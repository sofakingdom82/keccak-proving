"""Build a finite interval certificate for all viable block profiles at width 84."""
from functools import cache
from itertools import count
from pathlib import Path
import json

UPPER = None
ZERO = (0,)*14
WEIGHTS = tuple(range(3,30,2))
READER = (1,2,3,4,5,6,7,8,9,10,11,12,14,15)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def change(x,i,n):return x[:i]+(n,)+x[i+1:]

@cache
def basic(x):
    w=dot(x,WEIGHTS)
    h=dot(x,range(2,16))
    d=h-sum(x)
    fails=(49>h if w>83 else 49>84-w+h or 245>3*(84-w)+8+5*h or
           (w>0 and 98>84-w+13+2*h) or (49<=33+h and 98>84-w+12+2*h))
    if fails:return ('c',x)
    for r in range(2,min(d-35,8)+1):
        for j in range(min(14,r-1)):
            if not x[j]:continue
            t=[0]*14
            t[j]=x[j] if w<=84+2*WEIGHTS[j] else 1
            for i in range(j+1,min(14,r-1)):
                if w<=84+WEIGHTS[j]+WEIGHTS[i]:t[i]=x[i]
            if sum((2**(r-i-1)-1)*t[i] for i in range(min(14,r-1)))>=2**r:
                return ('g',x,r,tuple(t))

def pure_caps():
    caps = [5, 10]
    for j in range(2,len(WEIGHTS)):
        for n in range(1,51):
            if basic(tuple(n if i==j else 0 for i in range(len(WEIGHTS)))):
                caps.append(n-1)
                break
        else:
            raise RuntimeError("No blocker for weight "+str(WEIGHTS[j]))
    return tuple(caps)
UPPER = pure_caps()
print("Upper bounds",UPPER,flush=True)

@cache
def obstacle(x):
    # Inspect predecessors first to prefer small, reusable witnesses.
    for i,v in enumerate(x):
        if v:
            prior=obstacle(change(x,i,v-1))
            if prior:return prior
    return basic(x)

def trivial(l,h):
    return 11<l[0]+l[1] or dot(h,READER)<38

witnesses=[]
rows=[]
def ref(pool,value):
    if value not in pool:pool.append(value)
    return pool.index(value)

@cache
def end(l,h):
    if trivial(l,h):return 's'
    v=obstacle(l)
    if v:return 'b'+str(ref(witnesses,v))
    if l==h:return 'r'+str(ref(rows,l))

@cache
def estimate(l,h,d):
    if end(l,h):return (1,None)
    if d==0:
        from math import prod
        return (max(1.1,prod(y-x+1 for x,y in zip(l,h))**0.7),None)
    candidates=[]
    for j,(a,b) in enumerate(zip(l,h)):
        for c in {(a+b+1)//2,a+1,b}:
            if a<c<=b:
                size=estimate(l,change(h,j,c-1),d-1)[0]+estimate(change(l,j,c),h,d-1)[0]
                candidates.append((size,(j,c)))
    return min(candidates)
def build(l,h):
    v=end(l,h)
    if v:return v
    j,c=estimate(l,h,2)[1]
    return [j,c,build(l,change(h,j,c-1)),build(change(l,j,c),h)]
assert all(basic(tuple(v+1 if i==j else 0 for i,v in enumerate(UPPER))) for j in range(2,14)), "missing pure blocker"
tree=build(ZERO,UPPER)
pure=[ref(witnesses,basic(tuple(v+1 if i==j else 0 for i,v in enumerate(UPPER)))) for j in range(2,14)]
assert all(v is not None for v in witnesses)
used=set(pure)
def gather(t):
    if isinstance(t,list):
        gather(t[2]);gather(t[3])
    elif t.startswith('b'):
        used.add(int(t[1:]))
gather(tree)
indices=sorted(used)
def remap(t):
    if isinstance(t,list):return [*t[:2],remap(t[2]),remap(t[3])]
    if t.startswith('b'):return 'b'+str(indices.index(int(t[1:])))
    return t
tree=remap(tree)
witnesses=[witnesses[i] for i in indices]
pure=[indices.index(i) for i in pure]
print('witnesses',len(witnesses),'candidate profiles',len(rows),'tree bytes',len(json.dumps(tree)),flush=True)
print(rows,flush=True)
d=dict(tree=tree,witnesses=witnesses,rows=rows,pure=pure)
base=Path.cwd()

w=d['witnesses']
n=len(w)
rows=d['rows']
m=len(rows)
zero=[0]*14
upper=list(UPPER)
def vec(x):return '!['+','.join(map(str,x))+']'
def head(imports):return (f'import {imports}\nnamespace Exhaustive49\nopen CertifyProfiles49\nopen CountProfiles\n'
    'set_option maxRecDepth 16384\nset_option maxHeartbeats 4000000\n')
def obj(b):
 return '⟨'+vec(b[1])+','+(('0,'+vec(zero)) if b[0]=='c' else str(b[2])+','+vec(b[3]))+'⟩'
data=head('CertifyProfiles49')+'def catalogue : Array Witness := #[\n'+',\n'.join(map(obj,w))+']\n'
data+=f'def bad (i : Fin {n}) : Witness := catalogue[i.val]!\n'
data+='def endpoints : Array Row := #['+',\n'.join(map(vec,rows))+']\n'
data+=f'def endpoint (i : Fin {m}) : Row := endpoints[i.val]!\n'
(base/'Data49.lean').write_text(data+'end Exhaustive49\n')

check=head('Data49')
parts=[]
for start in range(0,n,8):
 length=min(8,n-start)
 check+=f'private theorem good{start} : ∀ j : Fin {length},Valid (catalogue[{start}+j.val]!) := by decide +kernel\n'
 parts.append((start,length))
check+=f'theorem all_valid (i : Fin {n}) : Valid (bad i) := by\n  have hi := i.isLt\n'
for start,length in parts:
 check+=f'''  by_cases h{start} : i.val<{start+length}
  · let j : Fin {length} := ⟨i.val-{start},by omega⟩
    have eq : {start}+j.val=i.val := by dsimp [j]; omega
    have g := good{start} j
    simpa only [eq,bad] using g
'''
check+='  omega\nend Exhaustive49\n'
(base/'Witnesses49.lean').write_text(check)

def expr(t):
 if isinstance(t,str):
  if t=='s':return '.skip'
  return ('(.bad ' if t[0]=='b' else '(.row ')+t[1:]+')'
 return '(.branch '+str(t[0])+' '+str(t[1])+' '+expr(t[2])+' '+expr(t[3])+')'
def size(t):return 1 if isinstance(t,str) else size(t[2])+size(t[3])
blocks=[]
seq=count()
def parcel(t,lo,hi):
 i=next(seq)
 name='node'+str(i)
 if size(t)<=49:
  proof='by decide +kernel'
  body=expr(t)
 else:
  key,v,l,r=t
  a=parcel(l,lo,f'(put {hi} {key} {v-1})')
  b=parcel(r,f'(put {lo} {key} {v})',hi)
  body=f'.branch {key} {v} {a} {b}'
  proof=f'Bool.and_eq_true_iff.mpr ⟨{a}_ok,{b}_ok⟩'
 blocks.append(f'private def {name} : Tree {n} {m} := {body}\nprivate theorem {name}_ok : {name}.valid bad endpoint {lo} {hi}=true := {proof}\n')
 return name
root=parcel(d['tree'],'lower','upper')
s=head('Data49')+f'def lower : Row := {vec(zero)}\ndef upper : Row := {vec(upper)}\n'
s+='\n'.join(blocks)
s+=f'''theorem integer_census (x : Row) (high : Fits x upper) (slots : x 0+x 1≤11) (many : 38≤loads x) (safe : ∀ i,¬Fits (bad i).p x) :
    ∃ i,x=endpoint i := by
  have low : Fits lower x := by intro j; fin_cases j <;> exact Nat.zero_le _
  exact {root}.sound bad endpoint x slots many safe lower upper {root}_ok low high

end Exhaustive49
'''
(base/'Boxes49.lean').write_text(s)
# The certified pure profiles bound each degree from seven through twenty-nine.
s='import Boxes49\nimport Witnesses49\n'+head('WeightedPlaceZeros').replace('import WeightedPlaceZeros\n','')
s+='''open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar PackingShorten PackingReduction Module Packing37 BoundaryBlocks BoundaryCuts
theorem sampled {c : Code (V 49) 49 83} (hyp : Hyp 49 83) (I : Finset (Block c)) (many : 38≤loads (counts I)) :
    ∃ i,(counts I : Row)=endpoint i := by
  have safe (i) := CertifyProfiles49.excludes hyp I (bad i) (all_valid i)
  obtain ⟨cubes,quints,slots⟩ := BoundarySlots.limits hyp (by decide) I
  let x : Row := counts I
'''
for j,(v,wid) in enumerate(zip(upper[2:],d['pure']),2):
 s+=f'''  have bound{j} : x {j}≤{v} := by
    by_contra! high
    apply safe {wid}
    intro t
    fin_cases t
'''
 for k in range(14):
  s+=f'    · '+(f'exact (show {v+1}≤x {j} by omega)' if k==j else 'exact Nat.zero_le _')+'\n'
s+='  have high : Fits x upper := by\n    intro t\n    fin_cases t\n'
for t in ['cubes','quints']+['bound'+str(j) for j in range(2,14)]:s+='    · exact '+t+'\n'
s+='  exact integer_census x high slots many safe\n\n#print axioms sampled\nend Exhaustive49\n'
(base/'Profiles49.lean').write_text(s)
print('files rendered',n,'witnesses,',len(blocks),'checked tree parcels')
