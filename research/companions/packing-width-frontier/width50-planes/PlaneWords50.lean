import PlaneWords49
namespace PlaneWords50
open PlaneWords49 (points seen bits admits firstPair lastPoint)

def masks73 : Array Nat := #[
0,4,4,4,4,4,4,4,5,6,4,12,4,20,5,6,
5,6,7,4,4,4,12,20,5,4,20,6,5,12,6,4,
1,0,2,20,7,0,0,8,1,0,5,0,8,6,16,0,
1,12,0,2,16,0,7,0,5,16,8,0,2,0,0,6,
1,6,0,0,2,8,21,0,7,0,0,18,0,0,8,4,
1,16,0,14,5,2,0,0,9,0,7,0,16,4,0,0,
1,0,13,0,0,22,2,0,17,10,0,4,7,0,0,0,
5,0,16,0,8,0,0,6,3,4,0,0,0,0,7,24,
1,24,3,0,0,0,0,2,3,0,8,2,17,0,0,0,
3,0,0,0,0,0,18,8,1,2,0,16,8,0,1,0,
1,0,16,0,0,2,11,0,1,0,2,0,0,8,0,18,
9,0,0,0,3,16,0,0,17,0,1,10,0,2,0,0,
1,0,0,2,9,0,0,16,1,0,19,0,2,0,0,8,
17,2,10,0,0,0,1,0,3,8,0,0,0,18,0,0,
1,2,0,8,16,0,0,2,9,16,0,0,0,0,3,0,
3,0,1,16,0,10,0,0,1,0,0,0,3,0,24,2]

def masks75 : Array Nat := #[
0,4,4,4,4,4,4,4,0,4,0,0,0,0,4,0,
0,0,4,4,0,4,0,0,0,4,0,4,4,0,0,4,
1,6,0,16,0,32,5,0,0,64,5,6,0,2,0,128,
0,8,5,2,0,6,0,256,1,0,0,512,0,1024,5,6,
1,6,7,0,0,0,16,1024,1,0,32,0,5,512,0,4,
0,0,64,8,5,2,7,0,0,256,2,0,0,4,128,6,
1,0,8,6,5,16,2,0,0,0,7,4,0,0,256,32,
1,128,0,0,0,0,512,2,0,4,1024,64,5,6,7,0,
1,0,3,0,3,256,0,2,0,0,0,2,16,64,1024,0,
1,0,0,128,32,0,0,8,1,2,512,0,0,0,1,0,
1,512,0,0,64,2,8,0,1,0,2,0,3,0,0,16,
0,32,256,1024,2,0,0,0,0,0,1,0,128,2,3,0,
1,0,0,2,8,0,3,0,1,1024,16,0,2,128,0,0,
0,2,0,0,3,0,1,512,1,0,0,0,256,0,32,64,
1,2,128,0,0,0,0,2,0,16,0,256,512,0,2,0,
0,0,1,0,1024,8,64,0,1,0,3,32,3,0,0,2]


def mask (m d x : Nat) : Nat :=
  if m=7 then (if d=3 then masks73 else masks75)[x]! else PlaneWords49.mask m d x

def eligible (m a b c : Nat) : Nat×Nat :=
  let xs := points a b c
  ((seen (mask m 3) xs).2.2,(seen (mask m 5) xs).1)

/-- The final six bits name the six irreducible quintics. -/
def permitted (e : Nat×Nat) (cubics quintics large : Nat) : Bool :=
  6≤bits (e.2 &&& 2016)+1+large && admits e cubics quintics

def fivePlane (a b c : Nat) : Bool :=
  (a==6 && b==18 && c==41) || ((a==10 || a==12) && b==18 && c==37)

def sevenPlane (a b c : Nat) : Bool :=
  (a==18 && b==108 && c==161) || (a==36 && b==90 && c==133) || (a==54 && b==72 && c==133)

def test (m a b c : Nat) : Bool :=
  let e := eligible m a b c
  if m=5 then
    (permitted e 0 4 1 && !fivePlane a b c) || permitted e 0 5 2 || permitted e 0 5 1 ||
    permitted e 1 3 2 || permitted e 1 4 3 || permitted e 1 4 2 || permitted e 1 4 1
  else if m=6 then
    permitted e 0 6 0 || permitted e 0 7 1 || permitted e 2 4 2 || permitted e 2 4 1 ||
    permitted e 3 3 3 || permitted e 3 3 2
  else permitted e 3 4 1 && !sevenPlane a b c

def check (m a : Nat) : Bool :=
  (List.range (2^(m+1))).all fun b =>
    !firstPair a b || (List.range (2^(m+1))).all fun c => !lastPoint a b c || !test m a b c

theorem checked {m a b c : Nat} (ok : check m a=true) (bb : b<2^(m+1)) (cc : c<2^(m+1))
    (first : firstPair a b=true) (last : lastPoint a b c=true) : test m a b c=false := by
  have rows := (List.all_eq_true.mp ok) b (List.mem_range.mpr bb)
  simp only [first,Bool.not_true,Bool.false_or] at rows
  have col := List.all_eq_true.mp rows c (List.mem_range.mpr cc)
  simpa [last] using col
end PlaneWords50
