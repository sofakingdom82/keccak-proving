"""Enumerate one-step witnesses using only the preceding pre-chi slice."""
from collections import Counter
depths=(1,2,3,4,6,8,12,24)
best={}
def search(r, omitted):
    if r>24:
        for d in depths:
            counts=Counter((24-i)%d for i in omitted)
            miss=len(omitted)
            objective=(24-miss+max(counts.values(),default=0),miss)
            item=(*objective,tuple(omitted))
            if d not in best or item<best[d]:
                best[d]=item
        return
    search(r+1,omitted)
    omitted.append(r)
    search(r+2,omitted)
    omitted.pop()
search(2,[])
for d in depths: print(d,*best[d])
