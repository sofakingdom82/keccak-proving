# SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
"""Verify every q-plane by explicit sets of coefficient masks and low-pivot elimination.

Independent of ranks.cpp's echelon-form enumeration and descending pivots.
Each retained null vector is checked against the newly added rows directly.
"""
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import prod
import argparse
import struct

def extend(basis, rows):
    rank = len(basis)
    for row in rows:
        while row:
            pivot = row & -row
            saved = basis.get(pivot)
            if saved is None:
                basis[pivot] = row
                rank += 1
                break
            row ^= saved
        if rank == 1600:
            break
    return rank

def null_vectors(basis):
    missing = [i for i in range(1600) if 1 << i not in basis]
    ordered = sorted(basis.items(),reverse=True)
    result = []
    for i in missing:
        v = 1 << i
        for p,row in ordered:
            if (v & row).bit_count() & 1:
                v |= p
        assert all(not ((v & row).bit_count() & 1) for p,row in ordered)
        result.append(v)
    return result

def gaussian_count(t, q):
    return prod((1<<t)-(1<<j) for j in range(q))//prod((1<<q)-(1<<j) for j in range(q))

def verify(path, n, t, q):
    fmt = '<I200s' if n<=32 else '<Q200s'
    source = {m:int.from_bytes(row,'little') for m,row in struct.iter_unpack(fmt,path.read_bytes())}
    masks = {(1<<n)-1 ^ sum(1<<i for i in missing)
             for count in range(4) for missing in combinations(range(n),count)}
    assert set(source)==masks
    base = {}
    extend(base, (source[k] for k in sorted(masks,reverse=True) if k.bit_count()>=n-2))
    faces = [k for k in sorted(masks,reverse=True) if k.bit_count()==n-2]
    @lru_cache(maxsize=None)
    def weights(c):
        out = []
        for s in faces:
            row = 0
            bits = c & s
            while bits:
                bit = bits & -bits
                row ^= source[s ^ bit]
                bits ^= bit
            out.append(row)
        return out

    # Coalesce equal planes by their full sorted set of members. A plane with
    # a full-rank parent is already certified. Keep Gaussian tables only for
    # the current depth and choose a single verified parent for each child.
    current = {(0,):base}
    for depth in range(1,q+1):
        active={}
        # The maximum bit in the first j vectors may be bounded by t-q+j:
        # every q-plane has at least j independent vectors on those axes.
        for parent,basis in current.items():
            for v in range(1,1<<(t-q+depth)):
                if v in parent:
                    continue
                child = tuple(sorted(parent+tuple(x^v for x in parent)))
                if child in active:
                    continue
                if basis is None:
                    active[child]=None
                elif depth==q:
                    # Compute the orthogonal complement once per parent,
                    # then ask directly whether any nonzero output survives.
                    if isinstance(basis,dict):
                        assert extend(basis.copy(),weights(v))==1600,(parent,v)
                    else:
                        for b in basis:
                            assert any((r&b).bit_count() & 1 for r in weights(v)), (parent,v,b)
                    active[child]=None
                else:
                    new=basis.copy()
                    rank=extend(new,weights(v))
                    if rank==1600:
                        active[child]=None
                    elif depth==q-1 and 1600-rank<=12:
                        kernel=null_vectors(new)
                        assert len(kernel)<=12,(depth,len(kernel))
                        link=[0]
                        for b in kernel:
                            link += [x^b for x in link]
                        active[child]=link[1:]
                    else:
                        active[child]=new
        assert len(active)==gaussian_count(t-q+depth,depth),(depth,len(active))
        print("depth",depth,"planes",len(active),"certified",sum(x is None for x in active.values()),flush=True)
        current=active
    assert all(x is None for x in current.values())

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('file',type=Path)
    parser.add_argument('n',type=int)
    parser.add_argument('t',type=int)
    parser.add_argument('q',type=int)
    args=parser.parse_args()
    verify(args.file,args.n,args.t,args.q)
