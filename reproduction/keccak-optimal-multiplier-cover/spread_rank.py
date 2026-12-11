# SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
"""Check the Keccak moment matrices for extension-field lines in four coordinates."""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import iter_unpack
from rank_reference import extend

def xtime(v, q, modulus):
    mask = (1 << q) - 1
    result = 0
    for j in range(4):
        a = (v >> (q*j)) & mask
        result |= ((a << 1) ^ (modulus if a >> (q-1) else 0)) << (q*j)
    return result

def lines(q):
    modulus = {2: 0b111, 4: 0b10011}[q]
    seen = {0}
    for v in range(1, 1 << (4*q)):
        if v in seen:
            continue
        orbit = [v]
        for _ in range((1 << q) - 2):
            orbit.append(xtime(orbit[-1], q, modulus))
        assert xtime(orbit[-1], q, modulus) == v
        assert len(set(orbit)) == (1 << q) - 1 and not seen.intersection(orbit)
        seen.update(orbit)
        yield orbit[:q]
    assert len(seen) == 1 << (4*q)

def verify(path, n, q):
    data = path.read_bytes()
    rows = {m:int.from_bytes(v, 'little') for m,v in iter_unpack('<I200s' if n<=32 else '<Q200s', data)}
    full = (1 << n) - 1
    masks = [full ^ sum(1 << i for i in D) for h in range(4) for D in combinations(range(n), h)]
    assert len(masks) == len(rows) and set(masks) == rows.keys()
    base = {}
    extend(base, (rows[m] for m in masks if m.bit_count() >= n-2))
    faces = [m for m in masks if m.bit_count() == n-2]
    def predecessors(c):
        for mask in faces:
            bits = c & mask
            row = 0
            while bits:
                bit = bits & -bits
                row ^= rows[mask ^ bit]
                bits ^= bit
            yield row
    count = 0
    minimum = 1600
    for forms in lines(q):
        basis = base.copy()
        for c in forms:
            if extend(basis, predecessors(c)) == 1600:
                break
        minimum = min(minimum, len(basis))
        if len(basis) < 1600:
            raise ValueError((forms, len(basis)))
        count += 1
    assert count == ((1 << (4*q)) - 1) // ((1 << q) - 1)
    print(f'{n} input axes, GF({1<<q}), {count} lines, minimum rank {minimum}, SHA256 {sha256(data).hexdigest()}')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('file', type=Path)
    parser.add_argument('n', type=int)
    parser.add_argument('q', type=int, choices=[2,4])
    args = parser.parse_args()
    verify(args.file, args.n, args.q)
