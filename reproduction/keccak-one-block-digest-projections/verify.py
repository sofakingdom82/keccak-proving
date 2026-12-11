"""Evaluate projected one-block Ethereum Keccak circuits and compare with PyCryptodome."""
import json
import operator
import random
from functools import lru_cache, reduce
from pathlib import Path
from Cryptodome.Hash import keccak

WORD = (1 << 64) - 1
RHO = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
RC = (1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001,
      0x8000000080008081, 0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a,
      0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
      0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a,
      0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008)
FULL = (WORD,) * 25
FIRST = (0, 0, 1, 13, 29, 45, 65, 96, 128, 232, 336, 440, 544, 648, 752, 856,
         960, 1040, 1120, 1200, 1280, 1360, 1440, 1520)
TAIL = {'bit': 32806, 'byte': 33789, 'selector': 34564, 'bloom': 34592}

def rotate(word, offset):
    return ((word << offset) | (word >> (64 - offset))) & WORD

def lanes(number):
    return tuple((number >> (64 * i)) & WORD for i in range(25))

def mix(state, combine):
    """Theta, rho and pi. OR propagates potentially variable or missing inputs."""
    parity = [reduce(combine, state[x::5]) for x in range(5)]
    out = [0] * 25
    for i, lane in enumerate(state):
        x, y = i % 5, i // 5
        d = combine(parity[(x-1) % 5], rotate(parity[(x+1) % 5], 1))
        out[y + 5 * ((2*x + 3*y) % 5)] = rotate(combine(lane, d), RHO[i])
    return out

@lru_cache(None)
def first_masks(n):
    return mix(lanes((1 << (8*n)) - 1), operator.or_)

def evaluate(message, plan):
    n = len(message)
    padded = bytearray(200)
    padded[:n] = message
    padded[n] ^= 1
    padded[135] ^= 128
    state = lanes(int.from_bytes(padded, 'little'))
    missing = (0,) * 25
    count = 0
    for r, selected in enumerate(plan):
        lin = mix(state, operator.xor)
        unknown = mix(missing, operator.or_)
        next_state = [0] * 25
        for i, keep in enumerate(selected):
            x, row = i % 5, i - i % 5
            j, k = row + (x+1)%5, row + (x+2)%5
            if keep & (unknown[i] | unknown[j] | unknown[k]):
                raise AssertionError(f'missing an input at round {r}, lane {i}')
            left, right = (~lin[j] & WORD), lin[k]
            if r == 0:
                vary = first_masks(n)
                paid = keep & vary[j] & vary[k]
                # Where one factor is fixed to one, its product copies the other wire.
                copy_right = keep & ~vary[j] & left
                copy_left = keep & vary[j] & ~vary[k] & right
                product = right & copy_right ^ left & copy_left
            else:
                paid, product = keep, 0
            product ^= (left & paid) & (right & paid)
            count += paid.bit_count()
            next_state[i] = (lin[i] ^ product ^ (RC[r] if i == 0 else 0)) & keep
        state = next_state
        missing = tuple(WORD ^ keep for keep in selected)
    return state[0].to_bytes(8, 'little'), count

def readout(b, kind):
    if kind == 'bit': return b[0] & 1
    if kind == 'byte': return b[0]
    if kind == 'selector': return b[:4]
    return tuple(int.from_bytes(b[i:i+2], 'big') & 2047 for i in (0, 2, 4))

def main():
    plans = {}
    for kind, rows in json.loads(Path(__file__).with_name('certificates.json').read_text()).items():
        assert all(mask.bit_count() == cost for mask, cost in rows)
        plans[kind] = [FULL] * (24 - len(rows)) + [lanes(mask) for mask, _ in rows]
    rng = random.Random(0x455448)
    messages = [m for n in range(136) for m in (bytes(n), b'\xff'*n, bytes(range(n)), rng.randbytes(n))]
    selectors = {b'transfer(address,uint256)': 'a9059cbb', b'balanceOf(address)': '70a08231', b'approve(address,uint256)': '095ea7b3'}
    messages += list(selectors)
    for m in messages:
        digest = keccak.new(digest_bits=256, data=m).digest()
        if m in selectors: assert digest[:4].hex() == selectors[m]
        for kind, plan in plans.items():
            output, cost = evaluate(m, plan)
            assert cost == (FIRST[len(m)] if len(m) < 24 else 1600) + TAIL[kind], (len(m), kind, cost)
            assert readout(output, kind) == readout(digest, kind), (m.hex(), kind)
    print(f'{len(messages)} messages across all 136 lengths, {len(messages) * len(plans)} projected circuits matched PyCryptodome; all gate counts and dependencies checked')

if __name__ == '__main__':
    main()
