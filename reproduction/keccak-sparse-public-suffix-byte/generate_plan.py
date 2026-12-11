#!/usr/bin/env python3
"""Emit the three public AND-selection masks (little-endian lanes, ascending tags)."""
import argparse
import functools
import operator
import struct

RHO = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
CONSTANTS = (1, 0x8082, 0x800000000000808A)
ALL_TAGS = (1 << 256) - 1
HAS_BIT = tuple(sum(1 << tag for tag in range(256) if tag >> axis & 1) for axis in range(8))


def index(x, y, z):
    return 64 * (x % 5 + 5 * (y % 5)) + z % 64


def neighbor(bit, advance):
    return index(bit // 64 + advance, bit // 320, bit)


def linear(values, merge):
    """Use XOR on values and OR on upper bounds for coefficient supports."""
    columns = [[functools.reduce(merge, (values[index(x, y, z)] for y in range(5)))
                for z in range(64)] for x in range(5)]
    result = [0] * 1600
    for lane, offset in enumerate(RHO):
        x, y = lane % 5, lane // 5
        for z in range(64):
            neighbors = merge(columns[(x - 1) % 5][z], columns[(x + 1) % 5][(z - 1) % 64])
            result[index(y, 2 * x + 3 * y, z + offset)] = merge(values[index(x, y, z)], neighbors)
    return result


def tag_union(word, tag):
    """Move each coefficient at u to u union tag."""
    for axis, mask in enumerate(HAS_BIT):
        if tag >> axis & 1:
            word = (word | (word << (1 << axis))) & mask
    return word


@functools.lru_cache(maxsize=250000)
def products(left, right):
    if left.bit_count() > right.bit_count():
        return products(right, left)
    result = 0
    while left and result != ALL_TAGS:
        low = left & -left
        result |= tag_union(right, low.bit_length() - 1)
        left ^= low
    return result


def coefficients(truth):
    for axis, mask in enumerate(HAS_BIT):
        truth ^= (truth & ~mask) << (1 << axis)
    return truth


def plan(byte, general):
    start = 8 * byte
    variable = [1 if general else int(j < 512 and not start <= j < start + 8) for j in range(1600)]
    public = [int(j in (512, 1087)) * ALL_TAGS for j in range(1600)]
    all_terms = [1] * 1600
    for axis in range(8):
        public[start + axis] = HAS_BIT[axis]
        all_terms[start + axis] |= 1 << (1 << axis)
    for constant in CONSTANTS:
        propagated = linear(variable, operator.or_)
        propagated_all = linear(all_terms, operator.or_) if general else None
        baseline = None if general else linear(public, operator.xor)
        fixed = None if general else [coefficients(item) for item in baseline]
        sampled = []
        for j in range(1600):
            b, c = neighbor(j, 1), neighbor(j, 2)
            nonlinear = products(propagated[b], propagated[c])
            sampled.append(nonlinear)
            if general:
                all_terms[j] = propagated_all[j] | products(propagated_all[b], propagated_all[c])
                variable[j] = (propagated[j] | products(propagated[b], propagated_all[c])
                               | products(propagated_all[b], propagated[c]))
            else:
                variable[j] = (propagated[j] | nonlinear | products(propagated[b], fixed[c])
                               | products(1 ^ fixed[b], propagated[c]))
                round_bit = ALL_TAGS if j < 64 and constant >> j & 1 else 0
                public[j] = baseline[j] ^ ((ALL_TAGS ^ baseline[b]) & baseline[c]) ^ round_bit
        yield sampled


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('byte', type=int, choices=range(64), metavar='BYTE')
    parser.add_argument('output')
    parser.add_argument('--general', action='store_true', help='allow an arbitrary 1600-bit common input state')
    args = parser.parse_args()
    with open(args.output, 'wb') as out:
        for selected in plan(args.byte, args.general):
            for tag in range(256):
                for lane in range(25):
                    lanes = selected[64 * lane:64 * (lane + 1)]
                    word = sum(((mask >> tag) & 1) << z for z, mask in enumerate(lanes))
                    out.write(struct.pack('<Q', word))


if __name__ == '__main__':
    main()
