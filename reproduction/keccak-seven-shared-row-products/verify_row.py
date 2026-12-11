"""Audit the ordinary polynomial identities and the 31 nonzero polar ranks."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

DIMENSION = 6
MONOMIALS = tuple(combinations_with_replacement(range(DIMENSION), 2))
WIRES = ((1, 2), (5, 34), (18, 32), (4, 8), (10, 32), (20, 40), (33, 48))
OUTPUTS = ((0, 1), (3, 4), (3, 5), (2, 4, 6), (0, 2))


def product(left, right):
    """Coefficient bits for an ordinary degree-two binary polynomial in six variables."""
    result = 0
    for k, (i, j) in enumerate(MONOMIALS):
        coefficient = ((left >> i) & (right >> j)) & 1
        if i != j:
            coefficient ^= ((left >> j) & (right >> i)) & 1
        result |= coefficient << k
    return result


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def polar_rank(coefficients):
    rows = [0] * DIMENSION
    for k, (i, j) in enumerate(MONOMIALS):
        if i != j and (coefficients >> k) & 1:
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return rank(rows)


def audit():
    unit = 1 << 5
    gates = [product(left, right) for left, right in WIRES]
    target = []
    for i, wires in enumerate(OUTPUTS):
        a, b, c = (1 << ((i + offset) % 5) for offset in range(3))
        expected = product(b, c) ^ product(unit, a ^ c)
        actual = product(unit, unit) if i == 3 else 0
        for wire in wires:
            actual ^= gates[wire]
        assert actual == expected
        target.append(expected)

    spectrum = Counter()
    low = []
    for mask in range(1, 1 << 5):
        combination = 0
        for i, output in enumerate(target):
            if (mask >> i) & 1:
                combination ^= output
        result = polar_rank(combination)
        spectrum[result] += 1
        if result <= 4:
            low.append(mask)
    assert spectrum == {4: 11, 6: 20}
    # Any six-wire encoding would be the even [6,5] binary code.
    # Each pair of wires would give a separate nonzero output of rank at most four.
    pairs = list(combinations(range(6), 2))
    assert len(pairs) == 15 and len(low) < len(pairs)
    exponents = [0, 4, 5, 7, 8, 11, 12, 13, 15, 16, 20, 21, 23]
    for i in range(24):
        value = 1 << i
        nibble = value ^ (value << 1) ^ (value << 3)
        byte = value ^ (nibble << 4)
        assert byte ^ (byte << 8) ^ (byte << 16) ^ (value << 11) == sum(1 << (i+j) for j in exponents)
    print("Five polynomial identities verified; polar ranks:", dict(sorted(spectrum.items())))
    print("The 11 low-rank masks:", low)


if __name__ == "__main__":
    audit()
