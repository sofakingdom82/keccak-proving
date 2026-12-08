"""Check local quintic and septic incidences in four-dimensional binary spaces.

A degree-d projective divisor is encoded by a nonzero coefficient word of
length at most d+1. Its multiplicity at infinity is d minus its finite degree.
Only a common factor matters when deciding whether two supports are disjoint.
"""
from itertools import combinations


def multiply(a, b):
    product = 0
    while a:
        if a & 1:
            product ^= b
        a >>= 1
        b <<= 1
    return product


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def irreducibles():
    polynomials = []
    for candidate in range(2, 256):
        if all(remainder(candidate, p) for p in polynomials):
            polynomials.append(candidate)
    return polynomials


def support(word, degree, atoms):
    mask = int(word.bit_length() <= degree)
    for index, p in enumerate(atoms, start=1):
        if remainder(word, p) == 0:
            mask |= 1 << index
    return mask


def word_mask(words):
    return sum(1 << word for word in set(words))


def packed(candidates, needed, occupied=0):
    if needed == 0:
        yield ()
        return
    for i, (word, mask) in enumerate(candidates):
        if len(candidates) - i < needed:
            break
        if occupied & mask:
            continue
        for rest in packed(candidates[i + 1:], needed - 1, occupied | mask):
            yield (word, *rest)


def search():
    atoms = irreducibles()
    quintics = range(1, 64)
    qmask = {q: support(q, 5, atoms) for q in quintics}
    smask = {s: support(s, 7, atoms) for s in range(1, 256)}
    # The seven binary projective lines in the three-dimensional multiplier space.
    lines = [(0, a, b, c) for a, b, c in combinations(range(1, 8), 3) if a ^ b == c]
    multiples = {q: [tuple(multiply(q, u) for u in line) for line in lines] for q in quintics}
    all_multiples = {q: word_mask(multiply(q, u) for u in range(1, 8)) for q in quintics}
    seen = set()
    examples = {(2, 6): None, (3, 4): None, (4, 2): None}
    for a, b in combinations(quintics, 2):
        if qmask[a] & qmask[b]:
            continue
        for left in multiples[a]:
            for right in multiples[b]:
                words = {x ^ y for x in left for y in right}
                assert len(words) == 16
                family = word_mask(words)
                if family in seen:
                    continue
                seen.add(family)
                # Two independent nonzero multiples imply three over the binary field.
                quints = [(q, qmask[q]) for q in quintics if (all_multiples[q] & family).bit_count() >= 3]
                septics = [(s, smask[s]) for s in sorted(words - {0})]
                for (nq, ns), example in examples.items():
                    if example is not None:
                        continue
                    for chosen in packed(quints, nq):
                        blocked = 0
                        for q in chosen:
                            blocked |= qmask[q]
                        other = next(packed(septics, ns, blocked), None)
                        if other is not None:
                            examples[nq, ns] = (chosen, other, sorted(words))
                            break
    return len(seen), examples


if __name__ == "__main__":
    count, examples = search()
    print("Distinct spaces containing two coprime quintic planes:", count)
    for target, example in examples.items():
        print(target, example if example else "no local family")
