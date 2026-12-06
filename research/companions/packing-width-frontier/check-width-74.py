"""Replay the finite 44-channel calculation described in width-44.md (Python 3.9+)."""
from collections import Counter
from functools import cache
from itertools import product

CHANNELS = 44
WIDTH = 74
WEIGHTS = tuple(range(3, 20, 2))
BASE = tuple((w - 1) // 2 for w in WEIGHTS)
FEES = tuple(v + 1 for v in BASE)
DEGREES = (1, 2, 3, 4, 5)
CAPACITY = (3, 1, 2, 3, 6)


def dot(row, coefficients):
    return sum(n * c for n, c in zip(row, coefficients))


def width_floor(k):
    """Known lower bounds on coefficient width after shortening by a nonempty cut."""
    bound = max(k, (5 * k - 6) // 3)
    if k == 30:
        return max(bound, 48)
    if 31 <= k <= 33:
        return max(bound, 2 * k - 12)
    if 34 <= k < CHANNELS:
        return max(bound, 2 * k - 13)
    return bound


def cut_excludes(row):
    readers = CHANNELS - dot(row, FEES)
    return readers > 0 and width_floor(readers) > WIDTH - dot(row, WEIGHTS)


def relation_excludes(row):
    """Find a set of pairwise disjoint puncturing kernels with too many points."""
    weight = dot(row, WEIGHTS)
    surplus = dot(row, BASE) - (WIDTH - CHANNELS)
    for rank in range(2, min(8, surplus) + 1):
        for i, (n, w, local) in enumerate(zip(row, WEIGHTS, BASE)):
            if n == 0 or local >= rank:
                continue
            # If two blocks of the smallest weight fail the pair test, take one.
            copies = n if weight <= WIDTH + 2 * w else 1
            points = copies * (2 ** (rank - local) - 1)
            for j in range(i + 1, len(row)):
                if BASE[j] < rank and weight <= WIDTH + w + WEIGHTS[j]:
                    points += row[j] * (2 ** (rank - BASE[j]) - 1)
            if points >= 2 ** rank:
                return True
    return False


@cache
def no_forbidden_subset(row):
    if cut_excludes(row) or relation_excludes(row):
        return False
    return all(no_forbidden_subset(row[:i] + (n - 1,) + row[i + 1:])
               for i, n in enumerate(row) if n)


@cache
def partitions(weight, least=1):
    if weight == 0:
        return ((),)
    return tuple((d,) + tail for d in range(least, weight + 1)
                 for tail in partitions(weight - d, d))


@cache
def block_options(weight):
    """Allow repeated factors within a block and unlimited places above degree five."""
    options = set()
    base = (weight - 1) // 2
    for factors in partitions(weight):
        used = tuple(int(d in factors) for d in DEGREES)
        marked = any(d in factors for d in (1, 3, 5))
        options.add((used, base + int(marked)))
        if marked:
            continue
        if weight == 17 and factors == (2, 4, 4, 7):
            options.add(((0, 1, 0, 2, 0), base + 1))
        if weight == 19 and 2 in factors:
            options.add((used, base + 1))
        if weight == 19 and factors == (4, 4, 4, 7):
            options.add(((0, 0, 0, 3, 0), base + 1))
    return sorted(options)


def reader_bound(row):
    states = {(0,) * len(DEGREES): 0}
    for weight, count in zip(WEIGHTS, row):
        options = block_options(weight)
        for _ in range(count):
            after = {}
            for used, readers in states.items():
                for local_used, local_readers in options:
                    total = tuple(a + b for a, b in zip(used, local_used))
                    if all(n <= limit for n, limit in zip(total, CAPACITY)):
                        after[total] = max(after.get(total, 0), readers + local_readers)
            states = after
    # Every omitted weight-one block needs a distinct remaining rational place.
    return max((r + CAPACITY[0] - u[0] for u, r in states.items()), default=0)


def run():
    # Width-three and width-five blocks use at most five and ten distinct places.
    limits = [5, 10]
    for i in range(2, len(WEIGHTS)):
        for n in range(1, CHANNELS + 1):
            row = tuple(n if j == i else 0 for j in range(len(WEIGHTS)))
            if cut_excludes(row) or relation_excludes(row):
                limits.append(n - 1)
                break
        else:
            limits.append(CHANNELS)
    print("Block multiplicity limits", limits, flush=True)
    survivors = Counter()
    for row in product(*(range(n + 1) for n in limits)):
        if row[0] + row[1] > 11:
            continue
        # At most eleven blocks can be marked by rational, cubic or quintic places.
        # Grant every weight-17 and weight-19 block an extra reader, even if marked.
        if dot(row, BASE) + 11 + sum(row[-2:]) < CHANNELS:
            continue
        if dot(row, FEES) + 3 < CHANNELS:
            continue
        if no_forbidden_subset(row):
            bound = reader_bound(row)
            survivors[bound] += 1
            print(row, "reader upper bound", bound, flush=True)
    print("Surviving profiles by reader upper bound", sorted(survivors.items()))
    if not survivors or max(survivors) >= CHANNELS:
        raise SystemExit("This calculation did not establish the claimed exclusion.")


if __name__ == "__main__":
    run()
