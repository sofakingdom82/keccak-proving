"""Derive the masks from Keccak RHO and count the scheduled products."""
from statistics import median
from pathlib import Path

rho = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
shifts = {r + k for r in rho for k in (0, 1)}
total = 0
for n in (32, 16, 8, 4, 2, 1):
    assert all(0 <= r < 2*n for r in shifts)
    even = {r//2 for r in shifts if r%2 == 0}
    odd = {r//2 for r in shifts if r%2 == 1}
    neighbors = {(i+1)%n for i in odd}
    assert all((i+1)%n in even for i in odd-even)
    mask = sum(1 << r for r in shifts)
    if n in (32, 16):
        assert mask == {32: 0xe3807fb03e7dcfdf, 16: 0xf8fcffff}[n]
        charge = 1 + len(shifts)
    else:
        assert shifts == set(range(2*n))
        charge = 0 if n == 1 else 1 + 2*(n-1)
    print(2*n, hex(mask), charge, "right", sorted(odd-even))
    total += charge
    shifts = even | odd | neighbors
assert total == 94
rows = [list(map(int, line.split()[1:])) for line in Path(__file__).with_name("samples.txt").read_text().splitlines()[1:]]
print("Median ns for dot, carry, shared", [median(col) for col in zip(*rows)])
