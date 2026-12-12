"""Summarize paired observations and verify the integer cost identities."""
from itertools import groupby
from pathlib import Path
from statistics import median

for n in range(12):
    for w in range(2**n + 1):
        active, touched = w, 0
        for j in range(1, n + 1):
            active = (active + 1) // 2
            touched += active
            assert active == (w + 2**j - 1) // 2**j
        assert touched == (n + w - 1 - (w - 1).bit_count() if w else 0)

rows = [list(map(int, line.split())) for line in Path(__file__).with_name("samples.txt").read_text().splitlines()[1:]]
print("blocks inputs depth cached_us prefix_us median_change% cached_bytes prefix_bytes")
for key, group in groupby(rows, key=lambda r: r[:3]):
    block_count, inputs, depth = key
    series = list(group)
    written = (inputs + 511) // 512
    held = written + (written < block_count)
    scale = (24 // depth) * 1600 * 16
    assert len(series) == 10 and all(r[6:] == [scale * block_count, scale * held] for r in series)
    print(*key, *(median(r[i] for r in series) for i in [4, 5]),
          round(median(100 * (r[5]/r[4] - 1) for r in series), 2), *series[0][6:])
