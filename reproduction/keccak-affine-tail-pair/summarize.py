"""Median costs and paired changes. Negative changes mean less time."""
from statistics import median
from pathlib import Path

samples = Path(__file__).with_name("samples.txt").read_text().splitlines()[1:]
rows = [list(map(int, s.split())) for s in samples]
print("pairs  samples  reference    direct   shifted   direct%  shifted%")
for n in sorted({s[1] for s in rows}):
    group = [s[3:] for s in rows if s[1] == n]
    a, b, c = [median(col) for col in zip(*group)]
    d, e = [median(100*(s[j]/s[0]-1) for s in group) for j in (1, 2)]
    print(f"{n:5} {len(group):8} {a:10.1f} {b:9.1f} {c:9.1f} {d:9.2f} {e:9.2f}")
