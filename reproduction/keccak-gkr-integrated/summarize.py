from statistics import median
from pathlib import Path
root=Path(__file__).resolve().parent
for f,m in [('stack-data.txt','new'),('fast-data.txt','fast'),('noReplay-data.txt','noReplay')]:
    if not (root/f).exists(): continue
    observed={}
    for line in (root/f).read_text().splitlines()[1:]:
        trial,typ,n,d,p,v=line.split()
        if int(trial):
            observed.setdefault((int(n),int(d)),{}).setdefault(int(trial),{})[typ]=[int(p)/1e3,int(v)/1e6]
    print(f,'input,depth,trials,prove_pin_ms,prove_candidate_ms,change_pct,verify_pin_ms,verify_candidate_ms,change_pct')
    for (n,d),trials in observed.items():
        assert len(trials)==(8 if m=='new' else 10)
        fields=[n,d,len(trials)]
        for column in range(2):
            cases=[(a['pin'][column],a[m][column]) for a in trials.values()]
            fields.extend([round(median(v),3) for v in zip(*cases)])
            fields.append(round(100*median(y/x-1 for x,y in cases),2))
        print(*fields)
