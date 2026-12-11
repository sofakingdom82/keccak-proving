from count import operands
from pathlib import Path
import json
def bloom(i):
    pair,bit=divmod(i,11)
    return 16*pair+(8+bit if bit<8 else bit-8)
examples={'bit':([0],3),'byte':(list(range(8)),3),'selector':(list(range(32)),2),'bloom':([bloom(i) for i in range(33)],2)}
allplans={}
for key,(bits,nrounds) in examples.items():
    sets=[set(bits)]
    for r in range(1,nrounds):
        sets.append(set().union(*(operands(i) for i in sets[-1])))
    ordered=sets[::-1]
    allplans[key]=[[sum(1<<i for i in ss),len(ss)] for ss in ordered]
    print(key,[len(x) for x in ordered],(24-nrounds)*1600+sum(len(x) for x in ordered))
Path('certificates.json').write_text(json.dumps(allplans)+'\n')
