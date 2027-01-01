#!/usr/bin/env python3
"""Verify available additional results and show the methods for each profile."""
import csv,os,sys
from pathlib import Path
from collections import Counter
if not __debug__:raise SystemExit('Run Python without -O')
sys.dont_write_bytecode=True
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path('src').resolve()))
from plan import profile,name,route
def read(path,marks=False):
    with open(path) as f:
        rows={}
        for r in csv.DictReader(f,delimiter=';'):
            p=tuple(map(int,r['profile'].split(',')))
            assert p not in rows and sum(p)==13 and int(r['count'])>=0
            rows[p]=(int(r['count']),r['methods'].split(',') if marks else [])
    return rows

rows=read('profiles.csv',True)
assert set(rows)==set(profile(13)) and len(rows)==309
assert sum(v for v,_ in rows.values())==int(Path('total.txt').read_text())
for p,(v,methods) in rows.items():
    assert methods[0]==route(p)
    if methods==['base'] and len(p)>1:
        methods[:]=['birkhoff','socle'] if len(p)==2 else ['cyclic','pair-orbits']
for path,method,n in [('pq/extra.csv','ANUPQ',112),('line-check/extra.csv','upper-spaces',7)]:
    if not Path(path).exists():continue
    extra=read(path)
    assert len(extra)==n
    for p,(x,_) in extra.items():
        v,methods=rows[p]
        assert v==x,(p,v,x)
        methods.append(method)
    print(path,n,'matching rows')
hist=Counter()
lines=['profile;count;first;additional']
for p,(v,methods) in rows.items():
    assert len(methods)==len(set(methods))
    hist[len(methods)]+=1
    lines.append(f'{name(p)};{v};{methods[0]};'+','.join(methods[1:]))
out=Path('coverage.csv')
out.write_text('\n'.join(lines)+'\n')
for k,n in sorted(hist.items()):print(n,'profiles with',k,'method(s)')
print('Wrote',out)
