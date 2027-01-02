from plan import profile,route,name
from klasse2_birkhoff import count_class2_row
from cyclic import zyklisch_count
from sockel import klasse2,kette
import sys
n0,n1=map(int,sys.argv[1:])
rows=[p for n in range(n0,n1+1) for p in profile(n) if route(p)=='base']
out={}
for d in sorted({p[0] for p in rows}):
    es=[p[1] for p in rows if len(p)==2 and p[0]==d]
    if es:
        z=count_class2_row(d,max(es))
        for p,v in klasse2(d,es).items():
            assert v==z[p[1]]
            out[p]=v
    for p in rows:
        if p[0]!=d or len(p)==2:continue
        if len(p)==1:out[p]=1
        else:
            v=zyklisch_count(d)[-1]
            assert v==kette(d)
            out[p]=v
for p in rows:print(name(p),out[p])
