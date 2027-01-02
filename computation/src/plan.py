"""Generate positive compositions, then assign a solver to each survivor."""
from pathlib import Path
from profiles import profile
import csv
def name(p):return ','.join(map(str,p))
def code(p):
    assert max(p)<10
    return ''.join(map(str,p))
def calibration_profiles():
    return [p for i in range(1,13) for p in profile(i)]

def read_checks():
    with open('checks.csv') as f:
        assert next(f).strip()=='profile;count'
        out={}
        for k,v in csv.reader(f,delimiter=';'):
            p=tuple(map(int,k.split(',')))
            assert p not in out and sum(p)<13 and int(v)>=0
            out[p]=int(v)
    assert set(out)=={p for i in range(1,13) for p in profile(i)}
    return out

def route(p):
    c=len(p)
    if c<=2 or p[1]==1:return 'base'
    d,e,h=p[:3]
    if c==3:
        if h==1:return 'one'
        if e==2:return 'two'
        if d+e<=9 or d==4:return 'graph'
        if h==2:return 'joint'
        assert d+e==10 and h==3
        return 'stream3'
    if d==2:return 'pc'
    k=code(p)
    if h==1:
        if c==4:return 'nine' if e==2 else 'sym'
        if d==8:return 'wide'
        if d+e>=9:return 'axis'
        return 'fast'
    if c==4:
        if k=='8221':return 'eight'
        if k=='7321':return 'four'
        if k=='4621':return 'inc'
        if k in ('3541','3631','4531'):return 'carrier'
        if d+e==10:return 'stream4'
        if k in ('3235','7222'):return 'fast'
        return 'four'
    if c==5:
        if k in '35311 44311 45211 54211 32224 32323 32332 32341 33241 33313 42223 42322 42331'.split():return 'bridge'
        return 'symbolic'
    return 'symbolic' if d+e>=6 else 'fast'

def alternatives(p):
    c=len(p)
    if c<3 or p[1]==1:return []
    d,e,h=p[:3]
    if c==3:
        methods=[]
        if h==2 and d<=8 and e<=6:methods.append('joint')
        if h>=2 and (d+e<=9 or d==4):methods.append('graph')
        if (d,e) in ((3,3),(4,3),(3,4),(4,4),(5,4)) and h==3:methods.append('stream3')
        return methods
    if d==2:return []
    if c==4 and h>=2:
        methods=[]
        if d+e<=9:methods+=['four','words']
        if e==2 and h==2 and p[3]==1:methods+=['eight']
        if p[3]==1 and d+e<=8:methods+=['inc','carrier']
        if p[2:]==(2,1) and (d,e) in ((3,3),(4,3),(3,4),(4,4),(5,4)):methods+=['stream4']
        return methods
    if c==4 and e==2:return ['sym'] if d<=8 else []
    if c>=5 and h==1:
        return (['wide'] if e==2 and d<=8 else [])+(['axis'] if d+e<=8 else [])
    return ['bridge'] if c==5 and sum(p)<=11 else []

def initialise():
    from klasse2_birkhoff import types,centralizer
    from math import prod
    import zentral
    p=Path('work')
    checks=calibration_profiles()
    targets=list(profile(13))
    assert len(targets)==309 and len(set(targets))==309
    rows=list(checks)+targets
    for filename,test,fmt in [
        ('plan',lambda x:len(x)>=4 and x[1]>=2,code),
        ('plan4',lambda x:len(x)==4 and x[0]>=3 and min(x[1:3])>=2,lambda x:' '.join(map(str,x))),
        ('plan5',lambda x:len(x)==5 and x[0]>=3 and min(x[1:3])>=2,lambda x:' '.join(map(str,x))),
        ('k3_plan',lambda x:len(x)==3 and min(x[1:3])>=2 and (sum(x[:2])<=9 or x[0]==4),lambda x:' '.join(map(str,x))),
        ('pair_plan',lambda x:len(x)==3 and x[2]==2 and 2<=x[1]<=6 and x[0]<=8,lambda x:' '.join(map(str,x))),
        ('eins_plan',lambda x:route(x)=='one',lambda x:' '.join(map(str,x[:2])))]:
        with (p/filename).open('w',newline='\n') as f:
            for x in rows:
                if test(x):print(fmt(x),'-',file=f)
    with (p/'module').open('w',newline='\n') as f:
        for h in range(1,8):
            for t in types(h):
                print(h,centralizer(t),len(t),*(x for pol,lam in t for x in (pol,len(lam),*lam)),file=f)
    with (p/'k3_gl').open('w',newline='\n') as f:
        for d in range(9):
            g=prod(2**d-2**i for i in range(d))
            mass=0
            for t in zentral.types(d):
                o=zentral.centralizer(t)
                assert g%o==0
                print(d,g//o,*zentral.matrix(t)[0],file=f)
                mass+=g//o
            assert mass==g

if __name__=='__main__':initialise()
