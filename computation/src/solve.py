"""One exact nonnegative count per profile and method."""
from collections import defaultdict
from engine import *
from plan import *
import re

# These are domain choices, not a table of group counts. The word solver
# has a 48-row elimination buffer. Use only its tested range of frames.
WORD_TARGETS=set("""
3343 3352 3424 3433 3442 3451 3523 3532 3622 4324 4333 4342 4351
4423 4432 4441 4522 5233 5323 5332 5341 5422 5431 6232 6322 6331 7231 7321
""".split())

def repair_tail(path):
    """Discard only an uncommitted record left by an interrupted text write."""
    if not path.exists():return
    with path.open('rb+') as f:
        size=f.seek(0,2)
        if not size:return
        f.seek(max(0,size-4096))
        tail=f.read()
        if tail.endswith(b'\n'):return
        cut=tail.rfind(b'\n')+1
        assert cut or size<=len(tail)
        f.truncate(size-len(tail)+cut)

def numeric(v):
    assert re.fullmatch('0|[1-9][0-9]*',v),v
    return int(v)
def tagged(file,tag):
    a=[x.split() for x in file.read_text().splitlines() if x.startswith(tag+' ')]
    assert len(a)==1,(file,tag)
    return a[0]

def tasks(s,checks,full):
    modes=defaultdict(list)
    for p in list(checks)+(list(profile(13)) if full else []):
        target=sum(p)==13
        modes[target,route(p)].append(p)
        if not target:
            for a in alternatives(p):
                if a!='words' or s.args.cross:modes[False,a].append(p)
        if s.args.cross:
            if target and len(p)==4 and p[1]>=2 and code(p) in WORD_TARGETS:
                modes[True,'words'].append(p)
            if len(p)>=4 and p[0]==2 and p[1]>=2 and (not target or len(p)<=8):
                modes[target,'symbolic'].append(p)
    sources=defaultdict(list)
    def finish(key,method,rows,expected):
        result={}
        for p,v in rows:
            assert p not in result and type(v)==int and v>=0,(key,p,v)
            result[p]=v
        assert set(result)==set(expected),(key,set(expected)-result.keys(),result.keys()-set(expected))
        return {name(p):v for p,v in result.items()}
    for target,method in sorted(modes):
        ps=sorted(set(modes[target,method]),key=lambda p:(sum(p),p))
        stage='count' if target else 'check'
        groups=defaultdict(list)
        for p in ps:
            group=''
            if method in ('axis','sym','stream3','stream4','inc','carrier','nine','eight','wide','one'):group=name(p).replace(',','_')
            elif method=='graph':group='big' if sum(p[:2])>9 else 'small'
            elif method in ('fast','symbolic','bridge','four','words','joint','pc'):
                if target and method not in ('pc','fast'):group=code(p)
                elif method=='pc':group=code(p)[:3]
                else:group=code(p)[:2]
            groups[group].append(p)
        for group,pp in groups.items():
            key=(stage+'-'+method+('-'+group if group else ''))
            first=pp[0]
            args,env,needed=[],{},['plans']
            if target:needed.append('calibrated')
            if method!='base':needed+=['cc-'+method]
            if method in ('pc','fast','axis','graph','symbolic','bridge','four','inc','carrier','words'):
                needed+=['classes']
                if any(sum(p[:2])==9 for p in pp):env['BIG']='1'
                if method in ('four','words') and first[:2]==(7,3):
                    # The stabilizer of the first parent has order 61436067840.
                    # Use its conjugacy classes rather than enumerating a flag stabilizer.
                    needed+=['groups-E73']
                    env['ELTERN']='73'
                if first[:2]==(4,6) or method=='graph' and group=='big':
                    needed+=['dual6','dual7']
                    env['WEIT']='1'
            if method in ('axis','wide','sym'):
                d,e=first[:2]
                module=f'module-{d}{e}'
                if module not in s.jobs:
                    def mod(k,t,d=d,e=e):
                        _,err=s.call(k,['bin/module',d,e,1],t)
                        row=tagged(err,'Modul')
                        assert list(map(int,row[1:3]))==[d,e]
                        return numeric(row[3])
                    s.register(module,mod,['cc-module','gl8']+(['calibrated'] if target else []),1,256,32)
                needed.append(module)
                if method=='axis' and d+e==10 and d>=5:
                    env['ELTERN']=str(d)+str(e)
                    if e>=4:env['AX']='1'
                    needed.append('groups-'+('A' if e>=4 else 'E')+env['ELTERN'])
            if method in ('stream3','stream4'):
                needed.append('groups-E'+code(first)[:2])
            if method in ('one','nine','eight','wide','two'):needed.append('gl10')
            if method in ('eight','wide','two'):needed.append('twospaces')
            if method=='joint':needed.append('planes')
            if method=='base':args=[sys.executable,'-B','src/simple.py',13 if target else 1,13 if target else 12]
            else:
                d,e=first[:2]
                keys=[code(p) for p in pp] if method!='one' else []
                args=['bin/'+method]
                if method in ('axis','pc','fast','symbolic'):args+=['hoch_'+method+'_',' '.join(keys)]
                elif method in ('bridge','four','words'):args+=[method+'_',' '.join(keys)]
                elif method in ('graph','joint'):args+=['k3_'+method+'_',' '.join(keys)]
                elif method=='one':args+=[f'{d},{e}',1]
                elif method=='two':args+=[1,*[10*p[0]+p[2] for p in pp]]
                elif method in ('inc','carrier'):args+=[1,keys[0]]
                elif method in ('stream3','stream4'):args+=[1,keys[0][:2]]
                elif method=='sym':args+=[d,e,1]
                elif method=='wide':args+=[1,0,keys[0]]
                elif method in ('eight','nine'):args+=[1,d]
                else:raise ValueError(method)
            def run(k,t,method=method,pp=pp,args=args,env=env):
                p=pp[0]
                # The remaining kernels check incomplete final lines themselves.
                prefix={'inc':'i','carrier':'j','stream3':'strom','stream4':'strom'}.get(method)
                if prefix:repair_tail(W/(prefix+code(p)+'.log'))
                out,err=s.call(k,args,t,env)
                lines=[r.split() for r in out.read_text().splitlines() if r]
                rows=[]
                if method=='base':
                    rows=[(tuple(map(int,a.split(','))),numeric(v)) for a,v in lines]
                elif method=='one':
                    r=tagged(err,'Summe')
                    assert tuple(map(int,r[1:3]))==p[:2]
                    rows=[(p,numeric(r[3]))]
                elif method=='two':
                    for r in err.read_text().splitlines():
                        a=r.split()
                        if a[0]=='Summe':
                            d,h,v,n=map(int,a[1:5])
                            contributions=[numeric(z[5]) for z in lines if z[:2]==a[1:3]]
                            assert len(contributions)==n and sum(contributions)==v
                            rows.append(((d,2,h),v))
                elif method=='sym':
                    r=tagged(err,'Symp')
                    assert tuple(map(int,r[1:3]))==p[:2]
                    rows=[(p,numeric(r[3])+s.result['module-'+code(p)[:2]])]
                else:
                    for r in lines:
                        a=tuple(map(int,r[0]))
                        v=numeric(r[1])
                        if method in ('axis','wide'):v+=s.result['module-'+code(a)[:2]]
                        if method in ('inc','carrier'):assert r[3]=='1'
                        if method in ('wide','eight'):assert r[2]=='1'
                        if method=='nine':assert r[-1]=='1' and v==numeric(r[2])+numeric(r[3])
                        if method in ('stream3','stream4'):
                            assert r[2]=='1'
                            end=total=0
                            with (W/('strom'+code(a)+'.log')).open() as f:
                                for row in f:
                                    lo,hi,x=map(int,row.split())
                                    assert lo==end+1 and lo<=hi and x>=0
                                    end=hi;total+=x
                            assert total==v and end==int(r[3])
                            if a[:2]==(5,5):assert end==s.result['E55']
                        if method in ('pc','fast','axis','symbolic'):assert r[3]==r[4]
                        if method in ('bridge','four','words'):
                            with (W/(method+'_'+code(a)+'.parents')).open() as f:
                                assert sum(numeric(line.split()[1]) for line in f)==v
                        rows.append((a,v))
                return finish(k,method,rows,pp)
            nt=1;mb=300;pri=35 if not target else 8
            if method=='symbolic':mb=2560 if key=='count-symbolic-442111' else 1150
            if method=='joint':nt=3;mb=720
            if target and method=='symbolic' and code(first) in ('442111','532111','433111','63211'):
                nt=2 if code(first)!='442111' else 1
            if not target and method in ('four','bridge','symbolic','words') and group in ('44','45','54'):
                nt=2
            if method in ('bridge','inc','carrier','four','words'):
                mb=600
                if target and code(first) in ('35311','44311','45211','54211','5431','4531','4621','4441'):
                    nt=3;pri=17
                    if method=='bridge':mb=980
            if method=='axis' and target and first[:2] in ((5,5),(6,4)):
                nt=3;mb=1200;pri=21
            if method=='stream4' and target and first[1]>=4:nt=7 if first[0]==5 else 4;mb=560;pri=23
            if method=='stream3' and target:nt=2;mb=420;pri=15
            if target and method=='symbolic' and code(first) in ('442111','532111','433111'):pri=18
            if method=='symbolic' and not target:mb=500
            if method=='bridge' and target and code(first)=='54211':pri=20
            s.register(key,run,needed,nt,mb,pri)
            for p in pp:sources[p].append((method,key))
    def collect(test):
        if test:reference=read_checks()
        ps=list(checks) if test else list(profile(13))
        rows=['profile;count;methods']
        nmethods=0
        total=0
        for p in ps:
            z=[(m,s.result[k][name(p)]) for m,k in sources[p]]
            assert z and len({v for m,v in z})==1 and route(p) in {m for m,v in z},(p,z)
            v=z[0][1]
            if test:assert v==reference[p],(p,v,reference[p])
            total+=v;nmethods+=len(z)
            rows.append(f'{name(p)};{v};'+','.join(m for m,v in z))
        write(Path('calibration.csv' if test else 'profiles.csv'),'\n'.join(rows)+'\n')
        if not test:write(Path('total.txt'),str(total)+'\n')
        return [len(ps),nmethods,total]
    checkjobs=sorted({k for p in checks for m,k in sources[p]})
    s.register('calibrated',lambda k,t:collect(True),checkjobs,files=['calibration.csv'])
    if full:
        deps=sorted({k for p in profile(13) for m,k in sources[p]})
        s.register('total',lambda k,t:collect(False),deps,files=['profiles.csv','total.txt'])
    return sources,collect
