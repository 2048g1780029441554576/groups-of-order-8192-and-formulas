#!/usr/bin/env python3
"""Check all class-three profiles with final dimension one and second dimension at least two."""
import argparse,csv,json,os,sys,shutil
from pathlib import Path
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT/'src'))
from engine import Scheduler,check_inodes,digest,setup,write,D,B
from plan import read_checks,profile,name

def eligible(p):
    return len(p)==3 and p[1]>=2 and p[2]==1
def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-j','--threads',type=int,default=2)
    ap.add_argument('--ram',type=int,default=2)
    ap.add_argument('--check-only',action='store_true')
    a=ap.parse_args()
    if a.threads<1 or a.ram<2:ap.error('need at least one thread and 2 GiB')
    check_inodes()
    cc=os.environ.get('CXX_LINES','clang++-21')
    if not shutil.which(cc):ap.error('set CXX_LINES to a clang++ compiler with _BitInt(256)')
    checks=read_checks()
    inputs=[ROOT/'checks.csv',*(ROOT/'src'/(x+'.py') for x in ('gl','zentral','plan','profiles','engine','gap_safe')),
        *(HERE/x for x in ('e_eins.cpp','e_base.hpp','e_rang.hpp','run.py'))]
    stamp=json.dumps({str(p.relative_to(ROOT)):digest(p) for p in inputs},sort_keys=True)
    Path('line-check').mkdir(exist_ok=True)
    os.chdir('line-check')
    lock=setup()
    old=D/'inputs.json'
    if old.exists() and old.read_text()!=stamp:raise SystemExit('Changed inputs. Start with a fresh line-check directory.')
    write(old,stamp)
    s=Scheduler(a)
    s.register('compile',lambda k,t:s.call(k,[cc,'-std=c++20','-march=native','-O3',HERE/'e_eins.cpp','-o',B/'line']) and None,mb=600,files=[B/'line'])
    s.register('gl',lambda k,t:s.call(k,[sys.executable,'-B',ROOT/'src/gl.py',10],out=Path('e_gl')) and None,files=['e_gl'])
    for test in (True,False):
        if not test and a.check_only:break
        wanted=[p for p in (checks if test else profile(13)) if eligible(p)]
        jobs={}
        for p in wanted:
            d,e,_=p
            key=f'line-{d}-{e}'
            deps=['compile','gl']+([] if test else ['test'])
            def count(key,t,p=p,test=test):
                d,e,_=p
                out,err=s.call(key,[B/'line',d,e,1]+(['test'] if test else []))
                tag=err.read_text().split()
                assert tag[:3]==['Summe',str(d),str(e)]
                parts=[x.split() for x in out.read_text().splitlines()]
                assert len(parts)==3*min(e,d)+int(e>d)
                assert all(len(x)==12 and int(x[10])>=0 and int(x[8])==int(x[9])*int(x[10]) for x in parts)
                value=sum(int(x[10]) for x in parts)
                assert value==int(tag[3])
                if test:assert value==checks[p],(p,value,checks[p])
                return value
            jobs[p]=s.register(key,count,deps,mb=150,priority=10 if not test and d in (4,5) else 0)
        def collect(k,t,jobs=jobs,test=test):
            rows={name(p):s.result[j] for p,j in jobs.items()}
            assert len(rows)==(28 if test else 7)
            if not test and (ROOT/'profiles.csv').is_file():
                with (ROOT/'profiles.csv').open() as f:
                    primary={r['profile']:int(r['count']) for r in csv.DictReader(f,delimiter=';')}
                assert all(primary[p]==v for p,v in rows.items())
                print('All seven alternative counts agree with the main run.')
            write(Path(k+'.csv'),'profile;count\n'+''.join(f'{p};{v}\n' for p,v in rows.items()))
            return len(rows)
        key='test' if test else 'extra'
        (D/(key+'.json')).unlink(missing_ok=True)
        s.register(key,collect,jobs.values(),files=[key+'.csv'])
    s.run()
    print('Calibration',s.result['test'],'profiles')
    if not a.check_only:print('Extra checks',s.result['extra'],'profiles')
if __name__=='__main__':run()
