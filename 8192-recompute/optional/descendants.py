#!/usr/bin/env python3
"""Independent descendant-tree check for small initial layers."""
import argparse, csv, fcntl, hashlib, json, os, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
os.chdir(HERE.parent)
sys.path.append(str(Path('src').resolve()))
from plan import profile, name, code, read_checks
from build import compile_pq
from gap_safe import monitor,check_inodes
WORK=Path('pq').resolve()
FAMILIES=((2,2),(2,3),(3,2))
def write(path,text):
    t=path.with_suffix('.tmp')
    t.write_text(text)
    t.replace(path)

def job(params):
    check_inodes()
    (d,e),rows,stage,number=params
    tag=f'{stage}-{d}{e}-{number}'
    before=time.monotonic()
    path=WORK/(tag+'.json')
    if path.exists():
        data=json.loads(path.read_text())
        assert sorted(data)==sorted(name(p) for p in rows)
        return data
    gap_script='PQAdresse:='+json.dumps(str(WORK/'pq'))+';;\n'
    gap_script+=(HERE/'count.g').read_text()
    gap_script+=f'ids:=Roots({d},{e});;\n'
    for p in rows:
        gap_script+=f'Print("Start {code(p)}\\n");Lauf({d+e},ids,{list(p[2:])});\n'
    gap_script+='Print("DONE\\n");QUIT;\n'
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        g=Path(tmp)/'run.g'
        g.write_text(gap_script)
        with (WORK/(tag+'.out')).open('wb') as out,(WORK/(tag+'.err')).open('wb') as err:
            p=subprocess.Popen(['/usr/bin/time','-f','%U %S %e %M','-o',WORK/(tag+'.time'),
                            sys.executable,'-B',Path('src/gap_safe.py').resolve(),gap,g],
                           stdin=subprocess.DEVNULL,stdout=out,stderr=err,start_new_session=True,
                           cwd=tmp,env=dict(os.environ,TMPDIR=tmp))
            if monitor(p,tmp,err,900):raise RuntimeError('GAP failed: '+str(err.name))
    lines=iter((WORK/(tag+'.out')).read_text().splitlines())
    root=next(lines).split()
    ids=list(map(int,root[1:]))
    assert root[0]=='ROOTS' and ids==sorted(set(ids)) and ids
    assert len(ids)==checks[(d,e)]
    data={}
    for p in rows:
        assert next(lines)=='Start '+code(p)
        values=[]
        for i in ids:
            line=next(lines).split()
            assert line[:2]==['OK',str(i)] and len(line)==len(p)
            a=list(map(int,line[2:]))
            assert all(x>=0 for x in a)
            values.append(a[-1])
        assert next(lines)=='Ende'
        val=sum(values)
        if stage=='test':assert val==checks[p],(p,val,checks[p])
        data[name(p)]=val
    assert next(lines)=='DONE' and next(lines,None) is None
    write(path,json.dumps(data,sort_keys=True)+'\n')
    print(tag,len(rows),'profiles',round(time.monotonic()-before,2),'seconds',flush=True)
    return data

def run(test,workers):
    stage='test' if test else 'extra'
    ps=[p for p in (checks if test else profile(13))
        if p[:2] in FAMILIES and len(p)>=(3 if test else 4)]
    jobs=[]
    for pair in FAMILIES:
        pp=[p for p in ps if p[:2]==pair]
        k=15 if test else 5
        for i in range(0,len(pp),k):jobs.append((pair,pp[i:i+k],stage,i//k))
    data={}
    with ThreadPoolExecutor(workers) as pool:
        for part in pool.map(job,jobs):
            assert not part.keys()&data.keys()
            data.update(part)
    assert len(data)==len(ps)
    if test:assert all(checks[p]==data[name(p)] for p in ps)
    else:assert len(data)==112
    write(WORK/(stage+'.csv'),'profile;count\n'+''.join(f'{name(p)};{data[name(p)]}\n' for p in ps))
    if not test and Path('profiles.csv').exists():
        with open('profiles.csv') as f:
            primary={a['profile']:int(a['count']) for a in csv.DictReader(f,delimiter=';')}
        assert all(primary[k]==v for k,v in data.items())
        print('Matched the primary run on all',len(data),'profiles.')
    print(stage,len(ps),'profiles',flush=True)

if __name__=='__main__':
    check_inodes()
    if not __debug__:raise SystemExit('Run Python without -O')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=1,choices=[1,2,3,4],help='concurrent GAP processes')
    parser.add_argument('--check-only',action='store_true',help='stop after calibration')
    args=parser.parse_args()
    gap=shutil.which(os.environ.get('GAP','gap'))
    if not gap:raise SystemExit('Set GAP to a GAP executable')
    gap=str(Path(gap).absolute())
    checks=read_checks()
    WORK.mkdir(exist_ok=True)
    lock=(WORK/'lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    files=[Path('checks.csv'),Path('src/plan.py'),Path('src/profiles.py'),Path('src/gap_safe.py'),Path('src/private.g'),
           *(HERE/n for n in ('build.py','descendants.py','count.g','count.patch'))]
    stamp=''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'\n' for f in files)
    marker=WORK/'inputs.txt'
    if marker.exists() and marker.read_text()!=stamp:raise SystemExit('Changed inputs. Start with a fresh pq directory.')
    write(marker,stamp)
    if not (WORK/'pq').is_file():compile_pq(WORK/'pq',gap)
    run(True,args.j)
    if not args.check_only:run(False,args.j)
