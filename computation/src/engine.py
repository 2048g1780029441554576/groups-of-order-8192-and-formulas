"""Small dependency scheduler. Only a successfully validated job gets a commit file."""
import hashlib, json, os, subprocess, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from threading import Lock
from contextlib import ExitStack
from build import binary
try:import fcntl
except ImportError:fcntl=None;import msvcrt
def lock(f):
    # Released by the operating system when the program ends, however it ends.
    if fcntl:fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
    else:f.seek(0);msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)

W=Path('work')
L=Path('log')
B=Path('bin')
D=Path('done')
def digest(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda:f.read(2**20),b''):h.update(block)
    return h.hexdigest()

def write(path,data):
    tmp=path.with_name(path.name+'.tmp')
    tmp.write_bytes(data.encode())
    tmp.replace(path)

def setup():
    if not __debug__:raise SystemExit('Run Python without -O')
    for p in (B,W,L,D):p.mkdir(exist_ok=True)
    guard=(D/'lock').open('a')
    try:lock(guard)
    except OSError:raise SystemExit('This directory is already in use')
    return guard

class Scheduler:
    def __init__(self,args):
        self.args=args
        self.max_ram=args.ram*1024
        self.jobs={}
        self.result={}
        self.started=time.monotonic()
        self.lock=Lock()
        self.active=set()
        self.stop=False
        self.environment={k:v for k,v in os.environ.items() if k not in
            'WEIT BIG ELTERN AX INCP PROBE55 TMAX TMIN PRUEF QUER AUDIT ZEIT NOFIX NOINNER NORED ZDEBUG MON TRACE OMP_THREAD_LIMIT OMP_NUM_THREADS OMP_DYNAMIC OMP_NESTED'.split()}
    def register(self,key,fn,requires=(),threads=1,mb=256,priority=0,files=()):
        assert key not in self.jobs,key
        self.jobs[key]=(fn,tuple(requires),min(threads,self.args.threads),mb,priority,list(map(str,files)))
        return key
    def call(self,key,cmd,threads=1,env=None,feed=None,out=None,tag=''):
        with ExitStack() as stack:
            stdin=stack.enter_context(Path(feed).open('rb')) if feed else subprocess.DEVNULL
            stdout=stack.enter_context(Path(out or L/(key+tag+'.out')).open('wb'))
            stderr=stack.enter_context((L/(key+tag+'.err')).open('wb'))
            cost=L/(key+tag+'.time')
            childenv=dict(self.environment,OMP_NUM_THREADS=str(threads),OMP_DYNAMIC='FALSE',
                          OMP_MAX_ACTIVE_LEVELS='1',OMP_WAIT_POLICY='PASSIVE',MALLOC_ARENA_MAX='2',
                          LC_ALL='C',PYTHONDONTWRITEBYTECODE='1')
            childenv.update(env or {})
            with self.lock:
                if self.stop:raise InterruptedError
                start=time.monotonic()
                program,*rest=map(str,cmd)
                if program.startswith('bin/'):program=str(Path(binary(program[4:])).resolve())
                p=subprocess.Popen([program,*rest],stdin=stdin,stdout=stdout,stderr=stderr,
                                   env=childenv)
                self.active.add(p)
            try:
                rc=p.wait()
                write(cost,f'{time.monotonic()-start:.3f}\n')
                if rc:raise RuntimeError(f'{key}{tag} exited with {rc}, see {stderr.name}\n'+Path(stderr.name).read_text(errors='replace')[-700:])
            finally:
                with self.lock:self.active.discard(p)
        return Path(stdout.name),Path(stderr.name)
    def job(self,key,threads):
        fn,deps,_,_,_,files=self.jobs[key]
        path=D/(key+'.json')
        if path.exists():
            obj=json.loads(path.read_text())
            for f,h in obj['files'].items():
                if digest(f)!=h:raise RuntimeError(f'Corrupt artifact {f}. Start with an empty working directory.')
            return obj['data'],False
        start=time.monotonic()
        val=fn(key,threads)
        record=dict(data=val,files={f:digest(f) for f in files},seconds=round(time.monotonic()-start,3),threads=threads)
        write(path,json.dumps(record,sort_keys=True)+'\n')
        return val,True
    def run(self):
        plan=set(self.jobs)-self.result.keys()
        for key in plan:
            assert set(self.jobs[key][1])<=self.jobs.keys(),(key,self.jobs[key][1])
        q=ThreadPoolExecutor(self.args.threads)
        running={}
        cpu,ram=self.args.threads,self.max_ram
        last=time.monotonic()
        try:
            while plan or running:
                for key in sorted(plan,key=lambda k:(not (D/(k+'.json')).exists(),-self.jobs[k][4],k)):
                    _,deps,nt,mb,_,_=self.jobs[key]
                    if not all(d in self.result for d in deps):continue
                    if mb>self.max_ram:raise ValueError(f'{key} needs {mb} MiB')
                    if nt<=cpu and mb<=ram:
                        running[q.submit(self.job,key,nt)]=(key,nt,mb)
                        plan.remove(key)
                        cpu-=nt;ram-=mb
                    elif key in ('E55','count-stream4-5_5_2_1','count-stream4-6_4_2_1'):
                        # Make space for this prerequisite before starting more short counts.
                        break
                if not running:raise RuntimeError(f'Dependency cycle: {sorted(plan)}')
                done,_=wait(running,timeout=1,return_when=FIRST_COMPLETED)
                for f in done:
                    key,nt,mb=running.pop(f)
                    cpu+=nt;ram+=mb
                    data,new=f.result()
                    self.result[key]=data
                    if new:print(f'[{time.monotonic()-self.started:8.1f}s] {key} OK',flush=True)
                if time.monotonic()-last>55:
                    last=time.monotonic()
                    print(f'{len(plan)} waiting. Running',*(a[0] for a in running.values()),flush=True)
        finally:
            with self.lock:
                self.stop=True
                for p in self.active:
                    p.kill()
            q.shutdown(wait=True,cancel_futures=True)
            self.stop=False

def signature(args):
    # All source files, including the driver. Read the independent table only at calibration.
    files=[Path('run.py'),*sorted(p for p in Path('src').rglob('*') if p.is_file() and '__pycache__' not in p.parts)]
    obj={f.as_posix():digest(f) for f in files}
    path=D/'inputs.json'
    if path.exists() and obj!=json.loads(path.read_text()):
        raise RuntimeError('The sources changed. Use a fresh copy.')
    write(path,json.dumps(obj,sort_keys=True)+'\n')
