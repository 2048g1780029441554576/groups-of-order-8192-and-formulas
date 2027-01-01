"""Contain GAP scratch files and watch the process group from its parent."""
import ctypes as c
from pathlib import Path
import os, platform, signal, stat, subprocess, sys, time

def check_inodes():
    # Compare used and total inodes directly, without rounding df -i output.
    fs=os.statvfs('/tmp')
    if fs.f_files and 2*(fs.f_files-fs.f_ffree)>fs.f_files:
        raise RuntimeError('More than half of /tmp inodes in use. Stopping.')

def stop_group(p):
    try:os.killpg(p.pid,signal.SIGKILL)
    except ProcessLookupError:pass
    p.wait()

def monitor(p,scratch,errors,limit):
    deadline=time.monotonic()+limit
    try:
        while True:
            check_inodes()
            if time.monotonic()>=deadline:
                raise TimeoutError(f'GAP exceeded {limit} seconds')
            length=os.fstat(errors.fileno()).st_size
            if length>65536:
                raise RuntimeError('GAP produced excessive diagnostics')
            if length and b'Error,' in Path(errors.name).read_bytes():
                raise RuntimeError('GAP reported an error. See '+str(errors.name))
            count=0
            for _,dirs,files in os.walk(scratch):
                count+=len(dirs)+len(files)
                if count>512:raise RuntimeError('GAP scratch file limit exceeded')
            try:rc=p.wait(timeout=0.25)
            except subprocess.TimeoutExpired:pass
            else:
                if os.fstat(errors.fileno()).st_size>65536 or b'Error,' in Path(errors.name).read_bytes():
                    raise RuntimeError('GAP reported an error. See '+str(errors.name))
                return rc
    except BaseException:
        stop_group(p)
        raise

def restrict(directory):
    # The kernel must deny creation itself outside this job. A failed
    # read/write open with O_CREAT may otherwise leave an empty file.
    if sys.platform!='linux' or platform.machine()!='x86_64':
        raise RuntimeError('Requires Linux x86-64 with Landlock support')
    lib=c.CDLL(None,use_errno=True)
    def call(n,*a):
        rc=lib.syscall(n,*a)
        if rc<0:raise OSError(c.get_errno(),'Landlock: '+os.strerror(c.get_errno()))
        return rc
    class Rule(c.Structure):
        _layout_='ms'
        _pack_=1
        _fields_=[('access',c.c_ulonglong),('fd',c.c_int)]
    call(444,0,0,1)
    create=sum(1<<i for i in range(6,13))
    rules=call(444,c.byref(c.c_ulonglong(create)),8,0)
    fd=os.open(directory,os.O_PATH|os.O_DIRECTORY)
    call(445,rules,1,c.byref(Rule(create,fd)),0)
    os.close(fd)
    if lib.prctl(38,1,0,0,0)!=0:raise OSError(c.get_errno(),'prctl')
    call(446,rules,0)
    os.close(rules)

if __name__=='__main__':
    check_inodes()
    scratch=Path(os.environ['TMPDIR']).resolve(strict=True)
    if scratch==Path('/tmp').resolve() or not stat.S_ISCHR(os.fstat(0).st_mode) or os.fstat(0).st_rdev!=os.stat('/dev/null').st_rdev:
        raise SystemExit('GAP requires a private TMPDIR and stdin from /dev/null')
    restrict(scratch)
    gap=sys.argv[1]
    os.execvp(gap,[gap,'-q','-A','--quitonbreak',str(Path(__file__).with_name('private.g').resolve()),*sys.argv[2:]])
