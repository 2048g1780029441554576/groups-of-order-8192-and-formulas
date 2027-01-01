#!/usr/bin/env python3
"""Recompute the profiles of groups of order 8192 from source."""
import os,sys,argparse,time,signal,shutil
from pathlib import Path
sys.dont_write_bytecode=True
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path('src').resolve()))
from engine import setup,signature,Scheduler
from plan import read_checks
from generate import prepare
from solve import tasks
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j','--threads',type=int,default=4,help='total number of workers, including OpenMP')
    parser.add_argument('--ram',type=int,default=6,help='memory budget in GiB, minimum 3 for a full run or 2 for calibration')
    parser.add_argument('--check-only',action='store_true',help='stop after calibration through order 4096')
    parser.add_argument('--cross',action='store_true',help='also run symbolic rank-two and word-based class-four checks')
    a=parser.parse_args()
    if a.threads<1:parser.error('need at least one thread')
    if a.ram<(2 if a.check_only else 3):parser.error('need at least 3 GiB for a full run or 2 for calibration')
    if not shutil.which(os.environ.get('GAP','gap')):parser.error('set GAP to a GAP executable')
    guard=setup()
    signal.signal(signal.SIGTERM,lambda *a:sys.exit(143))
    signature(a)
    s=Scheduler(a)
    full=not a.check_only
    prepare(s,full)
    checks=read_checks()
    sources,collect=tasks(s,checks,full)
    for p,items in sources.items():
        assert items and len(items)==len(set(items))
    # With optional checks, rebuild just the summaries, keeping previous solver jobs.
    for key in ('calibrated','total'):
        if key in s.jobs:(Path('done')/(key+'.json')).unlink(missing_ok=True)
    s.run()
    print('Calibration (profiles, checks)',*s.result['calibrated'][:2])
    if full:print('Profiles, computations, total',*s.result['total'])
    print('Elapsed seconds',round(time.monotonic()-s.started,2))
if __name__=='__main__':main()
