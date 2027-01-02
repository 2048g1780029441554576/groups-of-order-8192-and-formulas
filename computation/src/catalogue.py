"""Reconcile each orbit census before numbering the retained parents."""
from pathlib import Path
from math import prod
from collections import Counter
import sys
def frame(n,k):
    return prod((1<<n)-(1<<i) for i in range(k))
def gaussian(n,k):
    y,r=divmod(frame(n,k),frame(k,k))
    assert not r
    return y
def pairs():
    return [(n,d,n-d) for n in range(4,10) for d in range(2,n-1) if n-d<=d*(d+1)//2]
def merge():
    ids=Counter()
    with open('work/klein.txt','w',newline='\n') as small,open('work/eltern.txt','w',newline='\n') as big,open('work/stabilisatoren.txt','w',newline='\n') as classes:
        for n,d,e in pairs():
            prefix=f'{d}{e}'
            data=Path(f'log/polar-{d}.err').read_text().splitlines()
            [entry]=[s for s in data if s.startswith(f'{d} {e} ')]
            _,_,_,before,kept,mass,_=entry.split()
            assert int(mass)==gaussian(d*(d+1)//2,e)
            count=0
            with open('work/p'+prefix) as rows, open('work/c'+prefix) as groups:
                for line in rows:
                    i,dim,t,o,*q=map(int,line.split())
                    assert dim==d
                    count+=1
                    assert i==count and len(q)==e and t>=1+(n==9) and o>0 and not frame(d,d)%o
                    ids[n]+=1
                    if n==9:print(ids[n],d,t,*q,file=big)
                    else:print(n,ids[n],d,*q,file=small)
                    if o>192:
                        a,b,h,g,z=map(int,next(groups).split())
                        assert (a,b,h,g)==(n,i,d,o) and z>0
                        print(n,ids[n],d,o,z,file=classes)
                        total=0
                        for _ in range(z):
                            line=next(groups)
                            w,*u=map(int,line.split())
                            assert w>0 and o%w==0 and len(u)==d and all(0<x<1<<d for x in u)
                            total+=w
                            classes.write(line)
                        assert total==o
                assert count==int(kept)>0 and next(groups,None) is None
            print(d,e,before,kept,mass)
if __name__=='__main__':merge()
