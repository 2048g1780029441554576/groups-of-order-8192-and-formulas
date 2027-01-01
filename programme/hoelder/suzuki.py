"""Check both ranks and liftability for Sz(8). Pass the GAP executable as argument."""
import subprocess,sys
from pathlib import Path
from ast import literal_eval
from itertools import product
assert __debug__
s=subprocess.check_output([sys.argv[1] if len(sys.argv)>1 else 'gap',
      '-q','-A','--quitonbreak',Path(__file__).with_name('ovoid.g')],
      stdin=subprocess.DEVNULL,text=True)
assert s.splitlines()[-1]=='OK'
T,F,M=(literal_eval(s.split(k+'=')[1].split(r)[0].replace(chr(92)+'\n','')) for k,r in zip('TFM',('F=','M=','OK')))
P=range(1,64)
assert len(M)==64 and all(len(r)==64 for r in M)
def codes(gs,d):
    t={};reps=[]
    for x in product(P,repeat=d):
        if x in t:continue
        v=1<<len(reps);reps.append(x);todo=[x]
        while todo:
            y=todo.pop()
            if y in t:assert t[y]==v;continue
            t[y]=v
            for g in gs:todo.append(tuple(g[i] for i in y))
    return t,reps
def add(a,b,c,d):return a^c,b^d^(a&c)
def rank(rows):
    B={}
    for x in rows:
        while x:
            i=x.bit_length()
            if i not in B:B[i]=x;break
            x^=B[i]
    return len(B)
def check(gs):
    l,rep=codes(gs,1)
    h,rr=codes(gs,2)
    a=[l.get((x,),0) for x in range(64)]
    b=[[h.get((x,y),0) for y in range(64)] for x in range(64)]
    cob=rank(a[x]^a[y]^a[M[x][y]] for x,y in product(P,repeat=2))
    assert cob==len(rep)
    # Work modulo four with one bit vector per digit. A row without
    # a unit pivot gives one more binary equation after division by two.
    B={};even=set()
    for (x,) in rep:
        for y,z in product(P,repeat=2):
            u,v=b[x][y],b[M[x][y]][z]
            e,g=b[y][z],b[x][M[y][z]]
            j,k=add(u^v,u&v,e^g,e|g)
            while j:
                i=j.bit_length()
                if i not in B:
                    if k>>(i-1)&1:k^=j
                    B[i]=(j,k);break
                p,q=B[i]
                if not k>>(i-1)&1:q^=p
                j,k=add(j,k,p,q)
            else:even.add(k)
    full=rank([p for p,q in B.values()]+list(even))
    h2=len(rr)-len(B)-cob
    lift=len(rr)-full-cob
    row=len(rr),len(B),cob,full,h2
    assert row == ((567,556,9,558,2) if len(gs)==1 else (195,190,5,190,0))
    print('T' if len(gs)==1 else 'T,F',*row,'liftable',lift)
    assert h2==(2 if len(gs)==1 else 0) and lift==0
check([T]);check([T,F]);print('OK')
