"""e=2. Vollständigkeit durch doppelte Inzidenzzählung. Keine Elternlisten."""
from base import *
from klasse2_birkhoff import rank,act,symmetric
from itertools import combinations,product
import sys
def frame(n,k):
    return prod((1<<n)-(1<<i) for i in range(k))
def lines(b):
    return [(i,i) for i in range(b)]+list(combinations(range(b),2))
def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1
def spaces(n,r):
    for piv in combinations(range(n),r):
        rows=[[ (1<<j)|sum(1<<l for l in bits(u) if l<j) for u in range(1<<j) if not any((u>>k)&1 for k in piv)] for j in piv]
        yield from product(*rows)
def radical(b,qs):
    def val(x):
        return tuple(sum((x>>i)&(x>>j)&1 for k,(i,j) in enumerate(lines(b)) if (q>>k)&1)%2 for q in qs)
    h=list(map(val,range(1<<b)))
    return any(all(h[x^j]==h[j] for j in range(1<<b)) for x in range(1,1<<b))
def ker(rows):
    a={}
    for i,x in enumerate(rows):
        v=1<<i
        while x and x.bit_length() in a:
            y,w=a[x.bit_length()];x^=y;v^=w
        if not x:yield v
        else:a[x.bit_length()]=x,v

@cache
def mul(d):
    # Index einer Kubik, beta und Multiplikation mit x_i.
    code={}
    def bit(i,j,k):
        return 1<<code.setdefault(tuple(sorted((i,j,k))),len(code))
    return [[bit(i,j,k) for i,j in lines(d)] for k in range(d)]+[[bit(i,i,j)^bit(i,j,j) for i,j in lines(d)]]
def extend(d,b,q):
    return tuple(sum(1<<lines(d).index(lines(b)[j]) for j in bits(x)) for x in q)
def reduced(b):
    seen=set()
    maps=[]
    for g in product(range(1,1<<b),repeat=b):
        if rank(g)==b:maps.append((g,symmetric(g)))
    assert len(maps)==gl(b)
    for q in spaces(b*(b+1)//2,2):
        def key(q):
            x,y=q
            return tuple(sorted((x,y,x^y)))
        c=key(q)
        if c in seen:continue
        if len(list(ker([act(v,u) for v in mul(b) for u in q])))<2 or radical(b,q):continue
        stab=[]
        for g,M in maps:
            u=tuple(act(M,x) for x in q)
            a=key(u);seen.add(a)
            if a==c:
                tr=tuple(sum(((g[i]>>j)&1)<<i for i in range(b)) for j in range(b))
                stab.append(sum(x<<(b*i) for i,x in enumerate(tr)))
        yield q,stab
def census(d):
    # Zwei Kopplungszeilen. Basis des Bildes B: V -> M_2, plus S.
    m=mul(d);D=len(lines(d))
    off=len(mul(d)[0])*d+1
    total=0
    for b in range(min(4,d)+1):
        for basis in spaces(4,b):
            for S in range(16):
                mats=basis+(S,)
                if rank([a>>i&3 for a in mats for i in (0,2)])<2:continue
                if rank([((a>>i)&1)|((a>>(i+1))&2) for a in mats for i in (0,1)])<2:continue
                c=[[0]*D for _ in range(2)]
                for j,a in zip((*range(b),d),mats):
                    for bit in bits(a):
                        y=c[bit//2];shift=off*(bit%2)
                        for i,x in enumerate(m[j]):y[i]^=x<<shift
                x,y=c
                n=(1<<(2*D-rank(x+y)))-1
                for v in (x,y,[a^b for a,b in zip(x,y)]):n-=(1<<(D-rank(v)))-1
                assert n>=0
                total+=frame(d,b)*n
    return total
def run(d,base):
    mass=0;rows=[]
    for b,q,stab in base:
        x,y=extend(d,b,q)
        L=list(ker([act(v,u) for v in mul(d) for u in (x,y)]))
        if len(L)<2:continue
        orbit=exact(frame(d,b),len(stab))
        mass+=orbit*gl(2)*frame(len(L),2)
        rows.append((d,b,x,y,len(L),*L,len(stab),*stab))
    got=census(d)
    print(d,len(rows),mass,got,flush=True)
    assert got==mass
    return rows
if __name__=='__main__':
    base=[(b,q,s) for b in [2,3,4] for q,s in reduced(b)]
    for d in map(int,sys.argv[1:]):
        with open(DAT/f'zwei{d}','w',newline='\n') as f:
            for row in run(d,[a for a in base if a[0]<=d]):
                print(*row,file=f)
