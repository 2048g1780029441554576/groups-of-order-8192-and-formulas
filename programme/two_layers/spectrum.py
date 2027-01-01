"""Frobenius orbits and Jordan products for two layers."""
from collections import Counter,defaultdict
from functools import cache
from math import prod,lcm
from time import process_time_ns
assert __debug__
def exact(a,b):
    v,r=divmod(a,b)
    assert r==0 and v>=0
    return v
@cache
def gl(p,d):
    return prod(p**d-p**i for i in range(d))
@cache
def gr(q,n,k):
    if not 0<=k<=n:return 0
    return exact(prod(q**(n-i)-1 for i in range(k)),prod(q**(k-i)-1 for i in range(k)))
@cache
def partitions(n,bound):
    if not n:return ((),)
    return tuple((i,)+l for i in range(1,min(bound,n)+1) for l in partitions(n-i,i))
@cache
def cw(t):
    return tuple(sum(a>=i for a in t) for i in range(1,max(t)+1))
@cache
def central(q,t):
    v=sum(a*a for a in cw(t))
    return prod(q**j-1 for m in Counter(t).values() for j in range(1,m+1))*q**(v-sum(m*(m+1)//2 for m in Counter(t).values()))
@cache
def birk(q,t,h):
    """Polynom der Untermoduln, abgeschnitten auf h über dem Restklassenkörper."""
    out=[0]*(h+1)
    def step(i,left,cap,wt):
        out[h-left]+=wt
        if not left or i==len(t):return
        for b in range(1,min(cap,t[i],left)+1):
            # beim Übergang von b_prev auf b wird der vorige Faktor bekannt
            # gr(t_i,b_i) * gr(b_i,b_next) / gr(t_i,b_next)
            w=wt*gr(q,t[i],b)
            if i:
                w=exact(w*gr(q,cap,b)*q**(b*(t[i-1]-cap)),gr(q,t[i-1],b))
            step(i+1,left-b,b,w)
    step(0,h,h,1)
    return tuple(out)
def rank(M,p):
    A=[list(x) for x in M]
    r=0
    for j in range(len(M)):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j],-1,p)
        for k in range(r+1,len(A)):
            if (v:=A[k][j]*inv%p):A[k]=[(x-v*y)%p for x,y in zip(A[k],A[r])]
        r+=1
    return r
@cache
def block(p,a,b,kind):
    """Spaltenlängen für J_a ⊗ J_b, Sym²(J_a) oder Λ²(J_a), Eigenwert 1."""
    if a==b==1:return () if kind=='alt' else (1,)
    if kind=='tensor' and min(a,b)==1:return (1,)*max(a,b)
    pairs=[(i,j) for i in range(a) for j in range(b) if kind=='tensor' or i<j or i==j and kind=='sym']
    ix={x:i for i,x in enumerate(pairs)}
    n=len(pairs)
    N=[[0]*n for _ in pairs]
    for k,(i,j) in enumerate(pairs):
        for u,v in [(i-1,j),(i,j-1),(i-1,j-1)]:
            if min(u,v)<0 or (u==v and kind=='alt'):continue
            if (u,v) in ix:N[k][ix[u,v]]+=1
            else:N[k][ix[v,u]]+=1 if kind=='sym' else -1
    M=[[v%p for v in x] for x in N]
    t=[];r=n
    while r:
        s=rank(M,p)
        assert s<r
        t.append(r-s)
        if not s:break
        M=[[sum(a*b for a,b in zip(row,col))%p for col in zip(*N)] for row in M]
        r=s
    return tuple(t)
def classes(p,d):
    L=lcm(*(p**i-1 for i in range(1,d+1)))
    labels=[];seen=set()
    for a in range(1,d+1):
        for x in range(0,L,L//(p**a-1)):
            if x in seen:continue
            orbit=[];y=x
            while y not in seen:
                orbit.append(y);seen.add(y);y=y*p%L
            assert len(orbit)==a and y==x
            labels.append(tuple(orbit))
    def rec(first,left,z,js):
        if not left:
            yield z,js
            return
        for i in range(first,len(labels)):
            o=labels[i];a=len(o)
            if a>left:break
            for b in range(1,left//a+1):
                for t in partitions(b,b):
                    yield from rec(i+1,left-a*b,z*central(p**a,t),js+tuple((x,k) for k in t for x in o))
    return L,rec(0,d,1,())
def spectrum(p,d,h):
    L,types=classes(p,d)
    # Nur ein Repräsentant der Ausgabebahn, keine Multiplikation mit dem Grad.
    small={};group=gl(p,d)
    from math import gcd
    for a in range(1,h+1):
        for x in range(0,L,L//gcd(L,p**a-1)):
            if x not in small:small[x]=a
    short={x:a for x,a in small.items() if all(x<=x*pow(p,i,L)%L for i in range(1,a))}
    bucket=Counter();mass=0;length=0
    for z,js in types:
        wt=exact(group,z)
        mass+=wt;length+=1
        data=defaultdict(list)
        for j,(x,a) in enumerate(js):
            if p!=2 and x in short:data[x].append((1,)*a)
            y=x*2%L
            if y in short:data[y].append(block(p,a,a,'sym' if p==2 else 'alt'))
            for k in range(j):
                v,b=js[k];y=(x+v)%L
                if y in short:data[y].append(block(p,a,b,'tensor'))
        key=[]
        for x,lists in data.items():
            w=short[x];r=min(h//w,max(map(len,lists)))
            if r:key.append((w,tuple(sum(u[i] for u in lists if len(u)>i) for i in range(r))))
        bucket[tuple(sorted(key))]+=wt
    assert mass==group
    count=[0]*(h+1)
    for key,wt in bucket.items():
        poly=[wt]+[0]*h
        for w,t in key:
            factor=birk(p**w,t,h//w)
            for i in range(h,w-1,-1):
                poly[i]+=sum(poly[i-j*w]*factor[j] for j in range(1,i//w+1))
        for i,y in enumerate(poly):count[i]+=y
    return [exact(a,group) for a in count],length,len(bucket)
def solve(p,n):
    vals={};t0=process_time_ns();a=b=0
    for d in range(1,n):
        e=n-d;D=d*(d+1)//2
        if e>D:continue
        N,k,j=spectrum(p,d,min(e,D-e))
        a+=k;b+=j
        vals[d,e]=N[-1]
    return vals,a,b,process_time_ns()-t0
