"""Power and alternating forms over the field with three elements."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from collections import Counter

@cache
def parts(n, bound=0):
    if n==0:return ((),)
    return tuple((i,)+l for i in range(1,min(bound or n,n)+1) for l in parts(n-i,i))

def rem(a,b):
    a=list(a)
    for i in reversed(range(len(a)-len(b)+1)):
        z=a[i+len(b)-1]
        for j,c in enumerate(b):a[i+j]=(a[i+j]-z*c)%3
    return any(a[:len(b)-1])

@cache
def irr(d):
    return tuple(f for k in range(1,d+1) for v in range(3**k)
                 if v%3 for f in [tuple(v//3**j%3 for j in range(k))+(1,)]
                 if all(rem(f,b) for b in irr(k//2)))
one=(2,1)

def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return tuple(x%3 for x in v)


@cache
def types(d):
    fs=irr(d)
    def rec(n,j):
        if not n:
            yield ()
            return
        for i in range(j,len(fs)):
            f=fs[i];k=len(f)-1
            if k>n:break
            for u in range(1,n//k+1):
                for rest in rec(n-k*u,i+1):
                    for p in parts(u):yield ((f,p),)+rest
    t=tuple(rec(d,0))
    assert sum(Fraction(1,central(c)) for c in t)==1
    return t

@cache
def central(c):
    z=1
    for f,p in c:
        q=3**(len(f)-1)
        a=sum(min(i,j) for i in p for j in p)
        for k in set(p):
            for i in range(1,p.count(k)+1):
                z*=q**i-1
                a-=i
        z*=q**a
    return z

@cache
def matrix(c):
    d=sum((len(f)-1)*sum(p) for f,p in c)
    out=[]
    for f,p in c:
        for i in p:
            a=(1,)
            for _ in range(i):a=mul(a,f)
            j=len(out);k=len(a)-1
            for l in range(k-1):out.append(tuple(int(r==j+l+1) for r in range(d)))
            out.append((0,)*j+tuple(-x%3 for x in a[:-1])+(0,)*(d-k-j))
    return tuple(out)

@cache
def wedge(c):
    m=matrix(c)
    pairs=list(combinations(range(len(m)),2))
    return tuple(tuple((m[i][k]*m[j][l]-m[i][l]*m[j][k])%3 for k,l in pairs) for i,j in pairs)

@cache
def tensor(c,b):
    return tuple(tuple(x*y%3 for x in r for y in s) for r in matrix(c) for s in matrix(b))

def rank(m):
    # Drei mögliche Koeffizienten
    basis={}
    for v in m:
        for i,x in enumerate(v):
            x=v[i]%3
            if not x:continue
            if i in basis:v=[a-x*b for a,b in zip(v,basis[i])]
            else:
                basis[i]=[x*b%3 for b in v]
                break
    return len(basis)

def mm(a,b):
    t=list(zip(*b))
    return [[sum(x*y for x,y in zip(r,c))%3 for c in t] for r in a]

@cache
def primary(m,f,limit):
    k=len(f)-1;d=len(m)
    if k>d:return ()
    a=[[int(i==j) for j in range(d)] for i in range(d)]
    for x in reversed(f[:-1]):
        a=mm(a,m)
        for i in range(d):a[i][i]=(a[i][i]+x)%3
    p=a;cols=[];old=0
    for i in range(limit):
        v=d-rank(p)
        if v==old:break
        assert (v-old)%k==0
        cols.append((v-old)//k)
        if v==d or i+1==limit:break
        old=v;p=mm(p,a)
    return tuple(cols)

@cache
def gauss(n,k,q):
    if k<0 or k>n:return 0
    a,b=prod(q**n-q**i for i in range(k)),prod(q**k-q**i for i in range(k))
    assert a%b==0
    return a//b

@cache
def local(q,cols,r):
    if not r:return 1
    z=0
    for p in parts(r):
        if len(p)>len(cols) or any(t>a for t,a in zip(p,cols)):continue
        w=1
        for a,b,c in zip(cols,p,p[1:]+(0,)):
            w*=q**(c*(a-b))*gauss(a-c,b-c,q)
        z+=w
    return z

@cache
def col(f,b):
    p=dict(b).get(f,())
    return tuple(sum(r>=i for r in p) for i in range(1,max(p,default=0)+1))

@cache
def count(e,c,extra,short=0):
    if not e:return 1
    z=[1]+[0]*e
    for f in irr(e):
        k=len(f)-1
        a=list(col(f,c)[:e//k])
        a+=[0]*(e//k-len(a))
        if f==one and short and short<=len(a):a[short-1]-=1
        for m in extra:
            for j,x in enumerate(primary(m,f,e//k)):a[j]+=x
        if not a[0]:continue
        while not a[-1]:a.pop()
        for i in range(e,0,-1):
            z[i]+=sum(z[i-j*k]*local(3**k,tuple(a),j) for j in range(1,i//k+1) if z[i-j*k])
    return z[e]

def normal(d,e):
    tot=[Fraction() for _ in range(3)]
    for c in types(d):
        Z=central(c);extra=(wedge(c),)
        z=count(e,c,extra)
        p=dict(c).get(one,())
        tot[0]+=Fraction(z,Z)
        tot[1]+=Fraction((3**len(p)-1)*z,Z)
        for u in set(p):
            w=(3**p.count(u)-1)*3**sum(j>u for j in p)
            tot[2]+=Fraction(w*count(e-1,c,extra,u),Z)
    assert all(v.denominator==1 for v in tot)
    return list(map(int,tot))

def two(d,e):
    for a in range(d):
        tot=[Fraction() for _ in range(e+1)]
        for c in types(a):
            for b in types(d-a):
                z=central(c)*central(b)
                for j in range(e+1):
                    p=count(j,c,(wedge(c),wedge(b)))
                    m=count(e-j,b,(tensor(c,b),))
                    tot[j]+=Fraction(p*m,z)
        for j,v in enumerate(tot):
            assert v.denominator==1
            if v:yield (a,j),int(v)

def data(d,e):
    for q,c in zip((1,3,9),normal(d,e)):
        if c:yield 0,q,(),c
    for f,c in two(d,e):yield 2,1,f,c

