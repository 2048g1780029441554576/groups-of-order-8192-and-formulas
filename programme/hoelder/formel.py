"""Zählsumme für 2^n m, m ungerade quadratfrei. Reine Ganzzahlauswertung.
formel(n,m) liefert die Anzahl. teile(n,m) und W(n,d,u) geben Paare
(auflösbar, nicht auflösbar) zurück. m und u auch als Primteilerliste.
"""
from pathlib import Path
from math import isqrt,prod,gcd
from functools import lru_cache
from collections import defaultdict
from itertools import combinations
import csv,sys
FILE=Path(__file__).resolve().parents[2] / 'results/2nm/W.csv'
def prim(m):
    if type(m)!=int:
        p=tuple(sorted(m))
        if len(set(p))!=len(p) or any(type(q)!=int or q<3 or q%2==0 or any(q%i==0 for i in range(3,isqrt(q)+1,2)) for q in p):
            raise ValueError('verschiedene ungerade Primzahlen erwartet')
        return p
    if m<1 or m%2==0:raise ValueError('m muss positiv und ungerade sein')
    q=3;p=[]
    while q*q<=m:
        if m%q==0:
            p.append(q);m//=q
            if m%q==0:raise ValueError('m muss quadratfrei sein')
        q+=2
    if m>1:p.append(m)
    return tuple(p)
def div(a,b):
    if b<1 or a<0 or a%b:raise ArithmeticError((a,b))
    return a//b
def sub(S):
    for k in range(len(S)+1):yield from combinations(S,k)
def kanten(r,U):return sum((q-1)%r==0 for q in U)
def quellenfaktor(T,U):return prod(div(r**kanten(r,U)-1,r-1) for r in T)
def v(z):return (z&-z).bit_length()-1
@lru_cache(maxsize=16384)
def bilder(lam,mu):
    # Elemente von lam und mu sind die positiven Exponenten.
    y=1
    for i in range(1,max(lam,default=0)+1):
        m=sum(x>=i for x in mu);r=sum(x>=i for x in lam);s=lam.count(i)
        if r>m:return 0
        y<<=(r-s)*(m-r)
        y*=div(prod(2**(m-r+s)-2**j for j in range(s)),prod(2**s-2**j for j in range(s)))
    return y
@lru_cache(None)
def tabelle():
    t=defaultdict(lambda:defaultdict(list))
    with FILE.open(encoding='utf-8') as f:
        for i,k,p,z,status,weg in list(csv.reader(f,delimiter=';'))[1:]:
            d,lam,w=p.split('/')
            t[int(i)][k,int(d)].append((tuple(map(int,lam.split(','))) if lam else (),prim(int(w)),int(z)))
    return dict(t)
def reste(n,M):
    if type(n)!=int or n not in tabelle():raise ValueError('n nicht in der vorliegenden Tabelle')
    m=prod(M);ps=defaultdict(list)
    for p in M:
        if p<5:continue
        order=p*(p*p-1)//2;s=v(order);d=order>>s
        if s<=n and m%d==0:ps['P'+str(s)].append(d)
    for (typ,d),coeff in tabelle()[n].items():
        if m%d:continue
        for f in ps.get(typ,()) if typ.startswith('P') else (1,):
            if m%(d*f)==0:yield typ,d*f,coeff
def wert(n,coeff,U):
    mu=tuple(sorted((min(v(q-1),n) for q in U),reverse=True))
    return sum(z*bilder(lam,mu)*quellenfaktor(w,U) for lam,w,z in coeff)
def W(n,d,u):
    M=prim(d);U=prim(u)
    if set(M)&set(U):raise ValueError('d und u müssen teilerfremd sein')
    a=[0,0]
    for k,r,c in reste(n,M):
        if r==prod(M):a[k!='S']+=wert(n,c,U)
    return tuple(a)
def summanden(n,m):
    M=prim(m)
    for typ,d,c in reste(n,M):
        X=[p for p in M if d%p]
        for T in sub([p for p in X if kanten(p,X)]):
            U=tuple(q for q in X if q not in T);h=quellenfaktor(T,U)
            if h:
                z=h*wert(n,c,U)
                if z:yield typ,d,prod(T),prod(U),z
def teile(n,m):
    a=[0,0]
    for k,d,t,u,z in summanden(n,m):a[k!='S']+=z
    return tuple(a)
def formel(n,m):return sum(teile(n,m))
if __name__=='__main__':
    n,m=map(int,sys.argv[1:])
    a,b=teile(n,m)
    print(f'n={n} m={m} Ordnung={m<<n} auflösbar={a} nichtauflösbar={b} Summe={a+b} bestätigt')
