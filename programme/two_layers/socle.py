"""Count embeddings from images of socle generators."""
from functools import cache
from math import prod
def exact(x,y):
    v,r=divmod(x,y)
    assert r==0,(x,y)
    return v
def gl(d):
    return prod((1<<d)-(1<<i) for i in range(d))
from linear import types,centralizer,companion_matrix,symmetric,rank,compose,evaluate
from itertools import combinations

@cache
def klassen(d):
    order=gl(d)
    row=[(companion_matrix(t),exact(order,centralizer(t))) for t in types(d)]
    assert sum(w for _,w in row)==order
    return row

@cache
def module(e):
    return [(t,centralizer(t)) for t in types(e)]

def fest(S,es):
    @cache
    def stufen(f):
        M=evaluate(f,S)
        v=M
        out=[0]
        b=f.bit_length()-1
        for _ in range(max(es)//b):
            r=exact(len(v)-rank(v),b)
            if r==out[-1]: break
            out.append(r)
            v=compose(v,M)
        return out
    @cache
    def prim(f,lam):
        h=stufen(f)
        q=1<<(f.bit_length()-1)
        n=1
        for j,k in enumerate(lam):
            if k>=len(h) or h[k]-h[k-1]<=j: return 0
            n*=q**h[k-1]*(q**(h[k]-h[k-1])-q**j)
        return n
    ans=[]
    for e in es:
        v=0
        for typ,aut in module(e):
            emb=1
            for f,lam in typ:
                emb*=prim(f,lam)
                if not emb: break
            v+=exact(emb,aut)
        ans.append(v)
    return ans

def klasse2(d,es):
    tot=[0]*len(es)
    for g,w in klassen(d):
        for i,v in enumerate(fest(symmetric(g),es)):
            tot[i]+=w*v
    return {(d,e):exact(v,gl(d)) for e,v in zip(es,tot)}

