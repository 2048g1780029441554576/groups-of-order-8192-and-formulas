"""Einbettungen nach Bildern von Sockelerzeugern zählen.
Die Polynome, Matrix- und Klassengrundfunktionen stammen aus dem 4096-Paket.
Keine Primärzerlegung des Zielraums, keine Unterraumformel.
"""
from base import *
from klasse2_birkhoff import types,centralizer,companion_matrix,symmetric,rank,compose,evaluate
from itertools import combinations
import sys,time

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

def fix(g):
    return 1<<(len(g)-rank([x^(1<<i) for i,x in enumerate(g)]))

@cache
def blaetter(k):
    # Gleiche Polarform, gemeinsames GL auf dem Radikal und Tausch der Blätter.
    z=0
    for a,w in klassen(k):
        z+=w*((1+fix(a))**2+1+fix(compose(a,a)))
    return exact(z,2*gl(k))

@cache
def kette(d):
    z=0
    for g,w in klassen(d):
        # Alternierende Formen = Quadriken modulo dem Raum der Quadrate
        ext=[x>>d for x in symmetric(g)[d:]]
        z+=w*(fix(g)-1)*fix(ext)
    return exact(z,gl(d))+sum(blaetter(k) for k in range(d-2,-1,-2))

