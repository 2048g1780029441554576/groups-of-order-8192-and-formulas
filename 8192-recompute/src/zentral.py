"""Count 2-groups with central Frattini subgroup C4 x C2^k.

Pure Python 3.10+, using Burnside's lemma on the rational canonical
classes of GL(d,2). All linear maps are tuples of columns encoded as
integers, with coefficient of basis vector i in bit i.
"""
from functools import cache
from itertools import combinations
from math import prod


def parts(n, bound=None):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, n if bound is None else bound), 0, -1):
            for tail in parts(n-i, i):
                yield (i,) + tail


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
    return c


def mod(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


@cache
def irreducibles(d):
    if d == 0:
        return ()
    return tuple(
        p for e in range(1, d+1) for p in range((1 << e)+1, 2 << e, 2)
        if all(mod(p, q) for q in irreducibles(e//2)))


def types(d):
    ff = tuple(sorted(irreducibles(d), key=lambda f:(f.bit_length(), f)))
    def rec(n, i):
        if not n:
            yield ()
        else:
            for j in range(i, len(ff)):
                f = ff[j]
                e = f.bit_length()-1
                if e > n:
                    break
                for m in range(1, n//e+1):
                    for p in parts(m):
                        for t in rec(n-m*e, j+1):
                            yield ((f, p),) + t
    yield from rec(d, 0)


def centralizer(t):
    c = 1
    for f, p in t:
        q = 1 << (f.bit_length()-1)
        z = sum(min(i,j) for i in p for j in p)
        for i in set(p):
            for j in range(1, p.count(i)+1):
                c *= q**j - 1
                z -= j
        c *= q**z
    return c


def matrix(t):
    cols = []
    fixed = {}
    for f, p in t:
        for m in p:
            a = 1
            for _ in range(m-1):
                a = mul(a, f)
            off = len(cols)
            if f == 3:
                fixed.setdefault(m, []).append(a << off)
            b = mul(a,f)
            size = b.bit_length()-1
            cols.extend(1 << (off+i+1) for i in range(size-1))
            cols.append((b ^ (1 << size)) << off)
    # A nonzero fixed covector is equivalent under the centralizer to
    # one vector on a shortest nonzero primary block for X + 1.
    avail = 1 << sum(len(x) for x in fixed.values())
    reps = []
    for m in sorted(fixed):
        tail = avail >> len(fixed[m])
        reps.append((fixed[m][0], avail-tail))
        avail = tail
    return tuple(cols), reps


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def act(a, v):
    y = 0
    while v:
        b = v & -v
        y ^= a[b.bit_length()-1]
        v ^= b
    return y


def compose(a,b):
    return tuple(act(a,v) for v in b)


def rank(cols):
    pivots = {}
    for v in cols:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def unit(n):
    return tuple(1 << i for i in range(n))


def evaluate(f, a):
    ident = unit(len(a))
    y = ident
    for j in range(f.bit_length()-2, -1, -1):
        y = compose(a, y)
        if (f >> j) & 1:
            y = tuple(i^v for i,v in zip(ident,y))
    return y


def symmetric(g):
    d = len(g)
    pairs = tuple(combinations(range(d),2))
    loc = {(i,i):i for i in range(d)}
    for t,(i,j) in enumerate(pairs,d):
        loc[i,j] = loc[j,i] = t
    s = list(g)
    for i,j in pairs:
        y = 0
        for r in bits(g[i]):
            for h in bits(g[j]):
                y ^= 1 << loc[r,h]
        s.append(y)
    return tuple(s)


def quotient(a, ell):
    # The first d coordinates denote squares, so ell^2 is encoded by ell.
    pivot = ell.bit_length()-1
    def proj(v):
        if (v >> pivot) & 1:
            v ^= ell
        return (v & ((1 << pivot)-1)) | ((v >> (pivot+1)) << pivot)
    assert act(a,ell) == ell
    return tuple(proj(v) for i,v in enumerate(a) if i!=pivot)


def shape_and_heights(a, d):
    # N = a - 1, K = image of the linear forms modulo ell.
    # A fixed functional on A/K has height >= j in the dual module iff
    # it annihilates K + im N + ker N^j. The dimension equals
    # rank N^j - rank(N^j K + im N^(j+1)).
    n = len(a)
    N = evaluate(3,a)
    h = []
    shape = []
    power = unit(n)
    r = n
    while True:
        nxt = compose(N,power)
        z = rank(nxt)
        h.append(1 << (r-rank(nxt + power[:d-1])))
        if r == z:
            break
        shape.append(r-z)
        power,r = nxt,z
    assert h[-1] == 1
    return tuple(shape), tuple(h)


def shape(a, f, k):
    deg = f.bit_length()-1
    v = evaluate(f, a)
    p = v
    r = len(a)
    sizes = []
    for _ in range(k//deg):
        w = rank(p)
        if r == w:
            break
        assert (r-w)%deg == 0
        sizes.append((r-w)//deg)
        p = compose(v,p)
        r = w
    return tuple(sizes)


@cache
def gaussian(n, m, q):
    if m < 0 or m > n:
        return 0
    return prod(q**n-q**i for i in range(m)) // prod(q**m-q**i for i in range(m))


@cache
def primary(shape, deg, k):
    # Birkhoff's formula for submodules of a finite primary module.
    q = 1 << deg
    ans = [0]*(k+1)
    for t in range(k//deg+1):
        for p in parts(t):
            if len(p) > len(shape) or any(m>n for m,n in zip(p,shape)):
                continue
            c = 1
            for i, (m,n) in enumerate(zip(p,shape)):
                u = p[i+1] if i+1<len(p) else 0
                c *= q**(u*(n-m))*gaussian(n-u, m-u, q)
            ans[t*deg] += c
    return tuple(ans)


def fixed_count(s, d, k, ell):
    a = quotient(s, ell)
    p,h = shape_and_heights(a,d)
    # All other irreducible primary factors are unaffected by the
    # invariant hyperplanes cut out by the fixed dual functionals.
    other = (1,) + (0,)*k
    for f in irreducibles(k):
        if f==3:
            continue
        t = shape(a,f,k)
        if t:
            v = primary(t, f.bit_length()-1,k)
            other = tuple(sum(v[i]*other[j-i] for i in range(j+1)) for j in range(k+1))
    def number(shape_one):
        vals = primary(shape_one, 1,k)
        return sum(vals[i]*other[k-i] for i in range(k+1))
    total = number(p)  # zero functional
    for j in range(len(p)):
        multiplicity = h[j]-h[j+1]
        if multiplicity:
            pp = list(p)
            pp[j] -= 1
            assert pp==sorted(pp,reverse=True)
            total += multiplicity*number(tuple(pp))
    return total


def count(d, k, exhaustive_ell=False):
    if k < 0 or d < 1 or k+1>d*(d+1)//2:
        return 0
    gl = prod((1<<d)-(1<<i) for i in range(d))
    mass = total = 0
    for t in types(d):
        c = centralizer(t)
        assert gl%c==0
        size = gl//c
        mass += size
        g,reps = matrix(t)
        if not reps:
            continue
        s = symmetric(g)
        if exhaustive_ell:
            reps = [(x,1) for x in range(1,1<<d) if act(g,x)==x]
        total += size * sum(mult*fixed_count(s,d,k,ell) for ell,mult in reps)
    assert mass==gl and total%gl==0
    return total//gl


if __name__ == '__main__':
    for n in range(3,12):
        data = {d:count(d,n-d-2) for d in range(1,n-1)}
        print(n,data,sum(data.values()),flush=True)
