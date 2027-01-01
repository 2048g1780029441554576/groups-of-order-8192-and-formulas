#!/usr/bin/env python3
"""Klasse 2 ([d,e], d+e=n): Weg 1 (Burnside über GL(d,2) + Birkhoff-Formel).

Invariant subspaces are counted separately for each pair of dimensions.
"""
from functools import cache
from itertools import combinations
from math import prod
import time


def parts(n, bound=None):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, n if bound is None else bound), 0, -1):
            for tail in parts(n - i, i):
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
        a ^= b << (a.bit_length() - b.bit_length())
    return a


@cache
def irreducibles(d):
    if d == 0:
        return ()
    return tuple(
        p for e in range(1, d + 1) for p in range((1 << e) + 1, 2 << e, 2)
        if all(mod(p, q) for q in irreducibles(e // 2))
    )


def types(d):
    ff = tuple(sorted(irreducibles(d), key=lambda f: (f.bit_length(), f)))

    def rec(n, i):
        if not n:
            yield ()
        else:
            for j in range(i, len(ff)):
                f = ff[j]
                e = f.bit_length() - 1
                if e > n:
                    break
                for m in range(1, n // e + 1):
                    for p in parts(m):
                        for t in rec(n - m * e, j + 1):
                            yield ((f, p),) + t

    yield from rec(d, 0)


def centralizer(t):
    c = 1
    for f, p in t:
        q = 1 << (f.bit_length() - 1)
        z = sum(min(i, j) for i in p for j in p)
        for i in set(p):
            for j in range(1, p.count(i) + 1):
                c *= q**j - 1
                z -= j
        c *= q**z
    return c


def companion_matrix(t):
    cols = []
    for f, p in t:
        for m in p:
            a = 1
            for _ in range(m - 1):
                a = mul(a, f)
            off = len(cols)
            b = mul(a, f)
            size = b.bit_length() - 1
            cols.extend(1 << (off + i + 1) for i in range(size - 1))
            cols.append((b ^ (1 << size)) << off)
    return tuple(cols)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def act(a, v):
    y = 0
    while v:
        b = v & -v
        y ^= a[b.bit_length() - 1]
        v ^= b
    return y


def compose(a, b):
    return tuple(act(a, v) for v in b)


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
    for j in range(f.bit_length() - 2, -1, -1):
        y = compose(a, y)
        if (f >> j) & 1:
            y = tuple(i ^ v for i, v in zip(ident, y))
    return y


def symmetric(g):
    d = len(g)
    pairs = tuple(combinations(range(d), 2))
    loc = {(i, i): i for i in range(d)}
    for t, (i, j) in enumerate(pairs, d):
        loc[i, j] = loc[j, i] = t
    s = list(g)
    for i, j in pairs:
        y = 0
        for r in bits(g[i]):
            for h in bits(g[j]):
                y ^= 1 << loc[r, h]
        s.append(y)
    return tuple(s)


def shape(a, f, k):
    deg = f.bit_length() - 1
    v = evaluate(f, a)
    p = v
    r = len(a)
    sizes = []
    for _ in range(k // deg):
        w = rank(p)
        if r == w:
            break
        assert (r - w) % deg == 0
        sizes.append((r - w) // deg)
        p = compose(v, p)
        r = w
    return tuple(sizes)


@cache
def gaussian(n, m, q):
    if m < 0 or m > n:
        return 0
    num = prod(q**n - q**i for i in range(m))
    den = prod(q**m - q**i for i in range(m))
    assert num % den == 0
    return num // den


@cache
def primary(sh, deg, k):
    q = 1 << deg
    ans = [0] * (k + 1)
    for t in range(k // deg + 1):
        for p in parts(t):
            if len(p) > len(sh) or any(m > n for m, n in zip(p, sh)):
                continue
            c = 1
            for i, (m, n) in enumerate(zip(p, sh)):
                u = p[i + 1] if i + 1 < len(p) else 0
                c *= (q ** (u * (n - m))) * gaussian(n - u, m - u, q)
            ans[t * deg] += c
    return tuple(ans)


def invariant_subspaces(mat, e):
    """Zahl der mat-invarianten Unterräume aller Dimensionen 0..e."""
    ans = [1] + [0] * e
    for f in irreducibles(e):
        sh = shape(mat, f, e)
        if sh:
            v = primary(sh, f.bit_length() - 1, e)
            ans = [sum(v[j] * ans[i - j] for j in range(i + 1)) for i in range(e + 1)]
    return ans


def count_class2_row(d, max_e):
    """Berechnet N([d, e]) für alle 0 <= e <= min(max_e, d*(d+1)//2)."""
    D = d * (d + 1) // 2
    e_lim = min(max_e, D)
    gl = prod((1 << d) - (1 << i) for i in range(d))
    mass = 0
    totals = [0] * (e_lim + 1)
    for t in types(d):
        c = centralizer(t)
        assert gl % c == 0
        size = gl // c
        mass += size
        g = companion_matrix(t)
        s = symmetric(g)
        vals = invariant_subspaces(s, e_lim)
        for e in range(e_lim + 1):
            totals[e] += size * vals[e]
    assert mass == gl
    out = {}
    for e in range(e_lim + 1):
        assert totals[e] % gl == 0
        out[e] = totals[e] // gl
    return out


