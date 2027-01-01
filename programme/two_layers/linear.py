"""Binary conjugacy classes and symmetric squares."""
from functools import cache
from itertools import combinations
from math import prod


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


