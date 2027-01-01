"""Translate the second construction into the two published tables.

BahnenB gives exponents of cyclic factors. GewichteB gives column lengths.
There is no input from W or Mittel until the final equality tests.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import csv

BASE = Path(__file__).resolve().parents[2] / 'results/2nm'


def read(name, bound):
    groups = defaultdict(dict)
    with (BASE / (name + '.csv')).open(encoding='utf-8', newline='') as stream:
        r = csv.reader(stream, delimiter=';')
        assert next(r) == ('n Art d Ziel_ungerade Ziel_2 Anzahl' if name == 'BahnenB'
                           else 'n Art d u Typ Zähler Nenner').split()
        for level, kind, odd, target, typ, *value in r:
            n, d, w = map(int, (level, odd, target))
            assert 0 <= n <= 9 and kind in ('L', 'Z', 'P', 'F')
            if n > bound:
                continue
            lam = tuple(map(int, typ)) if typ != '-' else ()
            assert all(i > 0 for i in lam) and lam == tuple(sorted(lam, reverse=True))
            assert sum(lam) <= n and d > 0 and d % 2 == 1 and w > 0 and d % w == 0
            key = lam, w
            block = groups[n, kind, d]
            assert key not in block
            if name == 'BahnenB':
                z, = value
                block[key] = int(z)
            else:
                a, b = map(int, value)
                block[key] = Fraction(a, b)
            assert block[key] > 0
    return groups


def factors(w):
    p = 3
    while p*p <= w:
        if w % p == 0:
            w //= p
            assert w % p
            yield p
        p += 2
    if w > 1:
        yield w


def elementary(columns, w):
    rows = (2**sum(c >= i for c in columns) for i in range(1, max(columns, default=0)+1))
    return tuple(sorted((*rows, *factors(w))))


@cache
def graphs(lam, f):
    """For f=4,8 enumerate subgroups of Y_2 x C_f projecting onto Y_2.

    For a fixed intersection of index r, enumerate the graphs modulo it.
    The sizes of successive doubles determine the type of the inverse image.
    """
    assert f in (4, 8)
    orders = tuple(2**a for a in lam)
    out = Counter()
    for r in (1, 2, 4, 8):
        if f % r:
            continue
        choices = [range(0, r, r//gcd(r, a)) for a in orders]
        for images in product(*choices):
            group = set()
            for y in product(*(range(a) for a in orders)):
                offset = sum(a*b for a, b in zip(y, images)) % r
                group.update(y+(z,) for z in range(offset, f, r))
            assert len(group)*r == prod(orders)*f
            cols = []
            while len(group) > 1:
                size = len(group)
                group = {tuple(2*x % a for x, a in zip(g, orders+(f,))) for g in group}
                h = size.bit_length() - len(group).bit_length()
                assert h > 0 and len(group) << h == size
                cols.append(h)
            out[tuple(sum(c >= i for c in cols) for i in range(1, max(cols, default=0)+1))] += 1
    return out


def translate(bound, moments):
    source = read('BahnenB' if moments else 'GewichteB', bound)
    out = Counter()

    def add(n, label, d, lam, w, z):
        if not z:
            return
        if moments:
            out[n, label, d, lam, w] += z
        else:
            out[n, label, d, elementary(lam, w)] += z

    for (n, kind, d), block in source.items():
        if kind == 'Z':
            assert (n, 'L', d) in source
            if moments:
                assert block.keys() <= source[n, 'L', d].keys()
            continue
        label = {'L': 'S', 'F': 'Sz', 'P': {15: 'A5', 21: 'A7', 105: 'A5'}.get(d)}[kind]
        assert label
        for (lam, w), z in block.items():
            add(n, label, d, lam, w, z)
            if kind != 'L':
                continue
            if n+3 <= bound and gcd(d, 21945) == 1:
                add(n+3, 'J1', 21945*d, lam, w, z)
            for f in (4, 5, 7, 8):
                base = 4**f-1
                if n+f > bound or gcd(d, base) != 1:
                    continue
                tag = 'L'+str(f)
                if not moments:
                    count = prod(gcd(x, f) for x in elementary(lam, w))
                elif f in (4, 8):
                    count = sum(mult*block.get((mu, w), 0)
                                for mu, mult in graphs(lam, f).items())
                else:
                    count = gcd(w, f)*z + block.get((lam, w*f), 0)
                add(n+f, tag, base*d, lam, w, count if moments else count*z)
                if f in (5, 7) and d % f:
                    if moments:
                        add(n+f, tag, base*d*f, lam, w, z)
                    add(n+f, tag, base*d*f, lam, w*f, (f-1)*z if moments else z)

    # In the P_s blocks combine L and Z before imposing the extra character.
    for (n, kind, d), block in source.items():
        if kind != 'L' or d % 3 == 0:
            continue
        total = Counter(block)
        total.update(source.get((n, 'Z', d), {}))
        for (lam, w), z in total.items():
            if moments:
                value = (1 << len(lam))*z + total[lam+(1,), w]
            else:
                value = (1 << (lam[0] if lam else 0))*z
            for s in range(2, bound-n+1):
                add(n+s, 'P'+str(s), d, lam, w, value)
    for s in range(2, bound-5):
        add(s+6, 'P'+str(s), 455, (), 1, 1)
        if s+7 <= bound:
            add(s+7, 'P'+str(s), 455, (), 1, 5 if moments else 3)
            add(s+7, 'P'+str(s), 455, (1,), 1, 2)
    if bound == 9:
        assert sum(map(len, source.values())) == (1861 if moments else 1601)
    return dict(out)


def compare(bound, w, weights):
    for name, actual, moments in [('W', w, True), ('Mittel', weights, False)]:
        other = translate(bound, moments)
        assert actual.keys() == other.keys(), (name, list(actual.keys() ^ other.keys())[:5])
        for key, z in other.items():
            assert z == actual[key], (name, key, z, actual[key])
        print('B ->', name, len(other), 'OK')
