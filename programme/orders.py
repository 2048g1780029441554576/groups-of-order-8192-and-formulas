"""Cross-check seven individual orders. All calculations here use integers.

The ZIP checks below concern the shape and counts of the input. Run the
separate GAP test to verify the constructions and distinguish the groups.
"""
from collections import Counter
import csv
from itertools import groupby
from math import comb
from zipfile import ZipFile

from count import DATA, rows, square, teile

TYPES = '9,1 9,2 18,1 18,3 18,4 36,9 36,10 72,39 72,40 72,41 144,182'.split()
TOTALS = {2304: 15756178, 4608: 9880287690, 6400: 16321501, 6912: 195304244,
          7680: 18517111304, 8748: 177044, 9216: 109103274336956}


def put(d, k, v):
    assert k not in d, k
    d[k] = v


def vector(s):
    return tuple(map(int, s.split(','))) if s else ()


def order(h):
    size, index = vector(h)
    assert size > 0 and index > 0
    return size


def profile(s, prime, size):
    p = vector(s)
    assert all(x > 0 for x in p) and prime**sum(p) == size
    return p


def check_archive(parents):
    # Records for each Sylow group are consecutive. Uniqueness is tested
    # without keeping all 241,992 records in memory.
    counts, sylows, pairs = Counter(), Counter(), Counter()
    path = DATA.parent / 'programme/2304/witnesses_2304.zip'
    with ZipFile(path) as archive, archive.open('witnesses.txt') as stream:
        assert sorted(archive.namelist()) == ['README.md', 'witnesses.txt', 'zeugen.g']
        assert archive.testzip() is None
        last = 0
        for i, block in groupby((tuple(map(int, line.split())) for line in stream), lambda x: x[0]):
            assert last < i <= 56092
            last = i
            seen, per_parent = set(), Counter()
            for _, parent, a, b in block:
                assert 0 < a < b < 256 and (a, b) not in seen
                seen.add((a, b))
                per_parent[parent] += 1
            for parent, z in per_parent.items():
                counts[parent] += z
                sylows[parent] += 1
                pairs[parent] += comb(z, 2)
    assert counts == {8582: 131672, 8589: 110320}
    assert sylows == {8582: 17107, 8589: 6358} and pairs == {8582: 585379, 8589: 1081011}
    assert all(parents[k][-1] == z for k, z in counts.items())


def check_parents(data):
    # Compare with Section 6.1, Tables 1 to 3 of arXiv:1306.4239v2.
    ranks = {32: 8, 64: 37, 128: 28, 144: 193, 192: 208, 256: 9, 288: 834,
             384: 54, 576: 558, 768: 8, 1152: 16}
    prior = {48: 34210, 72: 6, 96: 728926, 144: 68945, 192: 24889, 288: 10835672,
             384: 426, 576: 1980937, 768: 8, 1152: 1967974}
    five = {8590: 707578, 8588: 203006, 8582: 131664, 8675: 120310, 8589: 110292}
    first, higher, classes, at576 = Counter(), Counter(), Counter(), Counter()
    for (n, h, p, fixed, k), z in data.items():
        if n != 8:
            continue
        # Combine the primary layers of the Fitting group position by position.
        layers = [2**d for d in p]
        odd = [] if k == 1 else [3, 3] if k == 9 and h in ('9,1', '18,1') else [k]
        for j, v in enumerate(odd):
            if j == len(layers):
                layers.append(1)
            layers[j] *= v
        d = len(layers)
        parent, rem = divmod(2304, layers[-1])
        assert rem == 0
        nil = k == 9 and h in TYPES[:2]
        classes['nilpotent' if nil else 'nicht nilpotent', d, parent] += z
        if not nil:
            if d == 1:
                first[layers[0]] += z
            else:
                higher[parent] += z
                if parent == 576:
                    at576[h, k, p] += z
    assert len(classes) == 50 and sum(classes.values()) == TOTALS[2304]
    for row in rows('2304/fclasses.csv'):
        kind, d, m, z = row.values()
        assert classes.pop((kind, int(d), int(m))) == int(z)
    assert not classes and first == ranks and higher == {**prior, 576: 1980985}
    assert 112184 + sum(ranks.values()) + sum(prior.values()) == 15756130 == TOTALS[2304]-48
    parents, subtotals = {}, Counter()
    for row in rows('2304/parents.csv'):
        m, index, h, k, p, z = row.values()
        assert int(m) == 576 and 1 <= int(index) <= 8681 and int(z) > 0
        put(parents, int(index), (h, int(k), vector(p), int(z)))
        subtotals[h, int(k), vector(p)] += int(z)
    assert subtotals == at576 and len(parents) == 865
    assert Counter(x[1] for x in parents.values()) == {9: 717, 3: 134, 1: 14}
    independent = {}
    for row in rows('2304/independent.csv'):
        index, h, p, z = row.values()
        if h not in TYPES[:2]:
            put(independent, int(index), (h, 9, vector(p), int(z)))
    assert independent == {m: v for m, v in parents.items() if v[1] == 9}
    with (DATA / '2304/descendants_order_576.csv').open(encoding='utf-8', newline='') as stream:
        # The original descriptive heading itself includes an unquoted comma.
        assert next(stream).strip() == 'SmallGroup(576,i): i,number_of_descendants_of_order_2304'
        supplied = {}
        for m, z in csv.reader(stream):
            put(supplied, int(m), int(z))
    assert supplied == {m: v[-1] for m, v in parents.items()}
    assert sum(supplied.values()) == higher[576]
    assert [supplied[i]-z for i, z in five.items()] == [0, 0, 8, 0, 28]
    assert sum(v for i, v in supplied.items() if i not in five) - (prior[576]-sum(five.values())) == 12
    check_archive(parents)
    print('2304: 865 parents at order 576. Difference +48 = 8 + 28 + 12. GAP is a separate test.')


def kernel_counts(file):
    d = {}
    for row in rows('2304/' + file + '.csv'):
        size = int(row['Ordnung']) if 'Ordnung' in row else 9 << int(row['n'])
        n = (size//9).bit_length()-1
        h, k = row['Typ'], int(row.get('C', row.get('C_S(N)')))
        m, rem = divmod(size, order(h))
        assert not rem and h in TYPES and size == 9 << n and k in (1, 3, 9)
        p, f = profile(row['Profil'], 2, m), vector(row['Fixprofil'])
        assert len(p) == len(f) and all(0 <= y <= x and (x-y)%2 == 0 for x, y in zip(p, f))
        assert p == f if k == 9 else p[0] > f[0]
        z = int(row['Anzahl'])
        assert z > 0
        put(d, (n, h, p, f, k), z)
    return d


def check_nine():
    cal = kernel_counts('catalogue')
    active = kernel_counts('fixed')
    action = kernel_counts('actions')
    assert all(key[-1] == 9 for key in action) and all(key[-1] != 9 for key in active)
    assert len(cal) == 548
    assert {k: v for k, v in cal.items() if k[0]} == {
        k: v for k, v in (action | active).items() if k[0] <= 7}
    assert kernel_counts('catalogue2304') == {k: v for k, v in action.items() if k[0] == 8}
    assert kernel_counts('extensions') == {k: v for k, v in active.items() if k[0] >= 8}
    assert kernel_counts('direct') == {k: v for k, v in active.items() if k[0] == 8}
    # The direct test records individual M as well as total counts.
    direct, from_m, from_l = Counter(), Counter(), Counter()
    for file in ('je_L', 'je_M'):
        for row in rows('2304/' + file + '.csv'):
            key = (int(row['n']), row['Typ'], vector(row['Profil']), vector(row['Fixprofil']), int(row['C']))
            z = int(row['Anzahl'])
            assert z >= 0
            item = key + (row['L_Ordnung'], row['L_ID'])
            if file == 'je_L':
                direct[key] += z
                assert int(row['Fixordnung']) == 2**sum(key[3])
                if key[1] not in TYPES[:2]:
                    put(from_l, item, z)
            else:
                from_m[item] += z
    assert from_m == from_l  # Missing M rows represent zero contributions.
    assert +direct == {k: v for k, v in active.items() if 5 <= k[0] <= 8}
    frame, profiles, normal = Counter(), set(), {}
    names = ('A', 'A', 'C2', 'C2', 'C2', 'C4', 'V4', 'C8', 'D8', 'Q8', 'SD')
    for row in rows('2304/frames.csv'):
        n = int(row['n'])
        p = profile(row['Profil_P'], 2, 2**n)
        assert p not in profiles
        profiles.add(p)
        for h, key in zip(TYPES, names):
            frame[n, h] += int(row[key])
    assert len(profiles) == 124
    for row in rows('2304/normal.csv'):
        assert row['Profil'] == row['Fixprofil'] == 'SUMME' and row['C'] == '9'
        put(normal, (int(row['n']), row['Typ']), int(row['Anzahl']))
    assert len(normal) == 99 and normal == dict(frame)
    by_type = Counter()
    for (n, h, p, f, k), z in action.items():
        by_type[n, h] += z
    assert {k: z for k, z in normal.items() if z and (k[0] < 9 or k[1] in TYPES[5:])} == by_type
    assert [normal[9, h] for h in TYPES[:5]] == [10494213]*2 + [408641062-10494213-18028-96437]*3
    assert Counter(k[0] for k in active if k[0] >= 8) == {8: 253, 9: 454}
    check_parents(action | active)
    result = {}
    for n in (8, 9):
        non = Counter()
        for (i, h, p, f, k), z in active.items():
            if i == n:
                non[h] += z
        assert (sum(normal[n, h] for h in TYPES), sum(non.values())) == square(n, 3)
        for h in TYPES:
            result[9 << n, h] = normal[n, h] + non[h]
    return result


def fixed_data(name):
    result = {}
    for row in rows('fixed/' + name + '.csv'):
        r, a, m, d, z = (int(row[k]) for k in ('r', 'a', 'm', '|N|', 'Anzahl'))
        h, p = row['H'], row['Profil von N']
        n = r**a * m
        assert (r, m) in ((3, 4), (2, 9), (2, 15), (2, 25), (2, 27))
        assert d*order(h) == n and z > 0
        if p == '*':
            assert (n == 7680 and order(h) in (15, 30)) or (n == 9216 and h in TYPES[:5] + ['36,10'])
        else:
            profile(p, r, d)
        put(result, (n, h, p), z)
    return result


def check_9216(a):
    # For five quotients the A table combines both contributions on the same core.
    stars = set(TYPES[:5] + ['36,10'])
    mixed = {'18,3', '36,10'}
    assert {h for h, p in a if p == '*'} == stars
    non = {(h, p): z for (h, p), z in a.items() if h in stars and p != '*'}
    for row in rows('fixed/A9216_nonnormal.csv'):
        h, p, z = row.values()
        assert h not in stars and 0 < int(z) <= a[h, p]
        put(non, (h, p), int(z))
    b, parts, by_core = {}, Counter(), Counter()
    for row in rows('fixed/B9216.csv'):
        assert (row['r'], row['a'], row['m']) == ('2', '10', '9')
        h, p, w = row['H'], row['Profil'], row['Bezug']
        d, k, z = (int(row[x]) for x in ('|N|', '|K|', 'Anzahl'))
        assert h in TYPES and order(h)*d == 9216 and k in (1, 3, 9) and z > 0
        assert w in ({'P'} if k == 9 else {'O2(L)', 'N'} if k == 3 and h in mixed else {'N'})
        profile(p, 2, {'P': 1024, 'N': d, 'O2(L)': 2*d}[w])
        put(b, (h, k, w, p), z)
        parts[h, k] += z
        if k != 9 and h not in mixed:
            by_core[h, p] += z
    assert len(b) == 1099 and len(by_core) == 186
    assert dict(by_core) == {key: v for key, v in non.items() if key[0] not in mixed}
    result = {}
    for row in rows('fixed/totals9216.csv'):
        h, k9, k3, k1, total, status = row.values()
        x, y, z, t = map(int, (k9, k3, k1, total))
        assert t == x+y+z
        if h == 'SUMME':
            assert set(result) == set(TYPES)
            assert (x, y+z) == square(10, 3)
            assert (x, y, z) == tuple(sum(parts[j, k] for j in TYPES) for k in (9, 3, 1))
            assert t == sum(a.values()) == sum(b.values()) == TOTALS[9216]
        else:
            assert h in TYPES and (x, y, z) == tuple(parts[h, k] for k in (9, 3, 1))
            assert y+z == sum(v for (j, p), v in non.items() if j == h)
            assert t == sum(v for (j, p), v in a.items() if j == h)
            put(result, h, t)
    assert h == 'SUMME'
    return result


def check_fixed():
    small, a, b = map(fixed_data, ('catalogue', 'A', 'B'))
    assert len(small) == 1135 and small == {k: v for k, v in b.items() if k[0] <= 2000}
    assert {k: v for k, v in a.items() if k[0] not in (7680, 9216)} == {
        k: v for k, v in b.items() if k[0] > 2000}
    assert Counter(n for n, h, p in a) == {
        2916: 37, 3200: 158, 3456: 373, 3840: 150, 6400: 245, 6912: 583,
        7680: 204, 8748: 60, 9216: 334}
    totals = Counter()
    for (n, h, p), z in a.items():
        totals[n, h] += z
    assert {h: v for (n, h), v in totals.items() if n == 8748} == {
        '4,1': 25221, '4,2': 31706, '12,3': 120117}
    for n, exp in [(3200, 7), (6400, 8)]:
        assert sum(v for (i, h), v in totals.items() if i == n) == sum(square(exp, 5))
    b15 = {}
    for row in rows('fixed/B7680.csv'):
        h, z = row['H'], int(row['Anzahl'])
        assert (row['r'], row['a'], row['m']) == ('2', '9', '15')
        assert order(h)*int(row['|N|']) == 7680
        assert int(row['auflösbar']) == int(h not in ('60,5', '120,34'))
        assert z == sum(int(row[k]) for k in ('Hall_normal', 'Bild_3', 'Bild_5', 'Bild_15', 'A5_oder_S5'))
        if order(h) in (15, 30):
            assert a[7680, h, '*'] == int(row['Hall_normal'])
        put(b15, h, z)
    assert len(b15) == 10 and b15 == {h: z for (n, h), z in totals.items() if n == 7680}
    for exp in (8, 9):
        n = 15 << exp
        ns = totals[n, '60,5'] + totals[n, '120,34']
        assert (sum(v for (i, h), v in totals.items() if i == n)-ns, ns) == teile(exp, 15)
    assert ns == 99926
    b9 = check_9216({(h, p): z for (n, h, p), z in a.items() if n == 9216})
    assert b9 == {h: z for (n, h), z in totals.items() if n == 9216}
    return {k: v for k, v in totals.items() if k[0] in TOTALS}


def check_orders():
    computed = check_nine() | check_fixed()
    supplied, totals = {}, Counter()
    for row in rows('quotients.csv'):
        n, h, z = int(row['Ordnung']), row['H'], int(row['Anzahl'])
        put(supplied, (n, h), z)
        totals[n] += z
    assert supplied == computed and len(computed) == 112 and totals == TOTALS
    for n, z in sorted(totals.items()):
        print(f'g({n}) = {z}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check_orders()
