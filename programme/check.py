"""Cross-check published tables offline. Run with Python 3.10+ without -O."""
from collections import Counter, defaultdict
from math import lcm
from pathlib import Path
import subprocess
import sys

from count import base_key, order8192, prime, rows, square, table, three
from profiles import compositions, fail
from orders import check_orders

HERE = Path(__file__).resolve().parent


def insert(mapping, key, value):
    assert key not in mapping, key
    mapping[key] = value


def split(text):
    return tuple(map(int, text.split(','))) if text else ()


def check8192():
    candidates = {p for p in compositions(13) if fail(p) == 0}
    assert len(candidates) == 309
    indexed = {}
    for i, row in enumerate(rows('8192/profiles.csv'), 1):
        p = split(row['Profil'])
        assert int(row['Nr']) == i and len(p) == int(row['Klasse'])
        insert(indexed, p, row)
    assert indexed.keys() == candidates
    totals = []
    for key in ('N', 'Z'):
        data = {}
        methods = {}
        for row in rows(f'8192/{key}.csv'):
            p = split(row['Profil'])
            assert row['n'] == '13' and row['Teil'] == 'A'
            assert row['Weg'] == indexed[p]['Weg ' + key]
            assert methods.setdefault(indexed[p][key], row['Weg']) == row['Weg']
            value = int(row['Anzahl'])
            assert value >= 0 and value == int(indexed[p]['Anzahl'])
            insert(data, p, value)
        assert len(methods) == (32 if key == 'N' else 33)
        assert data.keys() == candidates and list(data.values()).count(0) == 38
        totals.append(sum(data.values()))
    assert totals[0] == totals[1] == order8192() == 28879247138101957041153318843
    print('8192: 309 profiles, 38 zeros, g =', totals[0])


def degrees(r, bound):
    """First i with p dividing r^i - 1 for every prime encountered."""
    result = {}
    for i in range(1, bound + 1):
        x = r**i - 1
        p = 2
        while p * p <= x:
            if x % p == 0:
                result.setdefault(p, i)
                while x % p == 0:
                    x //= p
            p += 1
        if x > 1:
            result.setdefault(x, i)
    return result


def check_square():
    bases = table('2np2/B.csv', 'n', 'a', 'b')
    corrections = table('2np2/R.csv', 'n', 'p')
    bj = {}
    for row in rows('2np2/B_j.csv'):
        n, a, b, j = (int(row[k]) for k in ('n', 'a', 'b', 'j'))
        assert 0 <= j <= n and (n, a, b) in bases and row['Typ'] in 'ZDFI'
        insert(bj, (n, a, b, j, row['Typ']), int(row['Anzahl']))
    assert len(bj) == 1908 and min(bj.values()) > 0
    # Compute the same normal contributions from labelled targets.
    targets, factors, sums = {}, {}, Counter()
    for row in rows('2np2/targets.csv'):
        insert(targets, (int(row['n']), row['target']), int(row['count']))
    for row in rows('2np2/multiplicities.csv'):
        key = tuple(int(row[x]) for x in ('n', 'a', 'b'))
        target = row['target']
        mult = int(row['multiplicity'])
        assert mult > 0
        insert(factors, (*key, target), mult)
        sums[key] += mult * targets[key[0], target]
    assert (len(targets), len(factors)) == (1063, 5995)
    assert set(targets) == {(n, t) for n, a, b, t in factors}
    assert sums == {key: int(row['B']) for key, row in bases.items()}
    # Independently sum every applicable congruence by image size and type.
    series = defaultdict(Counter)
    seen = set()
    for row in rows('2np2/congruences.csv'):
        n, k, u, j, value = (int(row[x]) for x in ('n', 'k', 'Rest', 'j', 'Anzahl'))
        profile, kind = split(row['Profil_P']), row['Typ']
        key = (n, profile, kind, k, u, j)
        assert key not in seen and sum(profile) == n and 0 <= k <= n <= 11
        assert kind in 'ZDFIJ' and value > 0 and 0 <= j <= n
        seen.add(key)
        series[n][k, u or 1, j, 'I' if kind == 'J' else kind] += value
    assert len(seen) == 11162
    covered = set()
    for n in range(12):
        for x in range(1, max(2, 2**n), 2):
            key = base_key(n, x)
            covered.add(key)
            terms = Counter()
            for (k, u, j, kind), value in series[n].items():
                if (x - u) % (2**k) == 0:
                    terms[j, kind] += value
            for kind in 'ZDFI':
                for j in range(n + 1):
                    assert terms[j, kind] == bj.get((*key, j, kind), 0)
                assert sum(terms[j, kind] for j in range(n + 1)) == int(bases[key][kind])
            assert sum(terms.values()) == sums[key]
    assert len(bases) == 112 and bases.keys() == covered
    # Active cases. Check the support without relying on the correction table.
    deg = degrees(2, 11)
    assert len(corrections) == 98 and sum(int(row['R']) == 0 for row in corrections.values()) == 48
    assert {k for k, row in corrections.items() if int(row['R'])} == {
        (n, p) for p, f in deg.items() for n in range(f, 12)}
    rj, pieces = {}, Counter()
    for row in rows('2np2/R_j.csv'):
        n, p, j, d, z = (int(row[x]) for x in ('n', 'p', 'j', 'log_p_K', 'Anzahl'))
        kind = row['Sylow']
        assert kind in ('Z', 'E') and d in (0, 1) and 0 <= j <= n - deg[p] and z > 0
        insert(rj, (n, p, j, d, kind), z)
        pieces[n, p, kind + str(d)] += z
    assert len(rj) == 267
    for (n, p), row in corrections.items():
        fields = ['Z1', 'E1', 'Z0', 'E0']
        assert all(pieces[n, p, k] == int(row[k]) for k in fields)
        assert sum(int(row[k]) for k in fields) == int(row['R'])
        assert int(row['g']) == sum(square(n, p))
    catalogue = table('2np2/Eichung.csv', 'n', 'p')
    assert catalogue.keys() == {(n, p) for n in range(12) for p in range(3, 45)
                                if prime(p) and (p*p << n) <= 2000} | {(7, 5), (8, 3), (8, 5), (9, 3), (10, 3)}
    for (n, p), row in catalogue.items():
        assert (p*p << n) == int(row['Ordnung'])
        parts = square(n, p)
        assert parts == (int(row['B']), int(row['R']))
        assert sum(parts) == int(row['g']) == int(row['Referenz'])
    differences = {}
    compared = set()
    for row in rows('2np2/Vergleich.csv'):
        n, p = int(row['n']), int(row['p'])
        order, total = int(row['Ordnung']), int(row['g'])
        assert (p*p << n) == order and sum(square(n, p)) == total
        assert order not in compared
        compared.add(order)
        if row['Tabelle']:
            diff = total - int(row['Tabelle'])
            assert diff == int(row['Differenz'])
            if diff:
                differences[order] = diff
        else:
            assert not row['Differenz']
    assert compared == {p*p << n for n in range(11) for p in range(7, 224)
                        if prime(p) and 2000 < (p*p << n) <= 50000}
    assert differences == {49928: 1}
    print('2^n p^2: 112 base values, 98 corrections, 45 catalogue and 5 project matches. External difference at 49928: +1.')


def check_three():
    deg = degrees(3, 9)
    expected = {(n, 0, 3**j) for n in range(10) for j in range(n + 1)}
    expected.update((n, p, 3**j) for n in range(10) for p, f in deg.items() for j in range(n + 1)
                    if (p - 1) % (3**j) == 0 and n >= j + lcm(f, 3**j))
    co = table('3np/Koeffizienten.csv', 'n', 'p', 'q')
    assert co.keys() == expected and len(co) == 101
    fine, profiles, sums, layers = {}, Counter(), Counter(), Counter()
    for row in rows('3np/refined.csv'):
        n, p, q, z = (int(row[x]) for x in ('n', 'p', 'q', 'Anzahl'))
        v, w = row['Profil'], row['Fix']
        u, fixed = split(v), split(w)
        assert (n, p, q) in co and z > 0
        j = next(i for i in range(10) if 3**i == q)
        assert sum(u) == (n - j if p else n) and all(x > 0 for x in u)
        if p and w:
            assert len(u) == len(fixed) and fixed[0] < u[0]
            assert all(0 <= y <= x and (x-y) % lcm(deg[p], q) == 0 for x, y in zip(u, fixed))
        elif p:
            assert n in (8, 9) and (p, q) == (2, 1) and len(u) >= 3
        else:
            assert not w and len(u) >= j
        insert(fine, (n, p, q, v, w), z)
        term = f'H{q}(p={p})' if p else 'A' if q == 1 else f'B{q}'
        profiles[n, term, v] += z
        sums[n, p, q] += z
        layers[n, min(3, len(u)), p, q] += z
    assert len(fine) == 1513 and len(profiles) == 933
    assert sums == {k: int(row['Anzahl']) for k, row in co.items()}
    for name in ('A', 'B'):
        other = {}
        for row in rows(f'3np/{name}.csv'):
            insert(other, (int(row['n']), row['Teil'], row['Profil']), int(row['Anzahl']))
        assert other == dict(profiles)
    for row in rows('3np/Schichten.csv'):
        n, i = int(row['n']), int(row['Schichten'])
        for k, (p, q) in zip(('A', 'B3', 'B9', 'H1_2'), ((0, 1), (0, 3), (0, 9), (2, 1))):
            assert layers[n, i, p, q] == int(row[k])
    for row in rows('3np/Profile.csv'):
        p = int(row['p'])
        term = f'H3(p={p})'
        assert list(map(int, row.values())) == [p, profiles[9, term, '6,2'], fine[9, p, 3, '6,2', '0,2'],
            profiles[9, term, '7,1'], fine[9, p, 3, '7,1', '1,1'], sums[9, p, 3]]
    catalogue, derived = {}, {}
    for row in rows('3np/catalogue.csv'):
        insert(catalogue, (int(row['n']), int(row['p']), row['term'], row['profile'], row['fixed']), int(row['count']))
    small = {(n, p) for n in range(7) for p in range(2, 2000//3**n + 1) if p != 3 and prime(p)}
    for n, p in small:
        for (m, r, q, v, w), z in fine.items():
            if n == m and (p == r or (not r and (p-1) % q == 0)):
                insert(derived, (n, p, ('H' if r else 'B') + str(q), v, w), z)
        assert sum(three(n, p)) == sum(z for k, z in catalogue.items() if k[:2] == (n, p))
    assert catalogue == derived and len(small) == 500 and len(catalogue) == 1017
    for row in rows('3np/Eichung.csv'):
        n = int(row['n'])
        values = [z for key, z in catalogue.items() if key[0] == n]
        assert list(map(int, row.values())) == [n, sum(i == n for i, p in small), sum(values), len(values), 0]
    print('3^n p: 933 profiles, 101 coefficients, 500 catalogue matches (1017 keys).')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    check8192()
    check_square()
    check_three()
    for name in ('pruefen.py', 'quotienten.py'):
        subprocess.run([sys.executable, '-B', HERE / 'hoelder' / name], check=True)
    check_orders()
    print('All checks passed.')
