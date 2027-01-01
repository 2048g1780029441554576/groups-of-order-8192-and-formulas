"""Reconstruct every fixed-target coefficient by counting injections.
Run with standard Python 3 without -O. No database or internet required.
"""
from collections import Counter
import csv
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import sys
import formel
import vergleich

BASE = Path(__file__).resolve().parents[2] / 'results/2nm'


def rows(name):
    with (BASE / (name + '.csv')).open(encoding='utf-8', newline='') as f:
        data = csv.reader(f, delimiter=';')
        next(data)
        yield from data


def partitions(size, limit):
    yield ()
    for i in range(1, min(size, limit) + 1):
        for tail in partitions(size - i, i):
            yield (i,) + tail


@lru_cache(None)
def injections(shorter, longer):
    """Count injections from the first type into the second in descending order."""
    count = 1
    for j, i in enumerate(shorter):
        dim = sum(x >= i for x in longer)
        if dim <= j:
            return 0
        count *= 2**dim - 2**j
        count <<= sum(min(i - 1, x) for x in longer)
    return count


def tests(bound, weights):
    """Seven evaluations per block, some repeated or merely formal."""
    trials = ((), (3,), (17,), (7,13,31), (11,43,71,127),
              (3,5,7,17,257,7681), (11,13,19,29,31,37,41,43,73,109,113,127,241,337,641))
    blocks = {}
    for (n, kind, d, factors), weight in weights.items():
        blocks.setdefault((n, kind, d), {})[factors] = weight
    counts = Counter()
    formal = 0
    for (n, kind, d), terms in blocks.items():
        seen = set()
        for trial in trials:
            target = tuple(q for q in trial if d % q)
            a = sum(z * prod(gcd(x, q-1) for x in factors for q in target)
                    for factors, z in terms.items())
            assert a == formel.wert(n, formel.tabelle()[n][kind, d], target)
            seen.add(target)
            if kind.startswith('P') and trial == (3,):
                assert target == (3,)
                formal += 1
        counts[len(seen)] += 1
    if bound == 9:
        assert counts == {7: 131, 6: 84, 5: 16} and formal == 79
    print('Tests', len(trials)*len(blocks), 'distinct', sum(i*j for i,j in counts.items()),
          'blocks', dict(counts), 'P / (3,)', formal)


def verify(bound=9):
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert 0 <= bound <= 9
    raw, expected, reconstructed = {}, {}, Counter()
    for n, label, profile, coeff, status, method in rows('W'):
        d, lam, w = profile.split('/')
        if int(n) > bound:
            continue
        key = (int(n), label, int(d), tuple(map(int, lam.split(','))) if lam else (), int(w))
        assert key not in expected and int(coeff) > 0 and status == 'bestätigt'
        expected[key] = int(coeff)
    for n, label, d, factors, num, den, status in rows('Mittel'):
        n, d = int(n), int(d)
        if n > bound:
            continue
        values = tuple(map(int, factors.split(','))) if factors else ()
        key = n, label, d, values
        assert key not in raw and values == tuple(sorted(values))
        weight = Fraction(int(num), int(den))
        assert weight > 0 and status == 'bestätigt'
        raw[key] = weight
        odd = tuple(x for x in values if x % 2)
        assert odd == formel.prim(prod(odd)) and d % prod(odd) == 0
        mu = tuple(x.bit_length() - 1 for x in reversed(values) if x % 2 == 0)
        assert all(x & (x - 1) == 0 for x in values if x % 2 == 0)
        assert sum(mu) <= n
        for lam in partitions(sum(mu), max(mu, default=0)):
            count = injections(lam, mu)
            if count:
                for subset in formel.sub(odd):
                    factor = prod(p - 1 for p in subset)
                    reconstructed[n, label, d, lam, prod(subset)] += count * factor * weight
    assert all(v.denominator == 1 for v in reconstructed.values())
    assert reconstructed.keys() == expected.keys(), reconstructed.keys() ^ expected.keys()
    for key, value in reconstructed.items():
        assert value == expected[key], (key, value, expected[key])
    print("Mittel -> W", len(raw), len(expected))
    vergleich.compare(bound, expected, raw)
    tests(bound, raw)
    seen = set()
    small_counts, small_sums = Counter(), Counter()
    for n, m, order, a, b, goal, source, status in rows('Eichung'):
        n, m, order, a, b, goal = map(int, (n, m, order, a, b, goal))
        if n > bound:
            continue
        assert order not in seen and m << n == order and status == 'bestätigt'
        assert (order <= 2000 and source == 'Katalog') or (order in (3840, 7680) and source == 'Projekt')
        seen.add(order)
        if order <= 2000:
            small_counts[n] += 1
            small_sums[n] += goal
        assert a + b == goal and formel.teile(n, m) == (a, b), order
    eligible = {i for i in range(1, 2001) if formel.v(i) <= bound
                and all(i % (q*q) for q in range(3, 45, 2))}
    assert {i for i in seen if i <= 2000} == eligible
    assert [small_counts[n] for n in range(bound+1)] == [811,404,204,102,51,26,13,7,4,2][:bound+1]
    assert [small_sums[n] for n in range(bound+1)] == [1043,1761,2303,3526,6487,13583,38450,345222,3346341,419135275][:bound+1]
    if bound == 9:
        # Count eligible orders only. No published values enter this calculation.
        large = Counter()
        three_odd = three_any = 0
        for order in range(2001, 50001):
            n = formel.v(order)
            if n > 9:
                continue
            try:
                primes = formel.prim(order >> n)
            except ValueError:
                continue
            large[n] += 1
            three_odd += len(primes) >= 3
            three_any += len(primes) + (n > 0) >= 3
        assert [large[i] for i in range(10)] == [19456,9730,4859,2431,1216,609,306,150,75,39]
        assert (sum(large.values()), three_odd, three_any) == (38871,10285,19483)
        assert Counter(k[0] for k in expected) == dict(enumerate([1,2,7,19,44,92,174,336,620,1084]))
        print("2000 < N <= 50000", sum(large.values()), three_odd, three_any)
        assert (len(raw), len(expected), len(seen)) == (2084, 2379, 1626)
        assert formel.teile(2, 165) == (38, 2)
        assert (formel.formel(0, 273), formel.formel(1, 273)) == (5, 24)
        assert formel.formel(9, [3, 5]) == 18517111304
    print("Eichung", len(seen), "OK")


if __name__ == '__main__':
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
