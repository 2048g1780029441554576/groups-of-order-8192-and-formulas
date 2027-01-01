"""Recompute two-layer profiles. Each method starts with smaller orders."""
import argparse
import csv
from pathlib import Path
import spectrum
import socle
import ternary

ROOT = Path(__file__).resolve().parents[2] / 'results'


def rows(path):
    with (ROOT / path).open(encoding='utf-8', newline='') as f:
        yield from csv.DictReader(f, delimiter=';')


def binary(bound):
    expected = {}
    for filename in ['8192/two_layers.csv', '8192/profiles.csv']:
        for row in rows(filename):
            profile = tuple(map(int, row['Profil'].split(',')))
            if len(profile) == 2:
                assert profile not in expected
                expected[profile] = int(row['Anzahl'])
    for n in range(2, bound + 1):
        reference = {key: value for key, value in expected.items() if sum(key) == n}
        first, *_ = spectrum.solve(2, n)
        second = {}
        for d in range(1, n):
            if n - d <= d * (d + 1) // 2:
                second.update(socle.klasse2(d, [n - d]))
        assert reference == first == second, n
        print('2^%d  %d profiles  two methods agree' % (n, len(first)), flush=True)


def odd(bound):
    for n in range(2, bound + 1):
        reference = {}
        for row in rows('3np/refined.csv'):
            p = int(row['p'])
            if int(row['n']) == n and p in (0, 2) and row['Profil'].count(',') == 1:
                key = (p, int(row['q']), row['Profil'], row['Fix'])
                assert key not in reference
                reference[key] = int(row['Anzahl'])
        computed = {}
        for d in range(1, n):
            e = n - d
            if e > d * (d + 1) // 2:
                continue
            for p, q, fixed, value in ternary.data(d, e):
                key = (p, q, f'{d},{e}', ','.join(map(str, fixed)))
                assert key not in computed
                computed[key] = value
        assert computed == reference, (n, computed.keys() ^ reference.keys())
        print('3^%d  %d refined entries agree' % (n, len(computed)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=int, default=13, choices=range(2, 14))
    parser.add_argument('--ternary', type=int, default=9, choices=range(2, 10))
    args = parser.parse_args()
    binary(args.binary)
    odd(args.ternary)
