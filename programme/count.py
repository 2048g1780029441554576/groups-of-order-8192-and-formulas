"""Evaluate group counts from the accompanying CSV files using exact arithmetic."""
import argparse
import csv
from functools import cache
from math import gcd, isqrt
from pathlib import Path

from hoelder.formel import teile

DATA = Path(__file__).resolve().parents[1] / 'results'


def rows(path):
    with (DATA / path).open(encoding='utf-8', newline='') as f:
        yield from csv.DictReader(f, delimiter=';')


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def base_key(n, p):
    # gcd also covers the residue 1 when listing representatives modulo 2^n.
    a, b = (gcd(x, 2**n).bit_length() - 1 for x in (p - 1, p + 1))
    return n, a, b


@cache
def table(path, *key):
    result = {}
    for row in rows(path):
        k = tuple(int(row[x]) for x in key)
        if k in result:
            raise ValueError(f'Duplicate key {k} in {path}')
        result[k] = row
    return result


def square(n, p):
    if not (0 <= n <= 11 and p != 2 and prime(p)):
        raise ValueError('Expected 0 <= n <= 11 and an odd prime p')
    b = table('2np2/B.csv', 'n', 'a', 'b')[base_key(n, p)]
    corrections = table('2np2/R.csv', 'n', 'p')
    return int(b['B']), int(corrections.get((n, p), {'R': 0})['R'])


def three(n, p):
    if not (0 <= n <= 9 and p != 3 and prime(p)):
        raise ValueError('Expected 0 <= n <= 9 and a prime p other than 3')
    terms = table('3np/Koeffizienten.csv', 'n', 'p', 'q')
    normal = sum(int(terms[n, 0, 3**j]['Anzahl']) for j in range(n + 1) if (p - 1) % (3**j) == 0)
    active = sum(int(row['Anzahl']) for (i, r, q), row in terms.items() if i == n and r == p)
    return normal, active


def order8192():
    return sum(int(row['Anzahl']) for row in rows('8192/profiles.csv'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='family', required=True)
    sub.add_parser('8192', help='Sum all 309 profile counts')
    for n in (2304, 4608, 6400, 6912, 7680, 8748, 9216):
        sub.add_parser(str(n), help='Sum the quotient counts for order ' + str(n))
    for family, help_text in [('2nm', 'Odd squarefree m'), ('2np2', 'Odd prime p'), ('3np', 'Prime p other than 3')]:
        cmd = sub.add_parser(family, help=help_text)
        cmd.add_argument('n', type=int)
        cmd.add_argument('factor', metavar='m' if family == '2nm' else 'p', type=int)
    args = parser.parse_args()
    if args.family == '8192':
        print(f'g(8192) = {order8192()}')
        return
    if args.family.isdigit():
        total = sum(int(r['Anzahl']) for r in rows('quotients.csv') if r['Ordnung'] == args.family)
        print(f'g({args.family}) = {total}')
        if args.family == '2304':
            print('Unresolved difference of +48 from arXiv:1306.4239, Section 6.1. See README.')
        return
    n, x = args.n, args.factor
    try:
        parts = {'2nm': teile, '2np2': square, '3np': three}[args.family](n, x)
    except ValueError as exc:
        parser.error(str(exc))
    order = {'2nm': (2**n)*x, '2np2': (2**n)*x*x, '3np': (3**n)*x}[args.family]
    labels = 'solvable + nonsolvable' if args.family == '2nm' else 'normal + nonnormal'
    print(f'g({order}) = {parts[0]} + {parts[1]} = {sum(parts)} ({labels})')
    if order == 2304:
        print('Unresolved difference of +48 from arXiv:1306.4239, Section 6.1. See README.')


if __name__ == '__main__':
    main()
