"""Find periodic two-color witnesses on maximum-size sets from completed frontiers."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import accumulate


def rows(path):
    with open(path) as source:
        for line in source:
            gaps = tuple(map(int, line.split()))
            if not gaps or min(gaps) < 1:
                raise ValueError('expected a positive gap vector')
            yield gaps


def phase_certificate(gaps):
    points = list(accumulate((1,) + gaps))
    support = set(points)
    triples = [(a, y-a) for i, a in enumerate(points) for y in points[i+1:]
               if 2*y-a in support]
    counts = Counter(d for _, d in triples)
    # The mean is piecewise linear in the frequency. Changes of slope for
    # step d occur at multiples of 1/(4d). Reflection restricts it to [0,1/2].
    choices = {(1, 0)}
    for d in counts:
        choices.update((2*d, u) for u in range(2*d+1))

    def score(pair):
        b, u = pair
        total = 0
        for step, number in counts.items():
            residue = u*step % (2*b)
            total += number * max(0, b - 2*min(residue, 2*b-residue))
        return Fraction(total, b), b, u

    mean, b, u = min(map(score, choices))
    costs = []
    for t in range(2*b):
        low = {x for x in points if (u*x+t) % (2*b) < b}
        costs.append(sum((a in low) == (a+d in low) == (a+2*d in low) for a, d in triples))
    if sum(costs) != 2*b*mean:
        raise RuntimeError('explicit phase count disagrees with the step formula')
    return {'points': points, 'half_period': b, 'dilation': u,
            'phase': costs.index(min(costs)), 'mean': str(mean),
            'monochromatic': min(costs), 'triples': len(triples)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frontier')
    parser.add_argument('next_frontier')
    args = parser.parse_args()
    first = next(rows(args.frontier))
    size = len(first) + 1
    if len(next(rows(args.next_frontier))) != size:
        raise ValueError('expected frontiers for consecutive cardinalities')
    upper = min(map(sum, rows(args.next_frontier)))
    previous = None
    best_at = {}
    for gaps in rows(args.frontier):
        endpoint = 1+sum(gaps)
        if endpoint > upper or gaps > gaps[::-1]:
            continue
        cert = phase_certificate(gaps)
        key = (Fraction(cert['mean']), cert['monochromatic'], cert['points'])
        if endpoint not in best_at or key < best_at[endpoint][0]:
            best_at[endpoint] = key, cert
    for width in range(min(best_at), upper+1):
        if width in best_at and (previous is None or best_at[width][0] < previous[0]):
            previous = best_at[width]
        print(json.dumps(dict(previous[1], interval=width, cardinality=size), sort_keys=True))


if __name__ == '__main__':
    main()
