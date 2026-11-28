"""Minimize the number of monochromatic three-term progressions in two colors."""

import argparse
from collections import Counter
from itertools import accumulate


def progression_masks(gaps):
    points = list(accumulate((1,) + gaps))
    index = {x: i for i, x in enumerate(points)}
    masks = []
    for i, a in enumerate(points):
        for j in range(i + 1, len(points)):
            k = index.get(2 * points[j] - a)
            if k is not None:
                masks.append((1 << i) | (1 << j) | (1 << k))
    return masks


def coloring(n, edges, budget=0):
    """Branch on the next point. Only triples completed at that point need testing."""
    degree = [sum(bool(edge & (1 << i)) for edge in edges) for i in range(n)]
    order = sorted(range(n), key=lambda i: -degree[i])
    checks = [[] for _ in order]
    assigned = 0
    for level, i in enumerate(order):
        bit = 1 << i
        assigned |= bit
        checks[level] = [edge for edge in edges if edge & bit and not edge & ~assigned]

    def visit(level, first, second, remaining):
        if level == n:
            return first
        bit = 1 << order[level]
        for left in ((True,) if level == 0 else (True, False)):
            new_first, new_second = (first | bit, second) if left else (first, second | bit)
            changed = new_first if left else new_second
            used = sum(edge & changed == edge for edge in checks[level])
            if used <= remaining:
                result = visit(level + 1, new_first, new_second, remaining - used)
                if result is not None:
                    return result
        return None

    return visit(0, 0, 0, budget)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frontier', help='text file with one positive gap vector per line')
    args = parser.parse_args()
    minima = Counter()
    distribution = Counter()
    with open(args.frontier) as source:
        for line in source:
            gaps = tuple(map(int, line.split()))
            if not gaps or min(gaps) < 1:
                raise ValueError('expected a positive gap vector')
            edges = progression_masks(gaps)
            n = len(gaps) + 1
            distribution[len(edges)] += 1
            for budget in range(len(edges) + 1):
                mask = coloring(n, edges, budget)
                if mask is not None:
                    actual = sum(edge & mask in (0, edge) for edge in edges)
                    if actual != budget:
                        raise RuntimeError('constructed coloring failed verification')
                    if not minima[budget]:
                        print('first gap vector with minimum', budget, ':', *gaps, flush=True)
                    minima[budget] += 1
                    break
            else:
                raise RuntimeError('unrestricted two-coloring search failed')
    print('tested', sum(minima.values()), 'minimum monochromatic triples and frequency:', sorted(minima.items()))
    print('number of triples and frequency:', sorted(distribution.items()))


if __name__ == '__main__':
    main()
