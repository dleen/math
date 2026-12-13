#!/usr/bin/env python3
"""Exact finite controls for digit and support formulas in Paper 36."""

from itertools import product
from math import comb


def step(y):
    return (3 * y + 1) // 2 if y & 1 else y // 2


def check_projected_counts():
    # Keep the leading and units bits. Test the three residue classes of all
    # subsets in between, including the case of no available intermediate bit.
    for width in range(1, 12):
        total_weight = 0
        for pattern in range(1 << width):
            state = (1 << (width + 1)) + 2 * pattern + 1
            subset = pattern
            counts = [0, 0, 0]
            while True:
                s = (1 << (width + 1)) + 2 * subset + 1
                assert s & state == s and s % 2 and 2 * s > state
                counts[s % 3] += 1
                if subset == 0:
                    break
                subset = (subset - 1) & pattern
            weight = 1 << pattern.bit_count()
            assert sum(counts) == weight and min(counts) * 3 >= weight - 2
            total_weight += weight
        assert total_weight == 3**width
    print('Projected subset counts and digit sums passed through 11 interior bits')


def check_signed_patterns():
    # Compare all signed strings of length eight with nonadjacent strings.
    best = {}
    for digits in product((-1, 0, 1), repeat=8):
        x = sum(d << i for i, d in enumerate(digits))
        best[x] = min(best.get(x, 9), sum(abs(d) for d in digits))
    unique = {}
    for digits in product((-1, 0, 1), repeat=9):
        if any(x and y for x, y in zip(digits, digits[1:])):
            continue
        x = sum(d << i for i, d in enumerate(digits))
        assert x not in unique
        unique[x] = sum(abs(d) for d in digits)
        if x <= 0:
            continue
        top = x.bit_length() - 1
        for width in range(1, top + 1):
            shift = top - width
            kept = [d for d in digits[shift:]]
            assert not any(kept[width + 2:])
            truncated = sum(d << i for i, d in enumerate(kept))
            assert x >> shift in (truncated, truncated - 1)
    assert all(unique[x] <= w for x, w in best.items())
    for w in range(6):
        assert sum(v == w for v in unique.values()) == (1 << w) * comb(10 - w, w)
    print('Signed leading blocks and nonadjacent weights passed through nine slots')


def support(n):
    """Compute the full projected support up to a verified first hit."""
    t = odd = 0
    active = set()
    protected = set()
    while n != 1:
        assert t < 1000
        if n & 1:
            odd += 1
            s = n
            while s:
                if s % 3 == 0:
                    active.symmetric_difference_update({s << t})
                    if s % 2 and 2 * s > n:
                        protected.add(s << t)
                s = (s - 1) & n
        n = step(n)
        t += 1
    assert protected <= active
    return t, odd, len(protected), len(active)


def check_support():
    table = {5: (4, 1, 0, 0), 7: (11, 5, 2, 4), 21: (6, 1, 1, 1),
             27: (70, 41, 177, 427), 31: (67, 39, 175, 424),
             341: (10, 1, 3, 10), 703: (108, 62, 1742, 5332),
             871: (113, 65, 707, 1990), 6171: (165, 96, 5632, 17853)}
    for n, target in table.items():
        assert support(n) == target
    for m in range(2, 16):
        n = (4**m - 1) // 3
        count = sum(comb(m, j) for j in range(3, m + 1, 3))
        assert 3 * (1 + count) == 2**m + (2, 1, -1, -2, -1, 1)[m % 6]
        assert support(n)[3] == count
    print('All support table rows and fourteen one-odd-step controls passed')


def check_recursive_count():
    cases = 0
    for seed in range(1, 1500, 2):
        values = []
        n = seed
        while n != 1:
            assert len(values) < 1000
            values.append(n)
            n = step(n)
        values.append(n)
        assert len(values) == len(set(values))
        for width in range(5, 15):
            cutoff = 1 << width
            high, low = set(), set()
            for i, x in enumerate(values[:-width]):
                if x > cutoff:
                    continue
                bits = tuple(a % 2 for a in values[i:i + width])
                if 3**sum(bits) > cutoff // 4:
                    assert bits not in high
                    high.add(bits)
                else:
                    y = values[i + width]
                    assert y <= cutoff // 2 and y not in low
                    low.add(y)
            count = sum(x <= cutoff for x in values)
            smaller = sum(x <= cutoff // 2 for x in values)
            assert count <= width + smaller + len(high)
            cases += 1
    print('Recursive small-state count passed on', cases, 'segments and widths')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('These checks require assertions')
    check_projected_counts()
    check_signed_patterns()
    check_support()
    check_recursive_count()
