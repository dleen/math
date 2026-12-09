"""Farkas inequality for all listed columns, followed by a uniform Hodge sign check."""

import argparse
from fractions import Fraction
from math import ceil
from pathlib import Path

from fourier import Functional
from suppliers import (
    EXCEPTIONAL,
    TABLES,
    LIMIT,
    pair,
    read_index,
    binary_tables,
    original_tables,
)

prices = [
    -10,
    -7,
    -5,
    -4,
    -3,
    0,
    0,
    1,
    2,
    4,
    5,
    6,
    7,
    8,
    9,
    10,
    11,
    12,
    12,
    13,
    13,
    13,
    15,
    15,
    15,
    16,
    15,
    16,
    15,
    16,
    17,
    17,
    17,
    17,
    18,
    18,
    18,
    18,
    18,
    19,
    18,
    19,
    19,
    19,
    20,
    19,
    20,
    19,
    20,
    20,
    20,
    10,
    10,
    10,
    10,
]
C = Fraction(865800, 937)
price = dict(zip(range(1, 110, 2), prices, strict=True))


def check(f):
    assert sum(price.get(i, 29) for i in f) >= 0, f
    assert sum(i * i for i in f) >= 121 * len(f), f


def columns(originals):
    assert sum(x for x in prices if x < 0) == -29
    assert 29 + sum(x for x in prices if x < 0) >= 0
    assert (LIMIT + 2) ** 2 >= 121 * max(TABLES.values())
    for i in range(1, LIMIT + 1, 2):
        if i not in EXCEPTIONAL:
            check((i,))
        for a in EXCEPTIONAL:
            if pair(a, i):
                check((a, i))
    totals, references = read_index()
    payload = binary_tables(totals)
    if originals is not None:
        comparisons = zip(payload, original_tables(originals, references), strict=True)
        for encoded, original in comparisons:
            assert encoded == original, (encoded, original)
            key, weights = encoded
            assert key not in references or references[key][0] == weights
            check(weights)
    else:
        for key, weights in payload:
            assert key not in references or references[key][0] == weights
            check(weights)
    for (name, _), (weights, _) in references.items():
        if name == "Table3":
            check(weights)
    print("Positive table rows", sum(totals.values()), flush=True)
    print("Chenevier Table 3 supports", 44, flush=True)
    if originals is not None:
        print("Pinned originals independently checked row by row", flush=True)


def sweep():
    # 2K-periodic extension introduces no overlap with the nonconstant core.
    F = Functional(price, 29, 1024, 230)
    visited = 0
    worst = None

    def test(n, dmin, dmax):
        nonlocal visited, worst
        lo = Fraction(0) if dmax is None else Fraction(1, dmax)
        hi = Fraction(1, dmin)
        z = F.value(n, lo, hi)
        visited += 1
        if z < 0:
            if worst is None or worst[0] < z.upper():
                worst = (z.upper(), n, dmin, dmax)
            return
        if dmax == dmin:
            raise ValueError((n, dmin, z))
        mid = int(2 / (lo + hi))
        if dmax is not None:
            mid = min(dmax - 1, mid)
        mid = max(dmin, mid)
        test(n, dmin, mid)
        test(n, mid + 1, dmax)

    for n in range(363, ceil(3 * C), 2):
        # Variance <= r/3+2/3, hence r>=361. Lowest possible n odd is 363.
        dmin = max(3, ceil(Fraction(2 * n, n - 361)))
        dmax = None if n <= C else ceil(2 * n / (n - C)) - 1
        if dmax is None or dmin <= dmax:
            test(n, dmin, dmax)
    print("intervals evaluated", visited, "largest certified upper enclosure", worst)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--originals",
        type=Path,
        help="also audit the pinned chenevier.tex and tables/ originals",
    )
    args = parser.parse_args()
    columns(args.originals)
    sweep()
