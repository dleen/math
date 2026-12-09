#!/usr/bin/env python3
"""Finite checks for Paper 32B. Uses only Python's standard library."""

from collections import Counter
from itertools import combinations, product


def planes(q, n):
    """Yield each two-plane as its reduced row-echelon basis."""
    for pivots in combinations(range(n), 2):
        entries = [(i, j) for i in range(2) for j in range(pivots[i] + 1, n)
                   if j not in pivots]
        for values in product(range(q), repeat=len(entries)):
            rows = [[0] * n for _ in range(2)]
            for i, j in enumerate(pivots):
                rows[i][j] = 1
            for (i, j), value in zip(entries, values):
                rows[i][j] = value
            yield tuple(map(tuple, rows)), pivots


def contains(rows, pivots, vector, q):
    return all(
        (sum(vector[pivot] * row[j] for pivot, row in zip(pivots, rows)) - x) % q == 0
        for j, x in enumerate(vector)
    )


def symmetric4(u, v):
    return u[0] * v[2] + u[2] * v[0] + u[1] * v[3] + u[3] * v[1]


def nonsplit4(u, v, nonsquare):
    return u[0] * v[2] + u[2] * v[0] + u[1] * v[1] - nonsquare * u[3] * v[3]


def alternating4(u, v):
    return u[0] * v[2] - u[2] * v[0] + u[1] * v[3] - u[3] * v[1]


def symmetric5(u, v):
    return symmetric4(u, v) + u[4] * v[4]


def isotropic(rows, pairing, q):
    return all(pairing(u, v) % q == 0 for u in rows for v in rows)


def unipotent(v, q):
    a, b, c, d, e = v
    return ((a + b) % q, b, c, (d - c) % q, e)


def check_flags(q):
    squares = {x * x % q for x in range(1, q)}
    nonsquare = next(x for x in range(1, q) if x not in squares)
    even_flags = list(planes(q, 4))
    alternating = sum(isotropic(rows, alternating4, q) for rows, _ in even_flags)
    split_symmetric = sum(isotropic(rows, symmetric4, q) for rows, _ in even_flags)
    nonsplit_symmetric = sum(
        isotropic(rows, lambda u, v: nonsplit4(u, v, nonsquare), q)
        for rows, _ in even_flags
    )
    assert alternating == (q + 1) * (q * q + 1)
    assert split_symmetric == 2 * (q + 1)
    assert nonsplit_symmetric == 0

    all_isotropic = 0
    fixed_product = 0
    fixed_both = 0
    for rows, pivots in planes(q, 5):
        h_rows = tuple(unipotent(v, q) for v in rows)
        h2_rows = tuple(unipotent(v, q) for v in h_rows)
        for u, v in product(rows, repeat=2):
            assert (symmetric5(unipotent(u, q), unipotent(v, q)) - symmetric5(u, v)) % q == 0
        # A fixed GL flag is (U, (hU)^perp) with h squared fixing U.
        product_fixed = (
            all(contains(rows, pivots, v, q) for v in h2_rows)
            and all(symmetric5(u, v) % q == 0 for u in rows for v in h_rows)
        )
        both_fixed = (
            isotropic(rows, symmetric5, q)
            and all(contains(rows, pivots, v, q) for v in h_rows)
        )
        assert product_fixed == both_fixed
        fixed_product += product_fixed
        fixed_both += both_fixed
        all_isotropic += isotropic(rows, symmetric5, q)
    assert all_isotropic == alternating
    print(f"F_{q}: Sp4={alternating}, split SO4={split_symmetric}, "
          f"nonsplit SO4={nonsplit_symmetric}, SO5={all_isotropic}, "
          f"Fix(h theta)={fixed_product}=Fix(h) intersect Fix(theta)={fixed_both}")


def projective_lines(q, n):
    """Yield normalized representatives of the one-dimensional subspaces."""
    for pivot in range(n):
        for tail in product(range(q), repeat=n - pivot - 1):
            yield (0,) * pivot + (1,) + tail


def ternary_pairing(v, w):
    a, b, c = v
    x, y, z = w
    return a * y + b * x + c * z


def check_fibres(q):
    """Check the [3,1,1] moment-map fibre on every nonisotropic ternary line."""
    lines = list(projective_lines(q, 3))
    squares = {x * x % q for x in range(1, q)}
    fibres = Counter()
    for v in lines:
        norm = ternary_pairing(v, v) % q
        if norm == 0:
            continue
        fibre = [
            w for w in lines
            if ternary_pairing(w, w) % q == ternary_pairing(v, w) % q == 0
        ]
        assert len(fibre) == (2 if norm in squares else 0)
        fibres[len(fibre)] += 1
    assert fibres[0] and fibres[2]
    print(f"F_{q}: SO5 subregular fibres {{0: {fibres[0]}, 2: {fibres[2]}}}")


def partitions(n, maximum=None):
    if n == 0:
        yield ()
        return
    bound = n if maximum is None else min(n, maximum)
    for k in range(bound, 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail


def transpose(partition):
    return tuple(sum(row >= j for row in partition) for j in range(1, max(partition, default=0) + 1))


def dominates(high, low):
    size = max(len(high), len(low))
    return all(sum(high[:i]) >= sum(low[:i]) for i in range(1, size + 1))


def classical(partition, kind):
    wrong_parity = 1 if kind == "C" else 0
    return all(count % 2 == 0 for part, count in Counter(partition).items()
               if part % 2 == wrong_parity)


def collapse(partition, kind):
    choices = [item for item in partitions(sum(partition))
               if classical(item, kind) and dominates(partition, item)]
    greatest = [item for item in choices if all(dominates(item, other) for other in choices)]
    assert len(greatest) == 1
    return greatest[0]


def orbit_dimension(partition, kind):
    n = sum(partition)
    column_squares = sum(column * column for column in transpose(partition))
    odd_rows = sum(row % 2 for row in partition)
    if kind == "C":
        return (n * (n + 1) - column_squares - odd_rows) // 2
    return (n * (n - 1) - column_squares + odd_rows) // 2


def check_partitions():
    assert collapse((3, 2), "B") == (3, 1, 1)
    for n in (4, 5):
        kind = "C" if n == 4 else "B"
        chain = [item for item in partitions(n) if classical(item, kind)]
        assert all(dominates(a, b) for a, b in zip(chain, chain[1:]))
        assert [orbit_dimension(item, kind) for item in chain] == [8, 6, 4, 0]
        print(f"{kind}: {chain} with dimensions 8, 6, 4, 0")
    for size in range(1, 8):
        for source in partitions(size):
            pair = tuple(sorted(source + source, reverse=True))
            ordinary_even = tuple(2 * x for x in transpose(source))
            assert transpose(pair) == ordinary_even
            assert collapse(ordinary_even, "C") == ordinary_even
            ordinary_odd = (ordinary_even[0] + 1,) + ordinary_even[1:]
            assert transpose(pair + (1,)) == ordinary_odd
            assert classical(collapse(ordinary_odd, "B"), "B")
    assert collapse((2, 2), "D") == (2, 2)
    assert collapse((4, 2), "D") == (3, 3)
    print("Paired transposes and collapses checked through GL15.")


if __name__ == "__main__":
    for prime in (3, 5, 7):
        check_flags(prime)
        check_fibres(prime)
    check_partitions()
