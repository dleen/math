"""Check identities on marked rational lines over Z[1/6]. No third-party modules."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, prod


def outside_s(value):
    """Prime-to-six part of a nonzero integer."""
    value = abs(value)
    if not value:
        raise ValueError("coincident sections")
    for prime in (2, 3):
        while value % prime == 0:
            value //= prime
    return value


def determinant(rows):
    """Exact elimination independent of pairwise products."""
    a = [[F(x) for x in row] for row in rows]
    result = F(1)
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return F(0)
        if k != j:
            result = -result
            a[k], a[j] = a[j], a[k]
        result *= a[j][j]
        for row in a[j+1:]:
            factor = row[j] / a[j][j]
            for c in range(j, len(a)):
                row[c] -= factor * a[j][c]
    return result


def curve(seed, edges):
    assert seed > 0 and seed % 2 and seed % 3
    states = [seed]
    times = [0]
    marks = [F(seed)]
    for i in range(edges):
        y = 3*states[-1]+1
        g = (y & -y).bit_length()-1
        x = y >> g
        states.append(x)
        times.append(times[-1]+g)
        u = F((1 << times[-1])*x, 3**(i+1))
        assert u - marks[-1] == F(1 << times[-2], 3**(i+1))
        assert u.denominator == 3**(i+1)
        assert u.numerator & -u.numerator == 1 << times[-1]
        marks.append(u)
    return states, times, marks


def minor(points):
    return determinant([[p**j for j in range(len(points))] for p in points])


def vertical(points):
    a = minor(points)
    assert outside_s(a.denominator) == 1
    return outside_s(a.numerator)


def carry_product(marks, times):
    result = 1
    for i, j in combinations(range(len(marks)), 2):
        c = (marks[j] - marks[i]) * 3**j / (1 << times[i])
        assert c.denominator == 1 and gcd(c.numerator, 6) == 1
        result *= c.numerator
    return result


def content(v):
    # The positive generator of the fractional ideal spanned by rational v.
    v = list(v)
    from math import lcm
    den = lcm(*(x.denominator for x in v))
    return F(gcd(*(int(x*den) for x in v)), den)


def diameter_height(points):
    # Exponential of projective log-height of all differences.
    diffs = [abs(x-y) for x, y in combinations(points, 2)]
    return max(diffs) / content(diffs)


def evaluation_index(points, degree):
    # Columns at the points, before and after adding 0. Their determinant
    # ideals measure the exact index of the two evaluation lattices.
    before = content(minor(p) for p in combinations(points, degree+1))
    after = content(minor(p) for p in combinations(points+[F(0)], degree+1))
    index = before / after
    assert index.denominator == 1
    return int(index)


def unit_volume(d):
    return prod((4**j-3**j)**(d+1-j) for j in range(1, d+1))


def check():
    indices = set()
    cases = 0
    for n in range(1, 151, 2):
        if n % 3 == 0:
            continue
        x, k, u = curve(n, 6)
        a = [1/y for y in u]
        assert vertical(u) == carry_product(u, k)
        old = diameter_height(a)
        new = diameter_height(a+[F(0)])
        assert new / old == a[0] / (a[0]-a[-1])
        assert evaluation_index(a, 1) == 1
        idx = evaluation_index(a, 2)
        indices.add(idx)
        for i in range(len(k)-2):
            assert (3+(1 << (k[i+1]-k[i]))) % idx == 0
        cases += 1
    print(f"{cases} marked lines checked, quadratic indices {sorted(indices)}")

    # Two controls that really do incur the 5 and 7 costs.
    for n, expected in [(31, 5), (1, 7)]:
        _, _, u = curve(n, 3)
        idx = evaluation_index([1/t for t in u], 2)
        assert idx == expected, (n, idx)

    for d in range(1, 9):
        _, _, u = curve(1, d)
        assert vertical(u) == unit_volume(d)
        n = 3*(1 << (d+1))-1
        x, k, v = curve(n, d)
        assert k == list(range(d+1)) and x[-1] == 6*3**d-1
        assert vertical(v) == prod((3**j-2**j)**(d+1-j) for j in range(1, d+1))
        assert comb(d+2, 3) == sum(j-i for i, j in combinations(range(d+1), 2))

    # The gcd over all maximal minors of a unit-tail window includes
    # nonconsecutive selections.
    for d in range(1, 6):
        _, _, u = curve(1, d+3)
        assert gcd(*(vertical(list(v)) for v in combinations(u, d+1))) == unit_volume(d)
    print("quadratic controls 5 and 7, two determinant families, and unit minors passed")


if __name__ == "__main__":
    check()
