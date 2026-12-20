"""Finite checks for the BSD and Collatz note. Run with python-flint 0.9.0."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

from flint import arb, ctx

if not __debug__:
    raise SystemExit("Please run with assertions enabled")
ctx.prec = 192


def factors(n):
    assert n > 0
    p, out = 2, {}
    while p * p <= n:
        while n % p == 0:
            n //= p
            out[p] = out.get(p, 0) + 1
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = 1
    return out


def cube_vector(q):
    a, b = factors(abs(q.numerator)), factors(q.denominator)
    v = {p: (a.get(p, 0) - b.get(p, 0)) % 3 for p in a.keys() | b.keys()}
    return {p: e for p, e in v.items() if e}


def kernel(q):
    return prod(p**e for p, e in cube_vector(q).items())


def dimension(rows):
    """Sparse elimination over F_3."""
    basis = {}
    for row in rows:
        v = row.copy()
        while v:
            p = min(v)
            if p not in basis:
                basis[p] = {q: e * v[p] % 3 for q, e in v.items()}
                break
            a = v[p]
            for q, e in basis[p].items():
                v[q] = (v.get(q, 0) - a * e) % 3
                if not v[q]:
                    del v[q]
    return len(basis)


def sites(n):
    seq = [n]
    while seq[-1] != 1:
        x = seq[-1]
        seq.append((3 * x + 1 if x % 2 else x) // 2)
        assert len(seq) < 10000
    return len(seq) - 1, [
        b for a, b, c in zip(seq, seq[1:], seq[2:]) if a % 2 == b % 2 == 1 and not c % 2
    ]


def check_mark(x, second):
    assert x % 12 == 5
    s = (x + 1) // 6
    if second:
        u, v, k = 9 * s, 9 * s - 1, 1
        t = Fraction(3 * (x + 1) * (3 * x + 1))
    else:
        g = gcd(s, 3)
        u, v, k = (2 * s + 3) // g, 2 * s // g, 3 // g
        t = Fraction(4 * (x + 1) * (x + 10), 81)
    d = kernel(t)
    assert gcd(u, v) == 1 and u - v == k
    assert t == Fraction(4 * u * v, k * k)
    assert d == kernel(4 * u * v * k)
    h = Fraction(prod(p ** (e // 3) for p, e in factors(4 * u * v * k).items()), k)
    a, b = d * h, Fraction(-d * (u + v), k)
    assert t == d * h**3 and b**2 == a**3 + d * d
    assert (b - d) * u == v * (-2 * u / (k * h)) ** 3
    assert (6 * u * v) % (u + v) != 0
    row = cube_vector(b - d)
    assert row == cube_vector(Fraction(v, u))
    assert row and row.keys() == cube_vector(u * v).keys()
    return d, k, row, (a, b)


def check_fibres(count):
    sizes = []
    pairs = Counter()
    first = {}
    for second in (False, True):
        groups = defaultdict(list)
        for j in range(count):
            x = 12 * j + 5
            d, k, row, _ = check_mark(x, second)
            groups[d, k].append(row)
            if second:
                pairs[first[x], d] += 1
            else:
                first[x] = d
        for (_, k), rows in groups.items():
            signs = [tuple(v[p] for p in sorted(v)) for v in rows]
            reps = Counter(min(w, tuple(3 - a for a in w)) for w in signs)
            assert max(reps.values()) <= (1 if k == 1 else 3)
            assert len(reps) <= 2 ** (dimension(rows) - 1)
        sizes.append((len(groups), max(map(len, groups.values()))))
    assert max(pairs.values()) <= 2
    print(f"{count} admissible middles, (d,k) group counts and maxima {sizes}")


def check_collision():
    assert sites(59)[0] == 22 and sites(323)[0] == 64
    result = [check_mark(sites(n)[1][0], False) for n in (59, 323)]
    assert [(d, k, point) for d, k, _, point in result] == [
        (55, 1, (110, -1155)),
        (55, 1, (330, -5995)),
    ]
    assert dimension([cube_vector(110), result[0][2], result[1][2]]) == 3
    # 55 * 2^3 and 55 * 6^3 are the two abscissa cubes.
    # The rank upper bound uses the triangular explicit formula at T=log(100).
    bound = prime_bound(55, arb(100), 432 * 55**2)
    assert arb("2.81680459") < bound < arb("2.81680460")
    print("E_55 descent dimension 3, upper expression", bound)


def prime_bound(d, cutoff, nmax):
    """B_T with exp(T) = cutoff. The twist parameter must be cube-free."""
    assert kernel(d) == d and cutoff > 1
    T, pi = cutoff.log(), arb.pi()
    total = arb(0)
    # Our cutoffs are either integers or log of an integer. Include each
    # prime power strictly below the cutoff by a verified comparison.
    for p in range(2, int(cutoff.upper().ceil().unique_fmpz())):
        if any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            continue
        if p == 2 and d % 4 == 0:
            # Good reduction after X=4x, Y=8y+4t for d=4t, t odd.
            # y^2 + t y = x^3 has 3 points including infinity over F_2.
            ap = 0
        elif (6 * d) % p == 0:
            continue  # other bad primes are additive
        else:
            points = 1 + sum(
                (y * y - x**3 - d**2) % p == 0 for x in range(p) for y in range(p)
            )
            ap = p + 1 - points
        assert ap**2 <= 4 * p
        q, prev, cur = p, 2, ap
        while q < cutoff:
            total += cur * arb(p).log() * (T - arb(q).log()) / q
            prev, cur = cur, ap * cur - p * prev
            q *= p
        assert cutoff <= q
    return (arb(nmax).log() - 2 * (2 * pi).log() - 2 * arb.const_euler()) / T + (
        pi**2 / 3 - 2 * total
    ) / T**2


def check_clocks():
    # The unit cycle has no sites, so use the full first-hit prefix once.
    H = 2**32
    for start in (1, 3, 27, 59, 323, 1132923):
        steps, mids = sites(start)
        assert steps <= H
        counts = Counter(check_mark(x, True)[0] for x in mids)
        result = arb(0)
        for d, m in counts.items():
            assert m <= 2 ** len(factors(2 * d))
            result += m * m * prime_bound(d, arb(H).log(), 432 * d**4)
        assert result >= len(mids)
        print(f"n={start}, H={H}, {len(mids)} sites, J={result.str(10)}")
    # Nontrivial grid input, with no requirement that these be seam ordinates.
    vals = [y * y - 1 for y in (11, 31, 161)]
    assert {kernel(v) for v in vals} == {15}
    assert prod(vals) % (prod(factors(prod(vals))) ** 3) == 0


def check_forest():
    assert pow(-2, 18, 37) == pow(6, 18, 37) == 36
    assert len({pow(20, i, 37) for i in range(36)}) == 36
    for h in range(36, 72):
        states = [2 ** (h - i) * 3**i - 1 for i in range(h)]
        assert all(3 * x + 1 == 2 * y for x, y in zip(states, states[1:]))
        assert all((16 * x * x + 16 * x + 6) % 37 != 0 for x in states)
        assert any(x % 37 == 0 for x in states)


def check_lifts():
    steps, xs = sites(1132923)
    assert (steps, xs[:2]) == (63, [1699385, 1911809])
    x, y = xs[:2]
    a, b = Fraction(x + 1, x + 5), Fraction(2 * (y + 10), 3 * y + 1)
    constants = (2, 3, 5, 7, 11)
    assert dimension([cube_vector(q) for q in (*constants, a, b)]) == 7
    # The unit class at 3 is indexed by the power of 7 modulo ±1 mod 9.
    units = {sign * 7**i % 9: i for i in range(3) for sign in (-1, 1)}
    counts = Counter()
    for e in product(range(3), repeat=5):
        u = prod(p**j for p, j in zip(constants, e) if p != 3)
        counts[e[0], e[1], units[u % 9], e[2]] += 1
    assert len(counts) == 81 and set(counts.values()) == {3}

    # Unknown local signs at 3 are allowed to vary arbitrarily off the cube.
    def negatives(signs):
        return sum(
            n
            for (i, j, h, v5), n in counts.items()
            if (1, -1, -1)[i] * signs[3 * j + h] * (-1, 1, 1)[v5] == -1
        )

    lo = min(negatives((1, *rest)) for rest in product((-1, 1), repeat=8))
    assert lo == 111
    print("Negative lifts per quotient line, lower bound", lo)
    print("Relative rank lower bound under the stated inputs", lo * (3**2 - 1))


if __name__ == "__main__":
    check_fibres(10000)
    check_collision()
    check_clocks()
    check_forest()
    check_lifts()
