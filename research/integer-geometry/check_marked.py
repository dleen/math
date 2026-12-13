"""Exact finite checks for the marked-volume, marked-tensor and dual-marker notes."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod

from check_geometry import determinant
from check_shift_lift import word


def inverse(rows):
    n = len(rows)
    a = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
         for i, row in enumerate(rows)]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[k], a[j] = a[j], a[k]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def multiply(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def hankel(seq, height, width, start=0):
    return [seq[i:i+width] for i in range(start, start+height)]


def valuation(x, p=2):
    assert x
    if isinstance(x, Q):
        return valuation(x.numerator, p) - valuation(x.denominator, p)
    k = 0
    while x % p == 0:
        k += 1
        x //= p
    return k


def check_determinants():
    assert 3*22**6 < 4*21**6
    sigma = Q(22, 21)
    beta = 2/sigma
    count = 0
    for n in (3, 5, 7, 27, 31, 97):
        xs, _, g = word(n, 22)
        b = [beta**i * x for i, x in enumerate(g)]
        for N in range(2, 7):
            for indices in combinations(range(8), N):
                a = [[b[i+j]/b[i] for j in range(N)] for i in indices]
                det = determinant(a)
                if det:
                    Y = max(xs[1:max(indices)+N+1])
                    assert abs(det) * sigma**comb(N, 2) * Y**N >= 1
                    count += 1
    print("nonzero marked minors checked", count)


def check_pair():
    # Nonempty finite examples must be obtained before the terminating tail.
    count = 0
    for n in (3, 5, 7, 17, 27, 31, 97):
        _, f, g = word(n, 48)
        e = f[1:]
        for m in range(1, 11):
            G, E = hankel(g, m+1, m+1), hankel(e, m, m)
            if not determinant(G) or not determinant(E):
                continue
            w = [Q(1, 2**i) for i in range(m+1)]
            p = [dot(row, w) for row in inverse(G)]
            q = [dot(row, g[:m]) for row in inverse(E)]
            assert [dot(row, p) for row in G] == w
            assert all(dot(p, e[j:j+m+1]) == 0 for j in range(m))
            assert all(dot(q, e[j:j+m]) == g[j] for j in range(m))
            assert p[m] * (g[m]-dot(q, e[m:2*m])) == 1
            # Add a distant free column to each solution. Both tails now matter.
            p_tail = m+3
            q_tail = m+2
            p = [dot(row, [a-b for a, b in zip(w, g[p_tail:p_tail+m+1])])
                 for row in inverse(G)] + [0, 0, 1]
            q = [dot(row, [a-b for a, b in zip(g[:m], e[q_tail:q_tail+m])])
                 for row in inverse(E)] + [0, 0, 1]
            cross = sum(x*y*e[i+j]*((i < m)-(j < m))
                        for i, x in enumerate(p) for j, y in enumerate(q))
            assert sum(p[i]*g[i] for i in range(m, len(p))) + cross == 1
            count += 1
    assert count
    print("dual interpolation pairs and cancellations checked", count)


def check_decoder():
    # Only use examples with the stated integral splitting hypothesis.
    found = set()
    for n in (3, 5, 7, 17, 27, 31, 97):
        _, f, g = word(n, 40)
        for m in range(1, 5):
            for d in range(m, m+3):
                if (m, d) in found:
                    continue
                for h in range(10):
                    x = hankel(g, m, 2*m, h)
                    y = hankel(g, m, 2*m, h+d)
                    det = determinant(x+y)
                    if not det or abs(det) != Q(3)**valuation(det, 3):
                        continue
                    inv = inverse(x+y)
                    z = [[2**d*u+v for u, v in zip(row[:m], row[m:])] for row in inv]
                    D = multiply(z, x)
                    U = [[a-2**d*b for a, b in zip(row, other)] for row, other in zip(x, y)]
                    for i, row in enumerate(U):
                        for j, val in enumerate(row):
                            assert val == sum(2**k*f[i+h+j+1+k] for k in range(d))
                    assert multiply(x, D) == [[2**d*a for a in row] for row in x]
                    assert all(not a for row in multiply(U, D) for a in row)
                    assert min(valuation(a) for row in D for a in row if a) == 0
                    found.add((m, d))
                    break
    assert len(found) >= 4
    print("integrally split row decoders", sorted(found))


def check_invariants():
    # In the split (X,Y) basis form the actual marked rows, with X at
    # the chosen position and X-2^d Y everywhere else. Row words give
    # disjoint identical blocks. Determine Smith factors by minor ideals.
    from math import gcd
    for k in range(2, 5):
        for d in (1, 2, 5):
            cols = list(product((0, 1), repeat=k))
            rows = [[0 if c[i] else (-2**d)**sum(c) for c in cols] for i in range(k)]
            for r in range(1, k+1):
                g = 0
                for I in combinations(range(k), r):
                    for J in combinations(range(2**k), r):
                        g = gcd(g, int(determinant([[rows[i][j] for j in J] for i in I])))
                assert g == 2**(d*(r-1))
    print("all determinantal divisors of nine marked blocks checked")


def check_folding():
    # GF(16) with primitive polynomial x^4+x+1. Addition is XOR.
    def mul(a, b):
        t = 0
        while b:
            if b & 1:
                t ^= a
            a <<= 1
            if a & 16:
                a ^= 19
            b >>= 1
        return t

    def total(values):
        t = 0
        for z in values:
            t ^= z
        return t

    power = [1]
    for _ in range(15):
        power.append(mul(2, power[-1]))
    assert power[-1] == 1 and len(set(power[:-1])) == 15
    for m in (3, 5, 15):
        def root(j):
            return power[(15//m*j) % 15]
        for r in range(m-1, 2*m-1):
            for u, v in product(range(m), repeat=2):
                s = total(mul(root(u*a), root(v*((r-a) % m))) for a in range(m))
                assert s == (root(v*r) if u == v else 0)
        # Nonconsecutive slice set and nonconstant unit coefficients.
        S = list(range(m-1, 2*m-1, 2))
        a = [[mul(root(j*r), power[r % 15]) for r in S] for j in range(len(S))]
        for i in range(len(S)):
            j = next(j for j in range(i, len(S)) if a[j][i])
            a[j], a[i] = a[i], a[j]
            for j in range(i+1, len(S)):
                a[j] = [mul(a[i][i], x) ^ mul(a[j][i], y) for x, y in zip(a[j], a[i])]
    print("folding, Fourier extraction and Vandermonde rank checked over GF(16)")


def check_jets():
    xs, _, g = word(27, 75)
    xs = xs[1:65]
    assert len(set(xs)) == len(xs)
    for m in range(1, 6):
        groups = {}
        for h, y in enumerate(xs):
            groups.setdefault(y % 2**m, []).append((h, y))
        for group in groups.values():
            for (i, x), (j, y) in combinations(group, 2):
                for t in range(m+1):
                    assert (x*g[i+t]/g[i]-y*g[j+t]/g[j])/(x-y) == Q(1, 2**t)
            if len(group) < 3:
                continue
            values = [y for _, y in group]
            nodes = []
            for b in range(min(6, len(group))):
                def cost(y):
                    return valuation(prod(y-z for z in nodes))
                y = min(set(values)-set(nodes), key=cost)
                a = cost(y)
                nodes.append(y)
                weights = [Q(1, prod(u-v for v in nodes if u != v)) for u in nodes]
                assert a == max(-valuation(w) for w in weights)
                for i in range(b+1):
                    assert dot(weights, [u**i for u in nodes]) == (i == b)
                assert a >= m*b+valuation(factorial(b))
                if b == 2:
                    assert (a == 2*m+1) == (len({z % 2**(m+2) for z in values}) >= 3)
    print("classwise derivatives, dyadic interpolation costs and branching criterion checked")


def rank(rows):
    a = [[Q(x) for x in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((k for k in range(r, len(a)) if a[k][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        for k in range(r+1, len(a)):
            mult = a[k][j]/a[r][j]
            a[k] = [x-mult*y for x, y in zip(a[k], a[r])]
        r += 1
    return r


def check_delay():
    # Artificially perturb a rank-a sequence. This tests the Hankel
    # block proof, independently of any interpretation as an orbit.
    for a in (1, 2, 3):
        for J in (7, 10, 13):
            b = a+J
            g = [sum(Q(1, j**i) for j in range(3, 3+a)) + (i == b)
                 for i in range(2*J+3)]
            e = [x-2*y for x, y in zip(g, g[1:])]
            for u in range(a, J+1):
                assert rank(hankel(e, u, u)) == max(a, 2*u-J)
                H = hankel(g, u+1, J)
                aug = [row+[Q(1, 2**i)] for i, row in enumerate(H)]
                assert rank(aug) > rank(H)
            assert determinant(hankel(g, J+1, J+1))
    print("nine synthetic delayed discrepancies and minimal last shifts checked")


def check_residue_windows():
    # Each triple in a fixed congruence class of the displacement has
    # two-valued leading digits. The recurrence below is checked only
    # on the middle strip, with both boundary lengths allowed to vary.
    count = 0
    for B, poly in ((1, [-1, 1]), (2, [1, 1]), (3, [1, 1, 1]), (4, [1, 0, 1])):
        width = len(poly)-1
        for left, right in ((0, 0), (0, 1), (1, 0), (1, 1)):
            size = left+width+right+B
            for x in product((0, 1), repeat=size+B):
                y = [(x[i+B]-x[i]) % 3 for i in range(size)]
                if any(dot(poly, y[left+j:left+j+width+1]) % 3 for j in range(B)):
                    continue
                assert not any(y[left:left+B+width])
                count += 1
    assert count
    print("reduced windows with the three-residue condition checked", count)


if __name__ == "__main__":
    check_determinants()
    check_pair()
    check_decoder()
    check_invariants()
    check_folding()
    check_jets()
    check_delay()
    check_residue_windows()
