"""Exact finite checks for joint-area.md and label-extension.md. No third-party modules."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log2

from check_geometry import determinant
from check_marked import dot, hankel, inverse, multiply, rank, valuation
from check_shift_lift import word


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def apply(a, x):
    return [dot(row, x) for row in a]


def area(p, q):
    return [[x*v-y*u for u, v in zip(p, q)] for x, y in zip(p, q)]


def gram(a):
    return multiply(a, transpose(a))


def scaled(a, t):
    return [[x*t**i for i, x in enumerate(row)] for row in a]


def least_squares(a, b):
    return apply(transpose(a), apply(inverse(gram(a)), b))


def one_norm(a, b):
    # All matrices passed here are surjective. A minimum has a basic solution.
    best = None
    for order in combinations(range(len(a[0])), len(a)):
        basis = [[row[i] for i in order] for row in a]
        if determinant(basis):
            value = sum(abs(x) for x in apply(inverse(basis), b))
            best = value if best is None else min(best, value)
    assert best is not None
    return best


def check_matrices():
    total = dyadic = enumerated = 0
    for n in (1, 3, 5, 7, 13, 17, 27, 31, 97):
        xs, f, g = word(n, 45)
        for m in range(1, 10):
            cols = m+2
            H, E = hankel(g, m+1, cols), hankel(f, m, cols, start=1)
            if rank(H) != m+1:
                continue
            M = [H[0]] + E
            b = g[:m]
            w = [Q(1, 2**i) for i in range(m+1)]
            z = [-w[i]*sum(2**j*g[j] for j in range(i)) for i in range(m+1)]
            J = area(w, z)
            if any(x % 2 for x in xs[1:m+1]):
                assert min(valuation(x) for row in J for x in row if x) == -m
                dyadic += 1
            for t in (Q(1), Q(3, 2)):
                h, e, mat = [scaled(x, t) for x in (H, E, M)]
                p = least_squares(h, w)
                q = least_squares(e, b)
                B = area(p, q)
                assert multiply(multiply(h, B), transpose(h)) == J
                assert area(p, [y+11*x for x, y in zip(p, q)]) == B
                assert dot(p, q) == 0
                assert determinant(gram(mat)) == 4**m*determinant(gram(h))
                norm_sq = sum(B[i][j]**2 for i, j in combinations(range(cols), 2))
                assert norm_sq == dot(p, p)*dot(q, q)
                eb = [row+[x] for row, x in zip(e, b)]
                assert norm_sq == (determinant(gram(eb))-determinant(gram(e))) / determinant(gram(mat))
                assert dot(p, p) == determinant(gram(e)) / determinant(gram(mat))
                # Recover the optimal value directly on the second exterior power.
                inp = list(combinations(range(cols), 2))
                out = list(combinations(range(m+1), 2))
                A = [[h[i][r]*h[j][s]-h[i][s]*h[j][r] for r, s in inp] for i, j in out]
                y = [J[i][j] for i, j in out]
                assert least_squares(A, y) == [B[r][s] for r, s in inp]
                if m <= 3:
                    P, L, cost = one_norm(h, w), one_norm(e, b), one_norm(A, y)
                    assert P*L/2 <= cost <= P*L
                    enumerated += 1
                total += 1
    assert total and dyadic and enumerated
    print(f"{total} Gram and exterior minima, {dyadic} dyadic exponents, "
          f"{enumerated} basic-solution comparisons")


def isolators(words):
    # Polynomial dictionaries use square-free monomials indexed by coordinate sets.
    unit = frozenset()
    if len(words) == 1:
        return {words[0]: {unit: 1}}
    policies, missing = {}, []
    for x in words:
        for j, b in enumerate(x):
            smaller = [z for z in words if z[j] == b]
            if 2*len(smaller) <= len(words):
                src = isolators(smaller)[x]
                dst = {} if b else src.copy()
                for mon, c in src.items():
                    idx = mon | {j}
                    dst[idx] = dst.get(idx, 0) + (c if b else -c)
                policies[x] = dst
                break
        else:
            missing.append(x)
    if missing:
        assert len(missing) == 1
        poly = {unit: 1}
        for f in policies.values():
            for mon, c in f.items():
                poly[mon] = poly.get(mon, 0)-c
        policies[missing[0]] = poly
    return policies


def polynomial(p, x):
    return sum(c for mon, c in p.items() if all(x[i] for i in mon))


def check_labels():
    count = 0
    cube = list(product(range(2), repeat=3))
    for size in range(1, len(cube)+1):
        for words in combinations(cube, size):
            ops = isolators(words)
            for x in words:
                assert all(polynomial(ops[x], y) == int(x == y) for y in words)
                assert max(map(len, ops[x])) <= int(log2(size))
            count += 1
    # Distinct transient states of a terminating seed, used for the finite identities only.
    xs, f, g = word(27, 85)
    states = xs[1:64]
    assert len(set(states)) == len(states)
    t = Q(3, 2)
    for m in range(1, 7):
        bits = [tuple(a % 2 for a in xs[i+1:i+m+1]) for i in range(len(states))]
        d = [y/g[i]/t**i for i, y in enumerate(states)]
        pairs = []
        for i, j in combinations(range(len(states)), 2):
            assert (bits[i] == bits[j]) == ((states[i]-states[j]) % 2**m == 0)
            if bits[i] == bits[j]:
                pairs.append(((d[i]+d[j])/abs(states[i]-states[j]), i, j))
        if not pairs:
            continue
        P, i, j = min(pairs)
        p = [Q(0)]*len(states)
        p[i] = (states[i]/g[i])/(states[i]-states[j])
        p[j] = -(states[j]/g[j])/(states[i]-states[j])
        assert apply(hankel(g, m+1, len(p)), p) == [Q(1, 2**k) for k in range(m+1)]
        assert sum(abs(v)/t**k for k, v in enumerate(p)) == P
        # Independent dual certificate by intersecting every class's intervals.
        for w in set(bits):
            I = [k for k, key in enumerate(bits) if key == w]
            assert max(states[k]-d[k]/P for k in I) <= min(states[k]+d[k]/P for k in I)
    print(f"{count} Boolean subsets, exact secants and dual interval certificates")


if __name__ == "__main__":
    check_matrices()
    check_labels()
