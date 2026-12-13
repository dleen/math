"""Finite controls for mixed-orders, mark-height and price-switch."""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, lcm

from check_geometry import determinant
from check_joint import apply, transpose
from check_marked import dot, hankel, inverse, valuation
from check_shift_lift import word


def binary_rank(rows):
    pivots = {}
    for row in rows:
        x = sum(((v.numerator % 2) << i) for i, v in enumerate(row))
        assert all(v.denominator % 2 for v in row)
        while x:
            j = x.bit_length()-1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def mixed_orders():
    total = ranks = 0
    for n in (3, 7, 13, 27, 31, 97):
        xs, _, g = word(n, 84)
        y = xs[1:]
        u = [(4*x+1)*v/x for x, v in zip(y, g)]
        assert all(u[h]-u[h+1] == 2*g[h] and 2*u[h+1]-u[h] == g[h]/y[h]
                   for h in range(len(u)-1))
        normal = [s for s in range(5, 24) if binary_rank(hankel(y, s, s)) == s]
        for b in (1, 2, 3, 4, 6, 8, 11, 16, 25):
            kappa = 1 if b % 2 else 2+valuation(b)
            v = [x**b for x in u]
            d = [(x-z)/2**kappa for x, z in zip(v, v[1:])]
            for h, value in enumerate(d):
                assert value.denominator % 2
                assert value.numerator % 2 == y[h + (b % 2 == 0)] % 2
                total += 1
            for s in normal:
                L = (s-1)//4
                assert binary_rank(hankel(d, s, s)) >= s-1
                assert binary_rank([v[:s+1]]+hankel(d, L, s+1)) == L+1
                ranks += 1
    assert ranks
    print(f"{total} divided powers and {ranks} simultaneous rank tests")


def overlap():
    total = 0
    for size in (7, 11):
        for bits in product((0, 1), repeat=size):
            for m in range(2, size):
                width = m//2+1
                seen = {}
                for i in range(size-m+1):
                    seen.setdefault(bits[i:i+m], []).append(i)
                for starts in seen.values():
                    for q in range(1, m//2+1):
                        tails = {bits[i+m:i+m+q] for i in starts
                                 if any(i+q <= j < i+width for j in starts)}
                        assert len(tails) <= 1
                        total += 1
    print("overlapping classes with their predicted continuation", total)


def mark_squares():
    count = 0
    for n in (3, 5, 7, 13, 19, 27, 31, 97):
        _, f, g = word(n, 64)
        e = f[1:]
        last = None
        for a in range(1, 18):
            E = hankel(e, a, a)
            det = determinant(E)
            if not det:
                continue
            P = apply(inverse(E), [-x for x in e[a:2*a]]) + [Q(1)]
            z = dot(P, g[:a+1])
            assert abs(determinant(hankel(g, a+1, a+1)) * 2**a) == abs(z * det)
            num2 = sum(P[a-i]*sum(f[j]*2**(i+j) for j in range(a-i+1)) for i in range(a+1))
            den2 = sum(P[a-i]*2**i for i in range(a+1))
            assert num2-n*den2 == -2**(a+1)*z
            if last:
                q, P0, z0 = last
                assert z or z0
                assert all(not dot(P0, e[i:i+q+1]) for i in range(a-1))
                assert dot(P0, e[a-1:a+q])
                if z0:
                    assert valuation(z0*lcm(*(v.denominator for v in P0))) >= a-1
            last = a, P, z
            count += 1
    print("nonsingular squares and normalized marked determinants", count)


def cycle_control():
    # Block numerators, ascending order. Lift the simple 13-adic root.
    def A(x):
        return 81+27*x+9*x**2+3*x**3+x**6

    def B(x):
        return 81+27*x+9*x**2+3*x**4+x**5

    assert A(2) == 259 and B(2) == 251
    alpha = 2
    for j in range(1, 6):
        roots = [x for i in range(13) if ((x := alpha+i*13**j)**8-243) % 13**(j+1) == 0]
        assert len(roots) == 1
        alpha = roots[0]
    assert valuation(alpha-2, 13) == 1
    m = 32768
    for j, k in enumerate((100, 1036, 6444), 1):
        assert gcd(m, k) == 4
        assert valuation(k*A(alpha)+(m-k)*B(alpha), 13) == j
    # Small exact rational instances of the reduced denominator formula.
    controls = 0
    for m in (16, 32, 64, 128):
        for k in range(4, m, 4):
            d = gcd(m, k)
            if (k*A(2)+(m-k)*B(2)) % 13:
                continue
            num = sum(243**(m-1-h)*256**h*(259 if h < k else 251) for h in range(m))
            value = Q(num, 256**m-243**m)
            assert 19 < value < 20
            assert value.denominator == (256**m-243**m)//(256**d-243**d)
            controls += 1
    assert controls
    print(f"delayed 13-adic failures at orders 1, 2, 3 and {controls} rational controls")


def switch():
    _, _, g = word(7, 12)
    matrix = hankel(g, 4, 4, 1)
    assert determinant(matrix) == Q(1, 3**16)
    C = matrix[:2]
    U = [[x-4*y for x, y in zip(r, s)] for r, s in zip(C, matrix[2:])]
    for T, v, norm in ((C, [-1, 2], 2), (U, [-3, 5], Q(199, 306))):
        image = apply(transpose(T), v)
        assert 81**2 * dot(image, image) == norm*dot(v, v)
        assert min(valuation(x, 3) for x in T[0] if x) == -4
    assert min(valuation(x-y) for a, b in zip(C, U) for x, y in zip(a, b) if x != y) == 2
    print("three alternative error factors on the split pair of seed 7")


if __name__ == "__main__":
    mixed_orders()
    overlap()
    mark_squares()
    cycle_control()
    switch()
