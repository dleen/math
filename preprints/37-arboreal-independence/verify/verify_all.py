"""Exact finite certificates for the quadratic correspondence. Python stdlib only."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod


# Polynomial coefficients are in increasing order.
def plus(a, b):
    c = [0] * max(len(a), len(b))
    for z in (a, b):
        for j, x in enumerate(z):
            c[j] += x
    return c


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def eval_at(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = value*x + coefficient
    return value


def norm(poly):
    """Horner in Q[X][y]/(y^2-s*y+t), then norm the result."""
    s, t = [Q(1, 2), 2], [Q(-1, 32), Q(1, 4), Q(3, 4)]
    a, b = [0], [0]
    for c in reversed(poly):
        a, b = plus([c], [-v for v in times(t, b)]), plus(a, times(s, b))
    result = plus(times(a, a), times(b, plus(times(s, a), times(t, b))))
    while result[-1] == 0:
        result.pop()
    return result


def levels(k):
    polys = [[6, 16, 16]]
    for j in range(2, k+1):
        polys.append(norm(polys[-1]))
        assert len(polys[-1]) == 2**j + 1
        assert polys[-1][-1] == polys[-2][-1]**2 * Q(3, 4)**(2**(j-1))
    if k >= 2:
        assert [4*c for c in polys[1]] == [409, 1648, 2640, 1920, 576]
    return polys


def affine(word):
    a, b, d = 1, 0, 1
    for bit in word:
        a, b, d = 3**bit * a, 3**bit * b + bit*d, 2*d
    return Q(b, d), Q(a, d)


def words(m):
    return [w for j in range(m+1) for w in product((0, 1), repeat=j)]


def residue(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def binary_row(values, p):
    mask = 0
    for i, x in enumerate(values):
        r = pow(residue(x, p), (p-1)//2, p)
        if not r:
            return None
        if r == p-1:
            mask |= 1 << i
        else:
            assert r == 1
    return mask


def legendre_certificate(values, limit=5000):
    """Independent character rows prove squareclass independence over Q."""
    basis, primes = {}, []
    for p in range(3, limit, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        row = binary_row(values, p)
        while row:
            pivot = row.bit_length()-1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                primes.append(p)
                break
        if len(basis) == len(values):
            return primes
    raise AssertionError((len(basis), len(values)))


def check_specializations():
    y = 7
    starts = []
    for _ in range(10):
        starts.append(y)
        y = (3*y+1)//2 if y % 2 else y//2
    assert starts == [7, 11, 17, 26, 13, 20, 10, 5, 8, 4]
    # At 7, rational words give two genuine relations even though the
    # actual chronological family passes. Prove the remaining rank is 58.
    nodes = [eval_at(affine(w), 7) for w in words(3)]
    f = levels(4)
    values = [eval_at(g, x) for x in nodes for g in f]
    for roots in [(Q(7,2), Q(11,2), Q(7,8)), (Q(7,2), 17, Q(11,4))]:
        val = prod(values[4*nodes.index(x)] for x in roots)
        assert isqrt(val.numerator)**2 == val.numerator
        assert isqrt(val.denominator)**2 == val.denominator
    omitted = {4*nodes.index(x) for x in [Q(7,8), Q(11,4)]}
    independent = [v for i, v in enumerate(values) if i not in omitted]
    assert len(legendre_certificate(independent)) == 58
    print("All words at 7: exactly 58 independent signs out of 60")
    for name, nodes, k in [('shortcut', starts, 5),
                           ('all words at 11', [eval_at(affine(w), 11) for w in words(3)], 4)]:
        polys = levels(k)
        values = [eval_at(f, x) for x in nodes for f in polys]
        primes = legendre_certificate(values)
        assert len(primes) == len(nodes)*k
        print(name, 'trees', len(nodes), 'depth', k, 'independent signs', len(primes),
              'log2 degree', len(nodes)*(2**k-1), 'witness primes', primes)


def mod_trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def coprime(a, b, p):
    a, b = mod_trim(a, p), mod_trim(b, p)
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            u = a[-1]*inv % p
            offset = len(a)-len(b)
            for j, x in enumerate(b):
                a[offset+j] = (a[offset+j]-u*x) % p
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a) == 1


def check_geometric():
    p = 1000000007
    family = []
    polys = levels(4)
    for w in words(3):
        affine_mod = [residue(x, p) for x in affine(w)]
        for f in polys:
            a = [0]
            for c in reversed(f):
                a = mod_trim(plus(times(a, affine_mod), [residue(c, p)]), p)
            assert len(a) == len(f)
            assert coprime(a, [j*x for j, x in enumerate(a)][1:], p)
            assert all(coprime(a, b, p) for b in family)
            family.append(a)
    print('Disjoint squarefree factors modulo', p, len(family), 'degree', sum(len(a)-1 for a in family))


def orbit_colours(k):
    """All signed permutations on the last parents, as a recursively built orbit."""
    def orbit(depth, colour):
        if depth == 0:
            return [(colour,), (-colour,)]
        a, b = sorted({1, 2, 3} - {colour})
        pairs = product(orbit(depth-1, a), orbit(depth-1, b))
        return [z for x, y in pairs for z in (x+y, y+x)]
    return orbit(k-1, 1)


def check_orbits():
    for k in (2, 3, 4):
        orbit = orbit_colours(k)
        assert len(set(orbit)) == len(orbit) == 2**(2**k-1)
        assert len({sum(x*x for x in a) for a in orbit}) == 1
    # Three windows of length three, five independent binary indices.
    windows = [range(i, i+3) for i in range(3)]
    entries = [tuple(tuple(x[j] for j in w) for w in windows)
               for x in product((0, 1), repeat=5)]
    assert len(set(entries)) == 32
    for i, expected in enumerate((4, 8, 4)):
        blocked = {}
        for e in entries:
            blocked.setdefault(e[i], set()).add(e[:i] + e[i+1:])
        supports = set(map(frozenset, blocked.values()))
        assert len(supports) == expected
        assert sum(map(len, supports)) == len(set().union(*supports))
    print('Primitive signed point orbits and three overlapping windows checked')


if __name__ == '__main__':
    check_geometric()
    check_specializations()
    check_orbits()
