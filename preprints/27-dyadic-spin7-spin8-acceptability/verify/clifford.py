"""Exact Clifford arithmetic. A dictionary represents the left multiplication matrix.
Coefficients (a,b) mean a+b*sqrt(3). Positive overall scale is omitted.
For a product of vectors/rotors, divide by its positive Clifford norm to
obtain the unit representative. Rays distinguish u from -u.
"""
from functools import cache, reduce
from math import gcd

ONE = {0: (1, 0)}


@cache
def blade_sign(i, j):
    inversions = (i & j).bit_count()
    while i:
        bit = i & -i
        inversions += (j & (bit - 1)).bit_count()
        i ^= bit
    return -1 if inversions % 2 else 1


def primitive(d):
    d = {i: v for i, v in d.items() if v != (0, 0)}
    k = reduce(gcd, (x for pair in d.values() for x in pair), 0)
    if k <= 1:
        return d
    return {i: (a // k, b // k) for i, (a, b) in d.items()}


def mul(left, right):
    result = {}
    for i, (a, b) in left.items():
        for j, (c, d) in right.items():
            s = blade_sign(i, j)
            k = i ^ j
            u, v = result.get(k, (0, 0))
            result[k] = (u + s * (a*c + 3*b*d), v + s * (a*d + b*c))
    return primitive(result)


def prod(*items):
    return reduce(mul, items, ONE)


def neg(u):
    return {i: (-a, -b) for i, (a, b) in u.items()}


def adj(u):
    # Reversion followed by the grade involution: each unit vector inverts.
    out = {}
    for i, (a, b) in u.items():
        k = i.bit_count()
        sign = (-1) ** (k*(k+1)//2)
        out[i] = (sign*a, sign*b)
    return out


def vector(coords):
    return {1 << i: (c, 0) for i, c in enumerate(coords) if c}


def blade(indices):
    return {sum(1 << i for i in indices): (1, 0)}


def unit_axis(i):
    return blade([i])


def signed_perm_lift(p):
    """p lists signed one-based images; decompose into coordinate reflections."""
    n = len(p)
    current = list(range(1, n+1))
    lift = ONE
    for i, wanted in enumerate(p):
        old = current[i]
        if old == wanted:
            continue
        v = [0] * n
        v[abs(old)-1] += 1 if old > 0 else -1
        v[abs(wanted)-1] -= 1 if wanted > 0 else -1
        lift = mul(vector(v), lift)
        def reflect(x):
            if abs(x) == abs(old):
                return wanted if x == old else -wanted
            if abs(x) == abs(wanted):
                return old if x == wanted else -old
            return x
        current = [reflect(x) for x in current]
    assert current == list(p)
    for i, x in enumerate(p):
        y = prod(lift, unit_axis(i), adj(lift))
        if next(iter(lift)).bit_count() % 2:
            y = neg(y)
        expected = unit_axis(abs(x)-1)
        assert y == (expected if x > 0 else neg(expected))
    return lift


def compose(p, q):
    return tuple(p[abs(x)-1] * (1 if x > 0 else -1) for x in q)


def matrix_columns(u, n):
    """Column j of the 2**n-square left-regular matrix, in blade order."""
    for j in range(1 << n):
        yield {i ^ j: (blade_sign(i, j)*a, blade_sign(i, j)*b)
               for i, (a, b) in u.items()}
