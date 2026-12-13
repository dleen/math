"""Exact checks of the arithmetic section, truncated jets and three fibres."""

from fractions import Fraction as F
from math import gcd


def clean(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def evaluate(a, x):
    y = F(0)
    for t in reversed(a):
        y = x*y+t
    return y


def divide(a, b):
    a, b = clean(a), clean(b)
    q = [F(0)] * max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        i = len(a)-len(b)
        q[i] = a[-1] / b[-1]
        for j, t in enumerate(b):
            a[i+j] -= q[i]*t
        a = clean(a)
    return clean(q), a


def primitive_pair(a, b):
    x, y = a, b
    while y:
        x, y = y, divide(x, y)[1]
    a1, ra = divide(a, x)
    b1, rb = divide(b, x)
    assert not ra and not rb
    return [c/b1[-1] for c in a1], [c/b1[-1] for c in b1]


def check_lap(seed, expected):
    # Use only the three supplied periodic controls.
    x, total, times = seed, 0, []
    while not times or x != seed:
        assert len(times) < 8
        times.append(total)
        w = 3*x+1
        g = (w & -w).bit_length()-1
        nxt = w >> g
        alpha = F(2**total * x, 3**(len(times)-1))
        beta = F(2**(total+g) * nxt, 3**len(times))
        slope = beta/alpha
        assert slope == 1 + F(1, 3*x)
        assert slope.numerator % (1 << (g+1)) == 1 << g
        x, total = nxt, total+g
    a = [F(0)]*total
    for j, t in enumerate(times):
        a[t] = F(3**(len(times)-j-1))
    b = [F(0)]*(total+1)
    b[0], b[-1] = F(-3**len(times)), F(1)
    A, B = primitive_pair(a, b)
    d = evaluate(B, 2)
    assert d == expected and evaluate(A, 2) == d*seed
    assert gcd(d.numerator, 6) == 1
    print(f"seed {seed}, reduced denominator at 2 = {d}")


def check_formal_division(n, N):
    # Compare two constructions of the truncation modulo X^N.
    x, k = n, 0
    q = []
    f = []
    for _ in range(N):
        if x & 1:
            k += 1
            f.append(F(-1, 3**k))
            x = (3*x+1)//2
        else:
            f.append(F(0))
            x //= 2
        q.append(F(x, 3**k))
    # The extra top coefficient is the endpoint correction.
    poly = [F(n)] + [F(0)]*N
    for j, c in enumerate(q):
        poly[j] -= 2*c
        poly[j+1] += c
    assert poly[:N] == f and poly[-1] == F(x, 3**k)
    assert evaluate(poly, 2) == n
    derivative = evaluate([i*poly[i] for i in range(1, N+1)], 2)
    assert derivative == evaluate(q, 2) and 2*derivative >= n*N


if __name__ == "__main__":
    for seed, expected in ((1, 1), (-5, -1), (-17, -139)):
        check_lap(seed, expected)
    for start in (1, 3, 5, 7, 27, 31, 127, 191):
        for length in (1, 2, 3, 8, 17, 64, 255):
            check_formal_division(start, length)
    print("56 truncated section and derivative identities passed")
