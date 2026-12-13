"""Exact, bounded checks for shift-lift.md. No numerical rank tolerances."""
from fractions import Fraction as Q
from itertools import combinations
from check_geometry import determinant
from check_fibre import check_lap


def word(n, depth):
    states = [n]
    f, g, odds = [], [], 0
    for _ in range(depth):
        odd = n % 2
        odds += odd
        f.append(Q(-odd, 3**odds))
        n = (3*n+1)//2 if odd else n//2
        states.append(n)
        g.append(Q(n, 3**odds))
    return states, f, g


def weight(c):
    """Real sum in Q(sqrt(3)), stored as rational and sqrt(3) coordinates."""
    return tuple(sum((Q(abs(x), 3**((j+1)//2)) for j,x in c.items()
                      if j % 2 == parity), Q(0)) for parity in (0,1))


def mul(a,b):
    return (a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def check_unit(n):
    xs, f, g = word(n, 512)
    t = xs.index(1)
    L = max(0, t-2)
    assert 2*L+16 < len(f)
    c = {i+1:2**i for i in range(L)}
    c[L+1], c[L+2] = -3*2**L, -6*2**L
    for i in range(L+12):
        assert sum(x*f[i+j] for j,x in c.items()) == g[i]
    # The first L columns below have independent last nonzero coordinates
    # after applying 1-3S^2. The remaining two form a 2 by 2 determinant.
    h = [f[i+1]-3*f[i+3] for i in range(L+10)]
    assert all(x==0 for x in h[L:]) and (not L or h[L-1]!=0)
    assert f[L+1]*f[L+3]-f[L+2]**2
    if L <= 14:
        assert determinant([[f[i+j+1] for j in range(L+2)] for i in range(L+2)])
    q = (Q(1), Q(0))
    for _ in range(L):
        q = mul(q, (Q(0), Q(2,3)))
    assert weight(c) == mul((Q(2), Q(1)), (2*q[0]-1,2*q[1]))
    # Move a coefficient two positions to the right via the periodic tail.
    c2 = c.copy()
    c2[L+3] = 3*c2.pop(L+1)
    assert weight(c2) == weight(c)
    return t


def bezout(x, y):
    a, b, c, d = 1, 0, 0, 1
    while y:
        t = x//y
        x, y = y, x-t*y
        a, c = c, a-t*c
        b, d = d, b-t*d
    return (x, a, b) if x >= 0 else (-x, -a, -b)


def in_ring(x):
    d = x.denominator
    while d % 3 == 0:
        d //= 3
    return d == 1


def lift(f, target, start, stop):
    """Combine Cramer's numerators with integer Bezout coefficients."""
    m = len(target)
    cur = 0
    coeff = {}
    for ix in combinations(range(start, stop), m):
        rows = [[f[i+j] for j in ix] for i in range(m)]
        det = determinant(rows)
        if not det:
            continue
        cur, a, b = bezout(cur, det.numerator)
        coeff = {j:a*v for j,v in coeff.items()}
        for k,j in enumerate(ix):
            replaced = [row[:k]+[target[i]]+row[k+1:] for i,row in enumerate(rows)]
            coeff[j] = coeff.get(j,0)+b*det.denominator*determinant(replaced)
        if in_ring(Q(1,cur)):
            out = {j:v/cur for j,v in coeff.items() if v}
            assert all(in_ring(v) for v in out.values())
            for i,t in enumerate(target):
                assert sum(v*f[i+j] for j,v in out.items()) == t
            return out
    raise AssertionError((m,start,stop,cur))


def check_hankel(n, m, start, stop):
    _, f, g = word(n, m+stop)
    c = lift(f, g[:m], start, stop)
    assert all(v.denominator == 1 for v in c.values())
    # The same finite projection interpolates a moving target. Test
    # the exact equation Y-n+(X-2)(U+VY) after substitution.
    b = stop-1
    shifted = lift(f, g[b:b+m], start, stop)
    v = [-shifted.get(b-k,Q(0)) for k in range(b)]
    vf = [sum(v[k]*f[i-k] for k in range(min(b,i+1))) for i in range(b+m)]
    u = [-g[i]-vf[i] for i in range(b)] + [Q(0)]*m
    assert all(in_ring(a) for a in u+v)
    residual = [a+b1 for a,b1 in zip(u,vf)]
    for i in range(b+m):
        assert f[i] - (n if i == 0 else 0) - 2*residual[i] + (residual[i-1] if i else 0) == 0
    return max(c)


def check():
    starts = (1,3,5,7,9,11,15,17,27,31,127,191)
    print("first shortcut arrivals", {x:check_unit(x) for x in starts})
    print("integral lifts and marked equations on 27, last cut of each lift",
          [check_hankel(27, r, 1, 20) for r in range(1, 7)])
    # A signed periodic control with a nonunit denominator. Its shifted
    # span satisfies a recurrence that would force integrality at 139.
    check_lap(-17, -139)
    _, f, g = word(-17, 32)
    size = 11
    matrix = [[f[i+j+1] for j in range(size)] for i in range(size)]
    det = determinant(matrix)
    assert det != 0 and all(f[j+size]*3**7==f[j] for j in range(16))
    # If an 11-jet could be represented over Z[1/3], Cramer's rule
    # on the first 11 shifts would have no denominator divisible by 139.
    replaced = [[g[i]]+row[1:] for i,row in enumerate(matrix)]
    ratio = determinant(replaced)/det
    assert ratio.denominator % 139 == 0
    print("signed 11-jet obstruction, forced first coefficient", ratio)


if __name__ == "__main__":
    check()
