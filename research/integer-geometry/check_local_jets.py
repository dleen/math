"""Exact local polynomial relations for the moving divisor, using only integers.

Row k imposes coefficient k modulo p**(s-k). The output is the minimum
X-degree b of a relation of Y-degree <= d whose value at X=2 is nonzero
as a polynomial in Y modulo p. The field input p must be a prime > 3.
"""
from fractions import Fraction
from itertools import product
from check_fibre import divide, clean, evaluate
from functools import lru_cache


def series(n, s, modulus):
    """Coefficients of F from s shortcut departures, including even positions."""
    inv3 = pow(3, -1, modulus)
    coeff = -1
    out = []
    for _ in range(s):
        if n % 2:
            coeff = (coeff * inv3) % modulus
            out.append(coeff)
            n = (3*n + 1)//2
        else:
            out.append(0)
            n //= 2
    return out


@lru_cache(None)
def powers(n, p, s, d):
    modulus = p**s
    f = series(n, s, modulus)
    a = [[1]+[0]*(s-1)]
    for _ in range(d):
        a.append([sum(f[i]*a[-1][k-i] for i in range(k+1)) % modulus
                  for k in range(s)])
    return a


def entries(n, p, s, b, d):
    table = powers(n, p, s, d)
    columns = [(i, j) for j in range(d+1) for i in range(b+1)]
    rows = [[table[j][k-i] if k >= i else 0 for i,j in columns] for k in range(s)]
    return columns, rows


def primitive(v, columns, p, d):
    a = [0]*(d+1)
    for c, (i,j) in zip(v, columns):
        a[j] = (a[j]+c*pow(2,i,p)) % p
    return any(a)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def relation(n, p, s, b, d):
    """Successively restrict a generating list for the kernel in Z/p^s."""
    assert s > 0 and p > 3 and b >= 0 and d >= 0
    columns, rows = entries(n, p, s, b, d)
    m, length = p**s, len(columns)
    basis = [[int(i == j) for j in range(length)] for i in range(length)]
    for k,row in enumerate(rows):
        modulus = p**(s-k)
        vals = [dot(row, v) % modulus for v in basis]
        if not any(vals):
            continue
        # The least p-order in the row gives one cyclic generator of its image.
        power = 1
        while all(a % (power*p) == 0 for a in vals):
            power *= p
        i = next(j for j,a in enumerate(vals) if a % (power*p))
        reduced = modulus//power
        inv = pow(vals[i]//power, -1, reduced)
        pivot = basis[i]
        for j, a in enumerate(vals):
            if i != j and a:
                t = (a//power)*inv % reduced
                basis[j] = [(u-t*w) % m for u,w in zip(basis[j], pivot)]
        basis[i] = [u*reduced % m for u in pivot]
    for v in basis:
        if primitive(v, columns, p, d):
            assert all(dot(row,v) % p**(s-k) == 0 for k,row in enumerate(rows))
            return v
    return None


def minimal(n, p, s, d):
    # X^s is always a valid relation. Feasibility is monotone in b.
    low, high = -1, s
    while high-low > 1:
        mid = (low+high)//2
        if relation(n,p,s,mid,d) is None:
            low = mid
        else:
            high = mid
    return high


def brute(n, p, s, b, d):
    # Independent truncated polynomial substitution, for the tiny controls.
    m = p**s
    f = series(n, s, m)
    cols = [(i,j) for j in range(d+1) for i in range(b+1)]
    for cs in product(range(m), repeat=len(cols)):
        if not primitive(cs, cols, p, d):
            continue
        a = [0]*s
        for c,(i,j) in zip(cs,cols):
            if i >= s:
                continue
            v = [0]*s
            v[i] = c
            for _ in range(j):
                v = [sum(v[r]*f[k-r] for r in range(k+1)) for k in range(s)]
            a = [x+y for x,y in zip(a,v)]
        if all(x % p**(s-k) == 0 for k,x in enumerate(a)):
            return True
    return False


def inverse_mod(a, b):
    """Euclidean algorithm in Q[X] with the coefficient of a tracked."""
    r, t = a, b
    u, v = [Fraction(1)], []
    while t:
        q, rem = divide(r, t)
        coeff = u + [Fraction(0)]*max(0, len(q)+len(v)-1-len(u))
        for i, x in enumerate(q):
            for j, y in enumerate(v):
                coeff[i+j] -= x*y
        u, v = v, clean(coeff)
        r, t = t, rem
    assert len(r) == 1
    return [x/r[0] for x in u]


def check_bad_prime():
    """Certify e=1 at 139 and verify the exact minimum formula at the boundary."""
    a = list(map(Fraction, (729, 243, 81, 27, 0, 9, 3, 1)))
    b = [Fraction(-2187)] + [Fraction(0)]*10 + [Fraction(1)]
    p = 139
    assert evaluate(b, 2) == -p and evaluate(a, 2) == 17*p
    v = [p*c for c in inverse_mod(a, b)]
    assert all(c.denominator % p for c in v)
    rest = [Fraction(0)]*(len(a)+len(v)-1)
    rest[0] = p
    for i, x in enumerate(a):
        for j, y in enumerate(v):
            rest[i+j] -= x*y
    u, rem = divide(rest, b)
    assert not rem and all(c.denominator % p for c in u)
    for d in range(1, 5):
        for extra in (10, 11):
            assert minimal(-17, p, 12*d+extra, d) == extra
    print("verified 139 = U B + V A over the local ring and 8 sharp minima")


def verify():
    check_bad_prime()
    trials = 0
    for n,p in ((1,5),(-17,5),(3,5)):
        for s,b,d in [(1,1,2),(2,0,2),(2,1,1),(3,0,1)]:
            assert (relation(n,p,s,b,d) is not None) == brute(n,p,s,b,d)
            trials += 1
    print(f"{trials} tiny instances agree with exhaustive coefficient substitution")
    orders = (8,16,24,32,48)
    print("orders", orders)
    for n,p,d in ((1,139,1),(-5,139,1),(-17,5,1),(-17,139,1),(-17,139,2),(27,139,1)):
        vals = [minimal(n,p,s,d) for s in orders]
        print(f"n={n:3}, p={p:3}, d={d}    {vals}")
        if n == -17 and p == 139:
            # e=1 in the localization at (139, X-2), M=11.
            assert all(s-b <= 12*d for s,b in zip(orders,vals))
        if n == -17 and p == 5:
            assert max(vals) <= 11
        if n in (1,-5):
            assert max(vals) <= (2 if n==1 else 3)


if __name__ == "__main__":
    verify()
