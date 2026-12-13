"""Cross-check the weighted order by integral ghost coordinates.

This expands small Witt polynomials independently of the order formula.
At 139 it checks polynomial identities over the local ring instead of
expanding a jet with astronomically large exponents.
"""
from fractions import Fraction as Q
from itertools import product
from math import inf
from check_fibre import clean, divide, evaluate
from check_local_jets import inverse_mod, series


def add(a, b, c=1):
    out = a.copy()
    for term, value in b.items():
        out[term] = out.get(term, 0) + c*value
        if out[term] == 0:
            del out[term]
    return out


def mul(a, b):
    out = {}
    for i, u in a.items():
        for j, v in b.items():
            term = tuple(x+y for x, y in zip(i, j))
            out[term] = out.get(term, 0) + u*v
    return {t: x for t, x in out.items() if x}


def powpoly(a, k, length):
    r = {(0,)*length: 1}
    for _ in range(k):
        r = mul(r, a)
    return r


def ghost_order(coeff, p, length):
    # w_j(H(Delta)) = H(w_j(Delta)), over the integral polynomial ring.
    slots = []
    one = {(0,)*length: 1}
    for j in range(length):
        ghost = {tuple(p**(j-i) if r == i else 0 for r in range(length)): p**i
                 for i in range(j+1)}
        value = {}
        for c in reversed(coeff):
            value = add(mul(value, ghost), one, c)
        for i, slot in enumerate(slots):
            value = add(value, powpoly(slot, p**(j-i), length), -p**i)
        assert all(x % p**j == 0 for x in value.values())
        slots.append({k: x//p**j for k, x in value.items()})
    return min((sum(r*p**i for i, r in enumerate(k))
                for slot in slots for k, x in slot.items() if x % p), default=inf)


def predicted_order(coeff, p, length):
    levels = []
    for k, x in enumerate(coeff):
        if x % p**length:
            v = 0
            while x % p == 0:
                v += 1
                x //= p
            levels.append(k * p**v)
    return min(levels, default=inf)


def plus(a, b):
    c = list(a)+[Q(0)]*max(0, len(b)-len(a))
    for i, x in enumerate(b):
        c[i] += x
    return clean(c)


def times(a, b):
    if not a or not b:
        return []
    out = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return clean(out)


def power(a, k):
    out = [Q(1)]
    for _ in range(k):
        out = times(out, a)
    return out


def signed_certificate(b, d):
    p, n = 139, -17
    A = list(map(Q, (729,243,81,27,0,9,3,1)))
    B = [Q(-2187)]+[Q(0)]*10+[Q(1)]
    for f in (A,B):
        assert evaluate(f, 2) % p == 0
    # Reduction after dividing out the shared factor X-2 at the base slot.
    a1, a0 = divide(A,[Q(-2),Q(1)])
    b1, b0 = divide(B,[Q(-2),Q(1)])
    assert all(x % p == 0 for x in a0+b0)
    assert (n*evaluate(b1,2)-evaluate(a1,2)) % p == 60
    assert all(x % p == 0 for x in plus(times(b1,A),times([-1],times(a1,B))))
    V = [p*x for x in inverse_mod(A,B)]
    U, rem = divide(plus([Q(p)], times([-1], times(V,A))), B)
    assert not rem
    # Start with X^(b+11d) (U + VY)^d and reduce modulo BY-A.
    rows = [[Q(0)]*(b+11*d)+[Q(1)]]
    for _ in range(d):
        rows = [plus(times(u,U),times(v,V)) for u,v in
                zip(rows+[[]], [[]]+rows)]
    for j in range(d, 0, -1):
        q, rows[j] = divide(rows[j],B)
        rows[j-1] = plus(rows[j-1], times(q,A))
    assert all(len(row) <= b+1 for row in rows)
    assert all(c.denominator % p for row in rows for c in row)
    value = sum(evaluate(row,2)*n**j for j,row in enumerate(rows))
    assert value == (-1)**d * 2**(b+11*d)
    total = []
    for j, row in enumerate(rows):
        total = plus(total, times(row, times(power(A,j),power(B,d-j))))
    assert total == [Q(0)]*(b+11*d)+[Q(p**d)]
    return rows


def check():
    total = 0
    for p,length in ((2,3),(3,2),(5,2)):
        for tail in product((0, 1, -p, p**2), repeat=3):
            for first in (0, p, p**length):
                a = (first,)+tail
                assert ghost_order(a,p,length) == predicted_order(a,p,length), (a,p,length)
                total += 1
        a = [0]*(p+1)
        a[1], a[p] = p, 1  # two distinct slots of the same minimal weight
        assert ghost_order(a,p,length) == p
        total += 1
    print(f"{total} integral ghost expansions agree, including equal-weight terms")
    for d in range(1,6):
        for b in (10,11,15):
            signed_certificate(b,d)
    print("15 exact primitive polynomial identities verified for the -17 fibre")
    for m in (21, 47, 112, 503):
        z = 2**(m+1)-17
        assert series(z,m+1,139**6) == series(-17,m+1,139**6)
        assert series(z,m+2,139) != series(-17,m+2,139)
    print("four positive integer prefixes match the signed control to the predicted order")


if __name__ == "__main__":
    check()
