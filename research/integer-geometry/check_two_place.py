"""Exact checks of the two-place exterior-volume construction."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from check_geometry import determinant
from check_shift_lift import word


def order3(x):
    assert x
    def count(n):
        k = 0
        while n % 3 == 0:
            n //= 3
            k += 1
        return k
    return count(x.numerator) - count(x.denominator)


def minors(f, g, m, indices, multiplicities, target_copies):
    """Gram determinant and log_base_sqrt(3) of the largest 3-adic minor.

    Each normalized column has an unscaled rational part and a sqrt(3) power.
    Grouping repeated copies leaves the product of copy counts in each square.
    """
    cols = [(f[j:j+m], j, k) for j,k in zip(indices,multiplicities)]
    if target_copies:
        cols.append((g[:m], 0, target_copies))
    squares = Q(0)
    top = None
    for group in combinations(cols,m):
        det = determinant([vector for vector,_,_ in group])
        if not det:
            continue
        exp = sum(j for _,j,_ in group)
        squares += 3**exp * det**2 * prod(k for _,_,k in group)
        val = -exp - 2*order3(det)
        top = val if top is None else max(top,val)
    assert squares > 0
    gram = [[sum(k*3**j*v[x]*v[y] for v,j,k in cols) for x in range(m)] for y in range(m)]
    assert squares == determinant(gram)
    return squares, top


def compare(f, g, m, indices, ks):
    old, a = minors(f,g,m,indices,ks,0)
    new, b = minors(f,g,m,indices,ks,sum(ks))
    # The ratio is independent of a common replication at all places.
    twice_old, a2 = minors(f,g,m,indices,[2*k for k in ks],0)
    twice_new, b2 = minors(f,g,m,indices,[2*k for k in ks],2*sum(ks))
    assert (a,b) == (a2,b2) and new/old == twice_new/twice_old
    return new/old,b-a


def unit(seed):
    states,f,g = word(seed,48)
    t = states.index(1)
    L = max(0,t-2)
    m = L+2
    assert m <= 13
    indices = list(range(1,m+1))
    c = [2**j for j in range(L)] + [-3*2**L,-6*2**L]
    for ks in ([1]*m, list(range(1,m+1))):
        ratio,three = compare(f,g,m,indices,ks)
        assert three == L
        # In a basis the normalized coefficients are forced.
        assert ratio == 1+sum(ks)*sum(Q(x*x,k*3**j) for j,k,x in zip(indices,ks,c))
    # Supplying later unit cuts changes no ultrametric maximum.
    _,three = compare(f,g,m,indices+[m+1,m+2],[1]*(m+2))
    assert three == L
    return L


def witness(d, a):
    h = 1 + (2*a+1)*3**d
    n = 2**d * ((2**h+2)//3**(d+1))-1
    t = h+d
    x,f,g = word(n,t+4)
    assert x.index(1) == t
    assert all(x[k] % 2 for k in range(d+1))
    assert all(not x[k] % 2 for k in range(d+1,t))
    bound_sq = g[0]**2 / max(3**j * f[j]**2 for j in range(1,t+3))
    for m in range(1,d+1):
        cuts = list(range(d-m+1,d+1))
        cs = {j:3**j*( (x[d-j+2] if j>cuts[0] else 0) - x[d-j+1]) for j in cuts}
        for i in range(m):
            assert sum(cs[j]*f[i+j] for j in cuts) == g[i]
        assert all(c % (3**j) == 0 for j,c in cs.items())
        _,three = compare(f,g,m,cuts,[1]*m)
        assert three == 0
    return t, bound_sq


def check():
    print("unit log-volume gains at 3 in base sqrt(3)", {n:unit(n) for n in (1,3,5,7,13,21)})
    for d in range(1,7):
        t, sq = witness(d,0)
        print(f"all finite gains vanish through depth {d} at t={t}, first-row cost squared > {sq.numerator//sq.denominator}")
    for n,p,h in ((-1,1,1),(-5,2,3),(-17,7,11)):
        _,f,g = word(n,4*h)
        ratio,three = compare(f,g,h,list(range(1,h+1)),[1]*h)
        D = 3**p-2**h
        assert ratio == 1+h * sum(Q(2**(j-1)*3**p,D)**2 / 3**j for j in range(1,h+1))
        # The initial lap already attains the floor. After shifting a full lap
        # the coefficient norms at 3 shrink, so the exponent stays zero.
        _,three_late = compare(f,g,h,list(range(1+h,2*h+1)),[1]*h)
        assert three == three_late == 0
    print("signed periodic volumes and replication identities passed")


if __name__ == "__main__":
    check()
