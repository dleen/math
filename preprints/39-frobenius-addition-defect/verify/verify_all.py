"""Finite arithmetic tests for The Addition Defect on a Collatz Orbit.

Python 3.11+. No period-ring, differential independence, or infinite-orbit
theorem is inferred from these examples.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt


def v2(x):
    assert x
    return (x & -x).bit_length()-1


def odd_edge(x):
    a = 3*x+1
    g = v2(a)
    return g, a >> g


def prime_row(n):
    row = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            if p > 3:
                row[p] = row.get(p, 0)+1
            n //= p
        p += 1
    if n > 3:
        row[n] = row.get(n, 0)+1
    return row


def smith_orders(rows):
    """Dyadic valuations of Smith factors by Z_(2) elimination."""
    cols = sorted(set().union(*(set(v) for v in rows)))
    mat = [[Q(v.get(p,0)) for p in cols] for v in rows]
    orders = []

    def weight(q):
        return v2(q.numerator)-v2(q.denominator)

    while any(any(row) for row in mat):
        w,i,j = min((weight(v), i, j) for i,row in enumerate(mat)
                    for j,v in enumerate(row) if v)
        pivot = mat.pop(i)
        for row in mat:
            a = row[j]/pivot[j]
            assert a.denominator % 2
            row[:] = [v-a*b for v,b in zip(row,pivot)]
        orders.append(w)
    return orders


def check_smith():
    assert smith_orders([prime_row(n) for n in (25,19)]) == [0,1]
    for seed in range(1,70,2):
        x = seed
        states = [x]
        for _ in range(3):
            _, x = odd_edge(x)
            states.append(x)
        rows = list(map(prime_row,states))
        cols = sorted(set().union(*(set(v) for v in rows)))
        orders = smith_orders(rows)
        for h in range(1,4):
            n = 1 << h
            span = {tuple(0 for p in cols)}
            for row in rows:
                span = {tuple((a + k*row.get(p,0)) % n for p,a in zip(cols,word))
                        for word in span for k in range(n)}
            assert len(span) == 2**sum(max(0,h-j) for j in orders)
            # Killing all lower rational roots leaves exactly sign choices.
            parities = {tuple(x%2 for x in word) for word in span}
            assert len(parities) == 2**orders.count(0)
            square_classes = {tuple((x*(n//2)) % n for x in word) for word in span}
            assert len(square_classes) == len(parities)
    print('105 full and relative Kummer images agree with the Smith calculation')


def check_ghosts():
    for x in range(1,500,2):
        a = 3*x
        g,y = odd_edge(x)
        assert (1+a*a-(a+1)**2) == -6*x
        assert Q(1+a*a-(a+1)**2, 1+9-16) == x
        # Pair coordinates of omega_i in Q(sqrt(d)).
        d = a*(a+1)
        b = 2*a+1
        assert b*b-4*d == 1
        assert (2*b)**2-4 == 16*d
        assert v2(16*d) == 4+g
        assert Q((b+1)**2-4*d,(b-1)**2-4*d) == -Q(a+1,a)
        # Kummer translation of the normalized central reading.
        assert Q(-(a+1)*g+8,a+1) == -g+Q(8,3*x+1)
        for j in range(1,6):
            s = 2**j
            exact = Q(1+a**s-(a+1)**s,1+3**s-4**s)
            flat = Q(1+a**s,1+3**s)
            assert exact >= 1 and (exact == 1) == (x == 1)
            err = exact-flat
            if err:
                assert v2(err.numerator)-v2(err.denominator) >= s-2
            if j >= 3 and x > 1:
                assert err != 0
    a,b = 2,1
    for _ in range(12):
        assert a*a-3*b*b == 1
        assert a%2 == 0 and b%2 == 1
        x = b*b
        assert isqrt(3*x+1)**2 == 3*x+1
        a,b = 7*a+12*b,4*a+7*b
    print('250 edge identities, five positive shifts, and 12 Pell controls passed')


def check_edges():
    for seed in [1,3,5,7,9,25,27,55,127,871,6171]:
        t = 0
        x = seed
        offset = Q(0)
        for j in range(12):
            g,y = odd_edge(x)
            c = Q(3**j, 2**t)
            assert x == c*(seed+offset)
            new = offset + Q(2**t,3**(j+1))
            assert 3*x*(3*x+1) == (3*c)**2*(seed+offset)*(seed+new)
            assert new > offset
            t += g
            x, offset = y,new
        assert t <= 24+seed.bit_length()-1
    for r in range(1,9):
        # A run of r odd departures. The restart clears the explicit gap bound.
        seed = 2**(40*r*r+40*r)-1
        assert 3**r * seed > (32*12**r)**(4*r)
        x = seed
        vals = []
        for _ in range(r):
            vals.append(3*x*(3*x+1))
            g,x = odd_edge(x)
            assert g == 1
        # Check independently by Legendre rows instead of squaring huge products.
        pivots = {}
        for p in range(5, 2000, 2):
            if any(p%d == 0 for d in range(2,isqrt(p)+1)) or any(z%p == 0 for z in vals):
                continue
            mask = sum((pow(z,(p-1)//2,p) == p-1) << j for j,z in enumerate(vals))
            while mask:
                pivot = mask.bit_length()-1
                if pivot not in pivots:
                    pivots[pivot] = mask
                    break
                mask ^= pivots[pivot]
            if len(pivots) == r:
                break
        assert len(pivots) == r
    print('Affine endpoints and square-class witnesses through eight edges passed')


def check_isolation():
    # Exact rational poles, including all-even stretches and overlapping lists.
    seen = 0
    for length in range(1,10):
        for word in product((0,1), repeat=length):
            a,b,d = 1,0,1
            forms = []
            for bit in word:
                for h in range(1,5):
                    forms.append((3**h*a, 3**h*b+d))
                a,b,d = a*3**bit, b*3**bit+bit*d, 2*d
            assert len({Q(-w,v) for v,w in forms}) == len(forms)
            for (a,b),(c,d) in combinations(forms,2):
                # A resultant controls denominator overlap at any integer.
                assert (a*d-b*c) % gcd(a*7+b,c*7+d) == 0
            seen += 1
    print(seen,'shortcut words passed the simultaneous pole and gcd tests')


def check_interpolation():
    # An explicit nonzero auxiliary polynomial modulo the 7 ideals
    # (P(T+l), A_l(X)), P(T)=(T-3)^2. Distinct nodes in X, double nodes in T.
    # The homogeneous linear conditions include a derivative for the repeated root.
    points = [(0, Q(-1,3)), (1, Q(-5,9)), (2, Q(-19,27)),
              (4, Q(-73,81)), (7, Q(-347,243)), (11, Q(-3089,729)),
              (13, Q(-17459,2187))]
    # Generate the poles from the actual odd departures of 7.
    x,t,c = 7,0,Q(0)
    nodes = []
    for j in range(7):
        c += Q(2**t,3**(j+1))
        nodes.append((t,-c))
        g,x = odd_edge(x)
        t += g
    assert points == nodes
    terms = list(product(range(4), repeat=2))
    rows = []
    for offset,root in points:
        t = 3-offset
        rows += [[t**i * root**j for i,j in terms],
                 [i*t**(i-1)*root**j if i else Q(0) for i,j in terms]]
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                pivots[i] = [v/row[i] for v in row]
                break
            row = [v-row[i]*w for v,w in zip(row,pivots[i])]
    coef = [Q(0)]*len(terms)
    coef[next(j for j in range(len(terms)) if j not in pivots)] = Q(1)
    for i in sorted(pivots,reverse=True):
        coef[i] = -sum(x*y for x,y in zip(coef,pivots[i]))
    assert any(coef) and all(sum(x*y for x,y in zip(coef,row)) == 0 for row in rows)
    print('Simultaneous polynomial interpolation passed with double roots')


def check_controls():
    # A different positive affine law has the same valuation clock.
    for i in range(32):
        x = 24*6**i+1
        assert v2(3*x+1) == 2
        c = Q(x-1, 3*x+1)
        assert c == Q(6**(i+1), 1+3*6**(i+1))
        assert c < Q(1,3)
        assert gcd((c/(2*i+1)).denominator,6) == 1
        for j in range(1,9):
            d = 1+3*6**(i+j+1)
            assert (6**j-1) % gcd(c.denominator,d) == 0
    # Every segment goes forward to 1. The outward enumeration is reversed.
    xs = [1,5]
    for _ in range(60):
        b = xs[-1]
        new = next((2**k*b-1)//3 for k in range(2,6)
                   if (2**k*b-1) % 3 == 0 and (2**k*b-1) % 9 != 0)
        assert new > b and new%2 and odd_edge(new)[1] == b
        xs.append(new)
    # Differentiating the primitive of 7 gives nonzero terms only at the
    # shortcut positions 0,1,2,4,7 before the first visit to 1.
    x,t,terms = 7,0,{}
    for _ in range(10):
        if x != 1:
            terms[t] = Q(x-1,3*x+1)
        g,x = odd_edge(x)
        t += g
    assert terms == {0:Q(3,11),1:Q(5,17),2:Q(4,13),4:Q(3,10),7:Q(1,4)}
    print('Local approximation control, backward ray and exact primitive at 7 passed')


def power_limits(x, j, denominator=1 << 128):
    """Integer enclosure of denominator*x**(2**j), using nested floors."""
    if j >= 0:
        v = denominator * x**(1 << j)
        return v, v
    v = x * denominator**(1 << -j)
    for _ in range(-j):
        v = isqrt(v)
    return v, v+1


def check_determinants():
    # Bound the augmented determinant by exact signed interval products.
    from itertools import permutations
    count = 0
    for size in (1, 2, 3, 4):
        for rows in combinations((-3, -2, -1, 1, 2, 3), size):
            shifts = sorted((0,)+rows)
            for states in [(1,3,5,7,9), (1,7,11,13,17), (1,19,21,23,25)]:
                mat = []
                for j in shifts:
                    pairs = []
                    for x in states[:size+1]:
                        a,b = power_limits(3*x+1, j)
                        c,d = power_limits(3*x, j)
                        assert a > d
                        pairs.append((a-d,b-c))
                    mat.append(pairs)
                lower, upper = 0, 0
                for perm in permutations(range(size+1)):
                    parity = sum(x > y for i,x in enumerate(perm) for y in perm[i+1:]) % 2
                    lo = hi = 1
                    for row, col in enumerate(perm):
                        a,b = mat[row][col]
                        lo *= a
                        hi *= b
                    lower += -hi if parity else lo
                    upper += -lo if parity else hi
                assert 0 < lower <= upper
                count += 1
    print(count, 'mixed-shift determinants certified by rational enclosures')


def check_pointwise():
    for x in range(1,500,2):
        # Write w=(V/H)^2=6x+1-2*sqrt(d) in the basis (1,sqrt(d)).
        d = 3*x*(3*x+1)
        h = 1-3*Q(x-1,3*x+1)
        a,b = 6*x+1, -2
        # (w+1)^2 * H = 16*w, equivalent to the pointwise identity.
        assert h*((a+1)**2+d*b*b) == 16*a
        assert h*2*(a+1)*b == 16*b
    # At 7, H has a simple positive zero, ruling out a rational square.
    x = 7
    values = []
    while x != 1:
        values.append(Q(x-1,3*x+1))
        _,x = odd_edge(x)
    assert all(c > 0 for c in values)
    assert 1-3*values[0] > 0 > 1-3*sum(values)
    print('250 pointwise equations and the ordinary-product obstruction at 7 passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions for these checks.')
    check_smith()
    check_ghosts()
    check_edges()
    check_isolation()
    check_interpolation()
    check_controls()
    check_determinants()
    check_pointwise()
