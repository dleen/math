"""Exact finite controls for the product formula. Standard library, Python 3.11+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, prod


def v2(n):
    assert n
    return (n & -n).bit_length() - 1


def binomial_tail(n, cutoff):
    return 2 * sum(comb(n, j) for j in range(cutoff))


def truncated_walsh(n, cutoff):
    """Rows and columns numbered by binary words, truncated on three supports."""
    size = 1 << n
    visible = {i for i in range(size) if cutoff <= i.bit_count() <= n-cutoff}
    return [[sum((-2)**z.bit_count() for z in visible if z & x & y == z)
             if x in visible and y in visible else 0 for y in range(size)]
            for x in range(size)]


def rank(matrix):
    pivots = {}
    for row in matrix:
        row = list(map(F, row))
        for j in range(len(row)):
            value = row[j]
            if not value:
                continue
            if j not in pivots:
                pivots[j] = [z/value for z in row]
                break
            row = [z-value*y for z, y in zip(row, pivots[j])]
    return len(pivots)


def trace_sum(rows, x, y, z):
    # Constant component of the three row factors over Z[sqrt(2)].
    w = x.bit_count()+y.bit_count()+z.bit_count()
    if w % 2:
        return 0
    return (1 << (w//2))*sum(a*b*c for a,b,c in zip(rows[x], rows[y], rows[z]))


def quadratic():
    for n in range(1, 5):
        size = 1 << n
        full = truncated_walsh(n, 0)
        assert all(full[i][j] == (-1)**(i & j).bit_count()
                   for i, j in product(range(size), repeat=2))
        for cutoff in range(1+n//2):
            rows = truncated_walsh(n, cutoff)
            lost = [[x-y for x, y in zip(a,b)] for a,b in zip(full, rows)]
            assert rank(lost) <= 3*binomial_tail(n, cutoff)
            for a,b,c in product(range(size), repeat=3):
                value = trace_sum(full, a,b,c)
                w = a.bit_count()+b.bit_count()+c.bit_count()
                assert value == ((1 << (n+w//2)) if (a^b^c) == 0 else 0)
                r = trace_sum(rows, a,b,c)
                assert r == 0 or v2(abs(r)) >= 3*cutoff+(3*cutoff+1)//2
    # The large certificate uses counts, without approximating binomial tails.
    n, cutoff = 256, 100
    loss = 18*binomial_tail(n, cutoff)
    assert 10000*loss < 63*(1 << n)
    assert 3*cutoff+(3*cutoff+1)//2 == 450
    print('Quadratic order: powers 1 to 4 expanded. 256 copies retain 2^450 at <0.63% slice cost.')


def mixed():
    for r in range(2, 8):
        for n in range(1, 7):
            scale = 2**((r-1)*n)
            error = 0
            for idx in product((0,1), repeat=r):
                value = scale * F(2)**((r-1)*n*idx[0]-n*sum(idx[1:]))
                assert value.denominator == 1
                if all(idx) or not any(idx):
                    assert value == scale
                elif idx[0]:
                    assert value % 2**(r*n) == 0
                else:
                    assert value <= scale*F(2)**(-n)
                    error += value**2
            assert error <= 2**r*(scale*F(2)**(-n))**2
    # A projected ternary diagonal with one partial reader.
    for d in (4, 6, 8, 12):
        for f in range(1, d+1):
            if d % f:
                continue
            entries = [(i, i, i % f) for i in range(d)]
            for leg, size in enumerate([d, d, f]):
                others = [[e[l] for l in range(3) if l != leg] for e in entries]
                assert len(set(map(tuple, others))) == d
                assert all(sum(e[leg] == j for e in entries) == d//size for j in range(size))
            # Removing a coordinate subspace on a partial leg leaves the claimed rank.
            for deleted in range(f):
                a = [[int(i==j and i%f>=deleted) for j in range(d)] for i in range(d)]
                assert rank(a) == d*(f-deleted)//f
    print('Paired-entry mixed error and balanced partial observations verified.')


def bezout(a, b):
    old, new = (1, 0), (0, 1)
    while b:
        q, rem = divmod(a,b)
        old, new = new, tuple(x-q*y for x,y in zip(old,new))
        a, b = b, rem
    assert a == 1
    return old


def patching():
    # Two pivot choices for the unimodular [[2,1],[3,2]].
    # Truncate triangular factors independently and patch the remainders.
    for n in (3, 4, 6):
        cutoff = max(1, n//2-1)
        words = list(product((0,1), repeat=n))
        ok = [cutoff <= sum(w) <= n-cutoff for w in words]
        full = [[prod(((2,1),(3,2))[i][j] for i,j in zip(x,y)) for y in words] for x in words]
        def truncated(a,b,c,d):
            det = a*d-b*c
            # P L P diag(a,det/a) U P. Group terms by the common subword.
            def entry(x,y):
                i, j, s = sum(x), sum(y), sum(u*v for u,v in zip(x,y))
                return sum(comb(s,h)*F(c,a)**(i-h)*F(b,a)**(j-h)*a**(n-h)*F(det,a)**h
                           for h in range(cutoff, min(s,n-cutoff)+1))
            return [[entry(x,y) if ok[i] and ok[j] else F(0)
                     for j,y in enumerate(words)] for i,x in enumerate(words)]
        r = truncated(2,1,3,2)
        t = truncated(3,2,2,1)[::-1]
        a, b = 2**(2*n), 3**(2*n)
        h,k = bezout(a,b)
        assert h*a+k*b == 1
        assert all((a*x).denominator == (b*y).denominator == 1
                   for row,col in zip(r,t) for x,y in zip(row,col))
        joined = [[h*a*x+k*b*y for x,y in zip(row,col)] for row,col in zip(r,t)]
        assert all(x.denominator == 1 for row in joined for x in row)
        assert rank([[x-y for x,y in zip(row,col)] for row,col in zip(full,joined)]) <= 6*ok.count(False)
    print('Two triangular pivot choices and coprime denominator patching verified.')


def discriminant(x):
    return 16*x*x+16*x+6


def squarefree(n):
    v = 1
    p = 2
    while p*p <= n:
        while n % p**2 == 0:
            n //= p**2
            v *= p
        p += 1
    return n, v


def order(states):
    # m_c = g_c sqrt(c), computed directly by enumerating monomials.
    values, length = {}, {}
    for j in range(len(states)+1):
        for subset in combinations(states, j):
            c,v = 1,1
            for x in subset:
                r,u = squarefree(discriminant(x))
                g = gcd(c,r)
                c,v = c*r//(g*g),v*u*g
            values[c] = gcd(values.get(c,0),v)
            length.setdefault(c,j)
    d = len(values)
    h = d.bit_length()-1
    assert d == 2**h
    gram = [d*c*v*v for c,v in values.items()]
    assert all(v2(c*v*v) == length[c] for c,v in values.items())
    assert F(v2(prod(gram)),d) == h + F(sum(length.values()),d)
    # Multiplication closes integrally, including when the generators are dependent.
    for c,g in values.items():
        for e,f in values.items():
            a = gcd(c,e)
            assert (a*g*f) % values[c*e//a**2] == 0
    return d, F(v2(prod(gram)),d)


def shortcut(x):
    return (3*x+1)//2 if x%2 else x//2


def orbit():
    def beta(states):
        d,a = order(states)
        f,b = order([x for x in states if x%2])
        return d,f,a+b/2
    for x in range(1, 401):
        w = (x,shortcut(x),shortcut(shortcut(x)))
        d,f,value = beta(w)
        assert (value == F(15,4)) == (x in (1,2))
        if x > 2:
            assert d == 8 and value >= F(17,4)
    for x in range(1,120):
        for y in range(x+1,4*x+1):
            product_d = discriminant(x)*discriminant(y)
            assert isqrt(product_d)**2 != product_d
    assert [beta(w)[2] for w in [(7,11,17), (8,4,2), (4,2,1), (2,1,2)]] == [
        F(27,4),F(9,2),F(21,4),F(15,4)]
    # A global squareclass repetition and a redundant generator.
    assert order([1,2,1,2]) == order([1,2])
    assert order([2,2,2])[0] == 2
    print('400 three-state windows, squareclass separation and integral trace pairings verified.')


def evaluations():
    # Enumerate every row subset in a small prefix. Compute the dyadic
    # determinant order directly on columns cleared by powers of three.
    for seed in (1,2,7,22,27,31,37,2**12,3*2**16-1):
        x, time = seed, 0
        points, times = [], []
        while len(points) < 9:
            if x % 2:
                points.append(F(2**time*x,3**len(points)))
                times.append(time)
            time += 1
            x = shortcut(x)
        matrix = [[int((3**8*u)**j) for j in range(6)] for u in points]
        minima = [0]
        for d in range(1, 7):
            det_orders = []
            for subset in combinations(matrix,d):
                rows = [list(row[:d]) for row in subset]
                previous = 1
                for j in range(d-1):
                    pivot = rows[j][j]
                    for r in range(j+1,d):
                        for k in range(j+1,d):
                            num = pivot*rows[r][k]-rows[r][j]*rows[j][k]
                            assert num % previous == 0
                            rows[r][k] = num//previous
                    previous = pivot
                det_orders.append(v2(rows[-1][-1]))
            minima.append(min(det_orders))
            assert minima[-1] == det_orders[0]
        recovered = [minima[j+2]-2*minima[j+1]+minima[j] for j in range(5)]
        assert recovered == times[:5]
        modulus = 1 << (times[4]+1)
        assert (seed + sum(2**t*pow(3,-i-1,modulus) for i,t in enumerate(recovered))) % modulus == 0
    print('All finite Vandermonde minima and second differences checked for nine seeds.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions for these certificates.')
    quadratic()
    mixed()
    patching()
    orbit()
    evaluations()
