"""Exact checks for pair rank, cyclotomic descent and the filtered mark."""
from fractions import Fraction as Q
from itertools import combinations, product

from check_marked import determinant, dot, hankel, inverse, valuation
from check_shift_lift import word


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def pair_rank(bits, stop, loop_index=0):
    """All factors of an ultimately periodic sample, including its one-sided head."""
    source = bits + bits[loop_index:] * (stop+2)
    p, b, s, H = [], [], [], []
    for n in range(stop+1):
        S = {source[i:i+n] for i in range(len(bits))}
        S1 = {source[i:i+n+1] for i in range(len(bits))}
        special = {x for x in S if x+(0,) in S1 and x+(1,) in S1}
        p.append(len(S))
        s.append(len(special))

        def row(x):
            return 1 + sum(t << (j+1) for j, t in enumerate(x))

        b.append(rank2(row(x) for x in special))
        H.append(rank2(row(x) + sum((x[i] & x[j]) << (l+n+1)
                       for l, (i, j) in enumerate(combinations(range(n), 2))) for x in S))
        if n:
            assert H[n]-H[n-1] >= b[n-1]
            assert p[n]-p[n-1] == s[n-1]
        for h in range(n//2, n+1):
            assert s[n] <= s[h]*(s[h]+1)*b[n]
    return p[-1], H[-1]


def binary_controls():
    cases = 0
    for w in product((0, 1), repeat=8):
        for loop in (0, 3, 7):
            pair_rank(w, 9, loop)
            cases += 1
    print("binary languages with extension and two-ended bounds", cases)


def vp(x, p):
    return valuation(x, p) if x else float("inf")


def index_map(m):
    q = 2**m
    index = {}
    value = 1
    for j in range(q):
        index[(value-1)//4] = j
        value = 5*value % (4*q)
    assert len(index) == q and value == 1
    return index


def odd_count(y, m):
    word_bits = []
    for _ in range(m):
        word_bits.append(y % 2)
        y = (y+(2*y+1)*(y % 2))//2
    return tuple(word_bits)


def power_coords(m, states, coeffs, sigma):
    """Return rational pairs in the basis zeta^j times (1,xi), j<2^(m-1)."""
    q = 2**m
    ind = index_map(m)
    v = [[Q(), Q()] for _ in range(q//2)]
    for y, a in zip(states, coeffs, strict=True):
        j = ind[y % q]*sigma % q
        u, t = [(1, 0), (0, 1), (-1, -1)][(sigma*(1+sum(odd_count(y, m)))) % 3]
        weight = a if j < q//2 else -a
        v[j % (q//2)][0] += u*weight
        v[j % (q//2)][1] += t*weight
    return v


def displacement(m, states, coeffs):
    x = power_coords(m, states, coeffs, 1)
    def moved(sig):
        z = power_coords(m, states, coeffs, sig)
        # u+v*xi=(u+v)+v*(xi-1), whose two terms have distinct value groups.
        return min(min(vp(a+b-c-d, 3), vp(b-d, 3)+Q(1, 2))
                   for (a, b), (c, d) in zip(x, z))
    return min(moved(19), moved(83))


def cyclotomic():
    for prime, trace in ((19, 2), (83, 4)):
        assert trace == prime-sum((y*y-x**3-18*x*x-48*x) % prime == 0
                                  for x in range(prime) for y in range(prime))
    for m in range(3, 14):
        q = 2**m
        ind = index_map(m)
        assert all(ind[y+q//2] == (ind[y]+q//2) % q for y in range(q//2))
        for prime in (19, 83):
            assert pow(prime, q//4, q) == 1 and pow(prime, q//8, q) != 1
        assert len({odd_count(y, m) for y in range(q)}) == q

    states = (8, 20, 26, 14, 13, 17, 11, 7)
    actual, _, _ = word(9, 30)
    assert set(states) <= set(actual[1:])
    for nums, den, gap in (((-12, 0, 1, 1, 12, 0, -1, -1), 288, Q(1, 2)),
                           ((3, -1, -3, 1, 0, 0, 0, 0), -144, 0)):
        coeffs = [Q(x, den) for x in nums]
        masks = [odd_count(y, 3) for y in states]
        assert masks == list(product((0, 1), repeat=3))
        weights = [u*3**sum(w) for u, w in zip(coeffs, masks)]
        assert dot(weights, states) == 1 and sum(weights) == 0
        for j in range(3):
            assert sum(u*w[j]*3**sum(w[j+1:]) for u, w in zip(coeffs, masks)) == 0
        assert displacement(3, states, coeffs) == min(vp(x, 3) for x in coeffs)+gap

    cases = 0
    for seed in (3, 7, 9, 27, 31, 97, 127):
        xs, _, g = word(seed, 60)
        for m in range(3, 11):
            H = hankel(g, m+1, m+1)
            if not determinant(H):
                continue
            w = [Q(1, 2**j) for j in range(m+1)]
            p = [dot(row, w) for row in inverse(H)]
            states = xs[1:m+2]
            C = [p[j]*g[j+m]/xs[j+m+1] for j in range(m+1)]
            masses = {}
            for u, y in zip(C, states):
                v = y % (2**m)
                masses[v] = masses.get(v, Q()) + u
            ord0 = min(vp(x, 3) for x in masses.values())
            err = displacement(m, states, C)
            assert ord0 <= err <= ord0 + Q(1, 2)
            if ord0 != float("inf"):
                s = m-min(vp(q, 2) for q, mass in masses.items() if mass)
                if s >= 4:
                    orig = power_coords(m, states, C, 1)
                    assert power_coords(m, states, C, pow(19, 2**(s-2), 3*2**m)) == orig
                    assert power_coords(m, states, C, pow(19, 2**(s-3), 3*2**m)) != orig
            cases += 1
    assert cases
    print("two sharp ratios, two Hecke traces and actual detector grids", cases)


def strip_mark(poly, t):
    """Exact division by 1-tZ from the leading end."""
    a = poly.copy()
    out = []
    while len(a) > 1:
        top = a.pop()
        assert top % t == 0
        out.append(-top//t)
        a[-1] -= out[-1]
    assert a == [0]
    return out[::-1]


def filtration():
    count = 0
    for den in range(1, 10):
        for num in range(1, den+1):
            base = [(i*i-13)*3**(num*i//den) for i in range(11)]
            for t in (1, 2):
                extended = [0]+base
                # Multiplying by an extra 3 suffices for a one-step shift.
                poly = [3*(x-t*y) for x, y in zip(base+[0], extended)]
                assert all(x % 3**(num*i//den) == 0 for i, x in enumerate(poly))
                result = strip_mark(poly, t)
                assert result == [3*x for x in base]
                count += 1
    # For actual finite sections test the two different mark defects
    # of *the same* primitive recurrence and the nested leading ranks.
    normal_pairs = 0
    for n in (3, 5, 7, 9, 19, 27, 31, 55):
        xs, f, g = word(n, 60)
        e = f[1:]
        T = [a/y for a, y in zip(g, xs[1:])]
        assert all(T[i+1]-T[i] == 2*e[i] for i in range(len(e)))
        old = None
        for a in range(1, 16):
            H = hankel(e, a, a)
            if not determinant(H):
                continue
            P = [dot(row, [-x for x in e[a:2*a]]) for row in inverse(H)]+[Q(1)]
            if old is not None:
                from check_marked import rank
                b, D = old
                for j in range(a):
                    assert dot(D, T[j:j+b+1]) == dot(D, T[:b+1])
                    assert 2**j*dot(D, g[j:j+b+1]) == dot(D, g[:b+1])
                for size in range(b, a+1):
                    assert rank(hankel(e, size, size)) == max(b, 2*size-a)
                normal_pairs += 1
            old = a, P
    print("filtered divisions and consecutive normal pairs", count, normal_pairs)



def trace_word(r, modulus, size):
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x >> r:
                x ^= modulus
        return z

    def trace(x):
        t = 0
        for _ in range(r):
            t ^= x
            x = mul(x, x)
        assert t in (0, 1)
        return t

    x, powers = 1, []
    for _ in range(2**r-1):
        powers.append(x)
        x = mul(2, x)
    assert x == 1 and len(set(powers)) == len(powers)
    values = [trace(y) for y in powers]
    return [values[j % len(values)] for j in range(size)]


def check_span_mod2power(mat, rhs, b):
    """Simultaneous column membership by local diagonalization over Z/(2^b)."""
    n, k = len(mat), len(mat[0])
    a = [x+y for x, y in zip(mat, rhs)]
    mod = 1 << b
    for h in range(min(n, k)):
        choices = [(a[i][j] & -a[i][j], i, j)
                   for i in range(h, n) for j in range(h, k) if a[i][j]]
        if not choices:
            assert not any(any(row[k:]) for row in a[h:])
            return
        div, i, j = min(choices)
        a[h], a[i] = a[i], a[h]
        for row in a:
            row[h], row[j] = row[j], row[h]
        scale = pow(a[h][h]//div, -1, mod)
        a[h] = [x*scale % mod for x in a[h]]
        assert all(v % div == 0 for v in a[h][k:])
        for i in range(h+1, n):
            if a[i][h]:
                c = a[i][h]//div
                a[i] = [(x-c*y) % mod for x, y in zip(a[i], a[h])]
        # Clear entries to the right in the pivot row by column operations.
        # These change no later rows because their pivot column is now zero.
        a[h][h+1:k] = [0]*(k-h-1)
    assert not any(any(row[k:]) for row in a[k:])


def dyadic_products():
    count = 0
    for r, field in ((3, 11), (4, 19), (5, 37), (6, 67)):
        for b in range(1, r):
            subsets = [S for j in range(b+1) for S in combinations(range(r), j)]
            N = len(subsets)
            s = N+2
            bits = trace_word(r, field, 2*s+1)
            mod = 2**b
            coeffs = []
            u = pow(3, -1, mod)
            for bit in bits:
                if bit:
                    u = u*pow(3, -1, mod) % mod
                coeffs.append(-bit*u % mod)
            mat = [[1]+coeffs[h:h+N] for h in range(s)]
            targets = [[int(all(bits[h+i] for i in S)) for S in subsets]
                       for h in range(s)]
            assert rank2(sum(v << i for i, v in enumerate(row)) for row in targets) == N
            check_span_mod2power(mat, [[v*2**(b-1) for v in row] for row in targets], b)
            count += N
    print("dyadic mixed products in the shift span", count)


def secant_controls():
    matches = pairs = 0
    for seed in (3, 7, 9, 19, 27, 31, 55, 97, 127, 703):
        xs, _, g = word(seed, 90)
        Y = xs[1:]
        V = [Q(Y[i], 2**(i+1)*g[i]) for i in range(len(Y))]
        eta = Y[-1] / V[-1]
        tail = Q(0)
        for h in reversed(range(len(Y))):
            assert eta*V[h]-Y[h] == V[h]*tail
            if h:
                tail += Q(Y[h-1] % 2, 2) / V[h]
        # Choose the longest actual exact match at each mismatch position.
        by_break = {}
        for j in range(1, min(60, len(Y))):
            for i in range(j):
                if Y[j] == Y[i]:
                    continue
                m = valuation(Y[j]-Y[i])
                if not m or j+m >= len(Y):
                    continue
                assert all(Y[i+a] % 2 == Y[j+a] % 2 for a in range(m))
                assert Y[i+m] % 2 != Y[j+m] % 2
                k = (Y[j]-Y[i]) // (2**m)
                odd = sum(x % 2 for x in Y[j:j+m])
                assert Y[j+m]-Y[i+m] == 3**odd*k
                U, x = V[i]/V[j], (Y[j]-Y[i])/V[j]
                assert valuation(x) == j+m+1 and valuation(U) == j-i
                assert V[i+m]/V[j+m] == U
                assert x == (Y[j+m]-Y[i+m])/V[j+m]
                residual = (Y[j+m]-eta*V[j+m])-(Y[i+m]-eta*V[i+m])
                assert x-eta*(1-U) == residual/V[j+m]
                if j+m not in by_break or by_break[j+m][0] < m:
                    by_break[j+m] = (m, U, x)
                matches += 1
        for d, e in combinations(sorted(by_break), 2):
            _, U, x = by_break[d]
            _, V0, y = by_break[e]
            R = x*(1-V0)-y*(1-U)
            assert R == (x-eta*(1-U))*(1-V0)-(y-eta*(1-V0))*(1-U)
            assert valuation(R/x) == 0 and valuation(y/x) == e-d
            pairs += 1
    assert matches and pairs
    print("exact secant transports and distinct-break comparisons", matches, pairs)


def seed_controls():
    # Exact floor(3*l/(2*log2(3))) via powers. These are realizability
    # checks, not numerical checks of an ineffective asymptotic threshold.
    def block(length):
        c = 0
        result = []
        for i in range(1, length+1):
            bit = int(9**(c+1) <= 8**i)
            c += bit
            assert 9**c <= 8**i < 9**(c+1)
            result.append(bit)
        return result
    for H in (20, 40, 80, 200, 400):
        A, B, C, D = [block(j*H//20) for j in (4, 4, 3, 1)]
        D[0] = 1-B[0]
        bits = A+B+C+A+D+B+[1-C[0]]
        assert len(bits) == H+1
        x = 0
        mod = 2
        for bit in reversed(bits):
            x = (2*x-bit)*pow(3**bit, -1, mod) % mod
            mod *= 2
        states, _, _ = word(x or mod//2, H+1)
        assert [s % 2 for s in states[:-1]] == bits
        for i, j in ((0, 11*H//20), (H//5, 4*H//5)):
            assert valuation(states[j]-states[i]) == H//5
    print("realized two-break controls at five horizons")


if __name__ == "__main__":
    binary_controls()
    cyclotomic()
    filtration()
    dyadic_products()
    secant_controls()
    seed_controls()
