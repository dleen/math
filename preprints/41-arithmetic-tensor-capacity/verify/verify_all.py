#!/usr/bin/env python3
"""Exact finite checks for Preprint 41. Run without -O, Python >= 3.10."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product, accumulate
from math import comb, gcd, prod

if not __debug__:
    raise SystemExit("Run without -O")


class Tree:
    """W = (U x U) semidirect C2. Low bit is the root permutation."""
    def __init__(self, u=None):
        self.u = u
        if u is None:
            self.k, self.n, self.gens, self.switch = 0, 1, [], []
            self.table = [[0]]
        else:
            n = u.n
            self.k, self.n = u.k+1, 2*n*n
            self.gens = [1] + [2*n*x for x in u.gens]
            self.switch = [1] + [2*n*x for x in u.switch]
            if self.k < 4:
                self.table = [[self.mul(x, y) for y in range(self.n)]
                              for x in range(self.n)]
        self.classes = []
        self.cid = [-1]*self.n
        for x in range(self.n):
            if self.cid[x] != -1:
                continue
            orbit = [x]
            i = len(self.classes)
            self.cid[x] = i
            for a in orbit:
                for h in self.gens:  # involutions generating both branches by conjugation
                    b = self.mul(self.mul(h, a), h)
                    if self.cid[b] == -1:
                        orbit.append(b)
                        self.cid[b] = i
                    assert self.cid[b] == i
            self.classes.append(orbit)
        self.inv = [self.inverse(x) for x in range(self.n)]
        assert not self.k or all(self.mul(i, x) == 0 for i, x in enumerate(self.inv))
        self.ab = self.subgroups() if self.k < 4 else None

    def mul(self, x, y):
        n, t = self.u.n, self.u.table
        a, b = divmod(x >> 1, n)
        c, d = divmod(y >> 1, n)
        if x & 1:
            c, d = d, c
        return 2*(n*t[a][c]+t[b][d])+((x ^ y) & 1)

    def inverse(self, x):
        if not x:
            return 0
        n, t = self.u.n, self.u.inv
        a, b = divmod(x >> 1, n)
        if x & 1:
            a, b = b, a
        return 2*(n*t[a]+t[b])+(x & 1)

    def subgroups(self):
        """Close under adjoining one commuting element, deduplicating sets."""
        if not self.k:
            return [(0,)]
        t = self.table
        found = {(0,)}
        todo = list(found)
        for h in todo:
            for x in range(1, self.n):
                if x in h or any(t[x][a] != t[a][x] for a in h):
                    continue
                ext = list(h)
                y = x
                while y not in h:
                    ext.extend(t[y][a] for a in h)
                    y = t[x][y]
                new = tuple(sorted(ext))
                if new not in found:
                    found.add(new)
                    todo.append(new)
        return todo


def coordinates(table, orders=None):
    """All ordered direct product bases of the requested type, identity at 0.
    With no prescribed type, try largest cyclic factors first.
    """
    size = len(table)
    def extend(span, types):
        if len(span) == size:
            if orders is None or types == orders:
                yield types, span
            return
        choices = (orders[len(types)],) if orders else (16, 8, 4, 2)
        for m in choices:
            if m*len(span) > size:
                continue
            for x in range(1, size):
                if x in span:
                    continue
                powers = [0]
                for _ in range(m-1):
                    y = table[x][powers[-1]]
                    if y in span:
                        break
                    powers.append(y)
                if len(powers) == m and table[x][powers[-1]] == 0:
                    yield from extend(tuple(table[y][a] for y in powers for a in span),
                                      types+(m,))
    yield from extend((0,), ())


@lru_cache(None)
def automorphisms(orders):
    # Least significant cyclic factor varies first.
    def plus(x, y):
        z, base = 0, 1
        for m in orders:
            z += base*((x+y) % m)
            base *= m
            x, y = x//m, y//m
        return z
    indices = range(prod(orders))
    table = [[plus(x, y) for y in indices] for x in indices]
    maps = [a for _, a in coordinates(table, orders)]
    assert len(set(maps)) == len(maps)
    return maps


def sections(u):
    """All abelian sections A/D of U with cosets in standard coordinates."""
    by_type = defaultdict(list)
    t = u.table
    for a in u.ab:
        elems = set(a)
        elementary = all(t[x][x] == 0 for x in a)
        for d in u.ab:
            if not elems.issuperset(d):
                continue
            cosets, ids = [], {}
            for x in a:
                if x not in ids:
                    c = tuple(t[x][y] for y in d)
                    ids.update(dict.fromkeys(c, len(cosets)))
                    cosets.append(c)
            table = [[ids[t[x[0]][y[0]]] for y in cosets] for x in cosets]
            kind, basis = next(coordinates(table))
            by_type[kind].append((tuple(cosets[i] for i in basis), elementary))
    return by_type


def wreath_masks(w):
    """Yield (all intersected classes as a bit set, elementary flag), once per
    abelian subgroup. No conjugacy reduction on subgroups.
    """
    u = w.u
    n, t = u.n, u.table
    bits = [1 << c for c in w.cid]

    @lru_cache(None)
    def rectangle(c, d):
        mask = 0
        for x in c:
            for y in d:
                mask |= bits[2*(n*x+y)]
        return mask

    # Goursat: two projections, two kernels, one isomorphism of quotients.
    for kind, pairs in sections(u).items():
        maps = automorphisms(kind)
        for c, e in pairs:
            for d, f in pairs:
                if len(maps) == 1:
                    mask = 0
                    for x, y in zip(c, d):
                        mask |= rectangle(x, y)
                    yield mask, e and f
                else:
                    grid = [[rectangle(x, y) for y in d] for x in c]
                    for iso in maps:
                        mask = 0
                        for row, j in zip(grid, iso):
                            mask |= row[j]
                        yield mask, e and f

    # A root-moving coset has representative z=(a,a^-1 c) swap, c in B.
    # Its commuting base kernel is {(h,a^-1 h a) : h in B}.
    for b in u.ab:
        elementary = all(t[x][x] == 0 for x in b)
        for a in range(n):
            if any(t[h][a] < a for h in b):  # least a in B a
                continue
            inv = u.inv[a]
            kernel = [(h, t[inv][t[h][a]]) for h in b]
            mask = 0
            for x, y in kernel:
                mask |= bits[2*(n*x+y)]
            for c in b:
                z = 2*(n*a+t[inv][c])+1
                full = mask
                for x, y in kernel:
                    full |= bits[w.mul(2*(n*x+y), z)]
                yield full, elementary and c == 0


def check_groups():
    w = Tree()
    for k in range(1, 5):
        w = Tree(w)
        assert w.n == 2**(2**k-1)
        assert len(w.classes) == len(w.u.classes)*(len(w.u.classes)+3)//2
        sizes = [len(w.classes[w.cid[x]]) for x in w.switch]
        assert sizes == [2**(l-1)*2**(2**(k-l)-1) for l in range(1, k+1)]
        # Test the singleton diagonal intersection by counting conjugators
        # for EVERY class, including classes ineligible for order-two inertia.
        eligible = 0
        for i, orbit in enumerate(w.classes):
            counts = Counter(w.mul(w.mul(w.inv[g], orbit[0]), g) for g in range(w.n))
            assert set(counts) == set(orbit)
            assert set(counts.values()) == {w.n//len(orbit)}
            if i and w.mul(orbit[0], orbit[0]) == 0:
                eligible |= 1 << i
        if k < 4:
            def direct(h):
                mask = 0
                for x in h:
                    mask |= 1 << w.cid[x]
                return mask, all(w.table[x][x] == 0 for x in h)
            assert Counter(map(direct, w.ab)) == Counter(wreath_masks(w))
        marks = [1 << w.cid[x] for x in w.switch]
        weights = [F(2**l, size) for l, size in enumerate(sizes)]
        discount = {sum(m for m, b in zip(marks, bs) if b):
                    sum((v for v, b in zip(weights, bs) if b), F())
                    for bs in product((0, 1), repeat=k)}
        observed = Counter()
        # Retain the whole order-two class profile for arbitrary inertia weights.
        profiles = [set(), set()]
        switch_mask = sum(marks)
        seen = count = elementary = 0
        for mask, flag in wreath_masks(w):
            assert mask & 1 and (not flag or mask & ~(eligible | 1) == 0)
            seen |= mask
            count += 1
            elementary += flag
            profiles[flag].add(mask & eligible)
            hits = mask & switch_mask
            assert hits == marks[0] or not hits & marks[0]
            observed[hits, flag] += 1
        assert seen == (1 << len(w.classes))-1
        assert elementary == elementary_count(k)
        assert profiles[0] <= profiles[1]  # replace A by A[2] for EVERY such profile
        assert sum(1 << i for i in range(len(w.classes))
                   if any(m >> i & 1 for m in profiles[1])) == eligible
        assert count == sum(len(v)**2*len(automorphisms(typ))
                            for typ, v in sections(w.u).items()) + w.u.n*len(w.u.ab)
        best = max(discount[h] for h, _ in observed)
        assert best == max(discount[h] for h, flag in observed if flag)
        assert best == (sum(F(1, 2**(2**j-1)) for j in range(k-1)) if k > 1 else 1)
        print(f"W{k}: classes={len(w.classes)}, abelian={count}, elementary={elementary}, "
              f"|C|={sizes}, discount={best}, cost={2**k-1-best}", flush=True)


@lru_cache(None)
def hom(k, r):
    # Hom(F_2^r,W_k): fix the root character. If nonzero, choose an
    # involutive lift of one vector and a map of its kernel to the centralizer.
    if k == 0 or r == 0:
        return 1
    return hom(k-1, r)**2 + (2**r-1)*2**(2**(k-1)-1)*hom(k-1, r-1)


def elementary_count(k):
    counts = []
    for r in range(2**(k-1)+1):  # faithful action on 2^k points gives rank <= 2^(k-1)
        surj = [prod(2**r-2**i for i in range(j)) for j in range(r+1)]
        n = hom(k, r) - sum(a*b for a, b in zip(counts, surj))
        assert n >= 0 and n % surj[-1] == 0
        counts.append(n//surj[-1])
    return sum(counts)


def val(a, p):
    if not a:
        return float("inf")
    if isinstance(a, F):
        return val(a.numerator, p) - val(a.denominator, p)
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v


def det(rows):
    a = [list(row) for row in rows]
    sign = previous = 1
    for i in range(len(a)-1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for row in a[i+1:]:
            for j in range(i+1, len(a)):
                row[j] = (row[j]*a[i][i]-row[i]*a[i][j])//previous
        previous = a[i][i]
    return sign*a[-1][-1]


def covolume(rows, p):
    # Independent local elimination on the scaled lattice, with rational data.
    a = [list(map(F, row)) for row in rows]
    total = 0
    while a[0]:
        v, i = min((val(row[0], p), i) for i, row in enumerate(a))
        assert v != float("inf")
        total += v
        pivot = a.pop(i)
        a = [[x-y*(row[0]/pivot[0]) for x, y in zip(row[1:], pivot[1:])]
             for row in a]
        if not a:
            break
    return total


def check_jets():
    for p, n, nodes, blocks in [
        (3, 6, [0, 1, 2, 3, 4, 7, 9, 18], [(0, 2), (9, 1)]),
        (2, 6, list(range(8)), [(0, 2), (8, 2), (4, 1)]),
        (3, 5, list(range(6)), [(0, 2), (27, 2), (1, 1)]),
        (2, 4, [0, 2, 4, 6, 8], [(1, 1), (3, 1)]),
        (5, 3, [1, 2, 3], [(1, 1), (2, 1), (3, 1)]),
        (2, 1, [0], [])]:
        ev = [tuple(x**i for i in range(n)) for x in nodes]
        jets = [tuple(comb(i, j)*x**(i-j) if i >= j else 0 for i in range(n))
                for x, m in blocks for j in range(m)]
        s = len(jets)
        mixed = [min(val(det(e+h), p) for e in combinations(ev, n-r)
                     for h in combinations(jets, r)) for r in range(s+1)]
        delta = mixed[0]
        spectrum = [a-b for a, b in zip(mixed, mixed[1:])]
        assert spectrum == sorted(spectrum, reverse=True)
        if nodes[-1] == 18:
            assert delta == 4 and spectrum == [1, 0, -2]
        lo, hi = min(spectrum+[0])-2, max(spectrum+[0])+2
        beta = {}
        for t in range(lo, hi+1):
            scale = F(p)**t
            rows = ev + [tuple(scale*x for x in row) for row in jets]
            # The integral model multiplies each leg by p^h. Undo its shift.
            h = max(0, -t)
            index = covolume([[p**h*x for x in row] for row in rows], p)
            beta[t] = F(3*index, n)-3*h
            assert beta[t] == F(3, n)*(delta-sum(max(b-t, 0) for b in spectrum))
        slopes = {t: F(n, 3)*(beta[t+1]-beta[t]) for t in range(lo, hi)}
        assert all(v == sum(b > t for b in spectrum) for t, v in slopes.items())
        recovered = []
        for t in reversed(range(lo+1, hi)):
            mult = slopes[t-1]-slopes[t]
            assert mult.denominator == 1 and mult >= 0
            recovered += [t]*int(mult)
        assert recovered == spectrum
        print(f"jets p={p}, N={n}, Delta={delta}, spectrum={recovered}")


# Integer polynomial lifts modulo X^4. Divide ghost differences BEFORE reduction.
def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mul(a, b):
    return tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(4))


def power(a, m):
    b = (1, 0, 0, 0)
    for _ in range(m):
        b = mul(b, a)
    return b


def scale(a, m):
    return tuple(x*m for x in a)


def divide(a, m):
    assert all(x % m == 0 for x in a)
    return tuple(x//m for x in a)


def check_witt():
    for p in (2, 3):
        ring = set(product(range(p), repeat=4))
        def red(a):
            return tuple(x % p for x in a)
        def span(vectors):
            out = {(0,)*4}
            for v in vectors:
                if v not in out:
                    out = {red(add(a, scale(v, i))) for i in range(p) for a in out}
            return out
        carries = set()
        for a, b in product(ring, repeat=2):
            # w_0=0 for [a]+[b]-[a+b] using the sum of the lifts.
            ghost = add(add(power(a, p), power(b, p)), scale(power(add(a, b), p), -1))
            carries.add(red(divide(ghost, p)))
        first = span(carries)
        assert first == ring
        second = set()
        for a, b in product(first, repeat=2):
            # Multiply (0,a,z),(0,b,t) by ghost polynomials. Higher terms
            # involving z,t have a spare p in w_2/p^2, so zero lifts suffice.
            w1 = mul(scale(a, p), scale(b, p))
            w2 = mul(scale(power(a, p), p), scale(power(b, p), p))
            x1 = divide(w1, p)
            x2 = divide(add(w2, scale(power(x1, p), -p)), p*p)
            assert red(x1) == (0,)*4
            second.add(red(x2))
        image = span(second)
        assert image == {red(power(a, p)) for a in ring} < ring
        print(f"Witt p={p}, mod X^4: j=1 size {len(first)}, j=2 size {len(image)}")


def contact(poly, d, p):
    # Keys are (T exponent, tuple of transverse exponents).
    restriction = defaultdict(int)
    for (i, beta), c in poly.items():
        restriction[beta] += c*(-d)**i
    e = val(d, p)
    theory = min((sum(b)+val(c, p)//e for b, c in restriction.items() if c),
                 default=None)
    # Long division at the mark, independently for each transverse monomial.
    if theory is None:
        # In this case the polynomial quotient has degree below deg_T A.
        limit = max((i+sum(b) for i, b in poly), default=0)+1
    else:
        limit = theory+1
    failures = []
    for b in restriction:
        last = F(0)
        for i in range(limit+1-sum(b)):
            last = (poly.get((i, b), 0)-last)/d
            if val(last, p) < 0:
                failures.append(i+sum(b))
                break
        if theory is None:
            assert last == 0
    assert min(failures, default=None) == theory
    return theory


def check_contact():
    count = 0
    for p, d in [(2, 4), (3, -3), (5, 25)]:
        for a, b, c, h in product((0, 1, d, -d, d*d), repeat=4):
            poly = {(0, (0, 0)): a, (1, (0, 0)): b, (2, (0, 0)): c,
                    (0, (1, 2)): h, (1, (2, 1)): h, (3, (2, 0)): c}
            contact(poly, d, p)
            count += 1
    # U=X/Y, Y=1+Z, U=176+T. Restriction g(Y-1)^3 with g=175^2.
    g, d, width = 175**2, 175, 3
    assert gcd(*(g*comb(3, j) for j in range(4))) == g
    bill = 1
    for p in (5, 7):
        q = contact({(0, (3,)): g, (1, (0,)): 1, (0, (0,)): d}, d, p)
        e = val(d, p)
        assert q == width + val(g, p)//e == 5
        bill *= p**(e*max(0, q-width))
    assert bill == g
    print(f"contact: {count} three-variable cases, toric divisor={bill}=content")


def factors(n):
    i = 2
    while i*i <= n:
        if n % i == 0:
            yield i
            while n % i == 0:
                n //= i
        i += 1
    if n > 1:
        yield n


def cycle_series(gaps, limit, multiplier=1):
    """Total-degree coefficients by convolution at (2,3), no pole substitution."""
    r, H = len(gaps), sum(gaps)
    K = list(accumulate(gaps, initial=0))[:-1]
    def shift(m, i, x):
        return comb(m, i)*x**(m-i) if i <= m else 0
    D = 2**H-3**r
    series = {}
    for degree in range(limit+1):
        for i in range(degree+1):
            j = degree-i
            y = multiplier*sum(shift(t, i, 2)*shift(r-1-l, j, 3)
                               for l, t in enumerate(K))
            y -= sum(shift(H, h, 2)*series[i-h, j] for h in range(1, min(H, i)+1))
            y += sum(shift(r, h, 3)*series[i, j-h] for h in range(1, min(r, j)+1))
            series[i, j] = F(y, D)
            yield i, j, series[i, j]


def cycle_bound(gaps, p):
    r, H = len(gaps), sum(gaps)
    g = gcd(H, r)
    a, b = r//g, H//g
    e = val(2**b-3**a, p)
    assert e > 0 and p > 3
    K = list(accumulate(gaps, initial=0))[:-1]
    disp = [a*x-b*i for i, x in enumerate(K)]
    W = max(disp)-min(disp)
    bound = W+val(g, p)//e
    assert g % gcd(*Counter(disp).values()) == 0
    q = next((i+j for i, j, c in cycle_series(gaps, bound) if c.denominator % p == 0), None)
    assert q is not None and q <= bound
    return q, bound


def check_cycles():
    tested = 0
    for H in range(1, 11):
        for r in range(1, H+1):
            g = gcd(H, r)
            for p in factors(abs(2**(H//g)-3**(r//g))):
                if p <= 3:
                    continue
                for cuts in combinations(range(1, H), r-1):
                    gaps = [y-x for x, y in zip((0,)+cuts, cuts+(H,))]
                    cycle_bound(gaps, p)
                    tested += 1
    special = [cycle_bound(word, 5) for word in [(3,)*5, (2, 4, 3, 3, 3), (1, 1, 2, 4, 7)]]
    assert special == [(0, 1), (0, 2), (1, 6)]
    gaps = (1, 1, 3, 2, 4)
    x = 79
    for h, y in zip(gaps, [299, 629, 281, 301, 79]):
        assert 3*x+361 == (2**h)*y and y % 2
        x = y
    series = {(i, j): c for i, j, c in cycle_series(gaps, 1, 361)}
    assert (series[0, 0], series[1, 0], series[0, 1]) == (79, F(-123749, 361), F(110693, 1805))
    assert cycle_bound(gaps, 5) == (1, 12)
    print(f"cycles: {tested} word-prime pairs (H<=10), 5|g (q,bound)={special}")
    print(f"3x+361: value=79, dX={series[1,0]}, dY={series[0,1]}, q_5=1")


if __name__ == "__main__":
    check_groups()
    check_jets()
    check_witt()
    check_contact()
    check_cycles()
    print("All finite checks passed.")

