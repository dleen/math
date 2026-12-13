#!/usr/bin/env python3
"""Finite certificates for Preprint 42. Python >=3.10, no data or dependencies."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O: the certificate checks use assertions.")


# A symbol row is (multiplicity, coordinates x+y*a, factorization of z,
# factorization of 1-z). Exponents use a, 2, 1+a, -1, in that order.
A = (1, 0, 0, 0)
ONE = (F(1), F(0))
DATA = {
    3: [(1, (0, 1), A, (-1, 0, 0, 0))],
    7: [(4, (0, 1), A, (-1, 1, 0, 0)),
        (2, (1, 1), (-2, 2, 0, 1), (1, 0, 0, 1))],
    15: [(3, (0, 1), A, (-1, 2, 0, 0)),
         (4, (0, F(1, 2)), (1, -1, 0, 0), (1, -2, 1, 1)),
         (2, (1, F(1, 4)), (2, -3, 1, 1), (1, -2, 0, 1)),
         (2, (1, 1), (0, 0, 1, 0), (1, 0, 0, 1))],
}
# Belabas-Gangl, p. 24. Only applied over the three quadratic sources.
TAME_ORDER = {3: 1, 7: 2, 15: 2}


def boundary(d):
    k = (d + 1) // 4

    def multiply(z, w):
        x, y = z
        u, v = w
        return x*u - k*y*v, x*v + y*u + y*v

    def expand(exponents):
        z = ONE
        for (x, y), e in zip(((0, 1), (2, 0), (1, 1), (-1, 0)), exponents):
            if e < 0:
                norm = x*x + x*y + k*y*y
                x, y = F(x+y, norm), F(-y, norm)
            for _ in range(abs(e)):
                z = multiply(z, (x, y))
        return z

    wedge = dict.fromkeys(combinations(range(4), 2), 0)
    for n, (x, y), u, v in DATA[d]:
        assert expand(u) == (x, y) and expand(v) == (1-x, -y)
        assert n > 0 and y > 0  # strict positivity of each Bloch-Wigner term
        for i, j in wedge:
            wedge[i, j] += n*(u[i]*v[j] - u[j]*v[i])
    assert all(w == 0 if j < 3 else w % 2 == 0 for (i, j), w in wedge.items())


def prime(q):
    return q >= 2 and all(q % a for a in range(2, isqrt(q)+1))


def rank(rows, m):
    a = [list(r) for r in rows]
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j] % m), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        inv = pow(a[k][j], -1, m)
        for i in range(k+1, len(a)):
            c = a[i][j]*inv
            a[i] = [(x-c*y) % m for x, y in zip(a[i], a[k])]
        k += 1
    return k


# Rational intervals for log. Range reduction keeps the series ratio <= 1/9.
def small_log(x):
    t = (x-1)/(x+1)
    assert isinstance(t, F) and 0 <= t <= F(1, 3)
    n = 22
    lo = 2*sum(t**i/i for i in range(1, 2*n, 2))
    return lo, lo + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


@lru_cache(None)
def log_bounds(n):
    k = n.bit_length()-1
    return tuple(k*a+b for a, b in zip(small_log(F(2)), small_log(F(n, 2**k))))


def floors(ds, m):
    # Compositum discriminant from its three quadratic subfields for degree 4.
    degree = 2**len(ds)
    disc = prod(ds)**(degree//2)
    assert prime(m) and m >= 5 and disc % m
    residue_degree = 1 if all(pow(-d, (m-1)//2, m) == 1 for d in ds) else 2
    omega = degree//residue_degree
    delta = disc**(m-1)*m**(degree*(m-2))
    answer = []
    for e in (3, 2*(m-1), 3*(m-1)):  # rad(m)^3, m^2, m^3
        norm = m**(degree*e)
        endpoints = [((271*t+138*omega+413)/100)**2
                     for t in log_bounds(delta*norm)]
        a, b = (t.numerator//t.denominator for t in endpoints)
        assert a == b and endpoints[1]-endpoints[0] < F(1, 10**9)
        answer.append(a)
    assert answer[0] < answer[1] < answer[2]
    return answer


def reduce_rational(x, q):
    return (x.numerator*pow(x.denominator, -1, q)) % q


def evaluate(d, a, q, m, g):
    """Return power-residue exponents for y=(1-c)X and (1-c)X^inv."""
    h = (q-1)//m
    assert g != 1 and pow(g, m, q) == 1 and gcd(h, m) == 1
    roots = [pow(g, j, q) for j in range(m)]

    def cyclic(x):
        return prod(pow(1-roots[j]*x, j, q) for j in range(1, m)) % q

    den = cyclic(1)
    assert pow(den, h, q) == 1
    values = [1, 1]
    for b, sign in ((a, 1), (1-a, -1)):
        assert (b*b-b+(d+1)//4) % q == 0
        for n, (x, y), _, _ in DATA[d]:
            z = reduce_rational(x+y*b, q)
            if z in (0, 1) or pow(z, h, q) != 1 or pow(1-z, h, q) != 1:
                return None
            for i, arg in enumerate((z, pow(z, -1, q))):
                root = pow(arg, pow(m, -1, h), q)
                assert pow(root, m, q) == arg
                # Each root gives the same residue class at our primes.
                reps = [cyclic(root*t % q)*pow(den, -1, q) % q for t in roots]
                assert len({pow(v, h, q) for v in reps}) == 1 and all(reps)
                values[i] = values[i]*pow(reps[0], sign*n, q) % q
    logs = tuple(roots.index(pow(v, h, q)) for v in values)
    assert sum(logs) % m == 0  # [z^{-1}] = -[z] in the CGZ convention
    return logs


def sample(ds, m):
    assert all(gcd(m, 6*d*TAME_ORDER[d]) == 1 for d in ds)
    bounds = floors(ds, m)
    for q in range(2*m+1, bounds[0]+1, 2*m):
        h = (q-1)//m
        if h % m == 0 or not prime(q) or any(pow(-d, (q-1)//2, q) != 1 for d in ds):
            continue
        if ds != (3,) and pow(2, h, q) != 1:
            continue
        g = next(t for i in range(2, q) if (t := pow(i, h, q)) != 1)
        # The same rational prime can give distinct degree-one prime ideals.
        alphas = [next(j for j in range(q) if (j*j-j+(d+1)//4) % q == 0)
                  for d in ds]
        pairs = [evaluate(d, a, q, m, g) for d, a in zip(ds, alphas)]
        if any(t is None or not t[0] for t in pairs):
            continue
        rows, control = [], []
        for point in product(*[(a, 1-a) for a in alphas]):
            vals = [evaluate(d, a, q, m, g) for d, a in zip(ds, point)]
            for d, a, v in zip(ds, point, vals):
                alt = evaluate(d, a, q, m, g*g % q)
                assert all((4*x-y) % m == 0 for x, y in zip(alt, v))
            rows.append([t[0] for t in vals])
            s = sum(t[0] for t in vals) % m
            t = sum(t[1] for t in vals) % m
            control.append([s, (2*s-t) % m])  # X, 2X-X^inv = 3X
        r, c = rank(rows, m), rank(control, m)
        assert r == len(ds) and c == 1 and all((b-3*a) % m == 0 for a, b in control)
        print(f"D={'+'.join(map(str,ds))} m={m} B={bounds} q={q} g={g} "
              f"a={alphas} M={rows} rank={r} dependent={c}")
        return
    raise AssertionError("no witness in the certified window")


def local(p, k):
    """pi^k = zeta_p-1. Arithmetic modulo p^4 via Phi_p(1+X^k)."""
    e = (p-1)*k
    C = p*k
    modulus = p**4
    # Eisenstein polynomial, excluding its leading coefficient
    lower = [(k*(i-1), comb(p, i)) for i in range(1, p)]
    assert lower[0] == (0, p) and all(x % p == 0 for _, x in lower)
    one = [1]+[0]*(e-1)
    pi = [0, 1]+[0]*(e-2)

    def add(x, y, c=1):
        return [(a+c*b) % modulus for a, b in zip(x, y)]

    def mul(x, y):
        z = [0]*(2*e-1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    z[i+j] += a*b
        for i in range(2*e-2, e-1, -1):
            if z[i]:
                for j, b in lower:
                    z[i-e+j] -= b*z[i]
        return [a % modulus for a in z[:e]]

    def power(x, n):
        r = one
        while n:
            if n % 2:
                r = mul(r, x)
            n //= 2
            if n:
                x = mul(x, x)
        return r

    def valuation(x):
        return min([4*e]+[i+e*j for i, a in enumerate(x) if a
                          for j in range(4) if a % (p**(j+1))])

    assert power(add(one, power(pi, k)), p) == one
    assert valuation(power(pi, C)) == C
    # Representatives of U_1/U_{k+1}. Deeper corrections are invisible mod pi^{C+1}.
    levels = set()
    for digits in product(range(p), repeat=k):
        x = [1, *digits]+[0]*(e-k-1)
        v = valuation(add(power(x, p), one, -1))
        j = valuation(add(x, one, -1))
        assert v == p*j if j < k else v > C
        if v <= C:
            levels.add(v)
    assert levels == set(range(p, C, p))  # in particular C is missing
    assert 2*e >= C+1
    count = 0
    for depth in sorted({C+1, 2*e, 3*e}):
        for a in range(1, p):
            target = add(one, mul(power(pi, depth), add(pi, one, a)))
            assert valuation(add(target, one, -1)) == depth
            root = one
            for j in range(depth-e, 3*e):
                for b in range(p):
                    trial = add(root, power(pi, j), b)
                    if valuation(add(power(trial, p), target, -1)) >= j+e+1:
                        root = trial
                        break
                else:
                    raise AssertionError("Hensel step failed")
            assert power(root, p) == target
            count += 1
    return count, p**k


def actual_conductor(p):
    """X_3 at a split prime p, in O/(p) = F_p[T]/T^(p-1), T=zeta_p-1."""
    assert prime(p) and p % 6 == 1
    a = next(x for x in range(p) if (x*x-x+1) % p == 0)
    # The Teichmuller sixth root is its own p-th root. The two D(1)'s cancel.
    def numerator(x):
        coeff = [1]+[0]*(p-2)
        for j in range(1, p):
            factor = [(int(i == 0)-x*comb(j, i)) % p for i in range(p-1)]
            for _ in range(j):
                coeff = [sum(coeff[i]*factor[n-i] for i in range(n+1)) % p
                         for n in range(p-1)]
        assert coeff[0]
        return [c*pow(coeff[0], -1, p) % p for c in coeff]

    u, v = numerator(a), numerator(1-a)
    # All p-th powers of units are constant in this ring.
    d = next(i for i in range(p-1) if u[i] != v[i])
    assert d == p-2
    return p-d+1


if __name__ == "__main__":
    for d in DATA:
        boundary(d)
    print("Bloch boundaries D=3,7,15: exact zero; all shapes in upper half-plane")
    for ds, primes in [((3,), (5, 7)), ((7,), (5, 13)), ((15,), (7, 11)),
                       ((3, 7), (5, 11))]:
        for m in primes:
            sample(ds, m)
    trials = [local(p, k) for p in (3, 5, 7) for k in (1, 2, 3)]
    print(f"Local: {len(trials)} fields, {sum(t[1] for t in trials)} critical tests, "
          f"{sum(t[0] for t in trials)} roots mod p^4")
    print("X_3 local conductors:", {p: actual_conductor(p) for p in (7, 13, 19)})
    print("PASS")
