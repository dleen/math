#!/usr/bin/env python3
"""Exact integer checks for the r = 2 (four-term) circuit equation of Paper 30
against OpenAI's four-term exceptional locus (Four/ExceptionalLocus.lean).

Signed zero-sum tuple:  a = (T0, T1, T2, -T3),  T0 + T1 + T2 = T3, where
  T0 = u0 * 3^(p0+p1),  T1 = (2^l0 - 1) * 3^p1,
  T2 = (2^l1 - 1) * 2^(p1+l0),  T3 = u2 * 2^(p1+p2+l0+l1).
Everything is exact integer arithmetic; any failure raises AssertionError.
"""
import sys
from math import gcd
from itertools import permutations, combinations

def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2; k += 1
    return k

def circuit(y):                       # y odd >= 1 -> (p, u, l, next)
    p = v2(y + 1); u = (y + 1) >> p
    Y = u * 3**p - 1
    l = v2(Y)
    return p, u, l, Y >> l

def prime_set(n):
    s, d = set(), 2
    while d * d <= n:
        if n % d == 0:
            s.add(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        s.add(n)
    return s

def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k

def tuple_r2(y0):
    p0, u0, l0, y1 = circuit(y0)
    p1, u1, l1, y2 = circuit(y1)
    p2, u2, l2, y3 = circuit(y2)
    T0 = u0 * 3**(p0 + p1)
    T1 = (2**l0 - 1) * 3**p1
    T2 = (2**l1 - 1) * 2**(p1 + l0)
    T3 = u2 * 2**(p1 + p2 + l0 + l1)
    return (p0, u0, l0, p1, u1, l1, p2, u2), (T0, T1, T2, T3)

# The S4-orbit of the conic  X1 (X0 + X1) = X0 X2  on the plane sum = 0.
PERMS = list(permutations(range(4)))
def conic_hits(a):
    return [s for s in PERMS if a[s[1]] * (a[s[0]] + a[s[1]]) == a[s[0]] * a[s[2]]]

def main(N_rad=4001, N_conic=400001, N_long=4000001):
    # (A) identity, positivity, no vanishing subsum, gcd cancellation, radical bound
    for y0 in range(1, N_rad, 2):
        (p0, u0, l0, p1, u1, l1, p2, u2), (T0, T1, T2, T3) = tuple_r2(y0)
        assert T0 + T1 + T2 == T3 and min(T0, T1, T2) > 0
        a = (T0, T1, T2, -T3)
        for k in (1, 2, 3):
            for S in combinations(range(4), k):
                assert sum(a[i] for i in S) != 0          # no vanishing proper subsum
        g = gcd(gcd(T0, T1), gcd(T2, T3))
        assert g % 2 == 1 and u2 % g == 0                 # g odd, g | u2
        # projective radical: primes at which the four valuations are not all equal
        primes = set().union(*(prime_set(t // g) for t in (T0, T1, T2, T3)))
        radp = 1
        for q in primes:
            if len({vp(t, q) for t in (T0, T1, T2, T3)}) > 1:
                radp *= q
        bound = 6 * u0 * (u2 // g) * (2**l0 - 1) * (2**l1 - 1)
        assert bound % radp == 0                          # rad' | 6 u0 (u2/g)(2^l0-1)(2^l1-1)
        assert radp * g <= 6 * u0 * u2 * 2**(l0 + l1)
        assert T3 == max(T0, T1, T2, T3)                  # height = log(T3 / g)
    print(f"(A) identity / positivity / no vanishing subsum / gcd | u2 / radical bound: "
          f"OK for all odd y0 < {N_rad}")

    # (B) the conic is a genuine exception: (1, 2^k-1, 2^k(2^k-1), -4^k)
    for k in range(2, 40):
        a = (1, 2**k - 1, 2**k * (2**k - 1), -(4**k))
        assert sum(a) == 0 and a[1] * (a[0] + a[1]) == a[0] * a[2]
        assert gcd(a[0], a[1]) == 1
        radp = 1
        for q in prime_set(2 * (2**k - 1)):
            radp *= q
        assert radp <= 2 * (2**k - 1) and 4**k > radp * radp // 4          # max|a_i| > rad'^2 / 4
    for s in range(-6, 7):
        for t in range(-6, 7):
            a = (s * s, s * (t - s), t * (t - s), -t * t)
            assert sum(a) == 0 and a[1] * (a[0] + a[1]) == a[0] * a[2]
    print("(B) conic parametrisation (s^2, s(t-s), t(t-s), -t^2) and quality-2 family: OK")

    # (C) do circuit points land on the conic orbit?
    hits, paper_conic = {}, []
    for y0 in range(1, N_conic, 2):
        par, (T0, T1, T2, T3) = tuple_r2(y0)
        hs = conic_hits((T0, T1, T2, -T3))
        for s in hs:
            hits.setdefault(s, []).append(y0)
        if (0, 1, 2, 3) in hs:
            p0, u0, l0, p1, u1, l1, p2, u2 = par
            assert (2**l0 - 1) * u1 * 3**p1 == u0 * 3**p0 * (2**l1 - 1)   # Lean form of the conic
            assert l1 + p2 == l0 + p1                                      # conic_threeCircuit_identities
            paper_conic.append(y0)
    print(f"(C) odd y0 < {N_conic}: circuit points on the S4-orbit of the conic:")
    if not hits:
        print("    none")
    for s, ys in sorted(hits.items()):
        print(f"    perm {s}: {len(ys)} hits, first {ys[:8]}")
    print(f"    Paper-30 conic X1(X0+X1)=X0X2 hits: {len(paper_conic)} {paper_conic[:10]}")

    # (D) longer range for Paper 30's conic T1 (T0+T1) = T0 T2 and its (0 1)-swap.
    #     (Perm (3,2,1,0) in (C) is the same curve as (0,1,2,3): swap s <-> t.)
    h0, h1 = [], []
    for y0 in range(1, N_long, 2):
        _, (T0, T1, T2, T3) = tuple_r2(y0)
        if T1 * (T0 + T1) == T0 * T2:
            h0.append(y0)
        if T0 * (T0 + T1) == T1 * T2:
            h1.append(y0)
    print(f"(D) odd y0 < {N_long}: conic (0,1,2,3) hits {h0}; conic (1,0,2,3) hits {h1}")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
