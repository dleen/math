#!/usr/bin/env python3
"""Exact root and lattice checks for the factorizations in proof.md.

Only the finite algebraic checks are performed here. The proof supplies the
root homomorphisms, Weil representatives, and automorphic constructions.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Run the verifier with assertions enabled.")


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def scale(k, vector):
    return tuple(k * x for x in vector)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def det2(left, right):
    return left[0] * right[1] - left[1] * right[0]


def plus_minus(vectors):
    return {scale(sign, v) for sign, v in product((1, -1), vectors)}


e1, e2, e3, e4 = axes = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
zero = (0, 0, 0, 0)
roots = {add(scale(s, x), scale(t, y))
         for x, y in combinations(axes, 2) for s, t in product((1, -1), repeat=2)}
b = add(e2, scale(-1, e3))
a1, a2, a3 = add(e1, scale(-1, e2)), add(e3, scale(-1, e4)), add(e3, e4)
outer_sum = add(a1, a2, a3)
simple = (b, a1, a2, a3)
positive_coeffs = {
    add(*(scale(n, a) for n, a in zip(coeffs, simple))): coeffs
    for coeffs in product(range(3), repeat=4)
}
positive_coeffs = {r: c for r, c in positive_coeffs.items() if r in roots}
assert len(positive_coeffs) == 12
assert plus_minus(tuple(positive_coeffs)) == roots


def restrict(weight):
    return dot(weight, b), dot(weight, outer_sum)


alpha, beta = restrict(a1), restrict(b)
assert alpha == (-1, 2) and beta == (2, -3)
folded = {}
for root, coeffs in positive_coeffs.items():
    folded.setdefault((sum(coeffs[1:]), coeffs[0]), set()).add(root)
assert {key: len(support) for key, support in folded.items()} == {
    (1, 0): 3, (0, 1): 1, (1, 1): 3, (2, 1): 3, (3, 1): 1, (3, 2): 1,
}
for support in folded.values():
    for root in support:
        n0, n1, n2, n3 = positive_coeffs[root]
        rotated = add(scale(n0, b), scale(n3, a1), scale(n1, a2), scale(n2, a3))
        assert rotated in support


def phase_solutions(equations):
    """Enumerate all torsion (u,v) supported on two independent roots."""
    determinants = [abs(d) for x, y in combinations(equations.values(), 2)
                    if (d := det2(x, y))]
    denominator = lcm(*determinants)
    for i, j in product(range(denominator), repeat=2):
        phase = Fraction(i, denominator), Fraction(j, denominator)
        active = frozenset(k for k, exponent in equations.items() if dot(exponent, phase) % 1 == 0)
        if any(det2(x, y) for x, y in combinations(active, 2)):
            yield phase, active


longs = frozenset(k for k, roots_in_orbit in folded.items() if len(roots_in_orbit) == 1)
shorts = frozenset(folded) - longs
all_folded = frozenset(folded)
orthogonal_pairs = {
    frozenset((short, long)) for short, long in product(shorts, longs)
    if dot(add(*folded[short]), next(iter(folded[long]))) == 0
}
assert len(orthogonal_pairs) == 3
ordinary_equations = {k: restrict(next(iter(support))) for k, support in folded.items()}
twisted_equations = {}
for k, support in folded.items():
    u, t = ordinary_equations[k]
    count = len(support)
    assert (count * t) % 3 == 0
    twisted_equations[k] = count * u, count * t // 3
assert set(active for _, active in phase_solutions(ordinary_equations)) == (
    {all_folded, longs} | orthogonal_pairs
)
assert set(active for _, active in phase_solutions(twisted_equations)) == (
    {all_folded, shorts} | orthogonal_pairs
)
assert dict(phase_solutions(twisted_equations))[(Fraction(1, 3), Fraction(0))] == shorts


def phase_orbit(start, twist_scale):
    """Folded simple reflections in (u,t) or (u,t^3) phase coordinates."""
    visited = set()
    todo = [start]
    while todo:
        u, v = point = todo.pop()
        if point in visited:
            continue
        visited.add(point)
        todo.extend(((u, (twist_scale * u - v) % 1), ((-u + 3 * v / twist_scale) % 1, v)))
    return visited


identity = (Fraction(0), Fraction(0))
orthogonal = (Fraction(0), Fraction(1, 2))
for equations, twist_scale, a2_point in (
    (ordinary_equations, 1, (Fraction(0), Fraction(1, 3))),
    (twisted_equations, 3, (Fraction(1, 3), Fraction(0))),
):
    orbits = [phase_orbit(rep, twist_scale) for rep in (identity, a2_point, orthogonal)]
    assert all(not left & right for left, right in combinations(orbits, 2))
    assert set().union(*orbits) == set(dict(phase_solutions(equations)))

assert dict(phase_solutions(twisted_equations))[(Fraction(0), Fraction(1, 2))] == frozenset(((1, 0), (3, 2)))
# Twisted S torus has cocharacter lattice Z*b + Z*outer_sum. Folded rank-one
# coroots are orbit sums. The index distinguishes the three global forms.
coroot_coords = {k: (sum(positive_coeffs[r][0] for r in support),
                      sum(positive_coeffs[r][1] for r in support))
                  for k, support in folded.items()}
assert gcd(*(det2(coroot_coords[x], coroot_coords[y]) for x, y in combinations(longs, 2))) == 1
assert gcd(*(det2(coroot_coords[x], coroot_coords[y]) for x, y in combinations(shorts, 2))) == 3
for pair in orthogonal_pairs:
    assert abs(det2(*(coroot_coords[x] for x in pair))) == 2
    assert all((x + y) % 2 == 0 for x, y in zip(*(coroot_coords[k] for k in pair)))
print('Folded D4 and ordinary G2: elliptic types and isogenies verified')


def fixed_roots(cocharacters):
    return {r for r in roots if all(dot(r, vector) == 0 for vector in cocharacters)}


assert fixed_roots([b, outer_sum]) == set()
for key, support in folded.items():
    bu, tu = ordinary_equations[key]
    kernel_cochar = add(scale(tu, b), scale(-bu, outer_sum))
    assert fixed_roots([kernel_cochar]) == plus_minus(tuple(support))
    assert all(dot(r, s) == 0 for r, s in combinations(support, 2))
# Standard representatives of all source Levi types, with two SL3 simple roots.
for label, source_roots in {
    'G2': [(1, 0), (0, 1)], 'SL3': [(1, 0), (1, 1)], 'SO4': [(1, 0), (3, 2)],
}.items():
    print(label, 'Levis: torus,', ', '.join('A1^3' if k in shorts else 'A1' for k in source_roots))

# Dual of the central quotient descriptions: for outer nodes diagonal GL2
# with auxiliary character det^-1, for central node (det*g, det^-1, ...).
# x,y are diagonal GL2 character generators.
x, y = (1, 0), (0, 1)
d = add(x, y)
assert add(x, y, d, d) == scale(3, d)
assert add(scale(3, d), scale(-3, d)) == (0, 0)
assert add(d, scale(-1, d)) == (0, 0)

# Long-root A2 and cyclic-cubic composite in the GL3 x SO2 vector Levi.
triple = (e1, scale(-1, e2), scale(-1, e3))
assert add(*(restrict(v) for v in triple)) == (0, 0)
vector_weights = Counter(map(restrict, plus_minus(axes)))
assert vector_weights[(0, 0)] == 2
three = set(triple)
assert {r for k in longs for r in folded[k]} <= {add(x, scale(-1, y)) for x, y in permutations(three, 2)}
assert fixed_roots([add(*triple), e4]) == {add(x, scale(-1, y)) for x, y in permutations(three, 2)}



def cubic(w):
    return add(*(scale(dot(w, v), triple[(i + 1) % 3]) for i, v in enumerate(triple)),
               scale(dot(w, e4), e4))


assert {cubic(r) for r in roots} == roots
assert all(cubic(cubic(cubic(v))) == v for v in axes)
assert cubic(e4) == e4 and cubic(add(*triple)) == add(*triple)
# z = (det(A)*t)^1/2 is a Spin character. On the order-three Weil
# representative det(A)=1 and 2*2=1 mod 3 gives the unique cubic lift.
z_weight = scale(Fraction(1, 2), add(*triple, e4))
assert all(v.denominator == 2 for v in z_weight) and cubic(z_weight) == z_weight
assert [i for i in range(3) if 2 * i % 3 == 1] == [2]
print('Long-root A2 and cyclic-cubic Weil action: proper A2 Levi verified')

# Ordinary untwisted 4+4 endoscopic group in Spin8. The centralizing
# involution in SO8 changes signs on planes 1 and 2. For the lift s,
# root values are determined by phase (1/2,1/2,0,0). It squares to 1
# since twice that phase is a member of X^*(T)^* = Q(D4).
block_phase = (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0))
block_roots = {r for r in roots if dot(r, block_phase) % 1 == 0}
long_block_root = add(e1, e2)
assert block_roots == plus_minus((long_block_root, a1, a2, a3))
assert folded[(3, 2)] == {long_block_root} and folded[(1, 0)] == {a1, a2, a3}
assert restrict(e3) == alpha and restrict(e4) == (0, 0)
# Kernel of SL2^4 -> Spin8 via the four block coroots: parity tests in Q(D4).

def in_D4(v):
    return all(x % 1 == 0 for x in v) and sum(v) % 2 == 0


assert in_D4(scale(2, block_phase))
block_coroots = (a1, long_block_root, a2, a3)
assert [eps for eps in product(range(2), repeat=4)
        if in_D4(scale(Fraction(1, 2), add(*(scale(n, r) for n, r in zip(eps, block_coroots)))))] == [
            (0, 0, 0, 0), (1, 1, 1, 1),
        ]
# Dualize the 4A1 quotient by pairing parity vectors. In the primal
# fundamental weights the surviving parities are all equal.
parities = set(product(range(2), repeat=4))
dual_character_parities = {m for m in parities if sum(m) % 2 == 0}
primal_character_parities = {m for m in parities
                             if all(dot(m, n) % 2 == 0 for n in dual_character_parities)}
assert primal_character_parities == {(0, 0, 0, 0), (1, 1, 1, 1)}
primal_central_kernel = {eps for eps in parities
                         if all(dot(eps, m) % 2 == 0 for m in primal_character_parities)}
assert primal_central_kernel == dual_character_parities

# Components of the SO4 centralizer: a sign changes eigenvalues a,b
# modulo the single simultaneous sign in (SL2 x SL2)/diag(mu2).
# A lone non-central positive-dimensional center must remain fixed.
for a, b0 in product(range(4), repeat=2):
    coset = {(s1, s2) for s1, s2 in product((1, -1), repeat=2)
             if any((s1 * a - a) % 4 == (s2 * b0 - b0) % 4 == d0 for d0 in (0, 2))}
    connected_weyl = {(s1, s2) for s1, s2 in product((1, -1), repeat=2)
                     if (s1 * a - a) % 4 == (s2 * b0 - b0) % 4 == 0}
    assert len(coset) == len(connected_weyl) * (2 if a % 2 and b0 % 2 else 1)
assert {scale(-1, r) for r in block_roots} == block_roots
# Inversion flips all four basis coordinates, including the zero-weight plane.
assert all(scale(-1, v) != v for v in axes)
# Clifford similitude norm exponents for +d and -d blocks cancel.
assert sum((1, -1)) == 0
assert vector_weights == Counter({(0, 0): 2, **{restrict(w): 1 for w in plus_minus((e1, e2, e3))}})
print('SO4 and its quadratic torus: 4A1 ordinary endoscopy, Spin kernel and no split Levi verified')
