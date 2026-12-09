#!/usr/bin/env python3
"""Exact Paper 31 certificates. Standard library, Python 3.12. Run without -O."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def neg(x):
    return tuple(-a for a in x)


def sub(x, y):
    return add(x, neg(y))


def scale(c, x):
    return tuple(c * a for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def total(vectors, n):
    u = (0,) * n
    for v in vectors:
        u = add(u, v)
    return u


def coroot(a):
    return scale(Q(2, dot(a, a)), a)


def reflect(x, a):
    return sub(x, scale(dot(x, coroot(a)), a))


def chain(e):
    return [sub(x, y) for x, y in zip(e, e[1:])]


def centered(x):
    """Integral SL(n) weights in the orthogonal section of Z^n/Z(1,...,1)."""
    return tuple(a - Q(sum(x), len(x)) for a in x)


def spin_roots(d, e):
    roots = chain(e)
    if d % 2 and e:
        roots.append(e[-1])
    elif len(e) >= 2:
        roots.append(add(e[-2], e[-1]))
    return roots


@cache
def root_data(simple):
    # Track simple-root coordinates independently of the Euclidean realization.
    coords = dict(zip(simple, basis(len(simple)), strict=True))
    todo = list(simple)
    while todo:
        r = todo.pop()
        for i, a in enumerate(simple):
            s = reflect(r, a)
            v = list(coords[r])
            v[i] -= dot(r, coroot(a))
            if s in coords:
                assert tuple(v) == coords[s]
            else:
                coords[s] = tuple(v)
                todo.append(s)
    return tuple(r for r, v in coords.items() if min(v) >= 0)


@cache
def character(high, simple):
    """Freudenthal from the top, with a Weyl dimension completeness check."""
    assert all(dot(high, coroot(a)) >= 0 for a in simple)
    roots = root_data(simple)
    rho = scale(Q(1, 2), total(roots, len(high)))
    mult = Counter({high: 1})
    level = {high}
    while level:
        candidates = {sub(w, a) for w in level for a in simple}
        level = set()
        for u in candidates:
            if dot(u, u) > dot(high, high):
                continue
            den = dot(sub(high, u), add(add(high, u), scale(2, rho)))
            assert den > 0
            num = 0
            for r in roots:
                v = add(u, r)
                # Even if u is absent, an upper string might begin after a gap.
                # Bound by the norm ball, including a possible inward first step.
                while dot(v, v) <= dot(high, high):
                    num += 2 * dot(v, r) * mult[v]
                    v = add(v, r)
            m = Q(num, den)
            assert m >= 0 and m.denominator == 1
            if m:
                mult[u] = int(m)
                level.add(u)
    dimension = prod(Q(dot(add(high, rho), r), dot(rho, r)) for r in roots)
    assert mult.total() == dimension
    return mult


def rank(matrix):
    if not matrix:
        return 0
    rows = [list(map(Q, row)) for row in matrix]
    k = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k + 1, len(rows)):
            c = rows[i][j] / rows[k][j]
            rows[i] = [u - c * v for u, v in zip(rows[i], rows[k], strict=True)]
        k += 1
    return k


def check_form(parts, simple):
    two_rho_dual = (
        total(map(coroot, root_data(simple)), len(parts[0][0])) if parts else ()
    )
    highs = Counter(high for high, weights in parts)
    for high, weights in parts:
        opposite = [
            neg(w) for w in weights if all(dot(w, coroot(a)) <= 0 for a in simple)
        ]
        # An irreducible may have many antidominant weights. Select its lowest.
        low_dual = max(opposite, key=lambda w: dot(w, two_rho_dual))
        assert highs[low_dual] == highs[high]
        if high == low_dual:
            sign_exponent = dot(high, two_rho_dual)
            assert sign_exponent.denominator == 1
            assert int(sign_exponent) % 2 or highs[high] % 2 == 0


def check_module(name, roots, p, highest, expected, colors, movers, ranks, boundary=()):
    """Input mover labels come from the geometry or the stated model cut."""
    simple = tuple(roots)
    assert len(simple) == len(movers) == len(ranks)
    parts = [(v, character(v, simple)) for v in highest]
    full = sum((m for _, m in parts), Counter())
    assert full == expected and all(full[b] == 1 for b in colors)
    check_form(parts, simple)
    assert all(dot(p, a) > 0 for a in simple)
    assert set(colors) == set().union(*movers)
    seeds = set(colors) | set(boundary)
    assert all(dot(p, x) > 0 for x in seeds)
    assert all(dot(p, w) and full[w] == full[neg(w)] for w in full)
    # Reachability carries an integer witness for w = seed + sum n_i a_i.
    witness = {u: (u, (0,) * len(simple)) for u in seeds}
    for w in sorted(full, key=lambda x: dot(p, x)):
        if dot(p, w) <= 0:
            continue
        if w not in witness:
            i, u = next(
                (i, sub(w, a)) for i, a in enumerate(simple) if sub(w, a) in witness
            )
            seed, coeff = witness[u]
            n = list(coeff)
            n[i] += 1
            witness[w] = seed, tuple(n)
        seed, coeff = witness[w]
        assert (
            add(seed, total((scale(n, a) for n, a in zip(coeff, simple)), len(w))) == w
        )
    observed = []
    for a, group, expected_rank in zip(simple, movers, ranks, strict=True):
        assert {b for b in colors if dot(b, coroot(a)) > 0} == group
        assert all(dot(b, coroot(a)) == 1 and sub(a, b) in group for b in group)
        cols = sorted(w for w in full if dot(p, w) > 0)
        rows = sorted(w for w in full if dot(p, w) < 0)
        # All tested geometric/branching modules have simple weight lines.
        # For this one i, bases along its separate strings make every arrow
        # coefficient nonzero and rescalable to 1. Rank is basis-independent.
        assert all(m == 1 for m in full.values())
        matrix = [
            [
                int(v == sub(w, a) and any(w in m and v in m for _, m in parts))
                for w in cols
            ]
            for v in rows
        ]
        sources = {w for j, w in enumerate(cols) if any(row[j] for row in matrix)}
        targets = {v for v, row in zip(rows, matrix) if any(row)}
        assert sources == group and targets == set(map(neg, group))
        assert rank(matrix) == expected_rank == len(group)
        observed.append(expected_rank)
    print(f"{name:36} dim={full.total():2}  cut={len(colors):2}  ranks={observed}")


# Polynomial identities are compared by coefficients in a polynomial ring over Z.
# Determinants and scalar Levi coordinates in denominators are units.
class Poly(Counter):
    def __add__(self, other):
        r = Poly(self)
        r.update(other)
        return r

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        r = Poly()
        for u, c in self.items():
            for v, d in other.items():
                r[tuple(sorted(u + v))] += c * d
        return r


def var(s):
    return Poly({(s,): 1})


def mat(s):
    return [[var(s + str(i) + str(j)) for j in range(2)] for i in range(2)]


def mm(a, b):
    return [
        [sum((u * v for u, v in zip(row, col)), Poly()) for col in zip(*b)] for row in a
    ]


def det(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def adj(a):
    return [[a[1][1], -a[0][1]], [-a[1][0], a[0][0]]]


def first(a):
    return a[0][0], a[1][0]


def bracket(a, b):
    x, y = first(a)
    s, t = first(b)
    return x * t - y * s


def matrix_identities():
    a, b, h = mat("A"), mat("B"), mat("H")
    upper_a, upper_b = mat("T"), mat("U")
    upper_a[1][0] = upper_b[1][0] = Poly()
    # F = (A^-1 B)_21. This is tr(Ad(l) v f) for the adjacent-block link.
    # Cyclic trace contracts the two blocks; adjugation clears the denominator.
    assert mm(adj(a), b)[1][0] == bracket(a, b)
    assert bracket(mm(h, a), mm(h, b)) == det(h) * bracket(a, b)
    assert det(mm(h, a)) == det(h) * det(a)
    assert bracket(mm(a, upper_a), mm(b, upper_b)) == upper_a[0][0] * upper_b[0][
        0
    ] * bracket(a, b)
    assert det(mm(a, upper_a)) == det(a) * upper_a[0][0] * upper_a[1][1]
    # GL4, f=E12+E24, v=E21 or E43. Left diag(t,s) on M.
    t, s, outer, end = map(var, ("t", "s", "a", "d"))
    left = [[t, Poly()], [Poly(), s]]
    hm, mb = mm(left, a), mm(a, upper_a)
    assert hm[0][0] * outer == t * outer * a[0][0]
    assert t * end * adj(hm)[1][0] * det(a) == end * adj(a)[1][0] * det(hm)
    assert mb[0][0] == upper_a[0][0] * a[0][0]
    assert adj(mb)[1][0] == -upper_a[0][0] * a[1][0]
    # Exterior-square link in SO8: action on (wedge^2 B)^*.
    assert det(adj(b)) == det(b)
    # SO7: hyperbolic coordinates and a central square in the SO5 block.
    x, y, z, u, v = map(var, "xyzuv")
    q = x * v + y * u + z * z
    assert q - x * v == y * u + z * z
    # Root subgroup for the short root of SO5 fixes the highest isotropic
    # line. In a Witt basis this preserves q and the coordinate v=<w,e+>.
    c = var("c")
    assert (x - c * z - c * z - c * c * v) * v + y * u + (z + c * v) * (z + c * v) == q
    # SO7: the torus on the SO5 block scales the positive isotropic line
    # by t2. Use the inverse action on w and clear all Laurent denominators.
    # Both tori of SO5 and the external GL1 appear in this computation.
    l1, l2, l3 = map(var, ("l1", "l2", "l3"))
    transformed = (x * l3, y * l2, z * l2 * l3, u * l2 * l3 * l3, v * l2 * l2 * l3)
    den = l2 * l3
    xp, yp, zp, up, vp = transformed
    assert xp * vp + yp * up + zp * zp == den * den * q
    assert vp * outer * l1 == v * l2 * (outer * l1 * den)
    # det=0 of two nonzero columns is reduced: along ((1,0),(1,t))
    # the minor is t. Each unrelated pair can be chosen transverse there.
    print(
        "Symbolic matrix coefficients: GL4 entries, flag minors, exterior determinant, quadric."
    )


def type_a():
    e = basis(4)
    a = chain(e)
    std = list(map(centered, e))
    colors = [std[1], neg(std[2])]
    groups = [set(), set(colors), set()]
    assert [[dot(b, h) for h in a] for b in colors] == [[-1, 1, 0], [0, 1, -1]]
    weights = std + list(map(neg, std))
    high = [std[0], neg(std[-1])]
    check_module(
        "GL4 (3,1)",
        a,
        (3, 1, -1, -3),
        high,
        Counter(weights),
        colors,
        groups,
        [0, 2, 0],
    )

    def lift(x):
        return (*x, 0)

    z = (0, 0, 0, 0, 1)
    check_module(
        "GL4 (3,1) x affine line",
        list(map(lift, a)),
        (3, 1, -1, -3, 1),
        list(map(lift, high)) + [z, neg(z)],
        Counter(list(map(lift, weights)) + [z, neg(z)]),
        list(map(lift, colors)),
        [set(map(lift, g)) for g in groups],
        [0, 2, 0],
        [z],
    )
    assert all(w[-1] == 0 for w in map(lift, colors + a)) and z[-1] == 1
    grades = sorted(k for d in (3, 2) for k in range(1 - d, d, 2))
    assert sum(y - x == 1 for x in grades for y in grades) == 4
    print("GL5 (3,2) excluded: dim g(1)=4.")
    e = basis(6)
    a = chain(e)
    colors = []
    groups = [set() for _ in a]
    for i, j in combinations((0, 2, 4), 2):
        (k,) = {0, 2, 4} - {i, j}
        b = scale(Q(1, 2), sub(add(a[i], a[j]), a[k]))
        colors.append(b)
        groups[i].add(b)
        groups[j].add(b)
        # [ij]/det(M_i) is regular, of order one on D_ij alone.
        chi = sub(e[j], e[i + 1])
        for r, s in combinations((0, 2, 4), 2):
            (missing,) = {0, 2, 4} - {r, s}
            valuation = scale(Q(1, 2), sub(add(a[r], a[s]), a[missing]))
            assert dot(chi, valuation) == int((r, s) == (i, j))
    weights = [centered(total(t, 6)) for t in combinations(e, 3)]
    check_module(
        "GL6 (3,3)",
        a,
        (5, 3, 1, -1, -3, -5),
        [weights[0]],
        Counter(weights),
        colors,
        groups,
        [2, 0, 2, 0, 2],
    )


def other_types():
    e = basis(2)
    a = [sub(*e), scale(2, e[1])]
    check_module(
        "SO7 (3,1,1,1,1)",
        a,
        (5, 3),
        [e[0]],
        Counter(e + list(map(neg, e))),
        [e[1]],
        [set(), {e[1]}],
        [0, 1],
    )
    # Folded old coroot and added roots in ambient character coordinates.
    # We only use ambient representatives to compute the Cartan integers.
    e = basis(3)
    old, new = sub(e[0], e[1]), sub(e[1], e[2])
    h_old = add(old, scale(2, e[2]))
    assert [[dot(a, h) for h in (h_old, new)] for a in (old, new)] == [[2, -1], [-3, 2]]
    # Euclidean model of the resulting G2 dual system (old short).
    short, long = (1, -1, 0), (-2, 1, 1)
    assert [[dot(a, coroot(b)) for b in (short, long)] for a in (short, long)] == [
        [2, -1],
        [-3, 2],
    ]
    check_module(
        "Sp6 (3,3), folded G2",
        [short, long],
        (1, 0, 4),
        [],
        Counter(),
        [],
        [set(), set()],
        [0, 0],
    )
    e = basis(4)
    ordinary = add(sub(e[0], e[1]), sub(e[2], e[3]))
    added = [sub(e[1], e[2]), add(e[2], e[3])]
    lifts = [sub(e[0], e[1]), *added]
    cartan = [[dot(a, h) for h in [ordinary, *added]] for a in lifts]
    e = basis(3)
    # old short, then the two chain nodes in the dual (B3, reversed).
    a = [e[2], sub(e[1], e[2]), sub(e[0], e[1])]
    assert [[dot(x, coroot(y)) for y in a] for x in a] == cartan
    check_module(
        "SO8 (4,4), folded B3",
        a,
        (3, 2, 1),
        [],
        Counter(),
        [],
        [set() for _ in a],
        [0] * 3,
    )

    # Principal G2. On the split torus Ad(t)v_i=t^(-alpha_i)v_i.
    # Evaluate in simple-root character coordinates (adjoint G2).
    def principal_coefficients(t):
        return tuple(1 / Q(x) for x in t)

    torus, shift = (5, 7), (11, 13)
    assert principal_coefficients(tuple(x * y for x, y in zip(torus, shift))) == tuple(
        x * y
        for x, y in zip(principal_coefficients(torus), principal_coefficients(shift))
    )
    a = [short, long]
    check_module(
        "G2 principal", a, (1, 0, 4), [], Counter(), [], [set(), set()], [0, 0]
    )
    # Genuine product twist with the exceptional even sphere in the other factor.
    a = [(*v, 0) for v in a] + [(0, 0, 0, 2)]
    b = (0, 0, 0, 1)
    check_module(
        "G2 principal x SL3-backslash-G2",
        a,
        (1, 0, 4, 5),
        [b],
        Counter([b, neg(b)]),
        [b],
        [set(), set(), {b}],
        [0, 0, 1],
    )


def half_spin():
    for j in range(6):
        d = 12 - j
        k = d // 2
        e = basis(k + j // 2)
        simple = spin_roots(d, e[:k]) + spin_roots(j, e[k:])
        p = total((scale(Q(1, 2), coroot(r)) for r in root_data(tuple(simple))), len(e))
        if j == 2:
            p = add(p, e[-1])  # central Spin(2) shift
        assert all(dot(p, a) == 1 for a in simple)
        for parity in (0, 1):
            full = Counter()
            for signs in product((-1, 1), repeat=6):
                if signs.count(-1) % 2 == parity:
                    full[scale(Q(1, 2), signs[: len(e)])] += 1
            # Minuscule restriction: each dominant sign vector starts one block.
            high = [v for v in full if all(dot(v, coroot(a)) >= 0 for a in simple)]
            colors = {w for w in full if dot(w, p) == Q(1, 2)}
            groups = [{w for w in colors if dot(w, coroot(a)) == 1} for a in simple]
            check_module(
                f"Spin({d}) x Spin({j}), parity {parity}",
                simple,
                p,
                high,
                full,
                colors,
                groups,
                [len(g) for g in groups],
            )


def multiplicity_control():
    e = basis(3)
    a = tuple(chain(e))
    ch = character(sub(e[0], e[-1]), a)
    zero = (0, 0, 0)
    assert ch.total() == 8 and ch[zero] == 2
    # Actual matrix [E21,D] on traceless diagonal basis E11-E22, E22-E33.
    assert rank([[2, -1]]) == min(ch[zero], ch[neg(a[0])]) == 1
    print("A2 adjoint control: zero multiplicity 2, lowering rank 1.")


def descent_control():
    # T-backslash-PGL2, from GL1-backslash-GL2. Standard and its dual
    # each restrict to the two-dimensional SL2. The dual lowering is
    # minus the transpose of the standard lowering.
    e = basis(2)
    a = tuple(chain(e))
    up = centered(e[0])
    down = neg(up)
    covered = Counter(centered(w) for w in e + list(map(neg, e)))
    part = character(up, a)
    assert covered == part + part == Counter({up: 2, down: 2})
    assert rank([[1, 0], [0, -1]]) == 2
    print("Central restriction: two color lines over one weight, crossing rank 2.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so all certificates run.")
    matrix_identities()
    type_a()
    other_types()
    half_spin()
    multiplicity_control()
    descent_control()
    print("All exact checks passed.")
