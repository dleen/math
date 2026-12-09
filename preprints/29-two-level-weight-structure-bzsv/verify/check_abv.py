"""Exact rational orbit, conormal-fibre and Pyasetskii rank checks."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def matrix(n, entries=()):
    result = [[0] * n for _ in range(n)]
    for i, j, value in entries:
        result[i][j] = value
    return result


def diagonal(values):
    return matrix(len(values), ((i, i, v) for i, v in enumerate(values)))


def transpose(a):
    return [list(col) for col in zip(*a)]


def mul(a, b):
    cols = transpose(b)
    return [[sum(u * v for u, v in zip(row, col) if u and v) for col in cols] for row in a]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def add(a, b):
    return [[u + v for u, v in zip(ar, br)] for ar, br in zip(a, b)]


def bracket(a, b):
    return add(mul(a, b), scale(-1, mul(b, a)))


def flat(a):
    return sum(a, [])


def rref(rows, width):
    rows = [[Fraction(x) for x in row] for row in rows]
    pivots = []
    for j in range(width):
        i = len(pivots)
        k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [v / rows[i][j] for v in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[j]:
                rows[k] = [u - row[j] * v for u, v in zip(row, rows[i])]
        pivots.append(j)
    return rows, pivots


def rank(rows):
    return len(rref(rows, len(rows[0]))[1]) if rows else 0


def span_rank(matrices):
    return rank([flat(m) for m in matrices])


def nullspace(rows, width):
    reduced, pivots = rref(rows, width)
    vectors = []
    for j in sorted(set(range(width)) - set(pivots)):
        v = [Fraction(0)] * width
        v[j] = 1
        for i, p in enumerate(pivots):
            v[p] = -reduced[i][j]
        vectors.append(v)
    return vectors


def combine(coefficients, basis, n):
    a = matrix(n)
    for coeff, elt in zip(coefficients, basis):
        a = add(a, scale(coeff, elt))
    return a


def centralizer(x, basis):
    rows = transpose([flat(bracket(x, b)) for b in basis])
    return [combine(v, basis, len(x)) for v in nullspace(rows, len(basis))]


def tangent_rank(stabilizer, y):
    return span_rank([bracket(s, y) for s in stabilizer])


def lie_grade(basis, weights, degree):
    return [
        b for b in basis
        if all(not v or weights[i] - weights[j] == degree
               for i, row in enumerate(b) for j, v in enumerate(row))
    ]


def ambient_grade(weights, degree):
    n = len(weights)
    return [matrix(n, [(i, j, 1)]) for i, j in product(range(n), repeat=2)
            if weights[i] - weights[j] == degree]


def ortho_basis(dual):
    n = len(dual)
    basis = []
    for i, j in product(range(n), repeat=2):
        pair = dual[j], dual[i]
        if (i, j) < pair:
            basis.append(matrix(n, [(i, j, 1), (*pair, -1)]))
    return basis


def adjoint_data(basis, weights, x):
    d = len(basis)
    coordinates, pivots = rref([flat(b) for b in basis], len(basis[0]) ** 2)
    basis = [ [row[i:i+len(x)] for i in range(0, len(row), len(x))]
              for row in coordinates[:d] ]
    grades = [next(weights[i] - weights[j] for i, row in enumerate(b)
                   for j, v in enumerate(row) if v) for b in basis]

    def adjoint(y):
        cols = []
        for b in basis:
            v = flat(bracket(y, b))
            coords = [v[i] for i in pivots]
            assert bracket(y, b) == combine(coords, basis, len(x))
            cols.append(coords)
        return transpose(cols)

    return grades, adjoint, basis


def rank_paths(y, weights):
    d = len(y)
    power = y
    result = {}
    while any(flat(power)):
        length = len(result) + 1
        result[length] = [
            (w, rank([[power[i][j] for j in range(d) if weights[j] == w]
                      for i in range(d) if weights[i] == w - 2*length]))
            for w in sorted(set(weights)) if w - 2*length in weights
        ]
        power = mul(power, y)
    return result


def run(name, basis, weights, x, f, std=False):
    d = len(basis)
    zero = lie_grade(basis, weights, 0)
    plus = lie_grade(basis, weights, 2)
    minus = lie_grade(basis, weights, -2)
    assert len(zero) + sum(len(lie_grade(basis, weights, r)) for r in
                           set(i-j for i, j in product(weights, repeat=2)) - {0}) == d
    assert x in plus or span_rank(plus + [x]) == len(plus)
    assert f in minus or span_rank(minus + [f]) == len(minus)
    h = bracket(x, f)
    assert bracket(h, x) == scale(2, x)
    assert bracket(h, f) == scale(-2, f)
    stab = centralizer(x, zero)
    fibre = centralizer(x, minus)
    assert len(zero) - len(stab) == tangent_rank(zero, x) == len(minus) - len(fibre)
    ad_weights, ad, _ = adjoint_data(basis, weights, x)
    def trace_pair(a, b):
        return sum(a[i][j] * b[j][i] for i, j in product(range(len(a)), repeat=2))

    assert rank([[trace_pair(a, b) for b in minus] for a in plus]) == len(plus)
    assert rank([[trace_pair(a, b) for b in zero] for a in zero]) == len(zero)
    assert len(fibre) == len(plus) - rank([
        [trace_pair(bracket(z, x), y) for y in minus] for z in zero
    ])
    X, F, H = ad(x), ad(f), ad(h)
    assert bracket(X, F) == H
    explicit_reverse = {
        "SO6": [(7, 8, -1), (13, 9, 1)],
        "SO5": [(0, 6, -1), (2, 3, -1), (7, 4, 1)],
    }
    if name in explicit_reverse:
        entries = explicit_reverse[name]
        assert all(ad_weights[i] - ad_weights[j] == -2 for i, j, _ in entries)
        assert not any(flat(bracket(X, matrix(d, entries))))
    assert span_rank([x]) == 1
    assert len(zero) == ad_weights.count(0)
    assert rank([[X[i][j] for j, w in enumerate(ad_weights) if w == 0] for i in range(d)]) == len(zero) - len(stab)
    torus = diagonal([2 ** int(h[i][i]) if h[i][i] >= 0 else Fraction(1, 2 ** int(-h[i][i])) for i in range(len(h))])
    assert h == diagonal([h[i][i] for i in range(len(h))])
    assert mul(torus, x) == mul(scale(4, x), torus)
    assert mul(torus, f) == mul(scale(Fraction(1, 4), f), torus)
    assert len(centralizer(scale(4, x), zero)) == len(stab)

    def target(label, tw, target_x, embed, expected=None):
        lower = ambient_grade(tw, -2)
        central = ambient_grade(tw, 0)
        target_fibre = centralizer(target_x, lower)
        target_stab = centralizer(target_x, central)
        assert all(not any(flat(bracket(target_x, embed(y)))) for y in fibre)
        if name == "SO6":
            assert not fibre and target_fibre
        rand = Random(61)
        witnesses = [combine([rand.randrange(-3, 4) for _ in target_fibre], target_fibre, len(tw))
                     for _ in range(16)]
        y = max(witnesses, key=lambda y: (tangent_rank(target_stab, y), rank(y)))
        assert tangent_rank(target_stab, y) == len(target_fibre)
        source_y = combine([1] * len(fibre), fibre, len(x))
        assert tangent_rank(stab, source_y) == len(fibre)
        Y = embed(source_y)
        paths = rank_paths(y, tw)
        yp = rank_paths(Y, tw)
        assert all(dict(paths.get(k, [])).get(w, 0) >= r for k, wr in yp.items() for w, r in wr)
        assert all(not any(flat(bracket(target_x, z))) for z in [y, Y])
        assert all(not v or tw[i] - tw[j] == 2
                   for i, row in enumerate(transpose(y)) for j, v in enumerate(row))
        if expected is not None:
            orbit, fibre_dimension, path_ranks = expected
            assert not fibre and len(central) - len(target_stab) == orbit
            assert len(target_fibre) == fibre_dimension and paths == path_ranks and not yp
        print(label, "grade dims", sorted(Counter(tw).items()), "orbit dim",
              len(central) - len(target_stab), "fibre dim", len(target_fibre),
              "witness tangent", tangent_rank(target_stab, y), "reverse ranks", paths,
              "lifted reverse ranks", yp, flush=True)
    print(name, "Lie dims (0,+,-)", (len(zero), len(plus), len(minus)),
          "orbit dim", len(zero) - len(stab), "centralizer dim", len(stab),
          "fibre dim", len(fibre), "fibre witness tangent",
          tangent_rank(stab, combine([1] * len(fibre), fibre, len(x))), flush=True)
    if std:
        target(name + " std", weights, x, lambda y: y)
    expected = {
        "SO6": (50, 4, {1: [(0, 2), (2, 2)]}),
        "SO5": (17, 3, {1: [(-2, 1), (0, 2), (2, 2), (4, 1)],
                        2: [(0, 1), (2, 1), (4, 1)]}),
    }
    target(name + " Ad", ad_weights, X, ad, expected.get(name))


def g2():
    weights = [(-2,-1), (-1,-1), (-1,0), (0,0), (1,0), (1,1), (2,1)]
    a = matrix(7, [(1,0,1), (3,2,2), (4,3,1), (6,5,1)])
    af = matrix(7, [(0,1,1), (2,3,1), (3,4,2), (5,6,1)])
    b = matrix(7, [(2,1,1), (5,4,1)])
    bf = transpose(b)
    ha, hb = bracket(a, af), bracket(b, bf)
    assert bracket(ha, b) == scale(-3, b)
    assert bracket(hb, a) == scale(-1, a)
    assert not any(flat(bracket(a, bf))) and not any(flat(bracket(b, af)))
    assert not any(flat(bracket(b, bracket(b, a))))
    assert not any(flat(bracket(a, bracket(a, bracket(a, bracket(a, b))))))
    basis = [a, af, b, bf, ha, hb]
    for i, elt in enumerate(basis):
        for previous in basis[:i]:
            candidate = bracket(elt, previous)
            if any(flat(candidate)) and span_rank(basis + [candidate]) > len(basis):
                basis.append(candidate)
    assert len(basis) == 14
    run("G2", basis, [2*j for i,j in weights], b, bf)


if not __debug__:
    raise SystemExit("enable Python assertions for verification")

x = matrix(6, [(0,4,1), (1,3,-1)])
run("SO6", ortho_basis([3,4,5,0,1,2]), [1,1,1,-1,-1,-1], x, transpose(x), std=True)
x = matrix(5, [(0,2,1), (2,3,-1)])
run("SO5", ortho_basis([3,4,2,0,1]), [2,2,0,-2,-2], x, scale(2, transpose(x)))
g2()


def product_swap():
    e = matrix(2, [(0,1,1)])
    f = transpose(e)
    h = bracket(e, f)
    z = matrix(2)

    def blocks(a, b):
        return matrix(4, [(i,j,a[i][j]) for i,j in product(range(2), repeat=2)]
                      + [(i+2,j+2,b[i][j]) for i,j in product(range(2), repeat=2)])

    basis = [blocks(a,z) for a in [e,f,h]] + [blocks(z,a) for a in [e,f,h]]
    weights = [1,-1,1,-1]
    x1, x2 = basis[0], basis[3]
    zero = lie_grade(basis, weights, 0)
    assert len(zero) == 2
    assert tangent_rank(zero, x1) == tangent_rank(zero, x2) == 1
    assert all(x1[i][j] == 0 for i,j in product(range(2,4), repeat=2))
    assert x2[2][3] == 1
    swap = matrix(4, [(i,(i+2)%4,1) for i in range(4)])
    ad_weights, ad, _ = adjoint_data(basis, weights, x1)
    _, ad2, _ = adjoint_data(basis, weights, x2)
    assert ad_weights.count(0) == 2
    assert ad(x1) != ad(x2)
    assert ad2(x2) == ad(x2)
    swap_images = [mul(mul(swap,b),swap) for b in basis]
    for b, image in zip(basis, swap_images):
        assert mul(mul(swap,bracket(x1,b)),swap) == bracket(x2,image)
        assert mul(mul(swap,bracket(basis[1],b)),swap) == bracket(basis[4],image)
        assert mul(mul(swap,bracket(basis[2],b)),swap) == bracket(basis[5],image)
    print("SL2 x SL2", "distinct source factors", "orbit dimensions 1,1",
          "factor-swap intertwines Weil and both SL2 generators", flush=True)


product_swap()


def finite_weil_action():
    weights = [1, 0, -1, 1, 0, -1, 0]
    q = 4
    scaling = diagonal([Fraction(q) ** weight for weight in weights])
    inv_scaling = diagonal([Fraction(q) ** -weight for weight in weights])
    gamma = matrix(7, [(i, (i + 3) % 6, 1) for i in range(6)] + [(6, 6, -1)])
    frobenius = mul(scaling, gamma)
    inv_frobenius = mul(gamma, inv_scaling)
    assert mul(frobenius, inv_frobenius) == diagonal([1]*7)
    assert frobenius[6][6] == -1
    eigenspaces = {}
    for i, w in enumerate(weights[:3]):
        plus = [0] * 7
        minus = [0] * 7
        plus[i], plus[i+3] = 1, 1
        minus[i], minus[i+3] = 1, -1
        eigenspaces[Fraction(q)**w] = plus
        eigenspaces[-Fraction(q)**w] = minus
    for eigenvalue, v in eigenspaces.items():
        assert [sum(a*b for a,b in zip(row,v)) for row in frobenius] == [eigenvalue*a for a in v]
    x = matrix(7, [(0,2,-1), (3,5,-1)])
    f = transpose(x)
    h = bracket(x, f)
    assert bracket(h, x) == scale(2, x)
    assert bracket(h, f) == scale(-2, f)
    assert mul(mul(frobenius,x),inv_frobenius) == scale(q*q,x)
    assert mul(mul(frobenius,f),inv_frobenius) == scale(Fraction(1,q*q),f)
    centre = [0]*6 + [1]
    assert [sum(a*b for a,b in zip(row,centre)) for row in frobenius] == [0]*6 + [-1]
    print("finite Weil action", "two sl2 factors exchanged, central line eigenvalue -1,",
          "matched raising/lowering eigenvalues 16 and 1/16", flush=True)


finite_weil_action()


def disconnected_o4():
    weights = [2,0,0,-2]
    dual = [3,2,1,0]
    gram = matrix(4, [(i,j,1) for i,j in enumerate(dual)])
    reflection = matrix(4, [(0,0,1), (1,2,1), (2,1,1), (3,3,1)])
    assert mul(mul(transpose(reflection), gram), reflection) == gram
    assert mul(reflection, diagonal(weights)) == mul(diagonal(weights), reflection)
    x = matrix(4, [(0,2,1), (1,3,-1)])
    x2 = mul(mul(reflection,x),reflection)
    basis = ortho_basis(dual)
    plus = lie_grade(basis, weights, 2)
    assert span_rank([x,x2]) == len(plus) == 2
    assert len(centralizer(x, lie_grade(basis, weights, -2))) == 1
    print("O4 component swaps two distinct SO4 orbits at fixed grading",
          "with one-dimensional source conormals", flush=True)
    run("O4", basis, weights, x, transpose(x))


disconnected_o4()
