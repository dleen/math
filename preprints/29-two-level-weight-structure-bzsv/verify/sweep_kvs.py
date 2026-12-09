"""Exact character and color checks for the named realizations in cases().

Coordinates are Euclidean in the rational span of the dual weight lattice,
including central coordinates. Use --json to see every weight and crossing.
No numerical tolerance or library of precomputed characters is used.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import chain
import json
from math import prod


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def times(k, x):
    return tuple(k * t for t in x)


def minus(x, y):
    return plus(x, times(-1, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def addall(rows, n):
    out = (0,) * n
    for row in rows:
        out = plus(out, row)
    return out


def bases(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def coroot(x):
    return times(F(2, dot(x, x)), x)


def reflect(x, a):
    return minus(x, times(dot(x, coroot(a)), a))


def closure(seeds, successors):
    seen = set(seeds)
    todo = list(seen)
    while todo:
        for nxt in successors(todo.pop()):
            if nxt not in seen:
                todo.append(nxt)
                seen.add(nxt)
    return seen


def dominant(x, roots):
    while True:
        for a in roots:
            if dot(x, a) < 0:
                x = reflect(x, a)
                break
        else:
            return x


def positive_roots(simple):
    # Generate in the simple-root basis as well, to determine positivity.
    indexed = list(zip(simple, bases(len(simple))))
    def successors(pair):
        x, coeff = pair
        for a, e in indexed:
            yield reflect(x, a), minus(coeff, times(dot(x, coroot(a)), e))
    return sorted(x for x, coeff in closure(indexed, successors) if min(coeff) >= 0)


def coordinates(columns, value):
    """Solve columns @ x = value exactly, or return None outside the span."""
    matrix = [[F(col[i]) for col in columns] + [F(b)] for i, b in enumerate(value)]
    for j in range(len(columns)):
        p = next(i for i in range(j, len(matrix)) if matrix[i][j])
        matrix[j], matrix[p] = matrix[p], matrix[j]
        matrix[j] = times(1 / matrix[j][j], matrix[j])
        for i in range(len(matrix)):
            if i != j:
                matrix[i] = minus(matrix[i], times(matrix[i][j], matrix[j]))
    if any(row[-1] for row in matrix[len(columns):]):
        return None
    return tuple(row[-1] for row in matrix[:len(columns)])


def freudenthal(top, simple, positive):
    """Visit the next height only from actual weights of the preceding height."""
    n = len(top)
    rho = times(F(1, 2), addall(positive, n))
    two_rho_dual = addall((coroot(b) for b in positive), n)
    shifted = plus(top, rho)
    norm = dot(shifted, shifted)
    mult = {top: 1}
    frontier = {top}
    while frontier:
        candidates = {minus(x, a) for x in frontier for a in simple}
        frontier = set()
        for x in candidates:
            shifted_x = plus(x, rho)
            denom = norm - dot(shifted_x, shifted_x)
            if denom <= 0:
                continue
            total = 0
            for a in positive:
                y = plus(x, a)
                # Root strings are intervals; a candidate outside the support
                # can have a gap. Continue to the top height in that case.
                while dot(minus(top, y), two_rho_dual) >= 0:
                    total += dot(y, a) * mult.get(y, 0)
                    y = plus(y, a)
            m = F(2 * total, denom)
            assert m.denominator == 1 and m >= 0, (top, x, m)
            if m:
                mult[x] = int(m)
                frontier.add(x)
    dim = prod(F(dot(shifted, a), dot(rho, a)) for a in positive)
    assert sum(mult.values()) == dim
    return mult


def dual_basis(basic):
    gram = [tuple(dot(x, y) for y in basic) for x in basic]
    out = []
    for e in bases(len(basic)):
        linear = coordinates(gram, e)
        out.append(addall((times(k, b) for k, b in zip(linear, basic)), len(basic[0])))
    return out


def module_case(name, basic, spherical, movers):
    simple = [coroot(x) for x in spherical]
    vals = dual_basis(basic)
    colors = []
    for i, root in enumerate(simple):
        if i not in movers:
            colors.append([])
            continue
        counts = [dot(root, b) for b in basic]
        assert counts.count(1) == 2 and all(v in (0, 1) for v in counts)
        colors.append([v for v, k in zip(vals, counts) if k])
    return name, basic, simple, colors


def framed(m, n):
    l, k = min(m, n), min(m + 1, n)
    units = bases(l + k)
    e, f = units[:l], units[l:]
    E = [addall(e[:i] + f[:i+1], l+k) for i in range(k)]
    E += [addall(e[:i+1] + f[:i+1], l+k) for i in range(l)]
    spherical = [minus(v[i], v[i+1]) for v in [e, f] for i in range(len(v)-1)]
    return module_case(f"K17({m},{n}) canonical open", E, spherical, range(len(spherical)))


def symplectic_tensor(n, m):
    # Three active symplectic coordinates for K6, two for K7/K8.
    active = 3 if n >= 3 else 2
    slots = 3 if active == 3 else min(4, m)
    size = active + slots
    units = bases(size)
    e, f = units[:active], units[active:]
    def w(i, j):
        return addall(e[:i] + f[:j], size)
    E = [w(1, 1), w(2, 2), w(0, 2), w(1, 3), plus(w(2, 3), f[0])]
    a = minus(e[0], e[1])
    if active == 3:
        assert m == 3
        E.insert(2, w(3, 3))
        spherical = [a, minus(e[1], e[2]), plus(e[1], e[2])]
        kn = "K6"
        ordinary = [0, 1]
    else:
        spherical = [a, times(2, e[1])]
        ordinary = [0, 1]
        kn = "K7" if slots == 3 else "K8"
        if slots == 4:
            E.append(w(0, 4))
    for i in range(slots-1):
        ordinary.append(len(spherical))
        spherical.append(minus(f[i], f[i+1]))
    return module_case(f"{kn}(Sp{2*n} x GL{m}) canonical open", E, spherical, ordinary)


def covector_framed(m, n):
    l, k = min(m, n), min(m, n - 1)
    size = l + k + 1
    units = bases(size)
    e, f = units[:l], units[l:]
    E = [addall(e[:i+1] + f[:i], size) for i in range(k)]
    E += [addall(e[:i+1] + f[:i+1], size) for i in range(l)]
    E.append(times(-1, f[-1]))
    spherical = [minus(v[i], v[i+1]) for v in [e, f] for i in range(len(v)-1)]
    movers = list(range(len(spherical)))
    if k < n - 1:
        movers.pop()  # The last wall is f_k - f_n, with nonsimple A support.
    return module_case(f"K18({m},{n}) canonical open", E, spherical, movers)


def alternating_covector(n):
    units = bases(n+1)
    e, t = units[:n], units[-1]
    E = [plus(addall(e[:i], n+1), t) for i in range(1, n-1, 2)]
    E += [addall(e[:i], n+1) for i in range(2, n+1, 2)]
    E += [minus(t, e[-1])]
    spherical = [minus(e[i], e[i+2]) for i in range(n-2-(n % 2))]
    movers = []
    if n % 2:
        movers.append(len(spherical))
        spherical.append(minus(e[-2], e[-1]))
    return module_case(f"K16({n}) canonical open", E, spherical, movers)


def two_columns(kind, n):
    if kind == 19:
        x, y, t, u = bases(4)
        E = [plus(x,t), plus(x,u), addall([x,y,t,u],4), plus(t,u)]
        walls, movers = [minus(x,y), plus(x,y)], [0]
    else:
        x, y, t, f, g = bases(5)
        trace = plus(times(2,t), plus(f,g))
        E = [f, addall([x,t,f],5), addall([x,t,f,g],5), addall([x,y,trace],5), trace]
        walls, movers = [minus(x,y), plus(x,y), minus(f,g)], [0,2]
    return module_case(f"K{kind}({n}) canonical open", E, walls, movers)


def chain_module(kind, m, n):
    # Coordinates for first two positions on each outer factor, middle SL2
    # character, and a scalar character on each symplectic outer factor.
    size = 5 + (kind >= 22) + (kind == 23)
    x, y, z, u, v, *torus = bases(size)
    zero = (0,) * size
    t = torus[0] if kind >= 22 else zero
    q = torus[1] if kind == 23 else zero
    E = [addall(row,size) for row in [[x,t,z], [u,q,z], [x,t,u,q],
                                      [x,y,t,t], [u,v,q,q]]]
    E.extend(times(2, a) for a in torus)
    walls = [minus(x,y), times(2,z), minus(u,v)]
    if kind >= 22:
        walls.append(plus(x,y))
    if kind == 23:
        walls.append(plus(u,v))
    return module_case(f"K{kind}({m},{n}) canonical open", E, walls, [0,1,2])


def rectangular(m, n):
    units = bases(2*m)
    e, f = units[:m], units[m:]
    g = [plus(x,y) for x,y in zip(e,f)]
    E = [addall(g[:i+1],2*m) for i in range(m)]
    walls = [minus(g[i],g[i+1]) for i in range(m-1)]
    return module_case(f"K1({m},{n}) canonical open", E, walls, [])


def alternating(n, with_vector):
    size = n + int(with_vector)
    units = bases(size)
    e = units[:n]
    E = [addall(e[:i],size) for i in range(2,n+1,2)]
    if with_vector:
        E += [plus(addall(e[:i],size), units[-1]) for i in range(1,n+1,2)]
        walls = [minus(e[i],e[i+2]) for i in range(n-2)]
    else:
        walls = [minus(plus(e[i],e[i+1]), plus(e[i+2],e[i+3])) for i in range(0,n-3,2)]
    return module_case(f"K{15 if with_vector else 3}({n}) canonical open", E, walls, [])


def uncolored_samples():
    for m,n in [(1,3), (2,4), (3,3), (3,5)]:
        yield rectangular(m,n)
    for n in [4,5,6,7]:
        yield alternating(n, False)
        yield alternating(n, True)
    for n in [2,4]:
        yield module_case(f"K4({n}) standard symplectic module", [(1,1)], [], [])
        x,y,f,g = bases(4)
        E = [plus(x,f), addall([x,y,f,g],4), plus(f,g)]
        walls = [plus(minus(x,y),minus(f,g)), plus(x,y)]
        yield module_case(f"K5({n}) canonical open", E, walls, [])
    # Effective even-dimensional orthogonal vector action, open norm locus.
    for n in [8,10]:
        yield module_case(f"K9(SO{n}) canonical open", [(1,1),(0,2)], [(2,0)], [])
    # D5 spin and D4 double spin in Bourbaki coordinates, scalar slots last.
    e = bases(6)
    spin = times(F(1,2),addall(e[:5],6))
    E = [plus(spin,e[5]),plus(e[0],times(2,e[5]))]
    yield module_case("K10 Spin10 canonical open", E, [addall(e[1:5],6)], [])
    spin_a = times(F(1,2),minus(addall(e[:3],6),e[3]))
    spin_b = times(F(1,2),addall(e[:4],6))
    E = [plus(spin_a,e[4]), plus(spin_b,e[5]), addall([e[0],e[4],e[5]],6),
         times(2,e[4]),times(2,e[5])]
    walls = [minus(e[0],e[3]),plus(e[0],e[3]),plus(e[1],e[2])]
    yield module_case("K24 Spin8 canonical open", E, walls, [])
    for r in [3,4]:
        e = bases(r+1)
        E = [plus(times(F(1,2),addall(e[:r],r+1)), e[-1]),times(2,e[-1])]
        if r == 4:
            E.insert(1,plus(e[0],times(2,e[-1])))
        walls = [addall(e[r-3:r],r+1)]
        if r == 4:
            walls.insert(0,e[0])
        yield module_case(f"K{r+8} Spin{2*r+1} canonical open", E, walls, [])


def exceptional_samples():
    # E6 as the first six Bourbaki simple roots in the E8 realization.
    unit = bases(9)
    first = times(F(1,2), minus(plus(unit[0],unit[7]),addall(unit[1:7],9)))
    alpha = [first,plus(unit[0],unit[1])]
    alpha += [minus(unit[i],unit[i-1]) for i in range(1,5)]
    om = dual_basis(alpha)
    walls = [addall((times(k,b) for k,b in zip(cs,alpha)),9)
             for cs in [(0,1,1,2,2,2),(2,1,2,2,1,0)]]
    E = [plus(om[0],unit[8]), plus(om[5],times(2,unit[8])), times(3,unit[8])]
    yield module_case("K14 E6 cubic nonzero canonical open", E, walls, [])
    # Rank-one F4/B4 has primitive spherical root omega4 (short dominant root).
    yield "Spin9 in F4 (coordinate on omega4)", [(1,)], [(2,)], [[]]


def check_basis(vectors, label):
    # Exact Gram elimination tests independence and positive definiteness.
    gram = [[F(dot(x, y)) for y in vectors] for x in vectors]
    for i, row in enumerate(gram):
        pivot = row[i]
        if pivot <= 0:
            raise ValueError(f"{label} is dependent (Gram matrix is not positive definite)")
        for lower in gram[i + 1:]:
            factor = lower[i] / pivot
            for j in range(i + 1, len(gram)):
                lower[j] -= factor * row[j]


def validate(lattice, simple, groups):
    if not lattice or not lattice[0]:
        raise ValueError("expected a nonempty eigencharacter lattice basis")
    if len(simple) != len(groups):
        raise ValueError("expected one color group per simple root")
    colors = set(chain.from_iterable(groups))
    ambient_dimension = len(lattice[0])
    if any(len(v) != ambient_dimension for v in chain(lattice, simple, colors)):
        raise ValueError("inconsistent vector dimensions")
    check_basis(lattice, "eigencharacter lattice basis")
    if any(not any(a) for a in simple):
        raise ValueError("zero simple root")
    check_basis(simple, "simple-root basis")
    coroots = [coroot(a) for a in simple]
    for i, a in enumerate(simple):
        for j, h in enumerate(coroots):
            value = F(dot(a, h))
            if value.denominator != 1 or (value != 2 if i == j else value > 0):
                raise ValueError(f"invalid Cartan entry at ({i}, {j}): {value}")
        if any(F(dot(a, b)).denominator != 1 for b in lattice):
            raise ValueError(f"simple root {i} is outside the dual weight lattice")
        coeff = coordinates(lattice, coroots[i])
        if coeff is None or any(v.denominator != 1 for v in coeff):
            raise ValueError(f"simple coroot {i} is outside the eigencharacter lattice")
    if any(F(dot(c, b)).denominator != 1 for b in lattice for c in colors):
        raise ValueError("color is outside the dual weight lattice")
    for i, (a, h, group) in enumerate(zip(simple, coroots, groups, strict=True)):
        members = set(group)
        if len(group) != len(members):
            raise ValueError(f"duplicate color weight in root group {i}")
        for color in colors:
            pairing = dot(color, h)
            # Nonincident Cartan pairings may be negative.
            if max(pairing, 0) != int(color in members):
                raise ValueError(f"incorrect color incidence at root {i}: {color}, pairing {pairing}")
        if any(minus(a, color) not in members for color in group):
            raise ValueError(f"color group {i} is not closed under b -> a_i - b")
    return colors


def verify(case):
    name, lattice, simple, groups = case
    colors = validate(lattice, simple, groups)
    positive = positive_roots(simple)
    n = len(lattice[0])
    two_rho_dual = addall((coroot(b) for b in positive), n)
    D = {dominant(c, simple) for c in colors}
    maxima = set(D)
    for a in D:
        for b in D - {a}:
            diff = coordinates(simple, minus(b, a))
            if diff is not None and all(d >= 0 and d.denominator == 1 for d in diff):
                maxima.discard(a)
    mult = Counter()
    fs = {}
    for x in sorted(maxima):
        dual = dominant(times(-1, x), simple)
        assert dual in maxima
        power = dot(x, two_rho_dual)
        assert F(power).denominator == 1
        fs[x] = 0 if x != dual else (-1 if int(power) % 2 else 1)
        mult.update(freudenthal(x, simple, positive))
    def ascend(x):
        return [y for a in simple if (y := plus(x, a)) in mult]
    p = closure(colors, ascend)
    neg = {times(-1, x) for x in p}
    assert p.isdisjoint(neg) and p | neg == mult.keys()
    actual = {(i, x, minus(x, a)) for i, a in enumerate(simple) for x in p if minus(x, a) in neg}
    expected = {(i, x, minus(x, simple[i])) for i, group in enumerate(groups) for x in group}
    assert actual == expected
    assert all(mult[c] == 1 for c in colors) and 1 not in fs.values()
    assert all(mult[times(-1, x)] == v for x, v in mult.items()) and D == maxima

    def vec(v):
        return [int(t) if F(t).denominator == 1 else str(t) for t in v]
    return dict(case=name, eigencharacter_lattice_basis=list(map(vec,lattice)), simple_roots=list(map(vec, simple)),
                spherical_roots=[vec(coroot(r)) for r in simple],
                two_rho_coroot=vec(two_rho_dual),
                colors_by_root=[[vec(x) for x in g] for g in groups],
                color_translates=[(vec(c), vec(dominant(c, simple)), int(dot(c, two_rho_dual))) for c in sorted(colors)],
                maximal_highest_weights=[(vec(x), fs[x]) for x in sorted(maxima)],
                dimension=sum(mult.values()), weights=[(vec(x), mult[x], "+" if x in p else "-") for x in sorted(mult)],
                crossings=[(i, vec(x), vec(y), min(mult[x], mult[y])) for i,x,y in sorted(actual)])


def cases():
    yield from uncolored_samples()
    yield from exceptional_samples()
    for n in [2, 3, 5]:
        yield f"SO({2*n}) in SO({2*n+1})", [(1,)], [(2,)], [[(1,)]]
    yield "SL3 in G2 (coordinate on the spherical root lattice)", [(1,)], [(2,)], [[(1,)]]
    for n in [3, 4, 7]:
        yield symplectic_tensor(n, 3)
    for m in [3, 4, 5, 7]:
        yield symplectic_tensor(2, m)
    for m, n in [(1, 4), (2, 2), (2, 3), (2, 5), (3, 2), (3, 3), (3, 6), (5, 3)]:
        yield framed(m, n)
        yield covector_framed(m, n)
    for n in [4, 5, 7, 8]:
        yield alternating_covector(n)
    for n in [2, 3, 5]:
        for kind in [19, 20]:
            yield two_columns(kind, n)
    for m, n in [(2, 2), (2, 5), (3, 4), (4, 6)]:
        for kind in [21, 22, 23]:
            yield chain_module(kind, m, n)


def controls():
    # These are character tests only. The adjoint is not asserted to be S_X.
    e = bases(3)
    simple = [minus(e[0], e[1]), minus(e[1], e[2])]
    adj = freudenthal(minus(e[0], e[2]), simple, positive_roots(simple))
    assert len(adj) == 7 and adj[(0, 0, 0)] == 2 and sum(adj.values()) == 8
    # Abstract A2 datum with central twists of the adjoint. This exercises
    # all four assertions with genuinely repeated interior weight spaces.
    e1, e2, e3, z = bases(4)
    a1, a2 = minus(e1,e2), minus(e2,e3)
    top = plus(minus(e1,e3), z)
    groups = [[top,minus(a1,top)], [top,minus(a2,top)]]
    omega = dual_basis([a1,a2,z])
    test = verify(("abstract adjoint pair",omega,[a1,a2],groups))
    assert test["dimension"] == 16
    assert sorted(m for _,m,_ in test["weights"] if m > 1) == [2,2]
    # A shared color keeps both mover labels, and off-incidences may be negative.
    assert dot(groups[0][1], coroot(a2)) == -2
    malformed = [
        (omega, [a1, times(-1, a2)], [[], []], "invalid Cartan entry"),
        (omega, [a1, times(-1, a1)], [[], []], "simple-root basis is dependent"),
        (omega, [times(0, a1)], [[]], "zero simple root"),
        ([omega[0]] * 3, [a1, a2], groups, "eigencharacter lattice basis is dependent"),
        (omega, [a1, a2], [groups[0] + [top], groups[1]], "duplicate color weight"),
        (omega, [a1, a2], [groups[0], groups[1][1:]], "incorrect color incidence"),
        (omega, [a1, a2], [[top], groups[1]], "is not closed under b -> a_i - b"),
    ]
    for lattice, roots, colors, reason in malformed:
        try:
            validate(lattice, roots, colors)
        except ValueError as exc:
            assert reason in str(exc), str(exc)
        else:
            raise AssertionError(f"accepted malformed datum: {reason}")
    b = [(1, -1), (0, 1)]
    m = freudenthal((1, 1), b, positive_roots(b))
    assert m[(0, 0)] == 2 and sum(m.values()) == 10


def load_cases(source):
    def vectors(rows):
        if not isinstance(rows, list) or any(not isinstance(row, list) for row in rows):
            raise ValueError("expected a list of coordinate arrays")
        if any(type(a) not in (int, str) for row in rows for a in row):
            raise ValueError("coordinates must be integers or exact rational strings")
        return [tuple(F(a) for a in row) for row in rows]

    data = json.load(source)
    if not isinstance(data, list):
        raise ValueError("expected an array of case objects")
    for row in data:
        if not isinstance(row, dict) or not isinstance(row.get("case"), str):
            raise ValueError("expected a case object with a string name")
        groups = row["colors_by_root"]
        if not isinstance(groups, list):
            raise ValueError("expected an array of color groups")
        yield (row["case"], vectors(row["eigencharacter_lattice_basis"]),
               vectors(row["simple_roots"]), [vectors(group) for group in groups])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--datum", type=argparse.FileType("r", encoding="utf-8"),
                        help="JSON array; each case needs the lattice, roots and color groups")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions for verification")
    controls()
    try:
        selected = cases() if args.datum is None else load_cases(args.datum)
        records = []
        for case in selected:
            try:
                records.append(verify(case))
            except (ValueError, AssertionError) as exc:
                reason = str(exc) or "character or crossing check failed"
                raise ValueError(f"{case[0]}: {reason}") from exc
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    totals = (len(records), sum(len(r["weights"]) for r in records),
              sum(len(r["crossings"]) for r in records))
    if args.datum is None:
        assert totals == (73, 532, 250), totals
    if args.json:
        print(json.dumps(records, indent=2))
    else:
        for record in records:
            print(record["case"], record["dimension"], len(record["crossings"]))
        count, weights, crossings = totals
        print(f"{count} cases / {weights} weight records / {crossings} crossings; controls passed")
