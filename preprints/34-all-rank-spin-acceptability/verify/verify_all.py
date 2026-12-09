#!/usr/bin/env python3
"""Exact finite certificates for Paper 30. Run with Python 3.12, assertions enabled."""
from collections import Counter
from itertools import permutations, product
from math import gcd


def torus_state(turns):
    """Units of pi/2. Adding 4 to one coordinate multiplies the lift by -1."""
    return tuple(k % 4 for k in turns), sum(k // 4 for k in turns) % 2


def turns_of(state):
    turns, sheet = state
    return (turns[0] + 4 * sheet, *turns[1:])


def flip(turns, positions):
    return tuple(-k if i in positions else k for i, k in enumerate(turns))


def torus_orbits(rank, odd):
    # Type B allows one sign flip. Type D allows two, including in rank two.
    component = {}
    for turns in product(range(4), repeat=rank):
        for sheet in range(2):
            root = turns, sheet
            if root in component:
                continue
            component[root] = root
            pending = [root]
            while pending:
                current = turns_of(pending.pop())
                neighbors = [flip(current, {0} if odd else {0, 1})]
                for i in range(rank - 1):
                    swapped = list(current)
                    swapped[i], swapped[i + 1] = swapped[i + 1], swapped[i]
                    neighbors.append(swapped)
                for neighbor in neighbors:
                    state = torus_state(neighbor)
                    if state not in component:
                        component[state] = root
                        pending.append(state)
    return component


def check_tori():
    for n in range(3, 13):
        m, odd = divmod(n, 2)
        orbit = torus_orbits(m, odd)
        for g, label in orbit.items():
            turns = turns_of(g)
            plus = bool(odd or 0 in g[0])
            minus = 2 in g[0]
            for parity, sign in product(range(2), repeat=2):
                candidate = list(flip(turns, {0} if parity else set()))
                candidate[0] += 4 * sign
                expected = {(0, 0): True, (0, 1): plus and minus,
                            (1, 0): plus, (1, 1): minus}[parity, sign]
                assert (orbit[torus_state(candidate)] == label) == expected
        if not odd:
            assert torus_state((4,) * m) == ((0,) * m, m % 2)
            assert torus_state((-2, *(2,) * (m - 1))) == ((2,) * m, 1)
        print(f"Spin({n}): {4 * len(orbit):,} local Weyl comparisons passed")
        if not odd and m % 2:
            for g, label in orbit.items():
                turns = turns_of(g)
                plus_and_minus = 0 in g[0] and 2 in g[0]
                vector_symmetric = g[0].count(0) == g[0].count(2)
                for exponent in (1, 2, 3):
                    candidate = torus_state(tuple(k + 2 * exponent for k in turns))
                    expected = plus_and_minus and (exponent == 2 or vector_symmetric)
                    assert (orbit[candidate] == label) == expected
            print(f"Spin({n}): {3 * len(orbit):,} order-four center comparisons passed")


def multiply(left, right):
    """Integer Clifford coefficients, with e_i^2 = -1 and sorted generators."""
    terms = Counter()
    for a, x in left.items():
        for b, y in right.items():
            interchanges = sum((b & ((1 << (i + 1)) - 1)).bit_count()
                               for i in range(a.bit_length()) if (a >> i) & 1)
            terms[a ^ b] += x * y * (-1) ** interchanges
    divisor = gcd(*terms.values())
    return {mask: c // divisor for mask, c in terms.items() if c}


def inverse(lift):
    return {mask: c * (-1) ** (mask.bit_count() * (mask.bit_count() + 1) // 2)
            for mask, c in lift.items()}


def power(lift, exponent):
    result = {0: 1}
    for _ in range(exponent):
        result = multiply(result, lift)
    return result


def pin_lift(matrix):
    """Factor a signed permutation into swaps and individual sign reversals."""
    order = list(range(len(matrix)))
    lift = {0: 1}
    for j, (target, sign) in enumerate(matrix):
        i = order.index(target)
        if i != j:
            a, b = order[i], order[j]
            order[i], order[j] = b, a
            lift = multiply({1 << a: 1, 1 << b: -1}, lift)
        if sign == -1:
            lift = multiply({1 << target: 1}, lift)
    return lift


def permutation_sign(perm):
    return (-1) ** sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:])


def real_matrix(perm):
    """Pair complex coordinates i and i+4 by conjugation, then append det."""
    return [(perm[i] % 4, 1) for i in range(4)] + [
        (4 + perm[i] % 4, (-1) ** (perm[i] // 4)) for i in range(4)
    ] + [(8, permutation_sign(perm))]


def diagonal_fiber(n, basis):
    # The source is the entire Spin inverse image of a binary diagonal code.
    # A locally valid character vanishes on the kernel, hence factors through
    # the code. A centralizer preserves each common coordinate-weight space.
    masks = range(1 << len(basis))
    weights = [sum(bit << i for i, bit in enumerate(word)) for word in zip(*basis)]
    words = [sum(((a & weight).bit_count() % 2) << j
                 for j, weight in enumerate(weights)) for a in masks]
    full = (1 << n) - 1
    assert all(word.bit_count() % 2 == 0 for word in words)
    valid = set()
    for parity, char in product(range(2), masks):
        conditions = []
        for a, word in enumerate(words):
            sign = (a & char).bit_count() % 2
            condition = {(0, 0): True, (0, 1): 0 < word < full,
                         (1, 0): word < full, (1, 1): word > 0}[parity, sign]
            diagonal_exists = any((b.bit_count() % 2, (b & word).bit_count() % 2)
                                  == (parity, sign) for b in range(1 << n))
            assert condition == diagonal_exists
            conditions.append(condition)
        if all(conditions):
            valid.add((parity, char))
    volume_pairs = set()
    for b in range(1 << n):
        commutator = 0
        for j, weight in enumerate(weights):
            if (b >> j) & 1:
                commutator ^= weight
        volume = {b: 1}
        for a, word in enumerate(words):
            conjugated = multiply(multiply(volume, {word: 1}), inverse(volume))
            assert conjugated == {word: (-1) ** ((a & commutator).bit_count() % 2)}
        volume_pairs.add((b.bit_count() % 2, commutator))
    assert volume_pairs <= valid
    # Block permutation centralizers give the same sign/parity generators.
    by_weights = {(0, 0)}
    for w in set(weights):
        by_weights |= {(a ^ 1, b ^ w) for a, b in by_weights}
    assert volume_pairs == by_weights
    print(f"Spin({n}) diagonal source: |L|={len(valid)}, |D|={len(volume_pairs)}, "
          f"|L/D|={len(valid) // len(volume_pairs)}")
    return len(valid) // len(volume_pairs)


class PrimeSquare:
    def __init__(self, p):
        self.p = p
        self.elements = list(product(range(p), repeat=2))
        self.nonsquare = next(d for d in range(1, p) if pow(d, (p - 1) // 2, p) == p - 1)

    def add(self, x, y):
        return tuple((a + b) % self.p for a, b in zip(x, y))

    def mul(self, x, y):
        a, b = x
        c, d = y
        return (a * c + self.nonsquare * b * d) % self.p, (a * d + b * c) % self.p

    def pow(self, x, k):
        out = (1, 0)
        for _ in range(k):
            out = self.mul(out, x)
        return out

    def trace(self, x):
        return 2 * x[0] % self.p


def cycles(perm):
    remaining = set(range(len(perm)))
    while remaining:
        i = min(remaining)
        cycle = []
        while i in remaining:
            remaining.remove(i)
            cycle.append(i)
            i = perm[i]
        yield cycle


def check_spin9(p, positive):
    field = PrimeSquare(p)
    zeta = next(z for z in field.elements if field.pow(z, 4) == (p - 1, 0))
    weights = [field.pow(zeta, i) for i in range(8)]
    assert len(set(weights)) == 8
    assert all(field.add(weights[i], weights[i + 4]) == (0, 0) for i in range(4))
    t = pin_lift(real_matrix([(i + 1) % 8 for i in range(8)]))
    f = pin_lift(real_matrix([(p * i) % 8 for i in range(8)]))
    assert power(t, 8) == {0: 1}
    assert multiply(multiply(f, t), inverse(f)) == power(t, p)
    assert all(mask.bit_count() % 2 == 0 for mask in (*t, *f))
    failures = []
    checks = 0
    even_source_orbits = []
    remaining = set(range(8))
    proper_perms = [[(a + p ** b * i) % 8 for i in range(8)]
                    for a, b in product(range(8), range(2))
                    if permutation_sign([(a + p ** b * i) % 8 for i in range(8)]) == 1]
    while remaining:
        v = min(remaining)
        orbit = {perm[v] for perm in proper_perms}
        even_source_orbits.append(orbit)
        remaining.difference_update(orbit)
    for a, b in product(range(8), range(2)):
        perm = [(a + p ** b * i) % 8 for i in range(8)]
        chi = permutation_sign(perm)
        if b == 0 or chi == -1:
            continue
        for x in field.elements:
            checks += 1
            # A weighted cycle of length d has characteristic polynomial
            # X^d - exp(2pi*i*cycle_exponent/p). Since p is odd, -1 occurs
            # precisely when d is even and cycle_exponent is zero mod p.
            if not any(len(c) % 2 == 0 and
                       sum(field.trace(field.mul(x, weights[i])) for i in c) % p == 0
                       for c in cycles(perm)):
                failures.append((a, b, x))
    assert bool(failures) != positive
    assert permutation_sign([(i + 1) % 8 for i in range(8)]) == -1
    # W_F sign group is generated by chi and lambda. L contains both exactly
    # when the additional cosets pass. One trivial line gives a parity in D
    # and keeps the sign quotient. Dimensions and determinant are bit vectors.
    for columns, expected_kernel in (([(1, 1), (0, 1)], 1),
                                     ([(1, 1), (0, 1), (1, 0)], 2)):
        counts = Counter()
        for bits in product(range(2), repeat=len(columns)):
            counts[tuple(sum(bit * col[j] for bit, col in zip(bits, columns)) % 2
                         for j in range(2))] += 1
        assert counts[0, 0] == expected_kernel
        assert len(counts) == 4
    if p == 3:
        assert [len(orbit) for orbit in even_source_orbits] == [8]
    elif p == 5:
        assert [len(orbit) for orbit in even_source_orbits] == [4, 4]
        for orbit in even_source_orbits:
            ordered = sorted(orbit)
            assert permutation_sign([ordered.index((i + 2) % 8) for i in ordered]) == -1
    print(f"Spin(9) p={p}: exact tame lift, {checks} required wild-coset checks, "
          f"{len(failures)} failures" + (f", first {failures[0]}" if failures else ""))


def check_spin9_residue_seven():
    q = 7
    # A primitive 64th root is in F_(7^8). Its Frobenius orbit is eight
    # distinct weights, opposition is the fourth Frobenius, and b^48
    # has order four. Exponents model this exactly without a field scan.
    weights = [pow(q, i, 64) for i in range(8)]
    assert len(set(weights)) == 8
    assert all((weights[i + 4] - weights[i]) % 64 == 32 for i in range(4))
    assert 64 // gcd(64, q * q - 1) == 4
    shift = lambda i: 2 if i % 2 == 0 else -2
    assert all((weights[(i + shift(i)) % 8] - weights[i]) % 64 == 48
               for i in range(8))
    vector_t = real_matrix([(i + shift(i)) % 8 for i in range(8)])
    vector_t = [(target, -sign if target < 8 else sign) for target, sign in vector_t]
    t = pin_lift(vector_t)
    f = pin_lift(real_matrix([(i + 1) % 8 for i in range(8)]))
    assert power(t, 4) == {0: 1}
    assert multiply(multiply(f, t), inverse(f)) == power(t, q % 4)
    for a, k in product((1, 3), range(4)):
        perm = [(i + 2 * k + a * shift(i)) % 8 for i in range(8)]
        assert any(len(c) % 2 == 0 and
                   all((i + 4) % 8 in c for i in c)
                   for c in cycles(perm))
    print("Spin(9) q=7: alternate tame lift and all 8 required cosets passed")


def check_power_of_two_cycles():
    for d in (8, 16, 32, 64):
        checked = 0
        for q in range(3, d - 1, 2):
            multiplier = q
            while True:
                for offset in range(d):
                    # An even permutation is the part of the witness-negative
                    # coset where the determinant line does not help.
                    if (offset + (multiplier - 1) // 2) % 2:
                        continue
                    perm = [(multiplier * i + offset) % d for i in range(d)]
                    assert permutation_sign(perm) == 1
                    assert any(len(c) % 2 == 0 and
                               all((i + d // 2) % d in c for i in c)
                               for c in cycles(perm))
                    checked += 1
                multiplier = multiplier * q * q % d
                if multiplier == q:
                    break
        for a in range(1, d // 2, 2):
            for k in range(d // 2):
                perm = [(i + 2 * k + a * (2 if i % 2 == 0 else -2)) % d
                        for i in range(d)]
                assert any(len(c) % 2 == 0 and
                           all((i + d // 2) % d in c for i in c)
                           for c in cycles(perm))
                checked += 1
        print(f"Spin({d + 1}) odd residue: {checked:,} affine cycle cases passed")


def check_dyadic_codes():
    for d in (8, 12, 16):
        # (x+1)^2 and (x+1)^3 divide x^d+1. Signs in the square ideal
        # have even weight and even derivative at 1. The cubic ideal
        # has one further binary condition, its second Hasse derivative.
        derivative1, derivative2 = (
            sum(((i >> j) & 1) << i for i in range(d)) for j in range(2)
        )
        negative = [m for m in range(1 << d)
                    if m.bit_count() % 2 == 0
                    and (m & derivative1).bit_count() % 2 == 0
                    and (m & derivative2).bit_count() % 2 == 1]
        assert len(negative) == 2 ** (d - 3)
        for step in range(0, d, 2):
            cycle_masks = [sum(1 << i for i in c) for c in
                           cycles([(i + step) % d for i in range(d)])]
            even_cycle = (d // len(cycle_masks)) % 2 == 0
            for word in negative:
                signs = {(word & mask).bit_count() % 2 for mask in cycle_masks}
                assert 0 in signs and (even_cycle or 1 in signs)
        print(f"Spin({d + 1}) dyadic code: {len(negative):,} witness-negative words")


def replay_input_checks():
    check_tori()
    assert diagonal_fiber(6, [(1, 1, 0, 0, 1, 1), (0, 0, 1, 1, 1, 1)]) == 1
    assert diagonal_fiber(10, [(1, 1, 0, 0, 1, 1, 0, 0, 0, 0),
                               (0, 0, 1, 1, 1, 1, 0, 0, 0, 0)]) == 1
    check_spin9(3, positive=True)
    check_spin9(5, positive=True)
    check_spin9(7, positive=False)
    check_spin9_residue_seven()
    check_power_of_two_cycles()
    check_dyadic_codes()


def spin8_certificate(name, t_perm, f_perm, orbits, q_mod_four, wild_cases=None):
    """A line and its conjugate have labels i and i+4. Work on the eight-space."""
    t = pin_lift(real_matrix(t_perm)[:8])
    f_axes = real_matrix(f_perm)[:8]
    f = pin_lift(f_axes)
    unit = {0: 1}
    assert permutation_sign(t_perm) == permutation_sign(f_perm) == 1
    assert all((perm[i] + 4) % 8 == perm[(i + 4) % 8]
               for perm in (t_perm, f_perm) for i in range(8))
    adjusted = False
    if multiply(multiply(f, t), inverse(f)) != power(t, q_mod_four):
        assert len(orbits) == 2
        first = set(orbits[0])
        f_axes = [(target, -sign if target in first else sign) for target, sign in f_axes]
        f = pin_lift(f_axes)
        adjusted = True
    assert all(mask.bit_count() % 2 == 0 for lift in (t, f) for mask in lift)
    assert power(t, 4) == unit
    assert multiply(multiply(f, t), inverse(f)) == power(t, q_mod_four)
    generated = {tuple(range(8))}
    frontier = list(generated)
    while frontier:
        perm = frontier.pop()
        for gen in (t_perm, f_perm):
            nex = tuple(gen[i] for i in perm)
            if nex not in generated:
                frontier.append(nex)
                generated.add(nex)
    assert len(generated) == 8
    assert {frozenset(p[i] for p in generated) for i in range(8)} == set(map(frozenset, orbits))
    if len(orbits) == 1:
        assert power(f, 2) == power(t, 2) == power(multiply(t, f), 2) != unit
    columns = [(len(o) % 2, permutation_sign([t_perm[i] for i in sorted(o)]) < 0,
                permutation_sign([f_perm[i] for i in sorted(o)]) < 0) for o in orbits]
    image = Counter()
    for bits in product(range(2), repeat=len(columns)):
        image[tuple(sum(b*c[i] for b, c in zip(bits, columns)) % 2 for i in range(3))] += 1
    assert image[0, 0, 0] == 2  # empty and total, hence both spin fibers are central
    assert (0, 0, 1) not in image
    perm = list(f_perm)
    active = []
    for _ in range(4):
        paired = [c for c in cycles(perm) if len(c) % 2 == 0 and
                  all((i+4) % 8 in c for i in c)]
        assert paired  # identically zero exponent for EVERY wild translate
        active.append(list(perm))
        perm = [t_perm[i] for i in perm]
    print(f"Spin(8) {name}: Clifford tame relation, twist on first block={adjusted}, "
          f"orbits={list(map(len, orbits))}, centralizer order=4, unramified witness")
    return active, adjusted


def check_all_spin8():
    # Left quaternion multiplication on 1,i,j,k,-1,-i,-j,-k.
    qt = [1, 4, 3, 6, 5, 0, 7, 2]
    qf = [2, 7, 4, 1, 6, 3, 0, 5]
    quaternion, adjust_q = spin8_certificate("q=3 mod 4", qt, qf, [range(8)], 3)
    first = [0, 1, 4, 5]
    second = [2, 3, 6, 7]
    st, sf = list(range(8)), list(range(8))
    for block in (first, second):
        for j, i in enumerate(block):
            st[i] = block[(j+1) % 4]
            sf[i] = block[(j + (2 if block == second else 0)) % 4]
    split, adjust_s = spin8_certificate("q=1 mod 4", st, sf, [first, second], 1)
    # Independently specialize the trace pairing in F_(p^2) at representative primes.
    for p in (3, 5, 7, 13, 17):
        k = PrimeSquare(p)
        z = next(x for x in k.elements if k.pow(x, 2) == (p-1, 0))
        if p % 4 == 1:
            b = (0, 1)
            weights = [(0, 0)] * 8
            for block, c in ((first, (1, 0)), (second, b)):
                for j, i in enumerate(block):
                    weights[i] = k.mul(c, k.pow(z, j))
            tame, frob, active, adjusted = st, sf, split, adjust_s
            frob_scale = (1, 0)
        else:
            c = next(x for x in k.elements if k.pow(x, p+1) == (p-1, 0))
            weights = [(1, 0), z, c, k.mul(z, c)]
            weights += [((-x) % p, (-y) % p) for x, y in weights]
            tame, frob, active, adjusted = qt, qf, quaternion, adjust_q
            frob_scale = c
        assert len(set(weights)) == 8
        assert all(weights[tame[i]] == k.mul(z, w) and
                   weights[frob[i]] == k.mul(frob_scale, k.pow(w, p))
                   for i, w in enumerate(weights))
        assert all(k.add(weights[i], weights[(i+4) % 8]) == (0, 0) for i in range(8))
        for perm in active:
            for x in k.elements:
                signs = set()
                for c in cycles(perm):
                    exponent = sum(k.trace(k.mul(x, weights[i])) for i in c) % p
                    if exponent == 0:
                        neg = adjusted and c[0] in first
                        signs.add(-1 if neg else 1)
                        if len(c) % 2 == 0:
                            signs.update((-1, 1))
                assert signs == {-1, 1}
        print(f"  q={p}: {len(active)*len(k.elements)} corrected wild translates passed")


def check_exceptional_pairs():
    vectors = list(product(range(3), repeat=3))
    pairs = {(u, v) for u in vectors for v in vectors}
    group_size = 0
    for a, b, c in product(vectors, repeat=3):
        det = sum(a[i] * (b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
                  for i in range(3))
        if det % 3 != 1:
            continue
        group_size += 1
        fixed = [v for v in vectors if all((sum(u*w for u, w in zip(row, v)) + v[i]) % 3 == 0
                                            for i, row in enumerate((a, b, c)))]
        assert len(fixed) < 27
        pairs.difference_update(product(fixed, repeat=2))
    assert group_size == 5616 and not pairs
    print("SL3(3): all 729 ordered pairs inverted, no inverter on a basis")


def check_so10():
    # Character lattice (Z/4)^2 plus an integral norm exponent.
    weights = [(1,0,0), (0,1,0), (1,1,0), (0,0,1), (0,0,0)]
    def total(i, s, j, t):
        x = [s*a+t*b for a, b in zip(weights[i], weights[j])]
        return (x[0]%4, x[1]%4, x[2])
    roots = [(i,s,j,t) for i in range(5) for j in range(i+1,5)
             for s,t in product((1,-1), repeat=2)]
    assert all(total(*r) != (0,0,0) for r in roots)
    assert {r for r in roots if total(*r) == (0,0,1)} == {(3,1,4,1),(3,1,4,-1)}
    isotropy = 0
    for perm in permutations(range(5)):
        for signs in product((1,-1), repeat=5):
            if signs.count(-1) % 2 == 0:
                isotropy += all(total(j, s, 0, 0) == weights[i]
                                for i, (j,s) in enumerate(zip(perm, signs)))
    assert isotropy == 1
    for a,b in product(range(4), repeat=2):
        assert any(x % 2 == 0 for x in (a,b,a+b))
    print("SO(10): 40 roots, 1920 Weyl elements, two norm roots, torus centralizer")


def check_finer_c4_grid():
    # Sixths of a turn distinguish primitive sixth and third roots. This
    # catches a false 'equal +/- multiplicities alone' test on the quarter grid.
    m, den = 3, 12
    cases = rejected = 0
    for turns in product(range(den), repeat=m):
        multiplicities = Counter(v % den for t in turns for v in (t, -t))
        paired = all(multiplicities[i] == multiplicities[(i+den//2)%den] for i in range(den))
        expected = bool(multiplicities[0] and multiplicities[den//2] and paired)
        matches = set()
        for perm in permutations(turns):
            for signs in ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)):
                diff = [s*t - u - den//2 for t,s,u in zip(perm,signs,turns)]
                if all(d % den == 0 for d in diff):
                    matches.add(sum(d//den for d in diff) % 2)
        assert (0 in matches) == (1 in matches) == expected
        rejected += bool(multiplicities[0] == multiplicities[den//2] != 0 and not paired)
        cases += 1
    assert rejected
    print(f"C4 full-spectrum test: {cases} twelfth-grid states, {rejected} false shortcuts rejected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    replay_input_checks()
    check_all_spin8()
    check_exceptional_pairs()
    check_so10()
    check_finer_c4_grid()
