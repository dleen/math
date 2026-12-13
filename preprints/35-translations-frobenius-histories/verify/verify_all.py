#!/usr/bin/env python3
"""Exact finite controls for translations and finite degrees in Paper 35."""

from math import comb, gcd, lcm


def step(y):
    return (3 * y + 1) // 2 if y & 1 else y // 2


def gap_witness(x):
    """Input x is the odd successor on a gap of one. Return source and submask."""
    j = x.bit_length() - 1
    s = (1 << j) + 1
    if j & 1:
        return x, s
    bits = [1 << i for i in range(1, j) if x >> i & 1]
    for bit in bits:
        if bit % 3 == 1:
            return x, s + bit
    if len(bits) >= 2:
        return x, s + bits[0] + bits[1]
    assert x == s
    return (2 * x - 1) // 3, (1 << (j - 1)) + 1


def check_translates():
    for x in range(5, 1 << 17, 6):
        source, s = gap_witness(x)
        assert source == x or 3 * source + 1 == 2 * x
        assert s & 1 and s % 3 == 0 and s & source == s and 2 * s > x
    # The nonzero elements of F4 are 1, w, w+1. Their powers cycle modulo 3.
    for e in range(1, 193):
        for u in range(1, e + 1):
            if not comb(e, u) & 1:
                continue
            triple = 1 ^ (1, 2, 3)[(e - u) % 3] ^ (1, 3, 2)[(e - u) % 3]
            assert triple == int((e - u) % 3 == 0)
            if e % 3 and u % 3 == 0:
                assert not triple
    witnesses = 0
    for seed in range(1, 1025):
        x, events = seed, []
        for t in range(1024):
            if x & 1:
                events.append((t, x))
            if x == 1:
                break
            x = step(x)
        assert x == 1
        for (a, y), (b, x) in zip(events, events[1:]):
            if b != a + 1:
                continue
            source, s = gap_witness(x)
            j = b if x == source else a
            target = s << j
            # At b=1, Lucas' criterion counts all contributing odd events.
            hits = [i for i, state in events if (state << i) & target == target]
            assert hits == [j] and target % 3 == 0
            witnesses += 1
    print(f'Translate triples over F4 and {witnesses:,} isolated gap witnesses passed')


def rank(vectors):
    basis = {}
    for n in vectors:
        while n:
            j = n.bit_length()
            if j not in basis:
                basis[j] = n
                break
            n ^= basis[j]
    return len(basis)


def power_table(degree):
    """Find a binary polynomial for which X generates every nonzero element."""
    size = 1 << degree
    assert 1 <= degree <= 12
    for polynomial in range(size + 1, 2 * size, 2):
        t = 1
        powers = []
        for _ in range(size - 1):
            powers.append(t)
            t = t << 1
            if t >= size:
                t ^= polynomial
            if t == 1:
                break
        if len(powers) == size - 1 and t == 1:
            assert len(set(powers)) == size - 1
            return powers
    raise ArithmeticError(degree)


def character_rank(lap, h, ell, powers):
    """Enumerate the centers. Reduce each Artin-Schreier image on odd rays."""
    size = len(powers)
    width = lcm(h, ell)
    period = size // (2**h - 1)
    vectors = []
    for beta in range(0, size, size // (2**ell - 1)):
        for a in range(h):
            col = 0
            for clock, tag in lap:
                for u in range(3, tag + 1, 3):
                    if not comb(tag, u) % 2:
                        continue
                    # Before reduction the exponent is u*2^clock.
                    n = u << clock
                    coefficient = a * period + ((tag - u) << clock) * beta
                    while n % 2 == 0:
                        n //= 2
                        coefficient = (coefficient + (coefficient % 2) * size) // 2
                    col ^= powers[coefficient % size] << (width * n)
            vectors.append(col)
    return rank(vectors)


def cyclic_rank(lap, h, ell):
    """Expand the fixed matrix with T acting as a cyclic shift of m slots.

    Use embedding columns for the alpha basis. All entries then lie in F2.
    """
    g = gcd(h, ell)
    m = ell // g
    rows = {}
    maxbits = 0
    for t, tag in lap:
        sub = tag
        while sub:
            if sub % 3 == 0:
                j = (sub & -sub).bit_length() - 1
                s = sub >> j
                diff = tag - sub
                v = (diff & -diff).bit_length() - 1
                d = diff >> v
                maxbits = max(maxbits, d.bit_length())
                for r in range(h):
                    p = (r - t - j) % h
                    offset, u = divmod(r + v - j, g)
                    for block in range(m):
                        row = (s, r, block)
                        col = ((d * h + p) * g + u) * m + (block + offset) % m
                        rows[row] = rows.get(row, 0) ^ (1 << col)
            sub = (sub - 1) & tag
    return rank(rows.values()), 2 * maxbits


def check_degrees():
    # Formal tags exercise the field algebra. These are not positive cycles.
    examples = [(2, [(0, 7)]), (3, [(0, 7), (2, 11)]),
                (4, [(0, 5), (1, 13), (3, 23)]), (2, [(0, 19), (1, 25)])]
    tables = {}
    cases = 0
    for h, lap in examples:
        for ell in range(1, 13):
            degree = lcm(h, ell)
            if degree > 12:
                continue
            if degree not in tables:
                tables[degree] = power_table(degree)
            d = character_rank(lap, h, ell, tables[degree])
            if lap == [(0, 7)]:
                assert d == degree - gcd(3, degree)
            predicted, threshold = cyclic_rank(lap, h, ell)
            if ell >= threshold:
                assert d == predicted, (lap, h, ell, predicted, d)
                cases += 1
    assert cases >= 10
    print('Trace and cyclic ranks agree on', cases, 'formal examples above threshold')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('These checks require assertions')
    check_translates()
    check_degrees()
