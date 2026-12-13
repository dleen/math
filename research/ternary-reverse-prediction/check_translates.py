"""Finite checks of the translated history argument in characteristic two.

Bit i in an integer denotes the coefficient of z^i. All exponents used for
the direct binomial checks are small. Only the rank witness uses F_4.
"""

from math import comb


def translated(exponents):
    """Expand each (1+z)^e + 1 by ordinary integer binomial coefficients."""
    result = 0
    for e in exponents:
        for j in range(1, e + 1):
            result ^= (comb(e, j) & 1) << j
    return result


def hasse(poly, r):
    return sum(((poly >> j) & comb(j, r) & 1) << (j-r)
               for j in range(r, poly.bit_length()))


def multiplication(a, b):
    # F_4 = F_2[u] / (u^2 + u + 1).
    product = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return product ^ (7 if product & 4 else 0)


def power(b, r):
    out = 1
    while r:
        if r & 1:
            out = multiplication(out, b)
        b = multiplication(b, b)
        r >>= 1
    return out


def rank(rows):
    rows = [row[:] for row in rows]
    pivot = 0
    for col in range(len(rows[0])):
        other = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if other is None:
            continue
        rows[other], rows[pivot] = rows[pivot], rows[other]
        inverse = power(rows[pivot][col], 2)
        rows[pivot] = [multiplication(a, inverse) for a in rows[pivot]]
        for i in range(pivot+1, len(rows)):
            rows[i] = [a ^ multiplication(rows[i][col], b)
                       for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def check():
    hits = 0
    for seed in range(1, 66, 2):
        x, t = seed, 0
        exponents = []
        while (x << t) <= 512:
            r = 1 << t
            exponents.append(x*r)
            if x % 4 == 3 and x >= 7:
                defect = sum(1 << e for e in exponents) ^ translated(exponents)
                assert hasse(defect, r).bit_length() - 1 == r*(x-3)
                hits += 1
            x = 3*x+1
            g = (x & -x).bit_length() - 1
            x >>= g
            t += g
    assert hits
    print(f"{hits} isolated Hasse leading coefficients matched")

    # A late odd visit realized by a positive start. Three selectable low
    # bits at positions 1, 2, 3 of 255 give all three nonzero-center equations.
    # Incoming odd predecessor = (2*255-1)/3 is not integral, so instead
    # use 191, with odd predecessor (2*191-1)/3 = 127.
    x = 191
    assert 3*127 + 1 == 2*x
    rows = []
    for b in range(4):
        row = []
        for deletion in (0, 4, 8, 12):
            degree = 2*(x-1) - deletion
            value = 0
            for e in (127, 2*x):
                if e >= degree+2 and comb(e, 2)*comb(e-2, degree) % 2:
                    value ^= power(b, e-2-degree)
            row.append(value)
        rows.append(row)
    assert rank(rows) == 4
    print("four-center Hasse matrix has rank four at the odd edge 127 -> 191")


if __name__ == '__main__':
    check()
