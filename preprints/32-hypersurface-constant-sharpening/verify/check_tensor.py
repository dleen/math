"""Two finite cubic controls, using exact primitive weights and their tensor square."""

from math import comb
from flint import arb, acb, fmpz
from lower import Window, standard, tensor, pole_upper, prime_powers


def control(n, std):
    # The cubic Jacobian ring polynomial is exactly (1+t)^n.
    h = {
        i: fmpz(comb(n, (n - 3 * i) // 2))
        for i in range(-n, n + 1, 2)
        if 0 <= n - 3 * i <= 2 * n
    }
    beta = sum(h.values())
    assert beta == (2**n + (-1) ** n * 2) // 3
    end = {}
    for i, a in h.items():
        for j, b in h.items():
            end[i - j] = end.get(i - j, 0) + a * b
    assert sum(end.values()) == beta**2
    g = Window("5.5", "-0.13")

    def mean(w, rows, total, skip_zero):
        return sum(
            (2 if i else 1) * arb(rows[i]) / arb(total) * w.J(i)
            for i in sorted(rows)
            if i > 0 or (i == 0 and not skip_zero)
        )

    e = mean(std, h, beta, True)
    t = mean(g, end, beta**2, False)
    p = n % 2
    cap = sum(
        x * x
        for i, x in h.items()
        if i >= 0 and (i >= 11 and i != 13 if p else i == 0 or i >= 22)
    )
    pole = arb(cap) / arb(beta**2)
    v = arb(n) / 9
    assert e > standard(std, v, v, p)
    assert t > tensor(g, v, v)
    assert pole < pole_upper(v, v, p)
    cs = prime_powers(std)
    cr = prime_powers(g)
    deficit = e - (0 if p else arb(h[0]) / arb(beta)) * sum(cs.values())
    margin = (
        t
        + deficit**2 / sum(c * c / cr[q] for q, c in cs.items())
        - pole * 4 * g.length * acb.integral(lambda x, _: g.g(x), 0, 1).real
    )
    assert deficit > 0 and margin > 0
    print(
        "cubic",
        n,
        "standard",
        e.str(10),
        "tensor",
        t.str(10),
        "pole ratio <=",
        pole.str(10),
        "margin",
        margin.str(10),
    )


if __name__ == "__main__":
    control(2577, Window("1.20", "0.08"))
    control(2250, Window("1.25", "0.07"))
