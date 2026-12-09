"""Uniform interval certificates. Every margin is a lower bound on a quantity
which the relevant explicit formula forces to be nonpositive."""

from math import isqrt

from flint import acb, arb

from weil import LOG2, PI, Window


def prime_powers(w):
    out = {}
    for p in range(2, 3000):
        # L<8, so exp(L)<3000. Entries outside the support contribute zero.
        if any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            continue
        logp = arb(p).log()
        j = 1
        while j * logp < w.length:
            out[p**j] = 2 * w.H(j * logp) * logp / arb(p**j).sqrt()
            assert out[p**j] > 0
            j += 1
        if (j * logp - w.length).contains(0):
            assert j == 1 and p == 2 and w.length.str() == LOG2.str()
    return out


def eta(v):
    return 1 / (15 * v) + 64 / (945 * v * v) + arb("1e-12")


def central(v):
    return (2 / (PI * v)).sqrt()


def standard(w, lo, hi, p):
    T = w.theta(hi, p)
    assert T > 0
    if p:
        return T - eta(lo) / 2
    assert w.J(0) > 0 and w.J(2) > 0
    return (1 - central(lo)) * T - PI * eta(lo) / 4 - arb("1e-12")


def pole_upper(lo, hi, p):
    # Group constituents by their largest doubled weight. CL Theorem F.
    indices = range(11 if p else 22, 201, 2)
    leading = 1 if p == 0 else 0
    s = leading + sum((-arb(i * i) / hi).exp() for i in indices if i != 13)
    tail = hi / 398 * (-(arb(199) ** 2) / hi).exp()  # Gaussian tail integral
    # Poisson normalizer differs from sqrt(pi*v/2) by a relative < 1e-100.
    return 2 / (PI * lo) * (s + tail) * (1 + arb("1e-99")) + eta(lo)
    # Sum differences of squares bounded by sup |mu-gamma| times
    # sum(mu+gamma) <= 2. Fourier inversion gives sup <= eta/2.


def tensor(w, lo, hi):
    # Convolution difference in star norm <= 2 eta. Gaussian convolution
    # agrees with the even lattice Gaussian up to the Poisson parity factor.
    return w.theta(2 * hi, 0, False) - PI * eta(lo) / 2 - arb("1e-15")


def sweep(name, p, start, end, w, method, rwin=None, step=2):
    costs = prime_powers(w)
    S = sum(costs.values())
    if rwin:
        rs = prime_powers(rwin)
        denom = sum(c * c / rs[q] for q, c in costs.items())
        twice_phi = 4 * rwin.length * acb.integral(lambda x, _: rwin.g(x), 0, 1).real
    worst = None
    for lower in range(start, end, step):
        lo = arb(lower) / 3
        hi = arb(min(end, lower + step)) / 3
        F = standard(w, lo, hi, p)
        if method == "standard":
            m = F - S
        elif method == "geometry":
            q = 0 if p else central(lo)
            m = F - q * S - sum(c for k, c in costs.items() if k >= 4) - arb("1e-20")
        else:
            assert method == "tensor"
            D = F - (0 if p else central(lo) * S)
            assert D > 0
            m = tensor(rwin, lo, hi) + D**2 / denom - twice_phi * pole_upper(lo, hi, p)
        if worst is None or worst[0] > m.lower():
            worst = (m.lower(), lower)
        assert m > 0, (name, lower, m)
    print(name, "R <=", end, "minimum certified margin", worst, flush=True)


if __name__ == "__main__":
    for p, end in [(1, 685), (0, 575)]:
        sweep(
            "support log2 parity " + str(p),
            p,
            661 if p else 555,
            end,
            Window(LOG2, "-0.13"),
            "standard",
        )
    sweep("odd purity and HW", 1, 661, 770, Window("0.85", "-0.04"), "standard")
    sweep("even geometric HW", 0, 555, 900, Window("1.52", "-0.04"), "geometry")
    R = Window("5.5", "-0.13")
    sweep("odd automorphic tensor", 1, 770, 855, Window("1.15", "0.07"), "tensor", R)
    sweep("even automorphic tensor", 0, 555, 750, Window("1.25", "0.07"), "tensor", R)

    sweep(
        "odd purity and HW extension",
        1,
        770,
        772,
        Window("0.85", "-0.04"),
        "standard",
        step=1,
    )
    sweep(
        "even geometric HW extension",
        0,
        900,
        907,
        Window("1.55", "-0.04"),
        "geometry",
        step=1,
    )
    sweep("odd geometric HW", 1, 661, 1100, Window("1.7", "-0.04"), "geometry")
    sweep(
        "odd automorphic tensor extension",
        1,
        855,
        859,
        Window("1.20", "0.08"),
        "tensor",
        R,
        step=1,
    )
    sweep(
        "even automorphic tensor extension",
        0,
        750,
        751,
        Window("1.25", "0.07"),
        "tensor",
        R,
        step=1,
    )
