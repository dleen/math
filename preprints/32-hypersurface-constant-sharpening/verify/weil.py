"""Rigorous standard and tensor archimedean terms (Arb complex ball quadrature)."""

import sys

if sys.flags.optimize:
    raise RuntimeError("Certificate checks require Python assertions enabled")

from flint import arb, acb, ctx
from functools import lru_cache

ctx.prec = 104
PI = arb.pi()
LOG2 = arb(2).log()


class Window:
    """Autocorrelation of cos(pi u) + a cos(3 pi u), |u| <= 1/2."""

    def __init__(self, length, a=0):
        self.length = arb(length)
        self.a = arb(a)
        assert self.length >= arb("0.69") and self.length < 8
        assert self.a >= -arb("0.32") and self.a <= arb("0.32")
        self.coeff = [(1, arb(1))]
        if self.a != 0:
            self.coeff.append((3, self.a))
        self.norm = 1 + self.a**2

    def g(self, x):
        # x is the lag divided by the support length, in [0,1].
        if self.a == 0:
            return (1 - x) * (PI * x).cos() + (PI * x).sin() / PI
        y = 1 - x
        z = acb(0)
        for m, c in self.coeff:
            for n, b in self.coeff:
                for k, j in [(m - n, m + n), (m + n, m - n)]:
                    # y*sinc(k*pi*y/2), in a form entire even at y=0
                    v = y if k == 0 else (PI * k * y / 2).sin() / (PI * k / 2)
                    z += c * b * v * (PI * j * x / 2).cos()
        return z / self.norm

    def H(self, t):
        lag = abs(arb(t))
        if lag >= self.length:
            return arb(0)
        value = (self.g(acb(lag / self.length)) / acb(lag / 2).cosh()).real
        # An input ball can straddle the boundary. Enclose both branches.
        return value if lag < self.length else value.union(arb(0))

    @lru_cache(None)
    def J(self, i):
        L = self.length
        if i >= 4:

            def step(x, _):
                return self.g(x) * (-(i - 2) * L * x / 2).exp()

            return (
                self.J(i - 4)
                - 2 * L * acb.integral(step, 0, 1, abs_tol=arb("1e-20")).real
            )

        # finite part at zero: log(2*pi*L)+Euler+int_0^1 (K(x)-1)/x dx
        def integrand(x, _):
            t = L * x
            return self.g(x) * (-i * t / 2).exp() * L / t.sinh() - 1 / x

        start = arb(2) ** -38
        # |K'| < 100 for 0 <= x <= start and i <= 3. See the paper.
        integral = acb.integral(integrand, start, 1, abs_tol=arb("1e-19")).real
        result = (2 * PI * L).log() + arb.const_euler() + integral + arb(0, 100 * start)
        assert result.is_finite()
        return result

    def theta(self, v, parity, omit_zero=True):
        v = arb(v)
        # J'(u) in [-L/2,0] since t/(2 sinh(t/2)) <= 1.
        # For i >= 200, |J(i)| <= |J(0)| + L*i/2.
        assert v <= 650 and self.J(0).abs_upper() < 5
        num = arb(0)
        den = arb(0)
        for i in range(parity, 200, 2):
            if i == 0 and omit_zero:
                continue
            w = (1 if i == 0 else 2) * (-i * i / (2 * v)).exp()
            den += w
            num += w * self.J(i)
        q = (-(arb(199) ** 2) / (2 * v)).exp()
        # 5+4i <= 5i in tail. Sum over all positive integers via integral.
        return (num + arb(0, 10 * v * q)) / (den + arb(0, 2 * v * q))


if __name__ == "__main__":
    w = Window("0.85", "-0.04")
    assert w.H(0).contains(1)
    for lag in ("1", "1.70", "2"):
        assert w.H(lag) == w.H("-" + lag) == 0
    assert Window("0.875").H("0.875") == 0

    assert w.H(arb("0.85", "0.001")).contains(0)
    assert w.H(LOG2).overlaps(w.H(-LOG2)) and w.H(LOG2) > 0
    print("Weil window normalization, reflection, support and boundary controls pass")
