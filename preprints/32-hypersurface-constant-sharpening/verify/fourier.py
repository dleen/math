"""Certified finite Fourier coefficient extraction and grouping in inverse degree."""

import sys

if sys.flags.optimize:
    raise RuntimeError("Certificate checks require Python assertions enabled")

from flint import arb, ctx
from functools import lru_cache
from fractions import Fraction

ctx.prec = 104
PI = arb.pi()


def ball(x):
    return arb(x.numerator) / x.denominator if isinstance(x, Fraction) else arb(x)


class Functional:
    # E[price(|i|)] where price outside the given mapping is constant.
    def __init__(self, prices, default, K, J):
        self.K, self.J = K, J
        self.default = default
        delta = {i: (p - default) * (2 if i else 1) for i, p in prices.items()}
        self.b = [
            sum(v * (PI * (i * j) / K).cos() for i, v in delta.items()) / K
            for j in range(J)
        ]
        self.tail = sum(abs(v) for v in delta.values()) / arb(K)

    @lru_cache(4096)
    def lobes(self, u):
        t = ball(u)
        xx = [PI * j / self.K for j in range(1, self.J + 1)]
        if not u:
            return tuple(x.sinc() for x in xx)
        return tuple(((1 - t) * x).sinc() / (t * x).sinc() for x in xx)

    def value(self, n, lo, hi):
        # Domain lo <= 1/d <= hi can include 0 by continuity of our bound.
        assert 0 <= lo <= hi <= Fraction(1, 3) and self.J * 2 <= self.K
        lower = self.lobes(lo)
        upper = self.lobes(hi)
        w = self.b[0]
        for j, b in enumerate(self.b[1:]):
            x = lower[j] if lo == hi else lower[j].union(upper[j])
            w += 2 * b * x**n
        A = max(upper[-1].upper(), arb("0.5"))
        rem = self.tail * self.K * arb("1.5") * A ** (n - 2)
        # denominator 1+(-1)^n/(d-1)^(n-1), valid also for infinite d.
        delta = (ball(hi) / (1 - ball(hi))) ** (n - 1)
        un = arb(1) + arb(0, delta)
        return self.default + (w + arb(0, rem)) / un
