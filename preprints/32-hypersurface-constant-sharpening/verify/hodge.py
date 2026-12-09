"""Exact primitive Hodge multiplicities, computed by two coefficient formulas."""

from collections import defaultdict
from math import comb
import sys

if sys.flags.optimize:
    raise RuntimeError("Certificate checks require Python assertions enabled")


def coefficient_indices(n, d):
    assert n >= 3 and d >= 3
    for weight in range(n % 2, n, 2):
        index = (n - weight) * d // 2 - n
        if index >= 0:
            yield weight, index


def recurrence(n, d):
    """Logarithmic derivative of (1 + t + ... + t**(d-2))**n."""
    indices = {index: weight for weight, index in coefficient_indices(n, d)}
    ring = [1] + [0] * d
    span = len(ring)
    result = {}
    for k in range(max(indices) + 1):
        if k:
            value = (k + n - 1) * ring[(k - 1) % span]
            if k >= d - 1:
                value += (k - (n + 1) * (d - 1)) * ring[(k - d + 1) % span]
            if k >= d:
                value += (n * (d - 2) + d - k) * ring[(k - d) % span]
            ring[k % span], remainder = divmod(value, k)
            assert remainder == 0
        if k in indices:
            result[indices[k]] = ring[k % span]
    assert (
        sum((1 if i == 0 else 2) * v for i, v in result.items())
        == ((d - 1) ** n + (-1) ** n * (d - 1)) // d
    )
    return result


def inclusion(n, d):
    """Inclusion-exclusion, streaming the binomial coefficients with GMP."""
    from flint import fmpz

    events = defaultdict(list)
    signed = [fmpz((-1) ** j * comb(n, j)) for j in range(n + 1)]
    result = {}
    for i, k in coefficient_indices(n, d):
        result[i] = fmpz(0)
        for j in range(k // (d - 1) + 1):
            events[k - j * (d - 1)].append((i, j))
    b = fmpz(1)
    for k in range(max(events) + 1):
        for i, j in events.pop(k, ()):
            result[i] += signed[j] * b
        b = b * (k + n) // (k + 1)
    return result


if __name__ == "__main__":
    for n, d in ((3, 3), (4, 3), (9, 6), (12, 9)):
        assert recurrence(n, d) == inclusion(n, d)
    print("Hodge coefficient formulas agree on four small parity controls")
