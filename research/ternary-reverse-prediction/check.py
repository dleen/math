"""Integer-only companion to Langlands.SyracuseReversePrediction.

Run without arguments for the independent finite checks. With arguments
Z W H, predict the gap on entry to Z using its H low ternary digits.
Runtime is exponential in W. No enumeration of Collatz starts is needed.
"""

from collections import Counter
from itertools import product
import sys


def vote(counts):
    if counts:
        winner, size = counts.most_common(1)[0]
        if 2 * size > counts.total():
            return winner
    return 1


def recover(j, clock, numerator, powers):
    """Return the last chronological gap, or None for an invalid code."""
    for length in range(j, 1, -1):
        delta = numerator - powers[length - 1]
        if delta <= 0 or delta & 1:
            return None
        g = (delta & -delta).bit_length() - 1
        clock -= g
        if clock < length - 1:
            return None
        numerator = delta >> g
    return clock if numerator == 1 and clock >= 1 else None


def counts(z, j, bound, scale, powers):
    """Code coordinates, independent of any observed clock word."""
    modulus = powers[j]
    z %= modulus
    result = Counter()
    for clock in range(j, bound + 1):
        residue = (z << clock) % modulus
        for numerator in range(residue, j * scale * modulus + 1, modulus):
            group = recover(j, clock, numerator, powers)
            if group is not None:
                result[group] += 1
    return result


def predict(z, w, h):
    if w < 0 or h < 1:
        raise ValueError("Use W >= 0 and H >= 1")
    powers = [3**j for j in range(h + 1)]
    panel = Counter()
    for j in range(1, h + 1):
        base = powers[j].bit_length() - 1
        for c in range(w, 2 * w + 1):
            panel[vote(counts(z, j, base + c, 1 << (3*w), powers))] += 1
    return vote(panel)


def direct(j, k, scale):
    """Independent check. Generate words by total, pushing the affine map forward."""
    result = [Counter() for _ in range(3**j)]

    def visit(left, total, numerator):
        if left:
            for g in range(1, k - total - left + 2):
                yield from visit(left - 1, total + g, 3*numerator + (1 << total))
        elif numerator <= j * scale * 3**j:
            yield total, numerator

    # Keep the final gap outside the recursion so it labels the true branch.
    for total, num in visit(j - 1, 0, 0):
        numerator = 3*num + (1 << total)
        if numerator > j * scale * 3**j:
            continue
        for g in range(1, k - total + 1):
            z = numerator * pow(2, -(total + g), 3**j) % (3**j)
            result[z][g] += 1
    return result


def check():
    count = 0
    powers = [3**j for j in range(8)]
    for j, w in product(range(1, 7), range(2)):
        scale = 1 << (3*w)
        for offset in range(3*w + 1):
            k = powers[j].bit_length() - 1 + offset
            for z, expected in enumerate(direct(j, k, scale)):
                got = counts(z, j, k, scale, powers)
                assert got == expected, (z, j, k, scale, got, expected)
                count += 1
    print(f"{count} complete residue/clock/scale histograms matched")

    # The 3x-1 cycle 5 -> 7 -> 5 has incoming gaps 1 and 2.
    # Its signed 3x+1 version tests the same residue decoder on negative lifts.
    assert [predict(y, 1, 10) for y in (-7, -5)] == [1, 2]
    print("signed cycle control passed")
    # An actual positive prefix that is repetitive but not constant.
    # Each pair of exponents (1, 2) expands by 9/8.
    reps = 120
    start = 2 * (8**reps) - 5
    x = start
    for g in (1, 2) * reps:
        x, rem = divmod(3*x+1, 2**g)
        assert not rem and x & 1
    assert x == 2 * (9**reps) - 5
    print(f"verified {2*reps} growing positive edges with W=1")
    for h in (8, 16):
        period = 3**h
        assert predict(x, 1, h) == predict(x + period, 1, h) == 2
    print("terminal votes agree with the signed control and the true gap")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    else:
        print(predict(*map(int, sys.argv[1:])))
