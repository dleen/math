# [Open-Path First-Crossing Descent and Infinite Schedule Sieving for the Collatz Map](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Proves table-free partial-drop strict descent for contracting open Collatz prefixes of at most **18 odd runs**, using the saved-halving tower, two unimodular Farey brackets, and exact replay of all **2,455,856 odd starts** in `3 <= n < 4,911,714`. Also closes the explicit schedule sieve for **every `R >= 64`, `4 <= q <= floor(R/16)`**.

## Formal scope

The existing Lean descent theorem explicitly used here is `Langlands.FareyOpenDescent.open_circuit_first_descent_le_five` in [FareyOpenDescent.lean](../../lean/Langlands/FareyOpenDescent.lean): **r <= 5**. The new r <= 18 result is a written argument plus Python computation. The extension is not a new Lean verification.

The unconditional source cap `n <= 28*10^18` is the contrapositive of `Langlands.ConditionalRunEnvelope.first_descent_le_81_above_floor` in [ConditionalRunEnvelope.lean](../../lean/Langlands/ConditionalRunEnvelope.lean), with `r <= 18 <= 81`. This uses the above-floor theorem only; it does not assume the external finite-head input. The source permits a literal partial final coast and the earlier-bottom alternative used here.

[TwoSidedCycleSieve.lean](../../lean/Langlands/TwoSidedCycleSieve.lean) currently states `excluded_schedule_no_pos_cycle` and `excluded_schedule_exists_pos_rat_cycle` for `R >= 4815`; the paper supplies the written extension down to 64. [UniversalCycleBounds.lean](../../lean/Langlands/UniversalCycleBounds.lean) supplies `prefix_drop_rhin_height_bound_820` and `cycle_min_jensen_bound`. The height bound is now stated with its actual distinct-start and endpoint hypotheses. The declarations are listed in the existing [audit source](../../lean/AuditCollatzSuites.lean).

## Source verification

Primary sources inspected on December 7, 2026:

- [Rozier–Terracol, Discrete Mathematics 349 (2026), 115167](https://doi.org/10.1016/j.disc.2026.115167); [author's publication list](https://www.ipgp.fr/~rozier/publi.html) confirms the journal citation. [arXiv v5, Corollary 5.4](https://arxiv.org/html/2502.00948v5) gives first-crossing equality on `2 <= n <= 2.8e19`. This large verification is cited, not rerun.
- [rStation #143, v1, Theorem 1 and Section 1](https://rstation.ai/problems/collatz/papers/143): reports 86-run first-crossing equality, importing both that verified range and a closed-cycle exclusion through 91 rises. It is not a table-free result.
- [Elias De Jesús, Hexagon 2611.00459v4](https://hexagonmath.org/pdf/2611.00459v4), Theorem 8 on pp. 4–5 and dependency discussion on p. 6: 81 runs with Rozier–Terracol and Rhin. The identifier is **Hexagon**, not arXiv; revision dated November 25, 2026.
- [rStation #206, v1, Theorem 1](https://rstation.ai/problems/collatz/papers/206): reports no cycles through 166 minima, assuming Bařina's `2^71` verification; the source calls the result unrefereed and not formally verified.
- [rStation #247, v1, Theorem 1 and Section 2](https://rstation.ai/problems/collatz/papers/247): reports 167 and 168 minima excluded, combined with #206 and its external verification inputs. These computations were not rerun here.

The companion-growth remark retains its pre-existing explicit caveat that the Bennett–Filaseta–Trifonov preprint rows have not been aligned with the published article. That remark is not an input to either new proof.

## Build

```sh
tectonic -X compile paper.tex
python3 -m json.tool zenodo.json
```

The six-page PDF compiles without TeX or hyperref PDF-string warnings. The math section headings include explicit plain-text bookmark alternatives. The Zenodo metadata parses as JSON.

## Citation

```bibtex
@misc{Leen2026OpenPathCycleSieve,
  author = {Leen, David},
  title = {{Open-Path First-Crossing Descent and Infinite Schedule Sieving for the Collatz Map}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/12-effective-collatz-run-bounds/paper.pdf}},
  year = {2026}
}
```

## Exact replay (standard-library Python)

Run the following code with Python 3 from this directory. All comparisons are integer or rational comparisons; no floating-point logarithm is used. The replay checks every literal final-coast offset on all odd starts in the reduced range. It stops a start only after finding a smaller bottom, which supplies the earlier-bottom alternative for every subsequent prefix. A second implementation using individual shortcut steps cross-checks every start in the full range.

```python
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
import platform
import sys

started = perf_counter()
print("Python", sys.version.split()[0], "host", platform.node(), flush=True)
b = F(317, 200)
A = sum(b**j for j in range(18))
assert 3**200 < 2**317
assert 28 * 10**18 + 1 < 2**65
assert 64*A + 18 < 524287
assert (18*15502074)**2 < 2**57
assert F(55, 2)*A + 18 < 190537
assert 18*272873 == 4911714
print("rise tower and height rounding: PASS", flush=True)
for pl, ql, pu, qu, cap, incoming in [
    (780239,492276,301994,190537,15502074,524287),
    (176251,111202,125743,79335,272873,190537),
    (1054,665,11025,6956,1708,4815),
    (50508,31867,24727,15601,54962,32768),
]:
    a, c = 2**pu, 3**qu
    assert pu*ql-pl*qu == 1
    assert 2**pl < 3**ql and c < a
    assert incoming <= ql+qu
    assert (cap-1)*(a-c) < a <= cap*(a-c)
    print("bracket", (pl,ql,pu,qu), "det=1; signs PASS; ceil(G)=", cap, flush=True)
# Uniform residue estimate used by the incoming-run lower bound.
for s in range(10):
    assert 2**(s//5)*3**((s+1)//2) <= 2**(s+2)
assert 2**(208//5) > 300*1708
assert (8192//16)*(2**824)*8192**10 == 2**963
# Base and induction margin for the dyadic Rhin tail.
assert 824 + 11*14 == 978 < 2**10
assert 11 < 2**10
assert 2**(8192//5) > 2**963
# Low-R schedules have q <= floor(R/16) <= 12, covered by r <= 18.
assert max(R//16 for R in range(64,208)) == 12
print("sieve arithmetic: PASS", flush=True)

def v2(x):
    return (x & -x).bit_length()-1

def replay(n, ceiling, literal=False):
    x, R, S, power3 = n, 0, 0, 1
    peakmax, checks, circuits = n, 0, 0
    for r in range(1, ceiling+1):
        if literal:
            top, k = x, 0
            while top & 1:
                top = (3*top+1)//2
                k += 1
            bottom, ell = top, 0
            while not bottom & 1:
                bottom //= 2
                ell += 1
        else:
            k = v2(x+1)
            top = ((x+1) >> k)*3**k-1
            ell = v2(top)
            bottom = top >> ell
        R += k
        S += k+ell
        power3 *= 3**k
        peakmax = max(peakmax, top)
        circuits += 1
        for e in range(ell+1):
            if power3 < 1 << (S-e):
                checks += 1
                assert (bottom << e) < n, (n,r,e,R,S,bottom)
        # Later prefixes already have this strictly smaller earlier bottom.
        if bottom < n:
            break
        x = bottom
    return circuits, checks, peakmax

for n in range(3, 20494, 2):
    assert replay(n,18) == replay(n,18,literal=True)
print("literal shortcut cross-check: 10246 starts PASS", flush=True)
count = circuits = checks = 0
maxpeak = 0
trace = sha256()
for n in range(3,4911714,2):
    runs, tested, peak = replay(n,18)
    assert (runs,tested,peak) == replay(n,18,literal=True)
    count += 1
    circuits += runs
    checks += tested
    maxpeak = max(maxpeak,peak)
    trace.update(f"{n}:{runs}:{tested}:{peak}\n".encode())
    if count % 500000 == 0:
        print("progress",count,"of 2455856; seconds",round(perf_counter()-started,3),flush=True)
assert count == 2455856
print("full-range literal shortcut cross-check: PASS",flush=True)
print("PASS starts",count,"circuits",circuits,"contracting offsets",checks,
      "max peak",maxpeak,"trace sha256",trace.hexdigest(),flush=True)
print("seconds",round(perf_counter()-started,3),flush=True)
```

## Exact replay result

Both implementations passed over all 2,455,856 starts on Python 3.13.18 in one process (6.914 seconds).

```text
rise tower and height rounding: PASS
bracket (780239,492276,301994,190537): determinant 1; both power signs PASS; ceil(G)=15502074
bracket (176251,111202,125743,79335): determinant 1; both power signs PASS; ceil(G)=272873
bracket (1054,665,11025,6956): determinant 1; both power signs PASS; ceil(G)=1708
bracket (50508,31867,24727,15601): determinant 1; both power signs PASS; ceil(G)=54962
sieve arithmetic: PASS
full-range literal shortcut cross-check: PASS
starts=2455856; visited circuits=4265120; contracting offsets=4905157
violations=0; maximum visited peak=429277584788
trace SHA-256=1c74e546e4ffccb47bd47d93cf34f07c34a95c1d2327ca84bfb1922b0c8a3e9c
```

Reproduce without creating another source file:

```sh
python3 -u - <<'PYTHON'
from pathlib import Path
code = Path("README.md").read_text().split("```python\n", 1)[1].split("```", 1)[0]
exec(compile(code, "README.md:exact-replay", "exec"))
PYTHON
```
