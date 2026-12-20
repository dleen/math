# [Maximal Elliptic Division Towers, Exponential $3^\infty$-Selmer Growth, and Exact Carrier Separation on Consecutive Syracuse Blocks](paper.pdf)

David Leen · December 13, 2026 · Revised December 20, 2026 · Preprint 40 · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[TeX](paper.tex) · [Metadata](zenodo.json) · [Exact checks](verify/verify_all.py)

## How much survives on one block?

Put $U=\lceil e^{\sqrt h}\rceil$. Start at $y_0=2^h u-1$ with $U\le u\le2U$ and $10\mid u$. For almost all such parameters, **every one of the $h+1$ states** has a prime outside any fixed panel which divides no other state and occurs with exponent prime to three. Theorem A bounds the exceptional count by $U^{63/64+o(1)}$.

Theorem B keeps all $N=h-6$ departures from time $4$ through $h-3$, including times between dyadic records. The same block gives the following degrees. The reciprocal and plus towers use the base $B=TF^{\mathrm{ab}}$ of [Paper 06](https://github.com/dleen/math/tree/main/preprints/06-overlapping-kummer-towers). A carrier is a finite $D/F$ supplying the requested field after composition with $B$.

| Object | Degree | Galois minimum for carriers |
|---|---:|---:|
| Reciprocal division at depth $d$ over $B$ | $3^{(4d-2)N}$ | |
| Plus division at depth $d$ over $B$ | $3^{(2d-1)N}$ | |
| Carrier of all labelled plus flags | $3^{N+\lfloor(N+2)/2\rfloor}$ | $3^{2N+2}$ |
| Field of the undivided ordinary sum over $F$ | $3^N$ | |
| Carrier of the normalized scalar sum | $27$ | $243$ |

All $(3^N-1)/2$ cubic lines have negative sign for $E:y^2-18xy+1950y=x^3$. Over the principal radical compositum the $3^\infty$-Selmer corank increases by at least $3^N-1$ relative to $k=\mathbb Q(\zeta_3)$. The points themselves give Mordell–Weil gain at least $2N$. Any shortfall from $3^N-1$ in that gain requires at least the shortfall in new divisible $3$-primary Tate–Shafarevich corank.

**Proposition 6.2** assumes [Selmer corank equality over number fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). It upgrades the point-rank gain in Theorem B to $3^N-1$ and the gain in Theorem D to 26. The [same argument](../../research/bsd-collatz/fields.md) preserves the field distinction at even $h$ in Theorem C and its separate $abc$ hypothesis.

## Two details that affect the proof

* Section 3 computes both translated flex descents directly. Relative to the printed row $(2,2)$ constants in Paper 06, the factors are $3/2$ and $3$. The outside-panel matrices are unchanged. The second correction gives the exact chain identity of [Paper 17](https://github.com/dleen/math/tree/main/preprints/17-weighted-division-consecutive-flags). Sections 4 and 5 derive the group and carrier assertions with these constants.
* [Paper 05](https://github.com/dleen/math/tree/main/preprints/05-cubic-rank-gains-collatz), Proposition 3.1 gives the signs. Its Proposition 3.2 assumes a mixture of signs. Section 6 proves the required version for arbitrary kernel dimension, including the all-negative case of [Paper 15](https://github.com/dleen/math/tree/main/preprints/15-cubic-brauer-weight-one-collatz), Proposition 6.3.

## Fixed seeds and the global application

**Only Theorem C assumes rational $abc$.** It treats the inequality in [ClassicalABC](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/ComparatorChallenges/ClassicalABC.lean#L55-L58) as a hypothesis. At $2^h-1$ every interior window of $\lfloor\delta\sqrt h\rfloor$ departures has the required private primes of valuation one for fixed $0<\delta<\sqrt{8\log 2/(3\log 3)}$ and sufficiently large $h$. Removing repeated factors at even gaps includes the endpoint $\sqrt{2\log 2/\log 3}$ of the direct product estimate.

Odd $h$ gives the full sign conclusion. For even $h$ every 50 consecutive interior departures include a positive sign. The kernel on the original block has dimension $N-1$. One auxiliary departure within 50 steps gives an $N$-dimensional kernel and the full bound in its field. That field can differ from the original block field.

**Theorem D is unconditional.** Three independent classes give everywhere locally conjugate and pairwise conjugate Galois parameters for each of $F_4,E_6,E_7,E_8$. They separate on triples using the subgroups of [Paper 34](https://github.com/dleen/math/tree/main/preprints/34-all-rank-spin-acceptability). Their common degree-27 field over $k$ gives Selmer corank gain at least 26. The fields can be chosen successively linearly disjoint.

## Reproduction

~~~sh
python3 -B verify/verify_all.py
python3 -B verify/verify_all.py --certificates
tectonic -X compile paper.tex
~~~

The first command runs the checks with Python 3.9 or newer and assertions enabled. The second also prints the 726 private-prime certificates. The last builds `paper.pdf`.

For each state the certificate gives $h,i,p,z,a$. The verifier strips every panel prime and every shared prime to full multiplicity, checks coprimality with the discarded part, and proves $a^3<z<(a+1)^3$. Thus some prime of $z$ has exponent prime to three in the state. Where a prime is listed separately, the script checks its primality, valuation and exclusivity. The script checks individual primes for 717 states. At $h=240$ and indices 114, 138, 168, 180, 192, 212, 218, 222 and 240, a zero in the prime column denotes a certificate by the private noncube divisor alone. PARI/GP 2.17.4 helped generate the numerical data. Verification uses only standard-library integer and rational arithmetic.

The fixed-seed checks use actual valuation-one primes, with all eligible windows at $h=30,31,60,61$. The two length multipliers are $\sqrt{2\log 2/\log 3}$ and $5/4$. At $h=60$ the script also verifies the eight adjusted classes for times 41–48 with auxiliary time 49. The local test uses all 27 products for the first three marks of the first run. It computes both residue-field embeddings at split primes and uses the quadratic residue field at inert primes. The group check enumerates the linear action, its action on translations, all 729 ordered pairs and all 11,232 ordered bases.

These are written proofs with finite checks. No Lean verification, resolution of $abc$, or conclusion about eventual return of an infinite trajectory is claimed.

## Citation

~~~bibtex
@misc{Leen2026ConsecutiveDivision,
  author = {Leen, David},
  title = {{Maximal Elliptic Division Towers, Exponential $3^\infty$-Selmer Growth, and Exact Carrier Separation on Consecutive Syracuse Blocks}},
  howpublished = {Preprint 40},
  year = {2026}
}
~~~
