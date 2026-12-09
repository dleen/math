# [Exceptional Cylinders, Multifractal Spectrum, and Clock-Resolved Moments of the 3-Adic Syracuse Law](paper.pdf)

David Leen

December 8, 2026 · Preprint · License: CC BY 4.0

## Summary

For the fair Syracuse law, the exact level $E_\alpha$ and the lower-local-dimension sublevel $F_\alpha$ have the same Hausdorff dimension $h(\alpha/\ell)/\log 3$ for $\ell=\log_3 2\le\alpha<1$, where $h(s)=s\log s-(s-1)\log(s-1)$ and $h(1)=0$. A peak cut forces short-clock ancestors of every heavy cylinder. A geometric tilt of mean $\alpha/\ell$ attains the bound after accounting for coding collisions. The spectrum lies strictly below $2\alpha-1$ for $4\ell/3<\alpha<1$. Its jump from a left limit of about $0.9499555272$ to dimension one at $\alpha=1$ rules out concavity. The corrected high-moment parameter is $\alpha(q)=\ell/(1-2^{-q})$.

Peak masses are comparable to $(1-r)^m$ uniformly for $0<r\le0.6548$. Depth-14 integer certificates check 9,565,938 unit lifts per profile. The profile at $z=17/25$ gives the extension by a clock split, and the endpoint profile gives $0\le p(2/3)\le\log(5163/5000)<0.032080$. Scaling at each $r<2/3$ is equivalent to the open equality $p(2/3)=0$, where $p(r)$ is the limiting normalized-peak log growth per depth. The manuscript also gives the depth-12 proof through $13/20$ and the depth-eight proof through $3/5$.

On $[8/15,2/3]$ the maximizing residue is $-1$ at depths one and two. It switches once to $-1/4$ at depth three and to $1/8$ at each depth four through twelve. The depth-12 crossover is approximately $0.6226400930$. At $r=2/3$, the depth-14 peak is approximately $6.825270$ at $1/8\bmod 3^{14}$, with recent increases of about $0.37$ per level.

At $r=2/3$, the Haar density has finite relative entropy, with refinement information $I_n=O(n^{-5/4})$ and $\|W_n-f\|_1=O(n^{-1/8})$. The fixed point $-1$ rules out a continuous density and absolutely summable Fourier coefficients. The transfer operator preserves Haar integral and has spectral radius $e^{p(2/3)}$ on continuous mean-zero functions, while every finite projected chain is nilpotent on mean-zero densities. Fine Hölder oscillations rule out a contracting Lasota–Yorke inequality with an $L^1$ remainder, and factor one is impossible for a positive finite-depth Lyapunov witness.

The positive normalized limsup locus and the zero-dimensional minimum-lower-dimension locus are classified on $0<r\le8/15$. The paper gives the clock-restricted bracket $\sqrt m\ll\mathbb E_U H_m^2\ll m$, the all-geometric sharp child floor, the mod-81 slow-periodic exclusion, the upgraded kernel-checked 5-gap mod-729 exclusion through period mean $11/10 = 1.10$ ($5\times$ expansion of the margin past $1$ over $51/50$, zero `native_decide`), and the verified $3/2$-plateau obstruction in the two-geometric `row_budget` mechanism. For the unrestricted fair law, Lyapunov Weaver established the pressure exponents on both sides of order two and the sharp order $\mathbb E_U f_m^2\asymp m$. The latter improves the suite's $O(m^{3/2})$ upper bound after conversion to unit Haar. [rStation 9, Theorem 9](https://rstation.ai/problems/collatz/papers/9/v2) · [rStation 146, collision-energy corollary](https://rstation.ai/problems/collatz/papers/146/v1)

Reading finite Collatz gaps in reverse turns the uniform peak estimate into a bound on the number of canonical words with a fixed endpoint residue. [Paper 25, reversed-gap peak fibre theorem](../25-prescribed-collatz-continuations-horizon/paper.pdf)

## Lean 4 Verification

The peak bound and endpoint loci on $[1/2,8/15]$, the open high-moment fair formula, and the stated clock, moment and renewal certificates are formalized in the 19-module suite rooted at [`lean/Langlands/SyracuseMeasureBook.lean`](../../lean/Langlands/SyracuseMeasureBook.lean) (`Peak`, `Endpoint`, `LocalDimension`, `Hausdorff`, `Multifractal`, `LowerTail`, `ClockIndependence`, `SecondMoment`, `Renewal`, `Certificate`, `Blocks`, `Surplus`; plus [`lean/Langlands/SyracuseExtendedRootExclusion.lean`](../../lean/Langlands/SyracuseExtendedRootExclusion.lean) and [`SyracuseExtendedRootCertData.lean`](../../lean/Langlands/SyracuseExtendedRootCertData.lean) for the 5-gap mod-729 $11/10$ exclusion; Lean `v4.36.0`, zero `sorry`, zero `native_decide`, zero custom axioms; audited in [`lean/AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean)).

## Exact Python replay

From this directory the following command generates the depth-12 integer witness for $13/20$, checks all 1,062,882 lifts, and certifies the depth-eight bound and the full phase diagram through depth 12. It uses the Python standard library and keeps its data in memory.

```sh
awk '/^# BEGIN PAPER 11 VERIFIER$/ { code=1; next } code' paper.tex | python3 -B -
```

The manuscript specifies the integer recurrences for generating and independently checking the two depth-14 profiles, the rounding procedure for the endpoint peak, and the rational bounds used in the entropy criterion.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026SyracuseExceptionalMoments,
  author = {Leen, David},
  title = {{Exceptional Cylinders, Multifractal Spectrum, and Clock-Resolved Moments of the 3-Adic Syracuse Law}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/11-syracuse-measure-exceptional-moments/paper.pdf}},
  year = {2026}
}
```
