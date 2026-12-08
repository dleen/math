# [Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi L-Functions](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Local classification at parameter one

**Theorem E** classifies the full generic unitary spherical derived-$\mathrm{Spin}_{14}(\mathbb C)$ slice for $E_8/D_7$. Write $t=u q^x$ with $u$ compact and let $d$ be the grading cocharacter. The spherical simple at $u q^{d+x}$ is unitary exactly when a single Levi conjugation puts $t$ in $H=G_2(\mathbb C)\times G_2(\mathbb C)$ and $x$ in the generic spherical unitary region of $Z_H(u)^\circ$, with zero projection on its central torus.

The 1,439 Hermitian compact markings give 126 distinct marked diagrams. The counts below use each diagram once and include only faces with $x\ne0$.

| Decision | Off $H$ | In $H$ |
|---|---:|---:|
| Non-Hermitian | 2,534 | 0 |
| Negative reflection direction | 8,320 | 97 |
| Negative symmetric-square direction after reflection passes | 702 | 0 |
| Unitary | 0 | 498 |

Reflection and its symmetric square exclude all 9,022 Hermitian off-target representatives. For the positive direction, the two principal $A_2$ triples give the open orbit, and complementary-series reduction gives the criterion on $Z_H(u)^\circ$. The independent rank-two check agrees on all 636 on-target representatives, including 41 compact ones. Every face is decided.

For $u=1$, the dominant polytope $x_1+x_2<1$ has 17,148 relatively open faces in all dimensions. Its Hermitian section $x_7=0$ has 864 faces, with 804 off-target exclusions and 60 unitary faces. On the full purely real generic unitary region the totals are 1,743 off-target exclusions, 29 on-target exclusions and 100 unitary faces including the origin.

On the compact derived $\mathrm{Spin}_{14}(\mathbb C)$ torus of $E_8/D_7$, spherical unitarity is equivalent to a Hermitian positive semidefinite reflection form, to an active saturated $A_2\oplus A_2$ quartet summing to $d$, and to conjugacy into $G_2\times G_2$. Among 35,711 feasible marked alcove-face orbits, 34,272 fail Hermitianity, 1,268 have a negative reflection direction, and all 171 survivors carry a quartet. The two spin lifts of the orthogonal identity have different signatures. The paper also gives an $A_2^2+A_1$ non-tempered complementary series and the symmetric-square exclusion on the half-spin witness ray for $0<t<16/7$.

On the reciprocal generic unitary $\mathrm{GL}_8$ slice of $E_8/A_7$, the minimal tests are reflection, its symmetric square, and Frame's $15_q=\phi_{15,4}$ on each active $E_6$ factor. The symmetric square catches 24 of the 27 inner reflection bypasses. On the remaining three faces of the $E_6+A_2$ ray the $15_q$ block has inertia $(2,1,12)$. The grading table has 25 labelled rows for $F_4,E_6,E_7,E_8$ and 23 classes up to $E_6$ diagram symmetry.

## Exterior cubes and singular weights

For unitary cuspidal $\Pi$ on $\mathrm{GL}_n$ over any number field, the spherical exterior-cube Euler logarithm converges locally normally for $\Re s>2-3/(2(n^2+1))$. The product is holomorphic and nonvanishing there. For $\mathrm{GL}_9$ the threshold is $2-3/164$.

On $\mathrm{GL}_8$, Theorem B gives holomorphy at $1$ if $\det(X-q_v^{7/2}c_v(\Pi))$ has coefficients in one number field at almost all good places. Finite-order twists retain this hypothesis. Regular $C$-algebraic input is one application of the odd-residue-degree sign argument.

Over a totally real field, a unitary self-dual cuspidal $\mathrm{GL}_8$ representation of determinant one has a semisimple $\mathrm{SO}_8$ Galois attachment at every coefficient prime above which it is unramified, provided the infinitesimal character at each real embedding has integral entries $\{0,0,\pm a,\pm b,\pm c\}$ with $0<a<b<c$. The compact highest weight is $(c-3,b-2,a-1,0)$. The nondegenerate two-dimensional generalized zero eigenspace of the Sen operator gives the labelled Hodge–Tate conclusion. An exterior-cube pole first enters the adjoint-monodromy argument, where it forces $c=a+b$.

Gan gives the determinant-one $Q_8$ example. The paper computes the exterior-cube Euler factors for both $Q_8$ and $C_8$ and shows that the $C_8$ example realizes the outer determinant branch. [Gan, §§11.4–11.5](https://arxiv.org/html/2512.08307v3#S11.SS5)

On the compact derived $F_4/C_3$ torus with multiplier one and $x=0$, the spherical simple at parameter one is unitary exactly when the active grade-one roots contain one of the four complementary long pairs in the characteristic-two conflict graph. [Paper 08](../08-heisenberg-carrier-capacity/)

## The global half-spin residue

For unitary globally generic cuspidal Levi data the unramified constant-term scalar is

$$
\mathcal R^S(s)=\frac{L^S_{64}(s)L^S_{14}(2s)}
                     {L^S_{64}(1+s)L^S_{14}(1+2s)}.
$$

The Asgari–Shahidi standard transfer gives finite nonzero vector factors at 2 and 3, with $L^S_{14}(2)$ in the numerator. With positive order for zeros, $\operatorname{ord}_{1} L^S_{64}<\operatorname{ord}_{2} L^S_{64}$ gives a nonzero square-integrable Eisenstein residue. At every good place with derived-spin parameter, Theorem E then forces $G_2\times G_2$ containment without Ramanujan. A pole at 1 with holomorphy at 2 suffices. Noncancellation for a bare half-spin pole and the derived-spin restriction remain explicit hypotheses.

## Lean 4 verification and Python replay

The original finite certificates (120 $E_8$ roots, 141 active systems, all 2,269 inner and 531 outer $E_8/A_7$ exclusions including all 27 root-line exclusions, bypass showcase, all 25 labelled maximal gradings, $E_6/E_7$ alcove bounds, degree-56 contact roots & the quadratic example, and the $E_8/D_7$ half-spin control) are kernel-verified in [`lean/DleenMath/ExceptionalUnitarityCertificate.lean`](../../lean/DleenMath/ExceptionalUnitarityCertificate.lean) (+ 7 submodules under `lean/DleenMath/ExceptionalUnitarity/`, Mathlib-only, Lean `v4.33.1`, zero `sorry`, zero `native_decide`, standard axioms only).

The exact rational-arithmetic simplex enumerator and verifier is also embedded in the LaTeX source. It checks both determinant branches, all 27 root-line exclusions, the degree-56 contact and alcove bounds, the degree-64 witness, and all 25 labelled gradings. The analytic arguments and the reduction to finite face representatives are in the paper.

```sh
awk '/^# BEGIN PAPER 14 VERIFIER$/ { code=1; next } code' paper.tex | python3 -B -
```

The compact half-spin census, the new half-spin inertia and complementary-series controls, and the 24-plus-three higher-type refinement use manuscript proofs and a separate Python supplement. Its exact arithmetic covers both simple-root orders for the 27 bypasses. Run both commands from this directory. Both use only the Python standard library.

```sh
awk '/^# END PAPER 14 SUPPLEMENT$/ { exit } /^# BEGIN PAPER 14 SUPPLEMENT$/ { code=1; next } code' paper.tex | python3 -B -
```

The full non-tempered $E_8/D_7$ enumeration has its own source block. It uses NumPy and python-flint for exact matrix operations. With those packages available, the following command regenerates the marked diagrams, face census and rank-two comparisons. Appending diagram indices after the final `-` selects a partial replay. The Lean certificate covers the original half-spin witness. Theorem E combines the separate Python census with the open-orbit and complementary-series proofs in the manuscript.

```sh
awk '/^# END PAPER 14 SPIN CENSUS$/ { exit } /^# BEGIN PAPER 14 SPIN CENSUS$/ { code=1; next } code' paper.tex | python3 -B -
```

Related preprint [Paper 13 on the $E_7/A_6$ exterior cube and $G_2$](../13-gl7-g2-residual-unitarity/).

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ExceptionalResidualUnitarity,
  author = {Leen, David},
  title = {{Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi L-Functions}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/14-exceptional-residual-unitarity/paper.pdf}},
  year = {2026}
}
```
