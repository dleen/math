# [Arithmetic Tensor Capacity of Galois Extensions, Smith-Spectrum Recovery, and Addition-Ideal Obstructions](paper.pdf)

David Leen · December 13, 2026 · Preprint 41 · [CC BY 4.0](https://github.com/dleen/math/blob/main/preprints/LICENSE)

[TeX](paper.tex) · [Metadata](zenodo.json) · [Exact checks](verify/verify_all.py)

## How much can abelian base change save?

A finite field extension $E/\mathbb Q$ qualifies as a carrier of $L$ if $E\mathbb Q^{\mathrm{ab}}$ contains $L$. It can be nonnormal and can lie outside $L$. Minimize the logarithm of the simultaneous approximation rate of the triple trace tensor on $\mathcal O_E$ over these carriers.

**Theorem A** gives $\mathcal T(L)=\tfrac32\mathcal C(L)$ for every finite Galois extension, where $\mathcal C$ minimizes the logarithmic root discriminant. For tame inertia, a finite optimization averages over powers of an inertia generator. For inertia of order two, one abelian subgroup must meet the desired classes simultaneously. A class $C$ saves a fraction $1/|C|$ at its prime, however many of its elements the subgroup contains. The paper distinguishes the minimum outside a set of primes from the full minimum and bounds the difference.

**Theorem B** assumes rational $abc$. Start the shortcut map at $n$ and take the depth-$k$ correspondence trees above the first $s$ actual states. For fixed $k\ge2$, $s\to\infty$ and $s^2=o(\log n)$, their joint splitting field satisfies

$$
\frac{\mathcal C(L)}{s\log n}
=2^k-1-\sum_{j=0}^{k-2}2^{-(2^j-1)}+o(1).
$$

The proof uses disjoint switch supports at every depth. It combines aggregate prime separation with the local cost of the auxiliary quadratic characters. At depth four the leading coefficient falls from $15$ to $107/8$.

For the depth-one fields on runs from $2^h-1$, [Paper 38, Corollary 6.3](../38-product-formula-trace-tensors/paper.pdf) gives a conditional elliptic rank bound using rational BSD. That application is separate from the depth-$k\ge2$ capacity estimate here.

## What the Taylor coefficients detect

**Theorem C** reads the signed Smith exponents of a list of marked Taylor rows from the split trace thresholds of $L+p^tP$. Scale each fractional lattice into integral coordinates and subtract the resulting threshold shift. Second differences then detect negative exponents as well as repeated and zero exponents.

**Theorem D** computes the image of the $j$th addition-ideal grade in the raw Witt coordinate as $R^{p^{j-1}}$. A separate total-degree calculation gives the first nonintegral Taylor coefficient at a simple pole and a global divisibility bound for toric marks. For the $3x+361$ cycle through 79 the $Y$ derivative detects 5 at degree one while the $X$ derivative is integral there.

Theorems A, C and D are unconditional. The formal calculations use neither a height conjecture nor an assumption of eventual periodicity for arbitrary positive starts. The cycle application assumes a repeating word. These written arguments do not resolve Collatz.

## Reproduction

From this directory run

~~~sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
~~~

The verifier needs Python 3.10 or later and only the standard library. It enumerates all abelian subgroups through depth four, including the trivial subgroup, and independently counts elementary abelian subgroups using homomorphisms. It compares complete involution-class profiles and tests conjugator counts on every class.

| Depth | Classes | Abelian subgroups | Elementary abelian | Best discount |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 | 1 |
| 2 | 5 | 9 | 8 | 1 |
| 3 | 20 | 323 | 241 | 3/2 |
| 4 | 230 | 7,829,959 | 6,539,547 | 13/8 |

The other checks compare mixed minors with scaled lattice elimination, compute Witt products from ghost polynomials over integer lifts, and compare the pole formula with direct Taylor division. They include 1,875 multivariable cases, a sharp two-prime content example, 837 word-prime pairs of total gap at most ten, three cases with $5\mid g$, and the $3x+361$ control. The finite checks do not test the conjectural input or prove the asymptotic estimates.

## Sources and citation

The bibliography pins [Paper 08](https://github.com/dleen/math/blob/6741b2fd841f4515ef59515b6566f99f889e8643/preprints/08-heisenberg-carrier-capacity/paper.tex), [Paper 37](https://github.com/dleen/math/blob/6741b2fd841f4515ef59515b6566f99f889e8643/preprints/37-arboreal-independence/paper.tex), [Paper 38](https://github.com/dleen/math/blob/6741b2fd841f4515ef59515b6566f99f889e8643/preprints/38-product-formula-trace-tensors/paper.tex), [Joint jets](https://github.com/dleen/collatz-integer-geometry/blob/c5cf04af42db720c881ab5f35841f0521cbc3871/research/foundations/IntegerGeometry.tex) and [the addition-deformation note](https://github.com/dleen/collatz-integer-geometry/blob/c5cf04af42db720c881ab5f35841f0521cbc3871/research/addition-deformations/TwoVariable.md).

~~~bibtex
@misc{Leen2026ArithmeticTensorCapacity,
  author = {Leen, David},
  title = {{Arithmetic Tensor Capacity of Galois Extensions, Smith-Spectrum Recovery, and Addition-Ideal Obstructions}},
  howpublished = {Preprint 41},
  year = {2026}
}
~~~
