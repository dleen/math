# Integer sections and the cost of adding a marked point

Research notes, 12 December 2026. **Collatz remains open here.** These are written deductions with several local lemmas checked in Lean. There is no claim of priority. The principal interpolation estimates use no conjectural height inequality.

## Joint constraints on a whole family of repeated blocks

The [many-match argument](many-secants.md) generalizes the two-secant proof using a graph of the **actual bit equalities**. Draw one edge per pair of positions identified by a match among the first $H$ shortcut parity bits. On a hypothetical escape with limiting base-two state growth rate $\mu$,
$$
          H-\#\{\text{connected components, including isolated bits}\}
                   \le \frac{\mu}{1+\mu}H+o(H).
$$
This holds for any fixed number of repeats, including overlaps, and for arbitrarily many repeats when each has length at least a fixed positive fraction of $H$. There is a [finite version with seed size, terminal divisibility and prefix bounds](many-secants.md#1-the-theorem). If the graph is a forest this counts the full sum of match lengths. Two distinct breaks always give a forest. At three, [a single flipped bit](many-secants.md#why-a-correction-really-is-necessary) already defeats a raw-sum bound for finite words.

Let $\tau_m$ be the first starting index at which a length-$m$ block repeats a previous one. With a positive limiting speed,
$$
      \limsup_{m\to\infty}\frac{\tau_m}{m}
         \ge\frac{(1+\sqrt{1+\mu})^2}{\mu}\ge8.723411\ldots .
$$
At zero limiting speed the ratio tends to infinity. [The derivation](many-secants.md#8-oscillation-of-the-first-repeat) also constrains how its lower and upper limits can coexist. [Without any speed assumption](irregular-secants.md) a separate determinant argument gives a lower bound $4/(3\log_2(3/2))=2.279348\ldots$ at all sufficiently large jumps in the liminf sense.

The bounds are necessary conditions. We have no proof that an escape must violate them or that any return must be to the unit cycle.

## The two-secant estimate

[Joint separation of two parity matches](secant-separation.md) uses the two real evaluations of a divided difference and an amplification from the Langlands workbench. In a binary parity word let $R_d$ count the longest match ending just before position $d$ with some earlier block, **requiring that the next bits differ**. The two copies can overlap. The value is zero if there is no such match.

Suppose an escaping shortcut trajectory has limiting growth rate $\mu=\lim (\log_2 y_h)/h$. For any two distinct mismatch positions $d,e\le H$,
$$
                  R_d+R_e\le\frac{\mu}{1+\mu}H+o(H).
$$
The size bound by itself applies separately to each term. The joint conclusion uses the fact that their secants share a real endpoint but have different orders at 2. The coefficient is at most $1-\log_3 2$. The step at positive speed uses the $S$-unit and Subspace theorems, with sources given in the proof.

There is also a [finite version with a seed lower bound](secant-separation.md#proof-of-c). For example, a word with cumulative odd counts $r_h$ satisfying $r_h\log_2 3=1.5 h+o(H)$ uniformly through position $H$ and two such matches of length $H/5$ forces **every** positive integer realizing it to have $\log_2 x\ge H/10-o(H)$. It is an asymptotic statement, without an effective starting threshold. We have not shown that every escaping word would have two forbidden matches.

### Other consequences of the same program

* [Pairwise rank](pair-rank.md). For any binary word, its factor count is bounded by a constant times the factor length at all scales exactly when the space of pairwise label products together with linear terms has such a bound. Combined with the earlier arithmetic factor-complexity theorem, this forces unbounded rank per unit length of the **quadratic** observation space on every escape. It does not require a speed assumption.
* [Cyclotomic descent and the Hecke test](cyclotomic-detector.md). The full label-extension condition is equivalent to local rationality at 3 of one sum. Its discrepancy is measured by two normalized Hecke operators at 19 and 83 on a labelled family of twists of the elliptic curve from the Langlands repository. On arbitrarily large square grids an exact short detector exists, and its rational orbit under the normalized operator at 19 alone has dimension at least $2^{2m/(2+\log_2(3/2))-O_n(1)}$. The available family is itself exponentially large. No upper bound on the required space has been derived.
* [Filtered reconstruction](filtered-mark.md). At a limiting speed the same short polynomial pays a common integer denominator and controls the real size, with cancellations at two marks. Positive speed forces $\liminf d_N/N\ge2\mu/(1+\mu)$ for the rational Hankel ranks of $SF$. The [dyadic product calculation](dyadic-products.md) also transfers one binary digit of products back to the linear shift space on a specified spectral class of finite windows.
* [Paired derivative layers on cycles](mark-height.md#5-the-two-discriminant-forms-see-alternating-derivative-layers). The two discriminant pairings retain the odd and even layers separately up to isotropic reduction. The sign constraint does not exclude a nonunit cycle.

## One section, two operations

One positive odd integer $n$ gives the power series $F(X)=-\sum_i X^{K_i}/3^{i+1}$, where $K_i$ are its successive odd departure times. The marked divided difference is $G=(F-n)/(X-2)$. Dropping the first $j$ coefficients of $F$ gives a cut $S^jF$. Let $C_m$ be the infimum of $\sum_{j\ge1}|c_j|3^{-j/2}$ for finite $\mathbb Z[1/3]$-linear combinations of those cuts matching the first $m$ coefficients of $G$.

The [joint area calculation](joint-area.md) makes the derivative and reconstruction act on the **same columns** $H_{ih}=\gamma_{i+h}$ of $G$. Write $w_i=2^{-i}$, $z_i=-2^{-i}\sum_{j<i}2^j\gamma_j$. Then the simultaneous problem is one linear equation in an alternating matrix,

$$
                   H B H^\top=wz^\top-zw^\top .
$$

One can form $B$ as the signed area of a derivative detector and a reconstruction. Conversely, contractions of any solution give both operations back. This remains true if arbitrary sums of areas are allowed. On an escaping section the least integer multiplier for a lift over $\mathbb Z[1/3]$ is eventually $2^m$. At infinity the minimum area cost is within a factor of two of the product of the individual costs. For the Euclidean norms it is exactly their product and has a [single determinant formula](joint-area.md#3-one-exterior-volume).

### What the combined calculation says

* **High rank.** If an escape has state growth rate $\lambda=\lim_i i^{-1}\log y_i$ and the leading $m$ by $m$ Hankel matrix of $SF$ has rank $m-o(m)$, put $c=\log(2/\sqrt3)$. The derivative, reconstruction and joint area have respective log costs per step tending to $c$, $c+2\lambda$ and $2(c+\lambda)$. These are [conditional rate calculations](joint-area.md#1-definitions-and-results). The two hypotheses have not been established for every possible escape.
* **Multiplying labels.** A cheap detector for the linear coordinates can fail to realize their derivative on the same observed integer after multiplying labels. [Logarithmically many factors suffice](label-extension.md#3-recovering-the-full-price-with-few-factors) to detect the full price up to any fixed exponential ceiling. The dyadic cost stays the same. The [real separation](label-extension.md#4-a-separation-in-real-cost-and-in-the-length-of-the-formula) can be exponential, and no state growth limit is needed for the gap in the last required cut.
* **Higher derivatives.** On any escape, at unbounded depths $m$ a single binary minor supplies [short tests for pure powers at every order](mixed-orders.md). At order $b\ge(1+\epsilon)\log_2 m$, imposing all mixed products with dyadic denominator exponent at most $mb+O(b)$ requires a last cut of order at least $bm$ and combined logarithmic size and denominator cost of order at least $b^2m$.
* **At the integer mark.** [The arithmetic left on a square](mark-height.md) is visible in a denominator or a small singular value. For a nonunit cycle the shift derivative survives with values in a finite quotient. Some derivative layer carries a prime $5$ or $7\bmod 8$ to odd multiplicity. The [rational controls](mark-height.md#4-control-for-the-periodic-obstruction) show why this fact alone does not preclude an integer cycle.
* **Price comparison.** [A successful local switch on seed 7](price-switch.md#2-a-switch-that-actually-saves-norm) makes the product of error norms decay exponentially, while the alternatives retain almost the full rank. The general rank bound there applies to the split tensor construction. It does not assume the rank-one marked output of the area problem is split in that way.

**What is still missing.** No construction here extends the linear detector to the mixed products at a cost contradicting the lower bounds. The geometric proof would have to control the real and finite costs simultaneously, or otherwise exclude the expensive regime. For a nonunit cycle, the finite quotient is detected but there is no proof that it must be trivial.

## Bounds without a rank or growth hypothesis

The [two-sided volume argument](marked-volume.md) applies to every hypothetical escape. A cheap real representation, even one using distant cuts, forces a low-degree rational equation through the original integer mark. Conversely a small rank gives a controlled representation. The two estimates and the quadratic equation obeyed by the section give the following consequences.

| Fate of the seed | What follows for $C_m$ |
| --- | --- |
| Reaches 1 | Eventually constant, with the [exact formula](shift-lift.md#the-three-outcomes) |
| Nonunit cycle | Eventually infinite because a prime obstructs integral interpolation |
| Escape | Finite at every depth, with $\sqrt m\ll\log(2+C_m)\ll m$ at large depths and $\limsup_m m^{-1}\log(2+C_m)>0$ |

Thus a subexponential upper bound on $C_m$ at every large depth would suffice. The proved exponential upper bound is for the real relaxation, and the two agree on escape. **The missing case in that comparison is sustained large rank.** An upper bound solely at the real place would also leave nonunit cycles unresolved.

1. [Derivative and dual cost](dual-marker.md). On an escaping section the algebra generated by the observed state over finite-valued sequences is freely polynomial. A derivative of this algebra has an exact finite realization on the selected shifts. Its cost measures how long rank takes to grow. Higher divided derivatives detect branching inside a residue class.
2. [Identifying a marked position](marked-tensor.md). A test inspired by the actual OpenAI Lean specification has exact multiplier ideal $(2^d)$. Its position is recoverable away from 2 and disappears modulo 2. The paper's price rules give a conditional comparison for the new arrangement and an obstruction for the original one.
3. [Two-place exterior volume](two-place-volume.md). A rank-one change of the same determinant gives an explicit normalization at 3 and infinity. [Finite interpolation](shift-lift.md) gives arbitrary integral lifts on escape and computes the exact unit optimum.
4. [Newton edges and three-point contact](newton-contact.md). If the rank is sublinear on some escaping prefixes, a short residual period forces at least two different Newton slopes to approach $\log_3 2$. The proof works before projecting away other slopes.
5. [Moving the divisor](moving-divisor.md), [Witt jets](witt-contact.md), [local contact](local-contact.md) and [joint sections](joint-sections.md) give the underlying arithmetic model. The [source comparison](prior-art.md) and [release notes below](#what-was-actually-released) separate public sources from the constructions here.

### Verification

The eleven local Mathlib files check [graph packing, carry substitution and repeat-rate optimization](../../lean/Langlands/MarkedCopies.lean), [transport and the translated determinant step](../../lean/Langlands/MarkedSecants.lean), [pairwise independence and summation](../../lean/Langlands/MarkedPairRank.lean), [the rational operator dimension bound](../../lean/Langlands/MarkedHeckeOrbit.lean), [the alternating equation, its two norm inequalities and decoder](../../lean/Langlands/MarkedArea.lean), [quantitative recovery from label tests](../../lean/Langlands/MarkedLabels.lean), [local tensor identities and wire bounds](../../lean/Langlands/MarkedShiftTensor.lean), [the exact decoder ideal](../../lean/Langlands/MarkedRowDecoder.lean), [the cancellation between the two interpolation problems](../../lean/Langlands/MarkedDerivative.lean), [the reduced Newton window](../../lean/Langlands/MarkedNewton.lean), and [propagation of a quadratic law by a tensor square](../../lean/Langlands/MarkedRigidity.lean). The latter uses $d^2$ observations for a $d$-dimensional linear state. The written argument uses the smaller symmetric square. The global estimates, the construction of the state and the application to hypothetical escape remain written proofs. Upstream OpenAI Lean files were read at the pinned revision in [the tensor note](marked-tensor.md) and were not built here.

Replay from the repository root with

~~~sh
for test in research/integer-geometry/check_*.py; do python3 -B "$test" || exit 1; done
(cd lean && lake build Langlands.MarkedShiftTensor Langlands.MarkedRowDecoder Langlands.MarkedDerivative Langlands.MarkedRigidity Langlands.MarkedNewton Langlands.MarkedArea Langlands.MarkedLabels Langlands.MarkedPairRank Langlands.MarkedHeckeOrbit Langlands.MarkedSecants Langlands.MarkedCopies)
~~~

The new exact checks cover [families of copies, graph ranks and compressed carries](check_many_secants.py), [two-secant, rank, filtered and Hecke identities](check_frontier.py), [area and labels](check_joint.py) and [divided powers, marked minors, periodic controls and local switches](check_coupling.py). They check finite identities and examples. No numerical search is used to infer the asymptotic statements.

The [tangent-direction argument](tangent-directions.md) and the rest of this note develop the integral model, a calculation with the released marked-point height, and an exterior determinant test.

## The result and the missing direction

One positive start gives an infinite collection of sections of the arithmetic line over $R=\mathbb Z[1/6]$. Measure how often the sections meet, including the multiplicities of their contacts, using the index of their evaluation lattice for polynomials of degree at most $d$, with $d\ge1$. Write $G_d$ for the logarithm of that index divided by $\binom{d+2}{3}$. The definition uses the entire collection and does not require choosing a window.

| Fate of this one seed | Entire lattice | Least volume of a consecutive window |
| --- | --- | --- |
| Reaches 1 | $G_d\to\log 4$ | tends to $\log4$ |
| Enters a nonunit cycle | $\limsup G_d\le\log(22/7)$ | tends to the cycle mean of $\log(3+1/x)$, strictly above $\log3$ |
| Escapes | $\limsup G_d\le\log3$ | tends to $\log3$ |

For the **initial** window alone, the escape upper bound is $\log 3+(2\sqrt3-3)\log(3/2)<\log4$. This last estimate needs an argument for arbitrarily many rises and falls. The three volume measurements differ.

A sufficient lower bound is now precise. Prove $\limsup G_d>\log(22/7)$ for every one of the positive integral sections described below. That would settle both outstanding cases. The table is the **opposite** direction of the needed estimate. The lower bound is open and, given this table, is equivalent to convergence. A free choice of the real side, a finite set of points, or an estimate on total heights of marked lines does not establish it. The last sections explain why.

## What was actually released

Alpöge's [November note, p. 1](https://alpo.ge/remark.pdf) explains the role of multiplicity. The [December 1 post](https://x.com/__alpoge__/status/2127854463473815749) connects a pairing and a determinant of periods to that program. The [December 7 announcement](https://x.com/__alpoge__/status/2130080183470411888) mentions the search for a definition and a candidate notion of absolute shtukas. It does not define an integer derivative. [Peter Scholze's comment and answer](https://mathoverflow.net/questions/518553/would-a-shtuka-over-operatornamespec-bbb-z-prove-effective-results-in-numbe) distinguish the ambient geometry, where differentials might live, from the objects on it.

The [statement archive](https://alpo.ge/statements_only.tar.gz) inspected here had SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`. Its 41 Lean files state results with placeholder proofs. In SharpMordellConjecture.lean, lines 27, 140–163, 391–393 and 611–641 give a height from the differences of marked coordinates, a local disk condition, a proposed upper bound, and a comparison with the cotangent line. BogomolovMiyaokaYau.lean, lines 165–206, packages an integral lattice and an exterior determinant with norms at infinity. The constructions below use the first height literally over $\mathbb Q$ and develop a different determinant for the Collatz sections. None of the missing machinery is attributed to Alpöge. Our line has genus zero. In particular a positive-genus disk theorem cannot be invoked for it by just changing notation.

The original affine coordinate and the role of the three places are already in the [December swarm archive](https://github.com/dleen/collatz-conjecture/tree/6563cac68cacf8b58b12242171c3b41ec687d047/artifacts/collatz-swarm-20261210), lanes/lead/GEOMETRY.md, sections 1–3. What changes here is the simultaneous integral model of all the marks, the effect of forgetting a section, and the exterior index over the whole infinite chain.

## 1. An intrinsic description of the sections

Take successive positive odd states $x_i$ after omitting multiples of three. One odd transition suffices, since $2^{g_i}x_{i+1}=3x_i+1$ with $g_i\ge1$. This preliminary shift does not change the fate. Put $K_0=0$, $K_{i+1}=K_i+g_i$, and take the sections

$$
u_i=2^{K_i}x_i/3^i,\qquad u_{i+1}-u_i=2^{K_i}/3^{i+1}.
$$

The two excluded fibres prescribe the contact orders. In fact the following conditions on rational sections describe exactly the chains above.

* $0<u_0<u_1<\cdots$ at the real place, with $u_i\in R$.
* At two the orders $v_2(u_i)=K_i$ start at zero and increase strictly. At three the orders are $v_3(u_i)=-i$.
* Consecutive sections are disjoint over $R$, meaning $u_{i+1}-u_i$ is a unit of $R$.

Indeed the unequal orders at two and three force the orders of the difference to be $K_i$ and $-i-1$. Disjointness removes all other factors. Real orientation fixes the sign. Thus the displayed difference is forced. The points $3^iu_i/2^{K_i}$ are positive odd integers prime to three, and the difference equation gives the exact Collatz transitions. There is no relaxation of the integer source here.

In the affine source variable $X$, the value at the $i$-th cut of the frozen branch sequence is $3^i(X-x_0+u_i)/2^{K_i}$. Its zero has coordinate $x_0-u_i$. Put the distinguished section $x_0$ at infinity by $z=1/(x_0-X)$. The zeros then have coordinates $\alpha_i=1/u_i$. The original point at infinity becomes $z=0$. This fixes the charts used below.

## 2. Adding the missing point costs nothing at finite places in degree one

For a finite list $A$ of at least two different rationals use the projective height of its pairwise differences,

$$
H(A)=\sum_{v\le\infty}\log\max_{\alpha,\beta\in A}|\alpha-\beta|_v,\qquad |p|_p=p^{-1}.
$$

This is unchanged by a simultaneous rational affine change of coordinate. Put $A_N=\{\alpha_0,\ldots,\alpha_N\}$. For *each* finite place the diameter of $A_N$ is unchanged on adjoining zero. At two and three the largest norm already occurs against a point of strictly smaller norm. At $p>3$,

$$
|\alpha_{i+1}-\alpha_i|_p=|\alpha_i|_p|\alpha_{i+1}|_p,\qquad |\alpha_i|_p\ge1.
$$

An edge incident to a point of maximum norm therefore attains the maximum. At infinity the old diameter is $\alpha_0-\alpha_N$ and the new one is $\alpha_0$. The gain is exactly

$$
H(A_N\cup\{0\})-H(A_N)
  =-\log(1-\alpha_N/\alpha_0),\qquad
\frac{\alpha_N}{\alpha_0}=\prod_{i<N}\frac{3x_i}{3x_i+1}.
$$

This also calculates the first-order cost when the chain is very long. The $N$-th root of the ratio tends to $3/4$ on the unit basin, tends to a number strictly between $3/4$ and 1 on a nonunit cycle, and tends to 1 on escape. These statements follow by averaging the logarithms in the product.

There is a separate fact about **good reduction** for $N\ge3$. Normalize two marks at maximum distance to 0 and 1 with the distinguished infinity fixed. All marks then reduce distinctly exactly when all pairwise distances were maximal. This criterion is unchanged by adjoining the new mark at zero. At two and three the original configuration already fails. For $p>3$ a nonunit $u_i$ forces both its neighbors, when present, to be units. No two consecutive $u_i$ are nonunits, so among four or more marks at least two are units. Their reciprocals have distance at most one, smaller than the diameter if some $u_i$ is a nonunit. In the remaining case all $\alpha_i$ are units and zero is distinct from each in reduction. Thus even the set of bad primes is unchanged. Two upper bounds with the same conductor cannot be subtracted to bound this positive real gain.

## 3. Higher-order evaluation detects something degree one misses

In the reciprocal chart put $v_d(z)=(1,z,\ldots,z^d)$ and let $J_{d,N}$ be the index of $\sum_{i\le N}\mathbb Z v_d(\alpha_i)$ in the lattice obtained by adding $\mathbb Z v_d(0)$, for $N\ge d$. It is the least positive integer $D$ such that $D v_d(0)$ belongs to the original lattice.

For every choice of $d+1$ indices $I$, evaluating a polynomial at zero by interpolation gives coefficients

$$
w_i=\frac{u_i^d}{\prod_{j\in I\setminus\{i\}}(u_i-u_j)} .
$$

At $p=2,3$ the orders of the $u_i$ are distinct. Each denominator factor has order at most $v_p(u_i)$, so all $w_i$ are integral at both primes. No factor of six enters $J_{d,N}$. The index divides the common denominator of the weights on any chosen subset. It decreases by divisibility as more marks are added.

For $d=1$ consecutive sections give $J_{1,N}=1$. For $d=2$ the first nonadjacent contact appears. Three consecutive sections yield

$$
u_{i+2}-u_i=2^{K_i}(3+2^{g_i})/3^{i+2},\qquad
J_{2,N}\mid\gcd_{0\le i\le N-2}(3+2^{g_i}).
$$

One one-division edge followed by any further edge leaves only 1 or 5. If there is also an eligible two-division edge, the index is 1.

**Exact survival of five.** For an infinite chain avoiding 1 the eventual value is 5 precisely when every $g_i\equiv1\bmod4$ and no $x_i$ is divisible by five. Otherwise it is 1.

Indeed, such a chain has infinitely many gaps of one, since otherwise the odd states above 1 would eventually strictly decrease. If any gap is not $1\bmod4$, its triple removes the factor 5. In the remaining case the $u_i$ alternate between two distinct residues modulo 5 since $u_{i+2}-u_i$ vanishes there. If both are units then the polynomial vanishing at their two reciprocal residues has nonzero value at zero. Reduction modulo 5 makes integral interpolation impossible. If one class is zero, use a pair of consecutive gaps of one. Such a pair must exist. Without it every two successive gaps would sum to at least six and two steps from any odd value above 1 in this chain would strictly decrease it. Of the two starting indices of those one-gaps, choose the one with $u_i=0\bmod5$. In its triple the two outer entries vanish modulo 5 and their difference has exact order one. Every denominator in the weights is therefore paid by the numerator at 5. This triple removes the factor 5.

On the unit tail alone the eventual quadratic index is instead 7. The triple gives an upper bound of 7 and the reciprocal marks alternate between two nonzero classes modulo 7. This statement is for the tail with the earlier marks removed. Including a transient one-gap can destroy the factor 7.

## 4. The integral evaluation lattice of the entire chain

Now return to the integral $u$ chart and work over $R$. This is a different index from $J_{d,N}$. Take

$$
\mathcal L_d=\sum_{i\ge0} R v_d(u_i)\ \subseteq R^{d+1},\qquad
M_d=\#(R^{d+1}/\mathcal L_d),\quad B_d=\binom{d+2}{3},\qquad
G_d=B_d^{-1}\log M_d .
$$

The first $d+1$ points give full rank. The module is finitely generated since $R$ is Noetherian. No effective stabilization point is presumed. The exterior power of the lattice is the ideal generated by all maximal minors, with positive prime-to-six generator $M_d$, by diagonalizing a full-rank inclusion over the principal ideal domain $R$. Equivalently its logarithm is a sum of lengths at the finite primes, weighted by $\log p$. At each prime this records the minimum valuation across all maximal minors. Higher contact orders contribute with multiplicity in each minor. The minimum can discard contacts that occur in only some choices of marks.

For $i<j$ define the positive integer $C_{ij}$ by

$$
u_j-u_i=\frac{2^{K_i}}{3^j} C_{ij},\qquad
C_{ij}=\sum_{t=i}^{j-1} 2^{K_t-K_i}3^{j-1-t}.
$$

Only the first summand is odd, and only the last survives modulo three, so these factors are prime to six. For an index set $I$ of size $d+1$ the prime-to-six part of its determinant is exactly

$$
V(I)=\prod_{i<j,\ i,j\in I} C_{ij}.
$$

Indeed the determinant is the Vandermonde product. Therefore $M_d=\gcd_I V(I)$. This is a simultaneous constraint on all choices of sections, stronger than the volume of one sublattice. Define

$$
P_d=\frac{\log V(\{0,\ldots,d\})}{B_d},\qquad
L_d=\inf_s\frac{\log V(\{s,\ldots,s+d\})}{B_d}.
$$

Always $G_d\le L_d\le P_d$. For a consecutive window, the sum of the pairwise index distances is exactly $B_d$.

### The unit lattice

On the pure unit chain $u_i=(4/3)^i$. The full index equals

$$
U_d=\prod_{j=1}^d(4^j-3^j)^{d+1-j}.
$$

Consecutive nodes give this value. For arbitrary exponents $i_0<\cdots<i_d$, the alternating polynomial $\det(X_r^{i_s})_{r,s=0}^d$ is divisible over $\mathbb Z$ by $\prod_{r<s}(X_s-X_r)$. Evaluate at $X_r=(4/3)^r$ and transpose. This proves the required divisibility in $R$ for every choice of nodes.

If the trajectory has a transient of $b$ odd edges before reaching 1, its later marks form the same geometric progression up to an $R$-unit. Every selection of $d+1$ marks contains at least $d+1-b$ tail marks. Their pair factors are part of the whole determinant. For $d\ge b$ this gives $U_{d-b}\mid M_d\mid U_d$. Since $\log U_d=B_d\log4+O(d)$, the full index and the least window both have limiting normalized logarithm $\log4$.

### Periodic tails

For a cycle of $p$ odd edges let $a$ be the mean of $g_i\log2$ over the lap. The product of the actual state ratios gives

$$
a=\frac1p\sum_{\rm lap}\log(3+1/x_i)>\log3.
$$

Then $(K_t-K_i)\log2=a(t-i)+O(1)$ uniformly including the finite head. In the formula for $C_{ij}$ the last term is within bounded factors of $\exp(a(j-i))$, and a geometric sum bounds the rest by the same order. Thus $P_d,L_d\to a$. The nonunit case has $x_i\ge7$ on the lap because $1,3,5$ reach 1. Hence $a\le\log(22/7)$. No equality for $G_d$ is asserted on a hypothetical nonunit cycle.

### Escaping sections and the least window

Put $s_i=K_i\log2-i\log3$. On escape, $x_i\to\infty$ and $\log(u_N/u_0)=\sum_{i<N}\log(1+1/(3x_i))=o(N)$. Hence $\limsup s_N/N\le0$. For $m\ge1$ the minimum $b_m=\min_i(s_{i+m}-s_i)$ exists, since the possible sums of $m$ gaps are positive integers. These minima are superadditive and bounded below by $-m\log(3/2)$. No $b_m$ is positive, since concatenating $m$-blocks would contradict the preceding upper limit. Put $b_0=0$. Then $b_m/m\to b=\sup_{m\ge1} b_m/m\le0$, by splitting long lengths into blocks of a fixed length and a bounded remainder.

In a minimizing window of length $d$, every subinterval of length $l$ with complementary lengths $a,c$ satisfies

$$
s_{i+l}-s_i\le b_d-b_a-b_c
\le bl+2\max_{r\le d}(br-b_r)\le o(d)
$$

uniformly. Consequently on this one window

$$
3^{j-i-1}\le C_{ij} =3^{j-i-1}\sum_{t=i}^{j-1}\exp(s_t-s_i)
\le 3^{j-i-1}d\exp(o(d)).
$$

The lower bound holds on all windows. Summing proves $L_d\to\log3$ and $\limsup G_d\le\log3$.

### Escape at the original marked source

The least-window proof does not bound $P_d$ from above. The following bound keeps the first section fixed:

$$
\log3-o(1)\ \le P_d\le\log3+(2\sqrt3-3)\log(3/2)+o(1).
$$

Write $n=d+1$, $Y_i=\log(x_i+1)$ and $c=\log(3/2)$. The positive steps give $0\le Y_{i+1}\le Y_i+c$. Since $s_i=\log u_i-\log x_i$, the expression for $C_{ij}$ shows

$$
\log C_{ij}=(j-i-1)\log3+
Y_i-\min_{i\le t<j}Y_t+O(1+\log n)+o(n)
$$

uniformly. The $o(n)$ is bounded by the total variation of $\log u$ through the window, and replacing $\log x_i$ by $Y_i$ costs at most $\log2$ at either endpoint. Including $j$ in each minimum changes the sum by $O(n^2)$, by telescoping for each fixed $i$.

The functional $D(Y)=\sum_{i<j}(Y_i-\min_{i\le t\le j}Y_t)$ is convex, being a sum of maxima of linear functions. For fixed $Y_0$ it attains a maximum at a vertex of the compact polytope just given. At a vertex each $Y_i$, $i>0$, must attain one bound. No two bounds at a single index can be active, and the $n-1$ free coordinates require $n-1$ independent active constraints. The extremal paths thus increase by $c$ or reset to zero.

With $n$ vertices remaining, a first increasing segment of length $l$ starting at zero contributes $c\,l(l-1)(n-l)/2$ from pairs starting there and ending later. Pairs internal to that segment cost zero. Only the initial segment may start above zero, adding at most $Y_0 n^2/4$. Induction on the remaining vertices now gives

$$
D(Y)\le Acn^3+Y_0 n^2/4,\qquad
A=\max_{0\le u\le1}\frac{u(1-u)}{2(1+u+u^2)}
=\frac{2\sqrt3-3}{6}.
$$

Indeed with $u=(n-l)/n$ the first contribution is at most $Acn^3(1-u^3)$. The maximum occurs at $(\sqrt3-1)/2$. Dividing by $B_d$ gives the stated bound. It matters that an endpoint after a reset can already be high again. Counting only high-to-low endpoint pairs would miss such returns.

## 5. Which obstruction remains?

The geometry asks for a lower bound on **common integral contact** over all primes away from two and three. On the unit tail this contact is exhibited by the factorization of $U_d$. The sections of an arbitrary chain are joined by units, but that only controls neighboring sections. A prime dividing one determinant need not divide every maximal minor. Producing large index by choosing the most favorable minor reverses the required implication.

Here are three tests for an attempted lower bound.

* **The real side is indispensable.** The signed stationary path $x_i=-1$ has $u_i=-(2/3)^i$. All successive differences are positive units and both prescribed contact orders hold. Its full lattice has index $\prod_{j=1}^d(3^j-2^j)^{d+1-j}$ by the same alternating determinant proof. Its normalized logarithm tends to $\log3$. It is excluded by $u_0>0$. Finite-place data alone that also permit this section cannot force the proposed bound.
* **A full chain is indispensable.** The positive start $3\cdot2^{d+1}-1$ has $d$ consecutive gaps of one. Its first $d+1$ nodes are a translate of the signed example and have exactly its determinant. All real orientation and contact conditions hold for this prefix. This rules out a uniform-in-source finite-window lower bound of the required size. It does not address a bound on a fixed infinite positive chain.
* **The missing point is not expensive enough at finite places in low degree.** Even the full family of normalized disks in degree one cannot detect an extra finite cost when adjoining zero. On an infinite path avoiding 1 the eventual index in degree two is either 1 or 5. In the public statement archive the proposed inequality for all marked points is an upper bound with an additive term depending on their number. There is no lower bound for these exterior indices in the statements consulted.

The precise next problem is to find a restriction on the integer evaluation lattices that sees the real side of the **same** section at every depth. In particular, a geometric proof that these lattices cannot have the signed chain's small common contact, even with the larger $\log(22/7)$ allowance, would suffice. Nothing in the upper estimates forces such a restriction.

## Replay

Run `python3 -B research/integer-geometry/check_geometry.py` from the repository root. The check uses exact rational elimination and fractional ideals. It compares determinants with pair contacts, computes the first two indices on 50 positive odd three-units through 150 with six edges apiece, checks the surviving 5 and 7 examples, verifies both consecutive determinant formulas through degree eight, and tests all maximal minors in unit windows with three spare marks through degree five. These checks concern the finite identities only.
