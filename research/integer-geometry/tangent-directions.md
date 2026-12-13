# Can a positive integer orbit have a derivative at the missing section?

This is an attempt to construct a local geometric object for the positive Collatz problem. It uses the [integer sections](README.md#1-an-intrinsic-description-of-the-sections) and their actual incidences, including the two fibres excluded from the affine coordinate ring. This note proves a restriction on a possible counterexample. It supplies no general existence theorem for the derivative.

## Look at the graph at two

Take $u_i=2^{K_i}x_i/3^i$ with $x_i$ successive positive odd values, $g_i=v_2(3x_i+1)$ and $K_i=\sum_{j<i}g_j$. Each $u_i$ is a dyadic integer in the sense $u_i\in\mathbb Z_2$, with $v_2(u_i)=K_i$. Consider the points

$$
P_i=(u_i,u_{i+1})\ \in\ \mathbb A^2(\mathbb Z_2).
$$

They tend to the origin. Blow up the ideal $(X,Y)$, keeping the chart $R=Y/X$. The lifted points have coordinates

$$
(u_i,r_i),\qquad r_i=\frac{u_{i+1}}{u_i}=1+\frac1{3x_i}.
$$

The second coordinate is a direction on the exceptional line, and $v_2(r_i)=g_i$. The change from odd $x$ to $r=1+1/(3x)$ is a homeomorphism from $\mathbb Z_2^\times$ to $2\mathbb Z_2$. Its inverse is $x=1/(3(r-1))$. In particular $|r(x)-r(y)|_2=|x-y|_2$.

Call the set of subsequential limits of $r_i$ the **limiting directions**. This means limits in $\mathbb Z_2$ as $i\to\infty$, not the reduction modulo two, where all those directions coincide.

**Theorem.** On reaching 1 the only limiting direction is $4/3$. On entering a nonunit cycle of least odd period $p$, there are precisely $p$ limiting directions. On escape there are infinitely many limiting directions even after restricting to $v_2(r_i)=1$, the expanding chart. Yet on escape the very same rational $r_i$ converge to 1 in the real metric.

The first two assertions follow from injectivity and periodicity. The real assertion follows from $x_i\to\infty$. Here is a proof of the assertion about the expanding chart.

## Why a finite set of directions would trap the trajectory

Suppose a positive orbit escapes. All its values exceed 1. Mark the times with $g_i=1$. For large enough $i$, marked steps have real ratio at most $11/7$ and all other steps have ratio at most $11/14$. Hence the marked times have positive lower density. Indeed if $m$ of $n$ consecutive late steps are marked, their total log gain is at most $n\log(11/14)+m\log2$. For a fixed starting time the total is bounded below independently of $n$.

Suppose the odd values at marked times have a finite set $A$ of dyadic limit points of size $M$. Compactness gives $M>0$ and implies that all sufficiently late marked values lie arbitrarily close to $A$. Each member of $A$ is an odd unit with outgoing gap one.

There are arbitrarily late strings of $M+1$ successive **marked visits** within a bounded number of odd steps. Otherwise the distance between every $M$-th marked visit and the next such one would eventually exceed any fixed bound, contradicting positive lower density. We also need a bound on the total shortcut length, since a single intermediate gap might be large. The identity
$$
K_n\log2=\sum_{i<n}\log(3+1/x_i)+\log x_0-\log x_n
$$
gives $K_n\le2n+\log_2 x_0$. Thus the marked shortcut times themselves have positive lower density on the shortcut axis. To see this between consecutive odd times, the number of odd visits through shortcut time $t$ is at least $\lfloor(t-\log_2 x_0)/2\rfloor$ for all large $t$. The same spacing argument on that axis supplies the required bounded total shortcut length.

Extract a subsequence with one fixed finite gap word between these $M+1$ marked visits, and with a dyadic limit at each of them. The finite gap conditions are clopen congruences, and the corresponding finite branch maps are continuous. Thus all transitions persist at the limits with **exactly** those valuations. Two of the $M+1$ limits agree. The subword between them makes a genuine cycle of odd dyadic units. In particular the intervening marked limits on this cycle belong to $A$.

For clarity, the trapping step needs more than recurrence near a periodic direction. For each marked cycle value $a$ the finite word to the *next* marked visit is fixed on a sufficiently small neighborhood of $a$. Its image can be confined to a ball about the next marked cycle value containing no other member of $A$. Use disjoint balls about the points of $A$, then choose smaller input neighborhoods to secure both facts at the finitely many marked cycle values. Every late marked value lies in the union of the smaller neighborhoods. Once such a value enters the neighborhood of a marked cycle value, its next marked value must therefore be in the smaller neighborhood of the prescribed successor. An entrance exists by the definition of a limit point. Induction forces the entire future gap sequence to repeat the cycle word.

Two dyadic odd units with the same infinite gap word are equal. After $l$ odd steps their difference multiplied by $3^l$ is divisible by $2^{g_0+\cdots+g_{l-1}}$. Thus the entering positive integer is itself a periodic point. This contradicts escape. In particular the proof never assumes continuity at $-1/3$, where the odd map would require an infinite gap.

## A test by arithmetic multiplicity

Let $F\in\mathbb Z_2[[X,Y]]$ be any nonzero formal equation of multiplicity $m$ at the origin, with first homogeneous part $F_m$. On every escaping positive orbit there are infinitely many expanding indices $i$ with

$$
v_2(F(P_i))=mK_i+O(1).
$$

In fact one can make the difference on the right one fixed integer along a subsequence. Divide $F(P_i)$ by $u_i^m$. The result differs from $F_m(1,r_i)$ by an element of $2^{K_i}\mathbb Z_2$. The nonzero polynomial $F_m(1,T)$ has finitely many roots, so choose a limiting direction in the expanding chart away from them. The valuation of this polynomial is eventually constant along the selected subsequence. The constant can depend on the orbit and chosen direction.

Equivalently, even on that single chart a proposed counterexample must have zero ideal of formal equations vanishing on its tail. More strongly, no equation of fixed first multiplicity can have **unbounded extra order tending to infinity on the whole selected tail**. There is no assertion that a sparse subsequence cannot have exceptional contact.

A finite-precision formulation avoids guessing a formal equation. For each precision $l$ ask for a homogeneous form $Q_l$ over $\mathbb Z_2$ of degree at most $m$, with at least one odd coefficient, such that
$$
Q_l(1,r_i)\equiv0\pmod{2^l}
$$
at all sufficiently late expanding visits. The onset may depend on $l$. If this works for all $l$ with one fixed $m$, compactness of the coefficient vectors gives a nonzero polynomial vanishing on every limiting direction of the expanding chart. Indeed pass to a fixed degree and a convergent subsequence of primitive vectors. At each tested precision every limit point obeys that congruence, so the limiting polynomial vanishes there. Conversely any finite set of directions gives such a form by multiplying the corresponding linear factors. This supplies an exact **bounded-degree** obligation for excluding escape without requiring a predetermined compatible sequence of lifts.

For a nonunit cycle the number of distinct expanding directions is at least two. There must be a growing step. If there were exactly one in an odd period $p\ge3$, the product of the real ratios would be at most $(11/7)^p/2^{p-1}<1$. Here odd states are at least 7, and the inequality already holds for $p=3$. If $p=2$, one gap one and the other two give product greater than $9/8$, while the other gap at least three gives product at most $(11/7)^2/4<1$. A single growing step cannot be a period. Thus degree one on the expanding chart would suffice for convergence, with the unit case vacuous there. On the full graph the unit case is nonvacuous and the eventual equation is $3Y-4X=0$.

## An attempted construction and a real obstruction to it

A natural attempt extends the branch at each cut while keeping the word fixed. In the common source coordinate $U$ the actual neighboring sections move by

$$
(U,V)=(u_i+t,\ u_{i+1}+t).
$$

Each individual chart has an integral tangent with derivative one. This local fact does **not** produce a regular graph through the accumulating marked points. It gives an obstruction even on the unit tail.

Indeed a single analytic function $f$ at zero interpolating all sufficiently late unit-tail values satisfies $f(u_i)=(4/3)u_i$ there. The identity principle forces $f(X)=(4/3)X$ as a germ. One can see this directly by taking the first nonzero term in the difference, which dominates on sufficiently small nonzero inputs. But the derivative required by the moving source is 1. So these prescribed first jets cannot glue even on a convergent example. Requiring the ambient moving-branch derivatives would make the proposed theorem false. Interpolating the marked **values** remains a genuinely different question.

Nor does compactness of normalized coefficients alone construct the desired finite-multiplicity equation. The product $\prod_{i<N}(Y-r_iX)$ interpolates every finite set and is monic, yet its order is $N$. It tends to zero in the formal topology. Controlling the leading multiplicity is the missing step.

All the claims in this note are written arguments. This is a proposed application of the geometric idea of looking for multiplicity, not an identification of an unpublished definition. The proof does not assert that such a finite-degree supplier exists.
