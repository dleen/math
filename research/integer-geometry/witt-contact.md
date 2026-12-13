# An exact Witt-jet test for the moving divisor

**Status.** Written proof, with independent small checks. This is a conditional route to Collatz. It establishes what a certificate must do, and gives a sharp obstruction to making it by raising multiplicities. It does not supply the certificate for an unknown positive orbit.

The [December 11 OpenAI abc preprint, sections 2.1 and 2.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) works with derivatives formed by **Witt addition**, assigning weight $p^j$ to the $j$-th coordinate. Here we apply that operation to a different problem. We use only the Witt polynomial identities, given below, and assume neither the preprint's main results nor any unannounced integer geometry.

## The question over the integers

For one fixed positive odd source $n$, let $K_i$ be the shortcut times of its odd departures. Put
$$
F(X)=-\sum_{i\ge0}\frac{X^{K_i}}{3^{i+1}},\qquad
G(X)=\frac{F(X)-n}{X-2}.
$$
See [moving-divisor.md](moving-divisor.md) for the construction and proof that $G$ is integral over $\mathbb Z[1/3][X,X^{-1},F]$ exactly on the unit basin.

For a prime $p>3$, let $\Delta=(\Delta_0,\ldots,\Delta_{s-1})$ be a formal length-$s$ Witt increment, with independent coordinates in characteristic $p$. For a polynomial $P\in\mathbb Z_p[X,Y]$ test

$$
P(\Delta,F(\Delta))=0\quad\text{through weight }p^{s-1}
\quad\text{in every slot},\qquad P(2,Y)\ne0\bmod p. \tag{W}
$$

The second test is polynomial nonvanishing, not evaluation at one chosen value of $Y$. The first is taken at the formal origin of the base using the graph. Equivalently, translate $(0,F(0))$ by the Witt vector pair $(\Delta,F(\Delta)-F(0))$. This is a constrained translation along the graph. An ambient jet identity in two independent vectors is stronger.

**Theorem.** The source reaches 1 if and only if for every prime $p>3$ and all sufficiently large integers $s$, there exists $P=P_{p,s}$ passing (W) with
$$
\deg_X P\le\lfloor p^{s/2}\rfloor,\qquad
\deg_Y P\le\lfloor\sqrt s\rfloor . \tag{1}
$$
The starting depth can depend on the prime and source. The equations need not agree between depths or between primes. Each test is finite. The quantifier over unbounded depths is essential to the inference.

The bounds are examples, with deliberate slack. In particular the obstruction to a cycle is **linear in Witt length** in the $Y$ direction for the $X$ budget in (1), even though the jet order is exponential. The proof also works using all sufficiently large lengths at two distinct primes and unbounded sequences of lengths at the others.

## 1. Computing the order without expanding the slots

We use the coefficient map $\mathbb Z_p\to W_s(\mathbb F_p)\to W_s(\mathbb F_p[[\Delta_0,\ldots,\Delta_{s-1}]])$. See [Kedlaya, Witt vectors, §3.2](https://kskedlaya.org/prismatic/sec_Witt.html) for Frobenius and Verschiebung.

For $H=\sum_{k\ge0}h_kX^k\in\mathbb Z_p[[X]]$ define $\nu_s(H)$ as the least weight in any slot of $H(\Delta)$, with $\min\varnothing=+\infty$. The formula is
$$
\boxed{\nu_s(H)=\min_{k:\,v_p(h_k)<s} k\,p^{v_p(h_k)}.} \tag{2}
$$

Here is a verification. The ghost polynomial in index $j$ is $\sum_{i=0}^j p^i X_i^{p^{j-i}}$. Its homogeneity and the triangular recursion give addition homogeneous of weight $p^j$, and multiplication bihomogeneous of weight $p^j$ in each vector. Therefore the contribution of $h_k\Delta^k$ to its own slot $j$ is homogeneous of weight $kp^j$. In characteristic $p$, multiplication by $p$ shifts one slot to the right and raises the surviving slots to the $p$-th power. For $h_k=p^i u$ with $u$ a unit, the first surviving slot is $i$, equal to $\bar u^{p^i}\Delta_0^{kp^i}$. There is no surviving slot if $i\ge s$.

If the constant survives, the answer is zero. Otherwise the smallest candidate weight $m$ is positive, unless all terms vanish. At weight $m$ the addition corrections cannot contribute. Every correction monomial uses at least two positive-weight factors because adding zero is the identity. In any one slot only one $k$ can attain the minimum. Ties in different slots do not cancel. This proves (2), including for power series since only finitely many input terms can affect any fixed weight.

In particular, to check weight $L$ one only needs $k\le L$. For $1\le k\le L$ the coefficient must vanish to $p$-adic order at least $\min(s,1+\lfloor\log_p(L/k)\rfloor)$, and the constant must vanish modulo $p^s$. Such a jet is not the ordinary $(p,X)^s$ test of [local-contact.md](local-contact.md). Multiplication by a series with unit constant preserves $\nu_s$. Indeed in Witt multiplication, if one input has all slots of weight at least $m$, so does the product, as every monomial uses a slot of that input. Apply the same argument to the inverse.

## 2. How horizontal contact forces algebraicity

Fix a prime with a full ladder of tests. By (2) the reduction $\bar F$ has ordinary contact strictly greater than $p^{s-1}$ with $\bar P_{p,s}$ over $\mathbb F_p$. The latter polynomial is nonzero by the fibre test. Put $b_s=\lfloor p^{s/2}\rfloor$, $d_s=\lfloor\sqrt s\rfloor$. Factor $\bar P_{p,s}$ into irreducibles, counted with multiplicity. If a factor already vanishes on $\bar F$, we have algebraicity. Otherwise the contact orders sum, and there are at most $b_s+d_s$ factors. To compare intersections in both directions, weight each factor $Q$ by
$$
w_s(Q)=d_s\deg_X Q+b_s\deg_Y Q .
$$
The sum of the weights is at most $2b_s d_s$. Choose a factor $Q_s$ of contact at least $p^{s-1} w_s(Q_s)/(2b_s d_s)$. The factor multiplying $w_s$ tends to infinity. The selected factor depends on $Y$ since a pure $X$-polynomial has order at most its degree.

Consecutive selected factors must be associates for all large $s$. Otherwise their nonzero resultant in $Y$ has degree at most
$$
d_{s+1}\deg_X Q_s + b_{s+1}\deg_Y Q_s
$$
and at most the corresponding expression with the roles reversed. These are bounded multiples of the respective weights because successive ratios stay bounded. The resultant belongs to the ideal of the factors, so its order at zero is at least the lesser of their two contacts. For large $s$ both contacts exceed the degree bound, a contradiction. Thus one irreducible factor has unbounded contact and vanishes identically on $\bar F$.

Only the following standard residue-field dictionary is needed to pass back to the arithmetic section. By [Christol's theorem, stated in Bridy, Theorem 1.1](https://arxiv.org/pdf/1604.08241#page=1), the coefficients of $\bar F$ are $p$-automatic. Their nonzero indicator is obtained by a letter map. Since every $-3^{-i-1}$ remains nonzero at every such prime, **the same indicator** occurs in both characteristics. [Cobham's theorem, stated as Theorem 1.10 here](https://arxiv.org/pdf/1705.08979#page=8) gives eventual periodicity of that indicator from two distinct prime bases. This argument needs no hypothesis on the speed of an orbit. One can replace those two dictionary results by requiring the elementary linear horizontal test in [local-contact.md](local-contact.md) at one prime.

Periodic support forces periodic gaps and an actual periodic tail, by uniqueness of the dyadic value of a gap word. In particular $F$ is rational in characteristic zero. This is where the special coefficient law enters.

## 3. A vertical line limits the available Witt order

Write $F=A/B$ in lowest terms with $B$ monic and $A,B$ over $\mathbb Z[1/3]$. The denominator of the period formula has constant term a power of 3 up to sign, so $B(0)$ is a unit at $p$. If the eventual cycle is nonunit, the [positive-pole argument](moving-divisor.md#what-produces-the-vertical-component) supplies a prime $p>3$ at which $A(2)=B(2)=0\bmod p$. Put $M=\max(\deg A,\deg B)$ and take $UB+VA=p^e$ in $\mathbb Z_p[X]$, with $e$ finite.

For any $P$ of bidegree at most $(b,d)$ passing the fibre test, the polynomial $L=B^dP(X,A/B)$ has degree at most $b+Md$ and some coefficient of valuation at most $ed$. Otherwise, in the $p$-torsion-free ring $\mathbb Z_p[X,Y]/(BY-A)$ multiplying by $(U+VY)^d$ forces $p^{ed}[P]\in p^{ed+1}S$ with $S$ this ring, contradicting the nonzero specialization. The [local proof](local-contact.md#the-cost-of-a-vertical-component) gives the cancellation in detail. It follows from (2) that
$$
\boxed{\quad ed<s\quad\Longrightarrow\quad
 \nu_s(P(X,F))\le(b+Md)p^{ed}.\quad} \tag{3}
$$

At this one fixed prime the right side under (1) is at most $p^{s/2+o(s)}$, strictly below $p^{s-1}$ eventually. This rules out a nonunit cycle under (W). Conversely on the unit basin the exact relation $(X^2-3)Y-A_0(X)$ has zero substituted series and specializes to $Y-n$. It passes all sufficiently large tests. This proves the theorem.

## 4. Sharp control on the signed cycle through −17

The [sharpness construction](local-contact.md#sharpness-even-with-freely-chosen-nonlinear-equations) applies to this rational section with $p=139$, $M=11$ and $e=1$. For every $b\ge10$ and $d\ge1$ it produces a polynomial $P$ with
$$
 B^dP(X,F)=139^d X^{b+11d},\qquad
 P(2,-17)=(-1)^d 2^{b+11d}.
$$

Its value at the actual marked point is a unit. Consequently the maximum possible order over all polynomials of that bidegree bound passing the fibre test is **exactly**
$$
\max_P\nu_s(P(X,F))=
\begin{cases}
(b+11d)139^d,&d<s,\\
+\infty,&d\ge s .
\end{cases}
$$

At $d=s$ the entire substituted Witt vector is zero, even as a formal vector with no weight cutoff. Yet the original graph has a vertical line over 139. Thus an unrestricted increase in multiplicity can make **all** local orders pass without resolving the obstruction. This is a control for the one-graph lifting proposal. It is not a counterexample to any theorem in the OpenAI preprint, where the tests involve different polynomials, matrices and simultaneous targets.

## 5. Why unrestricted scalar operations lose the obstruction

There is a cheaper false positive in the larger class of scalar polynomials on Witt coordinates. Write $X_0,Y_0$ for the base slots at 139. Over $\mathbb F_{139}$ both $\bar A$ and $\bar B$ are divisible by $X-2$. Consider
$$
Q(X_0,Y_0)=
 \frac{\bar B(X_0)}{X_0-2}Y_0-
 \frac{\bar A(X_0)}{X_0-2}.
$$
The divisions are polynomial divisions in the residue field. On the formal graph $Q$ vanishes identically, since $X_0-2$ is invertible at the formal origin. But
$$
Q(2,-17)=-17 B'(2)-A'(2)=-194123=60\pmod {139}.
$$

So this **one scalar equation**, linear in $Y_0$, vanishes on every slot-length graph test of arbitrary order while remaining nonzero at the actual target. If prescribed target jets are desired, take $(Q/60)^{139^r}$ for $139^r$ greater than the required target weight. In characteristic 139 it agrees with 1 at the target through that weight, since a positive-weight error is raised to the same power. All this uses only base slots. Even requiring a vector output by putting $Q$ in the first slot and zero in the other slots would still lose the information.

A Witt **ring** polynomial with lifted coefficients must use its higher slots as dictated by Witt arithmetic. For fixed $Y$-degree one it cannot pass the all-order graph test at lengths greater than one, by (3). Hence lifting scalar certificates to ring polynomials with low $Y$-degree is a substantive and potentially impossible step. This example is a failure of that attempted transfer, not of the source paper.

Adding further orbit variables also creates a trap. For example, with an auxiliary variable $Z$ for the unit orbit, $Y((X^2-3)Z-1)$ has nonzero polynomial specialization at 2 and vanishes on every joint graph containing the unit, regardless of the orbit represented by $Y$. The polynomial primitivity test here is strictly a one-source test. The [joint argument](joint-sections.md) instead uses integrality in the actual ring generated by all the chosen sections.

## 6. Why the onset must depend on the positive source

The obstruction on the signed example has consequences even when the tested source is required to be a positive integer. Fix $s,b,d$ with $d<s$ and $(b+11d)139^d\le139^{s-1}$. Put $m=b+11d$ and choose any positive $n\equiv-17\bmod 2^{m+1}$. The first $m+1$ shortcut parities match those of $-17$. At each step application of the common affine branch loses just one power of two of precision. Thus the two formal sections agree modulo $X^{m+1}$.

If the positive source passed (W) at 139, multiply its substituted series by the signed control's $B^d$. Through degree $m$ the result is exactly the polynomial $B^dP(X,F_{-17})$ of degree at most $m$. Some coefficient has valuation at most $d$ by the vertical calculation. Formula (2) then gives index at most $m139^d$ for the positive source as well, a contradiction. We only need the first $m+1$ coefficients here, even if the requested weight is far larger.

This applies to (1) for arbitrarily large $s$. Taking $n=2^{m+1}-17$ for those lengths gives positive witnesses with $\log_{139}\log_2 n=s/2+o(1)$ that fail at length $s$. Hence no uniform onset over all positive starts is possible. This does not give one fixed integer failing at unbounded lengths.

## 7. Attempting the construction

The triangular formula (2) makes it possible to compare the cost of a direct construction with the available coefficients. To force the required order $L=p^{s-1}$ there are $L+1$ equations already modulo $p$, on $(b+1)(d+1)$ unknowns. At the bounds (1) the latter is $o(L)$. A count of unknowns cannot supply a nonzero kernel. Increasing $d$ to at least $s$ evades the bad-prime test on the signed example, even while $b$ stays fixed. Increasing $b$ to $L+1$ allows the orbit-independent answer $X^{L+1}$.

The issue with importing the new Witt construction directly is more specific than a shortage of equations. Here a polynomial is evaluated **along the graph of the unknown section**. The December abc preprint's Theorem 2.1 obstructs simultaneous identities between prescribed matrices with a local height saving. Its Proposition 3.1 gives directional divisibility in Witt coordinates for a finite configuration. Neither supplies the special low-degree ring polynomial on this graph. I found no producer of such a rank defect from the positivity of the integer point. The theorem above therefore remains a criterion.

[check_witt.py](check_witt.py) checks the order formula against 579 small integral ghost-coordinate expansions, including ties in different slots. It also constructs and verifies 15 exact polynomial identities for the signed example over the local ring. These checks use no proposed abc or Vojta theorem. The large weights at 139 are obtained symbolically from the identities.
