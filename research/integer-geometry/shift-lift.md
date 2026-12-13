# A finite lift on the original integer section, and the missing size bound

This is a written argument for the specific graph in [moving-divisor.md](moving-divisor.md). The useful change is that the finite interpolation step can be **constructed** on any hypothetical escape, with one equation over $\mathbb Z[1/3]$ serving all finite primes at once. On that same escape, every such construction has an unbounded cost at the real place. A lift to arbitrary finite order and a controlled lift are different assertions.

The [later marked-volume argument](marked-volume.md) strengthens the escape estimate below and gives a real upper bound.

## The three outcomes

Take a positive odd integer $n$ and put $R=\mathbb Z[1/3]$. Write $y_k$ for its shortcut orbit, $r_k$ for the number of odd departures before shortcut time $k$, and $K_i$ for the shortcut times of the successive odd departures. Use

$$
F=\sum_{k\ge0}f_k X^k=-\sum_{i\ge0}\frac{X^{K_i}}{3^{i+1}},
\qquad G=\frac{F-n}{X-2}=\sum_{k\ge0}\gamma_kX^k,\qquad
\gamma_k=\frac{y_{k+1}}{3^{r_{k+1}}}.
$$

Let $S$ remove the constant coefficient and shift the remaining coefficients down one place. In particular $S^j F=3^{-r_j}F_{y_j}$, interpreting the series of an even start with its initial zeros. These are actual later cuts of the same section.

For each $m\ge1$ seek a **finite** list $c_j\in R$, $j\ge1$, with
$$
G\equiv\sum_{j\ge1}c_j S^j F \pmod {X^m}. \tag{1}
$$
Define
$$
C_m=\inf_c\sum_{j\ge1}3^{-j/2}|c_j|
$$
using the ordinary real absolute value, with an empty infimum equal to infinity. The scale $\sqrt3$ is the positive pole of the unit section. Moving any coefficient of a unit tail two cuts later and multiplying it by 3 preserves this cost.

**Theorem.** The costs are nondecreasing. For $n$ reaching 1 at first shortcut time $t$, set $L=\max(0,t-2)$. Then

| Fate | Behavior of the same interpolation problem |
| --- | --- |
| Reaches 1 | For $m\ge L+2$, $C_m=(2+\sqrt3)(2(2/\sqrt3)^L-1)$. |
| Enters another cycle | $C_m=\infty$ for all sufficiently large $m$. |
| Escapes | Every $C_m$ is finite, but $\sum_{m\ge1} C_m^{-1}<\infty$, hence $C_m/m\to\infty$. |

In particular,
$$
 n\text{ reaches }1\quad\Longleftrightarrow\quad
 \sum_{m\ge1}\frac{1}{1+C_m}=\infty .
$$
For example an estimate $C_m\le C(n)m\log(2+m)$ for all sufficiently large $m$ would suffice. Nothing here proves it. It would also suffice to obtain $C_m=O_n(m)$ on an unbounded sequence. The ability to interpolate to every finite order by itself excludes only nonunit cycles.

## 1. Formal density with all integer primes retained

Suppose the orbit escapes. For every prime $p\ne3$, $\bar F\in\mathbb F_p[[X]]$ is irrational over $\mathbb F_p(X)$ in the sense of **not rational**. Otherwise its coefficients would be eventually periodic by the finite-field recurrence of a rational series. Reduction preserves the support exactly, including at 2. Thus the gap word would eventually repeat. Two starts with equal infinite gap words agree, by the affine identity modulo arbitrarily high powers of two. The orbit would return.

Fix $m$ and an arbitrarily late cutoff $J\ge1$. Consider the columns
$$
v_j=(f_j,\ldots,f_{j+m-1})^\mathsf T,\qquad j\ge J.
$$
They span $R^m$. Indeed a linear functional annihilating all the reduced columns modulo a prime $p\ne3$ would give a constant-coefficient recurrence on the tail of $\bar F$, which was just ruled out. Thus the columns span in every residue field. The cokernel of their span in $R^m$ is finitely generated. If nonzero it would have a nonzero reduction at some maximal ideal, by localization and Nakayama's lemma. Equivalently the ideal of the maximal minors has no prime divisor in this principal ideal domain. It is the unit ideal.

This gives a construction. Append columns until the gcd of the cleared maximal minors, after stripping factors of 3, is 1. A Bézout combination of the determinants and the corresponding adjugates gives a right inverse over $R$. On escape this terminates for **every** $m,J$ and every prescribed jet. There is no asserted bound on the last column required. In particular taking the first $m$ coefficients of $G$ gives (1). This is stronger than separate interpolation at each prime.

**In fact the coefficients can be ordinary integers.** For fixed $m$ the nonzero columns have only finitely many shapes up to scaling. Their nonzero entries are consecutive negative powers of 3 with a common minus sign. Discard the finitely many occurrences of shapes that do not recur infinitely often. The remaining columns still span over $R$, by applying the preceding argument with a later starting cutoff. For each such column $v_j$ and each $a\ge0$ there are later columns equal to $3^{-b}v_j$ with $b\ge a$. Multiplying one by $3^{b-a}$ realizes $3^{-a}v_j$ with an integer coefficient. Thus the ordinary $\mathbb Z$-span of the tail columns is all of $R^m$. This removes the denominator from the **multipliers**, not from the series being represented.

The proof also gives an algorithm without having to recognize recurrent shapes. Enumerate increasing finite column sets. Clear their denominators and the target's denominator by one power of 3 and test integer column membership by integer row and column operations. The search terminates on escape for any prescribed finite list over $R$. It need not terminate for an arbitrary target on a periodic orbit.

### Application to the local equations

For any fixed integer $r\ge0$, on escape and for **every sufficiently large $b$** there is a single polynomial of the form
$$
P=Y-n+(X-2)(U+VY),\qquad \deg U,\deg V\le b-1,\qquad U,V\in R[X]
$$
satisfying
$$
 P(2,Y)=Y-n,\qquad P(X,F)=0\bmod X^{b+r+1}. \tag{2}
$$

To see this, write $V=-\sum_{j=1}^b c_jX^{b-j}$. Then the coefficients of $G+VF$ in degrees $b,\ldots,b+r$ vanish precisely when the interpolation target in degree $k$ is $\gamma_{b+k}$ for $0\le k\le r$. The first spanning collection in the $r+1$ rows of the column calculation above can be fixed independently of $b$. Once a finite initial set of columns spans, the same right inverse serves every later target. Take $U$ to cancel the coefficients below $b$. This proves (2), including exact specialization at the original marked point. In particular one can choose $r$ tending to infinity in stages.

Consequently the vertical condition (2) in [local-contact.md](local-contact.md#the-cost-of-a-vertical-component) holds automatically on any escape. It also holds on a unit tail and is impossible on a nonunit cycle by the degree bound in that note. This completely separates its role from horizontal algebraization. In (2) above the gain can grow arbitrarily slowly, whereas the horizontal test needs much more contact relative to degree. The distinction persists when the same integer coefficients must work over all the residue fields.

More generally over $\mathbb Z[1/6]$ we may prescribe any fixed number $h$ of Taylor coefficients in $X-2$ for both coefficients of the linear equation. Replace $Y-n$ by $A_0+B_0Y$ of $X$-degree below $h$, and the multiplier by $(X-2)^h$. The new target series is $(A_0+B_0 F)/(X-2)^h$. It belongs to $\mathbb Z[1/6][[X]]$, and using $U,V$ of degree at most $b-h$ leaves $r+h$ high equations. The same proof applies. Without inverting 2 arbitrary prescriptions need not work. The actual first divided difference is integral by the edge equations.

## 2. Real cost of a lift

On escape let $b_l=2^l|f_l|$. Then $\sum_l b_l<\infty$. The only orbit estimate used here is [the real endpoint input and its derivation](joint-sections.md#escape-gives-a-second-point-over-2). It comes from [García–Tal, equation (6) and Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf#page=5). The exact shortcut equation gives $2^k\gamma_k\ge n/2$ for every $k$ because $2^j y_j/3^{r_j}$ is nondecreasing from $n$.

Put $q=\sqrt3/2<1$. In row $k$ of any lift of length $k+1$,
$$
\frac n2\le 2^k\gamma_k
\le\left(\sum_{j\ge1}3^{-j/2}|c_j|\right)
      \sup_{j\ge1}q^j b_{k+j}.
$$

This inequality is insensitive to the last cut used, signs, denominator sizes or the number of nonzero coefficients. Taking infima and summing gives
$$
\sum_{m\ge1}C_m^{-1}
 \le\frac2n\sum_{k\ge0}\sum_{j\ge1}q^j b_{k+j}
 \le\frac{2q}{n(1-q)}\sum_{l\ge1}b_l<\infty.
$$
All three outcomes in the table also hold for the variant restricting the $c_j$ to ordinary integers. The escape bound applies to every representation, the nonunit impossibility holds over the larger ring, and the following optimum uses integer multipliers.

For any positive start the first row makes the infimum positive when feasible, because $3^{j/2}|f_j|$ is bounded. On escape this follows from summability above, and on a period it follows from $2^H\le4^p$ for $p$ odd steps and $H$ halvings in a lap. Longer lifts project to shorter ones, so the costs are nondecreasing. The last half of the sum through $m$ now gives $m/C_m\to0$ on escape.

The finite lift in §1 has therefore not made the class small at infinity. A procedure using only the finite primes, even with one common integral coefficient list, can miss precisely this issue.

For fixed $m$ with an $R$-solution, its infimum $C_m$ is unchanged if real coefficients are allowed. Indeed for any finite real solution take the union of its support with that of an $R$-solution. The homogeneous kernel of the resulting rational matrix has a basis of integer vectors over the reals, by clearing denominators. Approximate the real coordinates of the difference of the two solutions in that basis by elements of $R$, which is dense in $\mathbb R$. The cost is continuous on this fixed support. No corresponding density claim is made for integer multipliers. Thus a proof that tracks only the real **minimum** cannot by itself certify feasibility at the finite places.

## 3. Finite rank and the exact unit cost

For a periodic tail the shifts of $F$ and the single vector $G$ lie in a finite-dimensional vector space over $\mathbb Q$. Projection to some finite initial segment is injective on this space. Indeed the decreasing kernels have zero intersection and their dimensions can drop only finitely often. Thus any sufficiently long solution of (1) is exact. Since $S^j F\in R[X,X^{-1},F]$, an exact solution is excluded by the [nonunit vertical component](moving-divisor.md#what-produces-the-vertical-component).

An explicit cutoff is available. If $F=A/B$ in lowest terms and $M=\max(\deg A,\deg B)$, then $BG=(A-nB)/(X-2)$ and $BS^jF$ for $j\ge1$ have degree at most $M-1$. For the shifts use $BSH=(BH-H(0)B)/X$. Agreement through $m\ge M$ therefore implies exact equality upon multiplication by $B$.

Suppose instead the source reaches 1. On the unit tail the shortcut pattern repeats every two steps. For a positive odd $n\ne1$ the last odd predecessor has $3x+1=2^g$ with even $g\ge4$. Thus the two positions just before the first 1 are both even. Put $D=1-3S^2$. The sequence $DSF$ is zero from index $L$ on. If $L>0$ its last nonzero coefficient is exactly at $L-1$, since $f_{t-2}=0$ and $f_t\ne0$. The formula for $\gamma_k$ similarly gives $S^L DG=0$, including the two terms before $t$, where $y_{t-1}=2$ and $y_t=1$. On the unit seed $L=0$ and the same identities hold from the start.

The relation $SF=(1-2S)G$ and $(1-2S)(-3-6S)=1-4D$ now give
$$
G=\sum_{k=0}^{L-1}2^k S^{k+1}F
  -3\cdot 2^L(S^{L+1}F+2S^{L+2}F).
$$
The indicated $L+2$ consecutive shifts are independent. Apply $D$ to a relation. The first $L$ shifts then have distinct last nonzero indices, and the last two vanish. The last two original shifts are independent by their opposite support parities. Every shift is killed by $S^L D$, so the first $L+2$ coefficients already determine any relation between them. Any later shift can be moved two places earlier by dividing its coefficient by 3 until it reaches the last pair. This preserves the cost of that summand, and collecting like terms cannot increase cost. Thus the displayed representation minimizes (1) for $m\ge L+2$. Summing its geometric weights proves the formula in the table.

## 4. Checks and next inference

The [companion](check_shift_lift.py) uses exact fractions and pairs representing $\mathbb Q(\sqrt3)$. It checks the unit formula on twelve starts including 27, constructs actual integer lifts at six short lengths and checks six marked equations on the terminating start 27, and detects the forced coefficient $2187/139$ at length 11 on the signed cycle through $-17$. These are bounded checks. Neither control is a positive counterexample.

The missing inequality is a joint real and integral estimate for the same columns. One useful target would be a bound on a subsequence of $C_m/m$ that can depend on $n$ but stays finite. The proof of surjectivity permits very distant columns and uncontrolled coefficients. The local contact and Witt calculations do not pay that cost.
