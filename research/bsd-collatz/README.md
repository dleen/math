# How often can a Collatz orbit use one elliptic curve?

20 December 2026 · Research note for review. The Collatz conjecture remains open. [Paper 15, §§6 and 9](../../preprints/15-cubic-brauer-weight-one-collatz/paper.pdf) contains the manuscript proofs.

The December 19 [rank paper](https://www.alphaxiv.org/abs/2612.birch-and-swinnerton-dyer-rank-conjecture) gives a way to read an upper bound on repetitions from finitely many prime counts. Its [companion on Tate–Shafarevich groups](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L1395-L1412) gives large groups of actual points on some trajectories already known to reach one. Both uses take the announced results as inputs.

Three conclusions stand out.

* At the second mark of [Paper 15](../../preprints/15-cubic-brauer-weight-one-collatz/paper.tex#L71-L107), a curve of rational rank $r$ can account for at most **$2^r$ distinct middle states**. The algebraic bound below uses classical 3-descent and Bennett. BSD replaces $r$ by the central vanishing order.
* Across $m$ distinct middles, the first two marks force total rational rank $\gg \sqrt m\log(2m)$, counting each twist once. With the separate truncated Vojta input, even the number of distinct prime supports of the second marks is $\gg m$.
* [The field calculations](fields.md) turn Selmer bounds in Papers 05, 15 and 40 into Mordell–Weil bounds and count extra directions already available over the constants of Paper 15. They also explain why large finite ranks are compatible with termination.

## What transfers from the release

The [revised TeX](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L389-L564) proves the rank equality over $\mathbb Q$ in two directions. In the first, congruences of evaluations on one space of sections play the role of intersections of Frobenius graphs. Translating flags of vanishing conditions by independent rational points gives a lower bound on a weighted prime sum. Its limiting mean gives analytic rank. In the reverse direction, changing the coupled conditions while holding the two marginal degrees fixed produces a quadratic loss of dimension. A second-moment argument detects independent translations. Recovering rational points requires compatibility with Frobenius and a height argument.

The prime counts and the rank equality apply directly to the rational twists below. A parity word by itself gives neither the compatible Frobenius actions nor the estimates on heights of sections. In particular, averaging over auxiliary choices for **one curve** in Chapter 2 does not average the curves selected by a Collatz trajectory. The rational leading coefficient formula would require another input. See the [formal scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) for the different scopes of the companion papers and their Lean results.

## 1. The two rational curves at a site

Use the shortcut map $T(n)=n/2$ for even $n$, $(3n+1)/2$ for odd $n$. A completed 110 consists of odd, odd, even departures. Its middle is $x=6s-1$ with $s$ positive and odd. All such middles occur, by starting at $4s-1$. Use the first two cubed abscissae $t_i$ and the corresponding negative ordinates of Paper 15. In each row put
$$
 U-V=k,\qquad t_i=4UV/k^2=d h^3,\qquad Y_i=-(U+V)/k,
$$
where $d$ is the unique positive cube-free integer in the rational cubeclass and $h>0$ is rational.

| Mark | $U$ | $V$ | $k$ |
|---|---:|---:|---:|
| First, $g=\gcd(3,s)$ | $(2s+3)/g$ | $2s/g$ | $3/g$ |
| Second | $9s$ | $9s-1$ | $1$ |

In both rows $\gcd(U,V)=1$. The second cubed abscissa is exactly $(3x+2)^2-1$. On
$$
 E_d:\quad v^2=u^3+d^2
$$
we have the rational point $P=(dh,dY_i)$. This is the original mark under $(u,v)\mapsto (u/d^{2/3},v/d)$ with positive real radicals. Compare the [existing twist sections](../../lean/Langlands/CMTwistTrajectory.lean) and [integer seam argument](https://github.com/dleen/langlands/blob/b49257df7b0a44cf328a1aaee57b0da4a457e673/results/integer-seam-rank.md).

Here is a short nontorsion check. Replace $d$ by $4kUV=d(kh)^3$, an isomorphic model over $\mathbb Q$. The point becomes $(4UV,-4UV(U+V))$. Its tangent slope $-6UV/(U+V)$ is nonintegral because $U+V$ is odd, at least five and coprime to $UV$. The doubled abscissa is therefore nonintegral. [Nagell–Lutz](https://wstein.org/edu/124/lectures/lecture27/lecture27/node5.html) excludes torsion. In particular every observed twist contributes at least one rank, even on a terminating path.

## 2. A repetition bound from descent

For fixed $d,k$ the support $S$ of $[UV]=[k^2d/4]$ is fixed. Brackets mean rational classes modulo cubes, and support means valuations nonzero modulo three. It is nonempty. Otherwise $U,V$ would both be positive cubes differing by one or three.

The descent homomorphism on $E_d(\mathbb Q)$ is represented at $P$ by $v-d$. Directly,
$$
 (v-d)U=V\left(\frac{-2U}{kh}\right)^3,\qquad
 \alpha(P)=[V/U].
$$
The image has dimension at most $r_d+1$ over $\mathbb F_3$, where $r_d=\operatorname{rank} E_d(\mathbb Q)$. See [Cohen–Pazuki, Definition 1.3 and Proposition 2.2](https://arxiv.org/pdf/0903.4963#page=4). The one extra dimension allows the rational 3-torsion.

For each $p\in S$, exactly one of $U,V$ carries the nonzero valuation. Thus the valuation vector of $\alpha(P)$ has no zero entries on $S$. Up to simultaneous sign, it determines the **unordered** pair of cube-free parts $A,B$ of $U,V$. Indeed the two possible entries at $p$ are $\pm v_p(UV)$ modulo three. To recover $U,V$ from that unordered pair solve
$$
                         |A a^3-B b^3|=k
$$
in positive integers, and put the larger value first. The use of an absolute value handles the swap. For $k=1$ there is at most one solution by [Bennett, Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Crelle2.pdf). In the first row $k$ fixes $g$ and hence $s$ once $V$ is known.

For $k=3$ there are at most **three** solutions. Negate both variables for a negative difference to obtain $Aa^3-Bb^3=3$ in integers. Both coefficients are units at three. Write $a=\lambda b+3w$ with $A\lambda\equiv B\bmod3$. After dividing by three the binary cubic in $w,b$ is integral of discriminant $-243(AB)^2$. It is irreducible since $A,B$ are coprime, cube-free and not both one. Apply [Delone–Nagell in Bennett, Theorem 1.3](https://personal.math.ubc.ca/~bennett/B-Cubic.pdf#page=3) to this cubic equal to one.

Take a basis of columns of the matrix of all these valuation vectors. If it has $b$ basis columns, restriction to them preserves all row distinctions, including after changing sign. There are at most $2^{b-1}$ pairs of opposite sign vectors on those columns. For nonempty data $1\le b\le r_d+1$. Consequently, writing $M_i(d)$ for the number of **distinct** middles with label $d$ in row $i$,
$$
                    M_2(d)\le 2^{r_d},\qquad M_1(d)\le 4\cdot2^{r_d}. \tag{1}
$$
The factor four adds the two possible gaps. This applies over all positive starts together. A smaller bound uses the actual dimension of the projected descent image. Simply counting all its vectors would lose the binary restriction and the identification of opposite signs.

The same proof works if $r_d$ counts only the rational span of the selected points modulo torsion. Restrict descent to the inverse image of that span in the finitely generated group. The free part has this smaller rank and the torsion contributes at most one dimension. This observation matters for the signed sums below.

## 3. Total rank and the signed sums

An ordered pair $(d_1,d_2)$ comes from at most two middles. To recall the argument, put $b=(x+1)/2$, $c=2b+9$ and $z=3b-1$. The pair fixes $[bc]$ and $[bz]$. For each active prime of $bz$, coprimality assigns its cube-free power to $b$ or $z$. At three it must go to $b$. Elsewhere $[bc]$ decides the assignment except possibly at 29, since $3c-2z=29$ and $\gcd(b,c)\mid9$. For each assignment Bennett applies to $3b-z=1$. This is the two-label argument from the [earlier note, §2](https://github.com/dleen/langlands/blob/b49257df7b0a44cf328a1aaee57b0da4a457e673/results/integer-seam-rank.md#2-two-characters-identify-at-most-two-integer-states).

Let $R=\sum_d r_d$ over the union of the two lists of labels on $m$ distinct middles, with the smaller ranks just described if desired. For any integer $j\ge1$, the labels of rank below $j$ account for at most $5\cdot 2^{j-1}R$ sites in either role combined, by (1) and positivity. There are at most $R/j$ remaining labels. Thus
$$
                   m \le 5\cdot 2^{j-1}R + 2(R/j)^2. \tag{2}
$$
For large $m$ take $j=\lfloor(\log_2 m)/4\rfloor$. At least one term is $\ge m/2$, giving $R\gg\sqrt m\log m$. With full ranks and BSD this bounds the order of the product of the distinct selected $L$-functions. It counts each label once even when it occurs in both rows.

**The same order of growth holds for the rank of the actual sums** $K_x=P_1+P_2-P_3-P_4$ on $Y^2=X^3+1$ with the four physical marks. Here is the extra argument needed to retain the additions.

1. Discard a fixed finite set of middles where two of the four labels coincide at one site. Such collisions occur, for example the last two cubed abscissae both equal 840 at $x=65$. Each label is a constant times a different pair from $x+1,x+5,x+10,3x+1$. Two equal classes force each factor in the symmetric difference to have cube-free part supported on the fixed primes dividing the constants or the nonzero pair determinants. Choose two such factors, including in the diagonal comparisons where four are available. Fixing their cube-free parts leaves an equation $A u^3-B v^3=c$ for fixed positive coefficients and fixed nonzero $c$, by eliminating $x$. There are finitely many pairs by [Evertse, Theorem 1](https://www.numdam.org/item/CM_1982__47_3_289_0.pdf#page=2) after dividing out the gcd, whose cube divides $c$. Each pair determines $x$.
2. Over the finite compositum of the selected radicals and $\zeta_3$, rationalize the point group. It is a vector space over $\mathbb Q(\zeta_3)$ by complex multiplication. The Galois group over $\mathbb Q(\zeta_3)$ acts linearly. Each real mark is an eigenvector for its abscissa character, and distinct rational cubeclasses give distinct characters since a noncube cannot acquire a cube root in a quadratic extension. Projection onto one character is $\mathbb Q$-linear.
3. Choose a rational basis of the surviving sums from the sample. Each basis element projects to at most four nonzero components. At a site using $d$ in row one or two its projection is that mark alone. Transport back to $E_d$ by the same isomorphism for every occurrence of $d$. Hence the sum of the smaller ranks is at most four times the rank of the sums. Apply (2) to the surviving sample. This lower bound on the signed sums needs no BSD.

## 4. Three coordinates give a uniform bound with an extra input

Assume [truncated Vojta, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L268) in just one setting. On $(\mathbb P^1)^3$ take the coordinate boundary at $-1,1,\infty$ in each factor, the big bundle $\mathcal O(1,1,1)$, rational points and $\epsilon=1/6$. The log canonical bundle is also $\mathcal O(1,1,1)$. For integers $y_i>1$ put
$$
       H=\log(y_1y_2y_3),\qquad B=\prod_{i=1}^3(y_i^2-1).
$$
A prime meeting multiple components of the boundary is counted **once**. Off a fixed proper closed set this gives $(5/6)H\le\log\operatorname{rad} B+O(1)$. Enlarge the set by the bounded head and choose a nonzero polynomial $f$ vanishing on its affine part. Thus away from $f=0$,
$$
                        (y_1y_2y_3)^2 < (\operatorname{rad}B)^3. \tag{3}
$$

Fix any set of primes $S$. Let $Y$ contain the $y>1$ for which the support of $[y^2-1]$ is exactly $S$. In every triple in $Y^3$, each prime of $B$ occurs to total exponent at least three. A prime active in one coordinate is active in all three, and any other prime that occurs has exponent at least three somewhere. Thus $(\operatorname{rad} B)^3\mid B<(y_1y_2y_3)^2$. Every triple lies on $f=0$. If $|Y|>\deg f$, successive univariate interpolation would give $f=0$ identically, a contradiction. **One constant $C$ bounds all support fibres**, even allowing the exponents one and two to vary. No numerical value for $C$ was extracted.

Apply this with $y=3x+2$ for the second mark. At least $m/C$ different supports occur. Even after omitting two and three there are at least $m/(4C)$, and these give different prime-to-six conductors, since $p>3$ contributes exponent two exactly when $p\mid d$. The local model is minimal there since the discriminant valuation at an active prime is four or eight, and it is additive since $j=0$. Consequently both the sum of ranks and the rank of the signed sums are $\gg m$, the latter by the projection argument. For the ratio $q_A=(25/81)(x+1)/(x+5)$, use $y=(x+3)/2$ instead. Then $y^2-1=b(b+2)$ with $b$ odd. The two factors are coprime, so $[b/(b+2)]$ determines exactly the same support as $[b(b+2)]$. This gives the same bound per rational ratio class and feeds the [fixed-start field argument](fields.md).

This step requires truncation on the product. Adding three one-variable estimates would count repeated primes three times. For a related uniformity result under Lang–Vojta see [Abramovich on stably integral points](https://arxiv.org/pdf/alg-geom/9505038). The argument here also permits different twists with the same support.

## 5. A finite prime sum and an example of rank two

Assume the rational rank equality and elliptic RH from the December release. Put $A_d(p^j)=\alpha_p^j+\beta_p^j$ for the two roots in the arithmetic normalization, taking missing roots as zero. At good primes the recurrence starts with $2,a_p$ and uses $A_{j+1}=a_p A_j-p A_{j-1}$. For $T>0$ and $N^*\ge N(E_d)$ set
$$
 \mathcal B_T(d)=
 \frac{\log N^*-2\log(2\pi)-2\gamma}{T}
 +\frac{\pi^2}{3T^2}
 -\frac{2}{T^2}\sum_{p^j<e^T}
     \frac{A_d(p^j)\log p}{p^j}(T-j\log p).
 \tag{4}
$$
Here $\gamma$ is Euler's constant. Then $r_d\le\mathcal B_T(d)$ **for every cutoff**, and $\mathcal B_T(d)\to r_d$ for fixed $d,N^*$. This finite inequality is important when the labels change with the horizon.

For the inequality use [Bober's explicit formula, Lemma 2.1](https://arxiv.org/pdf/1112.1503#page=3) with $f(t)=(\sin(Tt/2)/(Tt/2))^2$ and $f(0)=1$. The sum over zeros is nonnegative term by term under elliptic RH, and counts the central ones with weight one. The Fourier transform is $(2\pi/T)(1-2\pi|u|/T)_+$. The gamma term is
$$
 \frac{2}{T}\left[-\gamma+\int_0^\infty
        \frac{\min(1,x/T)}{e^x-1}\,dx\right]
 \le -2\gamma/T+\pi^2/(3T^2).
$$
Indeed use $\Re\psi(1+it)=-\gamma+\int_0^\infty(1-\cos(tx))/(e^x-1)\,dx$ and integrate against $f$. This proves (4) after increasing the conductor if necessary. Convergence also follows from the [rank paper, §16.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L61970-L62001). Its bounded remainder depends on the curve.

The first marks at $59\to89\to134$ and $323\to485\to728$ have $t_1=55\cdot2^3$ and $55\cdot6^3$. Both starts reach one, in 22 and 64 shortcut steps. The points on $E_{55}$ are $(110,-1155)$ and $(330,-5995)$. With columns $2,5,11$ their descent rows are $(1,1,-1)$ and $(1,-1,-1)$. Add $(1,1,1)$ from $(0,-55)$, since $[-110]=[110]$. The matrix has rank three modulo three. Thus the two points are independent modulo torsion and $r_{55}\ge2$.

For $E_{55}$ the discriminant is $-432\cdot55^4$. Its valuations at $2,3,5,11$ are $4,3,4,4$, all below twelve, so the model is minimal at each and has additive reduction there. By the conductor-discriminant bound and exponent two at additive primes above three, $N^*=432\cdot55^2$ suffices. At $T=\log 100$, [direct counting and 192-bit interval arithmetic](check.py) give
$$
                    2.81680459<\mathcal B_T(55)<2.81680460 .
$$
This pins both ranks at two under the stated inputs. The interval encloses the upper expression. The order of vanishing is an integer.

## 6. What the finite statistic detects on one orbit

For the first $H$ shortcut departures of a fixed start $n$, count **occurrences** of completed 110s wholly inside the word. Let $m_d$ count those with second label $d$ and take $N^*=432d^4$ in (4), the absolute discriminant of the integral model. For $H$ large take $T=\log\log H$ and put
$$
                   J_H(n)=\sum_{d:\,m_d>0} m_d^2\,\mathcal B_T(d).
$$
This uses prime powers below $\log H$. It needs the true local factors, including at two and three. Under the same December inputs as §5, with **no Vojta assumption**, the outcomes are as follows.

| Tail | Behavior |
|---|---|
| Reaches one | $J_H$ converges to a finite value. |
| Nonunit periodic | $J_H/H^2$ tends to a strictly positive finite limit. |
| Escape | $J_H\to\infty$ and $J_H\ll_n H^2/\log\log H$. |

Every nonunit tail has infinitely many completed sites. Consecutive odd steps must end, since a run of length $a$ forces $2^a\mid v+1$ at the start $v$. Without any further 110, odd departures are isolated, so the next odd value from $v>1$ is at most $(3v+1)/4<v$. Thus one is reached. The unit cycle itself has no 110. For a periodic tail the nonzero limiting coefficient is $\sum_d f_d^2 r_d$, where $f_d$ is the frequency of the label per shortcut step on one lap. The finite transient disappears after division by $H^2$. On escape, (4) and nontorsion already give $J_H\ge\sum m_d\to\infty$.

For the upper estimate one cannot interchange a limit over prime powers with a growing family of twists. Instead use two uniform bounds.

* **A return pays for the size of its label.** If middles $x,y$ sharing $d$ are $j$ steps apart, write $2^j y=3^q x+C$, $0\le C\le 3^j-2^j$, with $q$ odd departures. For each prime $p>3$ of $d$, select $a,b\in\{1,3\}$ so that $p\mid ax+1,by+1$. Then $p$ divides
  $$
                abC-b3^q+a2^j .
  $$
  All four such integers are nonzero. Otherwise the affine word sends $-1/a$ to $-1/b$ in the 2-adic integers. Integrality of the endpoint forces the parity at every step by reducing the numerator modulo two successively. The word starts with 10. The value $-1$ starts with 11, and $-1/3$ goes to zero and cannot finish at the specified root. This specializes the [return-word calculation](https://github.com/dleen/langlands/blob/b49257df7b0a44cf328a1aaee57b0da4a457e673/results/active-prime-chronology-test.md#1-an-upper-from-the-actual-return-words). Each integer is $O(3^j)$ and $d$ is cube-free, so $\log(2d)\ll j$. Sum consecutive gaps for one label. For singletons use $x+1\le(n+1)(3/2)^H$. In either case $m_d\log(2d)\ll_n H$.
* **Small labels cannot fill the clock on escape.** The support in §2 for the second mark is contained in the prime divisors of $2d$. Bennett's count gives $m_d\le 2^{\omega(2d)}\le 2d$ on injective paths. For $d\le\sqrt H$ use this directly, and for larger $d$ use the preceding gap bound. Thus $\max_d m_d\ll_n H/\log H$.

For $T\ge1$, Hasse's bound in (4) gives $\mathcal B_T(d)\ll \log(2d)/T+1+e^{T/2}$ by summing $2/\sqrt{p^j}$ over the prime powers and using $\log p\le T$. Hence $\max_d m_d\mathcal B_T(d)\ll_n H/\log\log H$. Multiply by $\sum m_d\le H$ to finish.

**What remains.** For escape alone, even a subsequence with total prime upper bounds on the distinct first and second labels $o(\sqrt m\log m)$ as the number $m$ of distinct sites grows would contradict (2). With §4, $o(m)$ suffices on the second labels alone. For a nonunit cycle the label set stops growing. One would need a separate exclusion or a bound on the occurrences. For example, a bounded subsequence of $J_H(n)$ for every $n$ would handle both. This is a reformulation, and the lower bound by the number of sites explains the difficulty. No such estimate is known here. The fixed-curve prime formula gives no cancellation over these orbit-selected labels. A bound independent of the starting integer would also face the arbitrarily long terminating examples in Paper 15.

## Checks and scope

The [Lean module](../../lean/Langlands/SeamTwistRank.lean) checks the two parametrizations, the twist equation and descent identity, the sign-vector bound, the finite radical and grid implications, the example's curve equations, and a conditional analytic implication. The arithmetic separation, descent image dimension, nontorsion, height inequality, field arguments, prime formula and asymptotics remain written steps. Its eight audited declarations use only the standard Lean axioms.

The [upstream solution](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean) applies the [two rank bounds](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/Assembly.lean) and identifies the Euler product with Mathlib's L-series. The [challenge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/BSD.lean) is a specification with a placeholder. [The comparison script](compare_statement.py) extracts only its definitions, checks definitional equality by reflexivity, and checks the theorem binder conversion on local Lean 4.36.0. Upstream pins 4.34.1. The upstream proof and Comparator were not run.

Run from the repository root with the local Lean dependencies installed. An optional argument to the comparison script supplies the pinned challenge file offline.

```sh
(cd lean && lake build Langlands.SeamTwistRank && lake env lean AuditResearch.lean)
python3 research/bsd-collatz/compare_statement.py
uv run --no-project --python 3.12 --with python-flint==0.9.0 python -B research/bsd-collatz/check.py
```

The arithmetic check covers $x=12j+5$ for $0\le j<10000$ across starts. It found 9,997 first-mark $(d,k)$ groups with maximum size two, and 10,000 singleton second-mark groups. This sample does not establish uniqueness for the second mark. The clock check uses six terminating starts at $H=2^{32}$. Once a trajectory reaches one, the remaining unit cycle contributes no sites. For example it gives $J_H(27)$ between $122.84609$ and $122.84610$ from ten sites. At two, if $d=4t$ with $t$ odd, the substitution $u=4X$, $v=8Y+4t$ gives the good model $Y^2+tY=X^3$. The other bad primes on these cube-free models have additive reduction. The prime sum and the field checks are separate from the sample.
