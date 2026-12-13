# The cost of extending the derivative to products of labels

**The gap.** A derivative detector can be cheap on individual shifts even when every extension compatible with products of the observed labels is expensive. A logarithmic number of factors per test suffices to expose the gap on any prescribed exponential scale. The same obstruction persists for the single alternating equation. At the prime 2 the exact cost stays unchanged.

## 1. Which products are being tested?

Assume an escaping integer section and use [the joint notation](joint-area.md). Fix $0<t<2$, $c=\log(2/t)$. Put
$$
 Y_h=y_{h+1},\quad \omega_h=3^{r_{h+1}}t^{-h},\quad
 W_h=(Y_h\bmod2,\ldots,Y_{h+m-1}\bmod2)\in\{0,1\}^m .
$$
Here $Y_{h+i}=y_{h+i+1}$. Two words agree exactly when the corresponding positive states are congruent modulo $2^m$, since a common step multiplies their difference by an odd unit and divides it by 2, and a mismatch gives an odd difference. The $W_h$ are actual labels on this one section. The normalized row functions $3^{r_{h+1}}e_{h+i}$ are functions of $W_h$ for $i<m$, by the formula for $f$. These functions also determine the labels by their zero patterns.

Let $P_m^{[k]}$ be the price $P_m(t)$ with the additional conditions
$$
 \sum_h a_h f(W_h)=0 \quad\text{for every multilinear polynomial of degree at most }k,
 \qquad a_h=p_h/3^{r_{h+1}}.
$$
Thus $\sum_h a_hY_h=1$ and the cost is $\sum_h \omega_h|a_h|$. The conditions test products of at most $k$ **binary** labels, including the constant. They are natural for the [derivation that kills all finite-valued sequences](dual-marker.md#1-the-derivative). They are extra conditions on a finite formula. Realizing the derivative only on the displayed linear coordinates does not imply them.

Write $P_m^{\rm all}=P_m^{[m]}$. For this price the added equations require $\sum_{W_h=w}a_h=0$ for every word. They already imply $Ep=0$. Define $A_m^{[k]}$ by adding to [the alternating equation](joint-area.md#1-definitions-and-results) the linear conditions
$$
                f_*^\top B E^\top=0,\qquad
                (f_*)_h=3^{-r_{h+1}}f(W_h),
$$
for those same functions. These hold for $pQ^\top-Qp^\top$ when $p$ satisfies the added tests. Conversely the contraction of $B$ against a reconstruction covector returns a detector annihilating the labels. The same duality argument as in [§2 of the area calculation](joint-area.md#2-the-derivative-and-the-decoder-live-on-the-same-columns) gives
$$
 \tfrac12 P_m^{[k]} L_m(t)\le A_m^{[k]}\le P_m^{[k]} L_m(t). \tag{1}
$$
Indeed a dual functional for $p$ now contains a linear combination of the label rows in addition to the rows of $M$. These extra terms contract to zero against $B E^\top$. On finite column sets use one containing an equal-word pair and a spanning set, then exhaust the available cuts. Redundant equations do not affect linear programming duality.

## 2. Full extension by a single secant

We have the exact formula
$$
       P_m^{\rm all}=\inf_{\substack{i<j\\ W_i=W_j}}
                  \frac{\omega_i+\omega_j}{|Y_i-Y_j|}. \tag{2}
$$
A pair gives the upper estimate by weights $\pm1/(Y_i-Y_j)$. Conversely inside each class transport the positive masses of a finite feasible list to its negative masses. All masses match, and each transported amount gives a contribution bounded by its cost divided by the right side of (2). Sum the bounds. The classes include an equal-word pair since there are infinitely many distinct states and finitely many words.

At 2 the least integer power clearing the detector is $2^m$ even for the full extension. Indeed some word has two different possible next labels. Otherwise every length-$m$ word evolves deterministically to an eventual period, impossible on escape. The two corresponding $Y$ values differ with valuation exactly $m$, and multiplication of the secant weights by $3^{r_{h+1}}$ leaves that valuation cost unchanged. The last row $2^{-m}$ of the target forces it. Combining with an integral reconstruction over $\mathbb Z[1/3]$ gives the same dyadic multiplier for the alternating problem at sufficiently large depths, with necessity from the entries of $J$. These conclusions for the enhanced tests are **local at 2**. Odd factors of a secant denominator have not been removed.

## 3. Recovering the full price with few factors

**Interpolation lemma.** On any $N$ distinct binary words, data of magnitude at most $M$ admit an interpolating multilinear polynomial of degree at most $\lfloor\log_2 N\rfloor$ and maximum magnitude on the entire cube at most $M\exp(O(\log^2(2N)))$.

To isolate one point, look for a coordinate on whose side there are at most $N/2$ points. At most one point lacks such a coordinate, because it would have the strict majority value everywhere. For each point with such a coordinate, recursively isolate it on that side and multiply by the one-bit indicator of the side. This raises degree by one and never increases the supremum norm. Use the constant one minus the sum of the other isolators for the exceptional point if present. Starting at $N=1$, the isolator norm therefore satisfies $B(N)\le1+N\max_{j\le N/2}B(j)$, giving the asserted bound after summing the $N$ data. Reduce powers of Boolean variables after multiplication. The proof uses no spacing, density or randomness of the words.

**Theorem.** For any fixed $K>0$ there is a constant $C=C(K,t)$ such that, for all sufficiently large $m$ on this one escape and $k\ge\lfloor\log_2\lceil Cm\rceil\rfloor$,
$$
        \boxed{\quad \min(P_m^{[k]},e^{Km})=\min(P_m^{\rm all},e^{Km}).\quad} \tag{3}
$$
So even when one asks for an arbitrary prescribed exponential range of prices, logarithmic degree suffices. The size of the family of all these tests can be large.

To prove this put $P_*=\min(P_m^{\rm all},e^{Km})$. On each observed word $w$ the closed intervals
$$
                  [Y_h-\omega_h/P_*,\,Y_h+\omega_h/P_*]\qquad (W_h=w)
$$
intersect pairwise by (2), hence have a common point by the interval property and compactness of any one member. Choose the point $b_w$ nearest zero. The elementary estimates
$$
       Y_h/\omega_h=t^h\gamma_h\ll_n(h+1)^{1/3}e^{-ch},
       \qquad Y_h+1\le(n+1)(3/2)^{h+1} \tag{4}
$$
give a global bound for these choices. For $h\ge Dm$, where $D>K/c+1$, the interval contains zero for large $m$. Hence $0\le b_w\le(n+1)(3/2)^{Dm+1}$ from the lower endpoints of the remaining intervals.

Interpolate these values on just the distinct words in $0\le h<\lceil Cm\rceil$. The lemma gives a polynomial $f$ of the stated degree and supremum at most $\exp((D\log(3/2)+o(1))m)$. Choose $C>D$ with $cC>K+D\log(3/2)$. For $h\ge\lceil Cm\rceil$, use (4) and $Y_h\ge1$ to obtain $|Y_h-f(W_h)|/\omega_h\le e^{-Km}$ for large $m$. On earlier indices the error is at most $1/P_*$ in the same norm by construction. Consequently every feasible list at this degree satisfies
$$
        1=\sum_h a_h(Y_h-f(W_h))\le P_*^{-1}\sum_h \omega_h|a_h|.
$$
This proves (3) since $P_m^{[k]}\le P_m^{\rm all}$.

## 4. A separation in real cost and in the length of the formula

Take $k_m=\min(m,\lceil\log_2(m\log(m+2))\rceil)$. This eventually meets the requirement of (3) for **every fixed** $K$. With $\lambda^+=\limsup_{i\to\infty}i^{-1}\log y_i$, one has on every escape
$$
 \liminf_m \frac{\log P_m^{[k_m]}}{m}
       \ \ge\ c\,\frac{\log2}{\lambda^+}
       \ \ge\ c\,\frac{\log2}{\log(3/2)} . \tag{5}
$$
The first right side is $+\infty$ when $\lambda^+=0$.

Indeed let $a>0$ satisfy $a\lambda^+<\log2$. For sufficiently large $m$ every $Y_h$ with $h<am$ is strictly below $2^m$. On each class subtract from $Y_h$ its common least nonnegative residue modulo $2^m$. The result vanishes through this initial interval and lies between zero and $Y_h$ later. Thus (4) bounds the normalization of a full detector by $\exp(-cam+o(m))$ times its cost. Now use (3) with any $K>ca$ and let $a$ approach the stated threshold. The bound on $\lambda^+$ follows from the second inequality of (4).

**Joint consequence.** If the state growth rate $\lambda$ exists, there are unbounded depths along which
$$
 \liminf \frac1m\log\frac{A_m^{[k_m]}}{A_m(t)}
        \ \ge\ c\left(\frac{\log2}{\lambda}-1\right)>0. \tag{6}
$$
In the zero-rate case the lower bound is infinite. Take a diagonal subsequence on the upper side of [the isolated-rank result](joint-area.md#6-what-the-hypotheses-buy), so $\limsup m^{-1}\log P_m(t)\le c$. Divide (1) by the base upper bound $P_m(t)L_m(t)$ and apply (5). If $d_m=m-o(m)$ the bound holds at **all** sufficiently large depths in the liminf sense. This compares two minimizations on the same integer section and uses no assumption of a common optimal list.

**There is also an unconditional gap in the last required cut.** On escape the reduction of $e$ modulo 2 is nonrational by [the spanning argument](shift-lift.md#1-formal-density-with-all-integer-primes-retained). It therefore has arbitrarily large nonsingular leading Hankel squares of size $N$ by the field-independent [leading-minor argument](marked-volume.md#5-why-the-graph-cannot-have-very-long-low-rank-stretches-on-escape). At $m=N-1$, $H$ with cuts $0,\ldots,m$ reduces to precisely that square, since $e_i=\gamma_i-2\gamma_{i+1}$. Both unextended operations and their alternating lift exist on this grid over the rationals, with the optimal dyadic allowance. But for fixed $1<a<\log2/\log(3/2)$ the labels of all cuts before $am$ are distinct at large $m$. The interpolation lemma isolates each cut by degree $k_m$. The extended detector would have to vanish on this whole support. The extended alternating equation also cannot be solved there by the contraction in §1.

The construction explains why tensoring a cheap linear detector and identifying its observation indices is dangerous. Products on independent observations do not automatically yield the derivative rule on a single observation. The algebraic derivation exists on the sequence algebra even on a hypothetical escape, and the estimates here measure the extra cost of realizing it on the actual integer rows. Pigeonhole in the first $2^m+1$ observations gives the crude upper bound $6(3/t)^{2^m}/2^m$ in (2). It does not give an upper bound comparable with the linear detector. The full detector can always use just two observations, potentially very far apart.

## 5. The exact rate in terms of the first repeated label

Write $\tau_m$ for the least $j$ with $W_i=W_j$ for some $0\le i<j$. Then $\tau_m\to\infty$ by distinctness of the states and the residue interpretation. When the state growth rate $\lambda$ exists,
$$
                \boxed{\quad\log P_m^{\rm all}=c\tau_m+o(\tau_m).\quad} \tag{7}
$$
The proof needs a lower bound for the difference of two states, including nearly coincident times. In fact
$$
        \log |Y_j-Y_i|=\lambda j+o(j)\qquad\text{uniformly for }i<j.
$$
For $\lambda=0$ use the lower bound 1 and the growth assumption. For $\lambda>0$, on any sequence of pairs pass to a subsequence with $i/j$ convergent. If the limit is less than 1, the smaller index gives an exponentially smaller value. Otherwise $d=j-i=o(j)$, and iteration gives $2^dY_j=3^a Y_i+C$ for some $a\le d$, with $0\le C\le d3^d$. Since $|3^a-2^d|\ge1$, we have $2^d|Y_j-Y_i|\ge Y_i-d3^d=e^{\lambda j+o(j)}$. These alternatives rule out any violation of uniformity. Also $\log(\omega_i+\omega_j)=(c+\lambda)j+o(j)$ uniformly by the edge product. Use (2), bounding all later pairs below and the first pair above.

If also $d_m=m-o(m)$ in the Hankel rank notation of [the joint calculation](joint-area.md), it follows from (1) and (3) there that
$$
       \log A_m^{\rm all}=c\tau_m+(c+2\lambda)m+o(\tau_m+m).
$$
Here the full extension measures a different property of the same section than the unextended linear lift. In (7) and here, $\tau_m$ is measured in indices of observations, not in values of the integer states.

## 6. A quantitative witness on one product

Even an approximate extension faces a constraint. Suppose $\lambda$ exists. Along **any** depths and exact linear detectors satisfying $\|p\|_t\le\exp(cm+o(m))$, some product of at most $\log_2 m+O(1)$ binary labels obeys
$$
 \left|\sum_h a_h\prod_{i\in I}(W_h)_i\right|
      \ \ge\ \exp(-O(\log^2 m))\sum_h |a_h|,\qquad |I|\le\log_2 m+O(1). \tag{8}
$$
The empty product can be omitted if the detector annihilates constants.

Choose $1<a<\log2/\log(3/2)$ and $H=\lceil am\rceil$. The first $H$ labels are distinct. The contribution of $h\ge H$ to $\sum |a_h|Y_h$ is at most $\exp(-c(a-1)m+o(m))$ by (4). Thus the mass $\sum_{h<H}|a_h|$ is at least $\exp(-\lambda am-o(m))$ by normalization. Meanwhile the mass $\sum_{h\ge H}|a_h|$ is bounded above by $\exp(-\lambda am-c(a-1)m+o(m))$ since $\log \omega_h=(c+\lambda)h+o(h)$ uniformly on tails in the sense of relative error in the exponent.

For clarity the finite estimate used on the first $H$ words is as follows. If all sums of weights on sets defined by fixing at most $k$ coordinates have magnitude at most $M$, and $H<2^{k+1}$, then every individual weight has magnitude at most $B_k M$, where
$$
 B_0=1,\qquad B_{k+1}=1+2^{k+2}B_k.
$$
Apply induction on each minority side and subtract the sum of the other weights from the total for the possible exceptional word. [MarkedLabels.recover](../../lean/Langlands/MarkedLabels.lean) checks this estimate and its zero-error consequence in Lean. Since $\log B_k=O(k^2)$, some test detects at least a fraction $1/(H B_k)$ of the initial mass with $k=\lfloor\log_2 H\rfloor$. Restoring the late observations only incurs the exponentially small relative error above. Expanding the test, including its zero-bit factors $1-(W_h)_i$, into at most $2^k$ monomials proves (8).

This applies directly to an alternating lift $B$ with cost at most $L_m(t)\exp(cm+o(m))$. Enlarge its finite column set to span the rows. Take a dual maximizer $v$ for reconstruction there, normalized by $|(E^\top v)_h|\le t^{-h}$. If its objective is $L_{\rm fin}=b^\top v\ge L_m(t)$ then $p=B E^\top v/L_{\rm fin}$ is a detector by (4) of the joint note. Its price is at most twice the area cost divided by $L_{\rm fin}$. Thus (8) exhibits a mixed product test in the **same** alternating solution. This accounts for cancellation among any number of decomposable summands.

[The exact checks](check_joint.py) test all nonempty subsets of the three-bit cube and compare weighted secants with independent interval certificates. The asymptotic estimates are written arguments.

## 7. The effect of changing the real weight

**At the endpoint the extension costs nothing extra.** At $t=2$ write $L=\lim_h 2^h\gamma_h$, allowing $+\infty$. This limit exists by monotonicity and is finite by [the real endpoint input](joint-sections.md#escape-gives-a-second-point-over-2), which is unnecessary for the following equality if $1/\infty=0$. For every fixed depth,
$$
            P_m(2)=P_m^{[k]}(2)=P_m^{\rm all}(2)=1/L.
$$
The initial coordinate gives the lower bound. For the upper bound take a recurring word, fix its first occurrence $i$ and send $j$ to infinity within that class in (2). Since $Y_j\to\infty$ and $\omega_j/Y_j=1/(2^j\gamma_j)$, the secant cost tends to $1/L$. The use of an infimum over an unbounded set of cuts matters here.

**For sufficiently small fixed $t$ the exponential separation requires no growth limit.** This supplementary observation changes the weight and is not an unconditional assertion at $\sqrt3$. Fix $\delta=1/10$ and a nonsingular leading $N$ square of $e$. Take $m=\lfloor(1-\delta)N\rfloor$ and the first $N+k$ cuts of $G$ beginning at zero, $k=N-m$. For the derivative dual polynomial $D$ of degree at most $m$ we have $|(D(S)G)_j|\le t^{-j}$ there. On the first $N+k-1$ cuts of $e$ this bounds the values by $(1+2/t)t^{-j}$. For $0<t\le1$ all $k$ translates $D,\ldots,Z^{k-1}D$ paired with the unscaled $N$ square thus have entries bounded by $3t^{-(N+k)}$.

By [the translated-volume lemma](marked-volume.md#2-the-volume-of-a-single-polynomial-moving-through-a-register), complete those rows on the orthogonal complement and apply Hadamard. For $D\ne0$ this gives
$$
 M(D)^k3^{-N(N+1)}
       \le (3\sqrt N\,t^{-(N+k)})^k N^{N-k}.
$$
The determinant lower bound uses $v_3$ denominators bounded in each permutation by $\sum_i(i+\sigma(i)+2)=N(N+1)$. Surjectivity follows since an exact dual annihilator would annihilate the nonsingular $e$ square. Using $|D(1/2)|\le 2^m M(D)$ gives along these depths
$$
 \limsup \frac{\log P_m(t)}{m}
 \le \frac{1+\delta}{1-\delta}\log(1/t)
       +\frac{\log3}{\delta(1-\delta)}+\log2 .
$$
The coefficient of $\log(1/t)$ is strictly smaller than $\log2/\log(3/2)$ in (5). Therefore the enriched-to-base area ratio is exponentially large on this subsequence for every sufficiently small fixed $t>0$, by (1) and the base comparison. This argument covers irregular growth only at these more heavily weighted prices. The sharper calculation in §4 retains the original weight when the state growth rate exists.
