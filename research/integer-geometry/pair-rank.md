# Pair products already detect nonlinear word complexity

**Written deduction.** The [mixed derivative problem](mixed-orders.md) tests products on one observed state, with the same cut in every factor. Here a consequence of that requirement appears at degree two, over every field. The question came from the short returns of the [Langlands word decomposition](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/algebraic-parity-complexity.md#2-the-combinatorial-cover-including-long-powers). The proof below uses only the two ends of a word and a rank calculation. It does not assume a Langlands correspondence for a Collatz trajectory.

## 1. An equivalence for any one-sided infinite binary word

Let $X_n$ be its set of length-$n$ factors, $p(n)=|X_n|$, with $X_0$ containing the empty word. Over a field $k$ put
$$
 h_2(n)=\dim_k\operatorname{span}_{X_n}\{1,x_i,x_ix_j:0\le i<j<n\},
$$
where all single coordinates $0\le i<n$ are included. These are restrictions of functions to the actual set of factors. Then
$$
               \boxed{\quad h_2(n)=O(n)\quad\Longleftrightarrow\quad p(n)=O(n).\quad} \tag{1}
$$
The constants in the proof work uniformly over fields. The statement concerns a bound at all large sizes. An isolated size with small rank does not suffice. The reverse implication is immediate.

**The price of branching.** Write $S_j$ for the length-$j$ words with two right extensions, $s_j=|S_j|=p(j+1)-p(j)$, and $b_j$ for the rank of the vectors $(1,x)$ on $S_j$, zero on the empty set. Taking the difference between values at $x1$ and $x0$ gives
$$
      h_2(j+1)-h_2(j)\ge b_j,\qquad s_j\le 2^{b_j}. \tag{2}
$$
The difference map kills all functions from the previous window, which insert injectively because every word extends on the right. Its image includes the constant and the single coordinates by multiplying by the last bit. For the second inequality project the span onto a choice of $b_j$ pivot coordinates. Projection is injective there and the entries are bits.

### Two overlapping ends

For $q\le j\le 2q+1$ we claim
$$
                         s_j\le s_q(s_q+1)b_j . \tag{3}
$$
Suppose $S_j$ is nonempty. For $q\le t\le j$ let $T_t$ consist of the length-$t$ suffixes of its members. Then $T_t\subseteq S_t$. For $t<j$ the increment $|T_{t+1}|-|T_t|$ is the number of words $u$ that admit both $0u$ and $1u$ in $T_{t+1}$. Each such $u$ starts with a left-special length-$q$ word and ends with a right-special length-$q$ word. There are at most $s_q+1$ left-special words. Indeed the length-$q$ words have indegrees zero, one or two in the factor graph of length-$(q+1)$ words. At most the initial prefix can have indegree zero. Count edges using $p(q+1)=p(q)+s_q$. Since $t\le 2q$, these two ends determine $u$. The increment is at most $s_q(s_q+1)$.

For every $t$ where the increment is positive, select two members of $S_j$ agreeing on a suffix of length $t$ but differing one place before it. Subtract their augmented rows. The rightmost nonzero coordinate is the differing position. Distinct $t$ give independent differences by triangularity, over any field. Any one augmented row contributes a further independent vector because its constant coordinate is one. Thus at most $b_j-1$ increments are positive. Starting with $|T_q|\le s_q$ proves (3).

### A quantitative bound

Set $C_n=\max_{1\le l\le n} h_2(l)/l$. Then
$$
                          p(n)\le 2^{4C_n}h_2(n).
$$
For any $2\le l\le n$ some $q$ between $\lfloor l/2\rfloor$ and $l-1$ satisfies $b_q\le2C_n$, by summing (2). An affine space of dimension $b_q-1$ meets the binary cube in at most $2^{b_q-1}$ points, by projection onto pivot coordinates of the translation space. Thus $s_q(s_q+1)\le2^{4C_n}$, also when $s_q=0$. By (2) and (3),
$$
 p(l)-p(q)\le 2^{4C_n}\big(h_2(l)-h_2(q)\big).
$$
Iterate with the same $C_n$ down to length 1, where $p(1)=h_2(1)$. This proves the quantitative bound and (1).

## 2. The same rank in the derivative algebra

For the shortcut trajectory let $Y_h=y_{h+1}$, $\epsilon_h=Y_h\bmod2$ and
$$
 E_i(h)=3^{r_{h+1}}e_{h+i}
       =-3^{-1-\sum_{l<i}\epsilon_{h+l}}\epsilon_{h+i}.
$$
Take the matrix of evaluations of $1,E_i,E_iE_j$ at all $h\ge0$, $0\le i<j<m$, including all single coordinates. Its entries belong to $\mathbb Z[1/3]$. Its reduction at 2 is precisely the matrix of (1) on the parity word. Thus its rational rank is at least $h_2(m)$ over $\mathbb F_2$, by lifting any odd minor. These are actual products in the [mixed test space](mixed-orders.md#1-a-single-pair-of-observed-coordinates), since $E_i=A_i-2A_{i+1}$.

Use as a written arithmetic input the rational Collatz factor-complexity theorem in [Paper 04](../../preprints/04-generalized-collatz-complexity/paper.tex) or the [Langlands full-limit manuscript](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/positive-parity-full-limit.md). Only the exclusion of bounded $p(m)/m$ on a nonperiodic orbit is needed. Dropping the first step preserves nonperiodicity. We obtain on every hypothetical escape
$$
 \limsup_{m\to\infty}\frac{1}{m}
 \dim_{\mathbb Q}\operatorname{span}\{1,E_i,E_i E_j:0\le i<j<m\}
       =+\infty. \tag{4}
$$
It is enough to use the products alone, since the affine part costs at most $m+1$. The same conclusion holds for the products of **unnormalized** shifts $e_{h+i}e_{h+j}$ by a common row scaling. The conclusion is about the entire sequence of observations. It does not say that the first $Cm$ observations suffice to witness an arbitrary rank.

**A consequence for formulas at every cut.** If for some constant $C$ and every sufficiently large $m$ each row $h$ is a linear combination of the next $\lceil Cm\rceil$ rows on the quadratic coordinates, the orbit must be eventually periodic. Indeed this would bound every finite initial row span by the last $\lceil Cm\rceil$ rows of a longer finite interval, by backward substitution. Consequently, on escape there are arbitrarily large $m$ and cuts $h$ at which no degree-two mixed derivative formula using that interval can assign a nonzero coefficient to $h$. The derivative kills the entire displayed family. Neither freedom of signs nor unbounded heights of the coefficients repairs this. Requiring the anchor is essential. This does not forbid a formula that skips $h$ altogether.

The missing estimate would be a bound on the actual quadratic rank, or a sufficiently short anchored relation available at every cut. The known $O(m^2)$ bound and formulas for pure powers do not give that. Even a proof of return by this route would still need to identify the unit cycle.

## 3. Why the limsup matters

Here is a binary control, independent of the integer branch condition. It is uniformly recurrent, has $p(n)/n\to\infty$, and has $\liminf h_2(n)/n=1$ over every field. This prevents a purely language-theoretic upgrade of (4) to a full limit from the same input.

Maintain a block $B$ of length $P$ with $P$ distinct cyclic windows of length $N\asymp\sqrt P$, and let $A$ be its length-$N$ prefix. Initially take $P$ large with $N=\lfloor\sqrt P\rfloor$. A random binary block works with positive probability. For any pair of starts the probability of equality is $2^{-N}$, since the $N$ equalities form disjoint chains after cutting the circle outside the two windows and ordering the starts at distance at most $P/2$. The union bound suffices.

Write $Q=\lfloor P/N\rfloor$, $m_i=Q-i$ for $0\le i<12$, and $M=\mathrm{lcm}(m_0,\ldots,m_{11})$. Use the frames
$$
 F_j=B A^{Q+1}\prod_{i=0}^{11}
        (B A^{j\bmod m_i} B A^{Q-(j\bmod m_i)}),\qquad 0\le j<M .
$$
All have length $D\asymp P$. The new block $B'=F_0\cdots F_{M-1}$ has length $P'=DM\asymp P^7$, since $M\asymp Q^{12}$ by bounded pairwise gcds. Take the largest multiple $N'$ of $D$ at most $\sqrt{P'}$ and the prefix $A'$ of that length.

In any infinite concatenation of $A,B$, the length-$N$ window at a position inside a $B$ agrees with its cyclic one since the next block starts with $A$. Thus $B$-starts are precisely occurrences of $A$ whose next occurrence is $P$ positions away. Any occurrence inside an $A$ has a further occurrence within $N$ positions. The run of $Q+1$ copies of $A$ between $B$-starts therefore identifies frame starts in the periodic concatenation of $B'$. The other run lengths identify the twelve residues, hence the frame index modulo $M$. So $B'^\infty$ has least period $P'$.

Split the frame positions into twelve fixed intervals, including the delimiter in the first. The corresponding sequences, zero outside their own positions, have periods dividing $Dm_i$. Their sum satisfies the monic recurrence $\prod_i(S^{Dm_i}-1)$ of degree $d=O(P^{3/2})<N'$. Identical cyclic $N'$-windows propagate forward and contradict the least period. Hence the construction iterates. Both new blocks are concatenations of the preceding ones beginning with $B$. Their nested prefixes define an infinite word in which each factor appears with bounded gaps, since it lies in some $B$ which begins every next-level block.

At size $N'$ every window in this limit belongs to $B'^\infty$ or $A'^\infty$ by the common-prefix property. For the former the coordinates are spanned by the first $d$ using the recurrence. The latter has at most $N'$ windows. Thus $h_2(N')\le N'+1+d+\binom{d+1}{2}=N'+o(N')$.

Meanwhile $p(N)\ge P$. For $4N\le n\le P$ use a segment $BA^tB$ with $1\le t\le\lfloor n/(2N)\rfloor-1$ from the first counter. Place the run and the first $N$ letters of the following $B$ in an $n$-window, with fewer than $P$ preceding and trailing letters of the two copies of $B$. There are at least $n/2$ placements. The first and last full occurrences of $A$ inside the window identify the placement and $t$, so $p(n)\gg n^2/N$. Combined with $p(n)\ge P$, this gives $p(n)/n\gg\sqrt{P/N}$ in that range. Monotonicity covers $[N,4N]$ and $[P,D]$. For $D\le n\le N'$ the $M$ distinct frames give $p(n)\ge M\gg N'$, with $M/N'\to\infty$. This proves the full complexity limit. Aperiodicity forces $h_2(n)\ge n+1$, since any affine dependence of the single coordinates gives a deterministic finite recurrence. This proves the claimed liminf.

The same small-rank subsequence survives the rational weighting used in §2. Form $e$ on this binary control with each one contributing the next negative power of 3. On a periodic $B'$ window every frame has the same number $W$ of ones. For the mask of slot $i$ the geometric recurrence is $S^{Dm_i}-3^{-Wm_i}$, since the mask and the count before that slot within its frame repeat after $m_i$ frames. Their product still has degree at most $d$. A normalized row differs from the periodic row by a common scalar. Products of the normalized entries consequently have rank at most $\binom{d+1}{2}$ there. The $A'$ windows add at most $N'$ rows. The single normalized coordinates have rank at least $N'$ by binary reduction. This control is a word, without an assertion that its inverse parity seed is a positive integer.

## 4. A costed version for the Langlands Frobenius histories

The [history construction](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/history-fields.md) puts an odd observation at the exponent $2^hY_h$ in characteristic two. Keep the clock as a separate coordinate, allow every observation, and for any scalar mask $f(h)\in\mathbb F_2$ set
$$
                 \mathcal W_f(U,Z)=\sum_{h\ge0} f(h)U^{2^h} Z^{2^hY_h}.
$$
The product with **the same observation index** means $\mathcal W_{fg}$. It is not ordinary multiplication of power series. In particular for the masks $\epsilon_{h+i},\epsilon_{h+j}$ the product is the exact mixed coordinate in §2 after reduction. Both the clock and the state are retained.

Allow $r$ arbitrary source masks $g_1,\ldots,g_r$ shared by all target coordinates of length $m$. For each target mask $f$ (constant, single or pair), allow a different formula
$$
       B_f\mathcal W_f=Q_f+\sum_{\nu=1}^r\sum_{i\ge0}
                    P_{f,\nu,i}\mathcal W_{g_\nu}^{\,2^i} . \tag{5}
$$
All polynomials are in $\mathbb F_2[U,Z]$, $B_f\ne0$, each sum is finite, and the separate degrees of all coefficients are at most $H$. No bound is placed on the Frobenius powers or the number of terms. The masks may change with $m$.

**Theorem.** On one escaping source,
$$
                h_2(m)\le r+2+\lfloor\log_2(H+1)\rfloor
$$
over $\mathbb F_2$. In particular $(r+\log(H+1))/m$ is unbounded on any family of such formulas valid at every large $m$.

Indeed fix $s=2+\lfloor\log_2(H+1)\rfloor$. Inspect the coefficient rectangle starting at $(2^h,2^hY_h)$ and extending by $H$ in both coordinates, for $h\ge s$. A contribution from clock $l$ with power $2^i$ would have to satisfy $l+i=h$, since neighboring clock coordinates are separated by at least $2^{h-1}>H$. At that clock, the distinct positive integer states are separated in the second coordinate by at least $2^h>H$. This forces $l=h$ and $i=0$. Thus
$$
              B_f f(h)=\sum_\nu P_{f,\nu,0}g_\nu(h)
$$
as polynomials for every such $h$. Read any nonzero coefficient of $B_f$. All target masks on that tail lie in the span of the $r$ given masks. Returning the first $s$ rows increases rank by at most $s$. Now apply (4).

Formula (5) includes arbitrary rational linear combinations after clearing the denominators at the stated height. It does not include general nonlinear uses of the inputs or an arbitrary uncharged coefficient field. In particular an abelian character calculation by itself does not give (5). Conversely, a construction of (5) within the stated linear budget on each integer would force periodicity.

[MarkedPairRank.lean](../../lean/Langlands/MarkedPairRank.lean) checks the independence under extension in (2), independence of triangular differences, and the arithmetic summation given the branching hypotheses. The factor graph and its application remain written arguments. [The checker](check_frontier.py) tests the finite branching estimates on one-sided controls.
