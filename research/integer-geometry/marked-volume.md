# Recovering an arithmetic equation from one real interpolation

**Written result, independent of the December conjectural applications.** The [two-place calculation](two-place-volume.md) measured the cost of adding a single column. Here one interpolating polynomial acts in many directions at once. The resulting volume comparison works in **both** directions. It does not yet exclude an escaping section of large rank.

## 1. Statement

Use the shortcut orbit $y_i$ of a positive odd integer $n$, the number $r_i$ of odd steps strictly before $i$, and the [moving section](moving-divisor.md)
$$
 F=\sum f_iX^i,\qquad f_i=-\frac{y_i\bmod 2}{3^{r_i+1}},\qquad
 G=\frac{F-n}{X-2}=\sum\gamma_iX^i,\qquad
 \gamma_i=\frac{y_{i+1}}{3^{r_{i+1}}}.
$$
Let $S$ drop the constant coefficient. Set $e=SF=(1-2S)G$ and $\pi=\sqrt3$. Write
$$
 R_m=\inf\left\{\sum_{j\ge1}|c_j|\pi^{-j}:
 G=\sum_{j\ge1}c_j S^j F\bmod X^m,\quad c_j\in\mathbb R,\quad
 \text{finite support}\right\},\qquad
 d_m=\operatorname{rank}_{\mathbb Q}(e_{i+j})_{0\le i,j<m}.
$$
The [earlier cost](shift-lift.md) $C_m$ requires $c_j\in\mathbb Z[1/3]$. The two infima agree whenever this is feasible. Call an orbit escaping if it has infinitely many distinct states.

**Theorem.** With absolute implicit constants,

* For every positive odd seed, $\log(2+R_m)\ll d_m+\log(n+1)$. A real lift of this size can be taken with last cut $O(m+\log(n+1))$.
* If the orbit never visits 1, $d_{\lfloor m/2\rfloor}+\log(n+1)\ll\log(2+R_m)$ for $m\ge2$.
* On escape, for sufficiently large $m$,
$$
 \boxed{\quad \sqrt m\ll\log(2+C_m)\ll m,\qquad
         \limsup_m\frac{\log(2+C_m)}{m}>0 .\quad} \tag{1}
$$

There is an effective conversion in the second assertion. Set $l=\log(2+R_m)$. If $m$ exceeds a sufficiently large absolute multiple of $l$, one obtains $A,B\in\mathbb Z[X]$ of degree and logarithmic coefficient height $O(l)$ with
$$
 B(0)B(2)\ne0,\qquad A(2)=nB(2),\qquad BF-A=0\bmod X^{m-O(l)}. \tag{2}
$$
Thus the real lift recovers a low-degree rational graph with the correct value at the mark. Its specialization can still have a nonunit factor $B(2)$. The proof also gives a short rational lift of cost $\exp(O(l))$ at the reduced depth.

To rule out escape it would now suffice to bound the real price by $\exp(o(m))$ at all large depths, or by $\exp(o(\sqrt m))$ along any unbounded subsequence. A real estimate alone would leave the nonunit cycle case. The analogous estimate for $C_m$ would also handle cycles by [failure of integral feasibility](shift-lift.md#3-finite-rank-and-the-exact-unit-cost). No such estimate is proved here.

## 2. The volume of a single polynomial moving through a register

For a nonzero polynomial $P$ let $M(P)$ be its Mahler measure, the geometric mean of $|P|$ on the unit circle. We use three elementary facts. The Euclidean volume of the coefficient vectors
$$
                   P,ZP,\ldots,Z^{k-1}P
$$
in any space containing them is at least $M(P)^k$. Indeed the successive Gram–Schmidt distances are coefficient norms of $P$ times monic polynomials. The coefficient norm dominates the geometric mean by Parseval and Jensen, and the Mahler measure of a monic polynomial is at least one. The root formula also gives $\|P\|_1\le 2^{\deg P} M(P)$.

Finally, if $P(a)=1$ at $0<a<1$ and $\|P\|_1\le L$, then
$$
 M(P)\ge L^{-2a/(1-a)}. \tag{3}
$$
The Poisson average of $\log|P|$ at $a$ is at least zero by subharmonicity. The Poisson kernel is at least $(1-a)/(1+a)$. Integrate the nonnegative function $\log L-\log|P|$ against this kernel to obtain (3). This is the point of keeping the integer mark throughout the change of volume.

## 3. A marked real lift forces a rank bound

Assume 1 is never visited. Every odd state is at least 7 since 3 and 5 reach 1. Use
$$
 \sigma=22/21,\qquad \beta=2/\sigma,\qquad \rho=\pi/\beta<1,\qquad b_i=\beta^i\gamma_i.
$$
The ratio $\gamma_{i+1}/\gamma_i$ is $1/2$ or $(1+1/(3y_{i+1}))/2$. Hence $b_i$ is positive nonincreasing. For a lift of cost $C$, let $Y=\max_{1\le k\le m}y_k$. Row $i<m$ gives
$$
 1\le C\sup_{j\ge1}\min\{\pi^j/y_{i+1},\rho^j\}.
$$
For the first estimate use $r_{i+j}\ge r_{i+1}$. For the second use $|f_{i+j}|\le\gamma_{i+j-1}/21$ and $\beta<21$. The two bounds cross at $\beta^j=y_{i+1}$. Thus $1\le n\le Y\le C^{\log\beta/\log(\beta/\pi)}\le C^7$, using the initial odd step.

For any $D\ge1$ truncate the lift and put
$$
 P(Z)=1-(1-\sigma Z)\sum_{j=1}^D c_j\beta^{1-j} Z^{j-1},
 \qquad L=1+4C .
$$
Here $P(1/\sigma)=1$ and $\|P\|_1\le L$ since $(1+\sigma)\beta<4$. The exact relation $e=(1-2S)G$ and the tail estimate above give
$$
              |(P(S)b)_i|\le C\rho^{D+1} b_i \qquad(0\le i<m). \tag{4}
$$
This estimate has no dependence on the last cut, the field of coefficients or the number of summands.

### The same minor at two places

Take $2\le N\le m$, any $N$ distinct rows $i$ in $0\le i\le m-N$, and the $N$ columns $0\le j<N$ of $H_{ij}=b_{i+j}/b_i$. If the determinant is nonzero then
$$
 |\det H|\ge \sigma^{-N(N-1)/2}Y^{-N}. \tag{5}
$$
Indeed, pull $\beta^j$ out of column $j$ and $1/y_{i+1}$ out of row $i$. The remaining entry is $y_{i+j+1}/3^{r_{i+j+1}-r_{i+1}}$. Clear the largest power of 3 in any permutation term. On a maximizing permutation use
$$
             3^{r_{i+j+1}-r_{i+1}} y_{i+1}\le 2^j y_{i+j+1}.
$$
This follows by dropping the positive additions on the edges. The resulting numerator is a nonzero integer. The product uses each column once and all end states are at most $Y$, proving (5). Clearing the worst denominator in each entry independently would lose the comparison.

Now take $D=\lfloor N/2\rfloor$, $k=N-D$. Apply $H$ to the $k$ translates from §2. Each output entry has absolute value at most $C\rho^{D+1}$ by (4) at the translated row and $b_{i+j}\le b_i$. Complete the input by an orthonormal basis of the orthogonal complement. The input volume is at least $L^{-42k}$ by (3). Every entry of $H$ lies in $[0,1]$, so its operator norm is at most $N$. Hadamard gives the safe bound
$$
 |\det H|\le N^N L^{43k}\rho^{k(D+1)}. \tag{6}
$$
Combining (5) and (6), using $k(D+1)\ge N^2/4$, gives
$$
 \eta N\le\log N+50\log L,\qquad
 \eta=-\tfrac14\log\big((\sqrt3/2)(22/21)^3\big)>0 .
$$
The sign is exact since $3\cdot22^6<4\cdot21^6$. Consequently for $N=\lceil A_0\log L\rceil$ with a sufficiently large absolute constant $A_0$, the first $N$ columns on **all** rows through $m-N$ are dependent, provided $N\le m$. This remains true if there are fewer than $N$ available rows.

The row and column scalings are invertible. Thus a nonzero rational polynomial of degree $t<N$ annihilates $\gamma$ on these rows. If $2N>m$ the desired rank bound is trivial. Otherwise $t\ge1$ and we can extend the first $t$ coefficients by this recurrence. The extension agrees through index $m-N+t$. Its image under $1-2S$ has rank at most $t$ and agrees with $e$ through index $m-N+t-1$. In the $\lfloor m/2\rfloor$ square the remaining error is supported in the last at most $N-t$ rows. Thus $d_{\lfloor m/2\rfloor}\le N$. Taking lifts arbitrarily near the infimum proves the second assertion.

## 4. Recovering the mark and going back from rank to cost

Here 1 may be visited. We use $\gamma_i\le n$ since $\gamma_0=(3n+1)/6$ and the ratios are at most $2/3$.

**Small dependence lemma.** Suppose the matrix $(e_{i+j})_{0\le i<s,\,0\le j\le2r}$ has rank at most $r$, with $r\ge1$ and $s\ge100r+\lceil\log_2(n+1)\rceil$. There is an integer polynomial $D$ of degree $t\le2r$, with $\log\|D\|_1=O(r)$, such that
$$
             D(1/2)\ne0,\qquad D(S)G=0\bmod X^s . \tag{7}
$$
In particular $G=Q(S)e\bmod X^s$ for
$$
 Q(Z)=\frac{1-D(Z)/D(1/2)}{1-2Z},\qquad \|Q\|_1\le\exp(O(r)).
$$
Indeed, $|D(1/2)|\ge2^{-t}$ and exact division by $1-2Z$ does not increase the one-norm, by its Laurent expansion at infinity.

To prove (7), normalize up to $r$ independent rows separately to integers of size at most $3^{2r}$. This is possible because successive nonzero entries in a row decrease by a factor 3. Put $J=(2r+1)3^{2r}$. On coefficient lists in $\{0,\ldots,J\}^{2r+1}$ each normalized row takes at most $1+J^2$ values, since the entries can be chosen nonnegative. Two lists have identical image. Their difference gives a nonzero $D$ of one-norm at most $(2r+1)J$ killing $e$ through $s$ rows.

Put $z=D(S)G$. Then $z_0=2^s z_s$, with $z_s\in\mathbb Z[1/3]$ and $3^{2r+1}z_0$ integral. The latter integer is divisible by $2^s$ but has magnitude at most $3^{2r+1} n(2r+1)J<2^s$. Hence $z_0=\cdots=z_s=0$. If $D(1/2)=0$, divide by $1-2Z$ in $\mathbb Z[Z]$. The quotient kills $e$ on at least these same $s$ rows and has no larger norm. Repeat to obtain (7). A nonzero constant cannot kill $G$.

**From a recurrence to (2).** Write $B(X)=X^tD(1/X)$ and take $U$ to be the part of $BG$ of degree below $t$. Then $BG-U=0\bmod X^{s+t}$ by (7). Set $A=nB+(X-2)U$. This gives $A(2)=nB(2)$ and $B(0)B(2)\ne0$. Multiplying both $A,B$ by $3^t$ clears the denominators and gives logarithmic height $O(r+\log(n+1))$. Apply the lemma with $r=N$, $s=m-3N$ in §3. The $2N+1$ columns through these $s$ rows agree with the rational extension there. Their rank is at most $t_{\rm ext}<N$. Taking $C\le 1+R_m$ and $m$ sufficiently large relative to $l$ ensures the size hypothesis and proves (2).

### A uniform exponential upper bound, including high rank

First prove $\log(2+R_m)\ll m+\log(n+1)$. Put $s=200m+\lceil\log_2(n+1)\rceil$ and $J_0=s+4m$. Form the $2m$ by $J_0$ rectangle $H=(e_{i+j})$ starting at zero.

If the rows are dependent, a polynomial of degree below $2m$ annihilates $e$ on $J_0$ rows. Its translates show that the first $4m+1$ columns through $s$ rows have rank at most $2m$. In detail, use the leading coefficient to express each successive column in terms of earlier ones. All required translates are by at most $4m$. Apply the lemma with $r=2m$.

Otherwise use the dual of finite-dimensional one-norm minimization for cuts $1$ through $J_0+m$. A feasible dual vector has polynomial $P=\sum_{i<m}p_i Z^i$ with
$$
     |\sum_{i<m}p_i e_{i+j}|\le\pi^{-j-1}\le1
                       \qquad(0\le j<J_0+m).
$$
Its objective is $\sum_{i<m}p_i\gamma_i$. The finite map onto the first $m$ rows is surjective by full row rank. The dual optimum equals the minimum cost, equivalently by separation of the scaled column hull and its negative taken together.

Take the $m+1$ translates of $P$ as rows of length $2m$ and complete them by orthonormal rows in their orthogonal complement. For $P\ne0$ this change of basis has determinant at least $M(P)^{m+1}$ in magnitude. Each translated row times $H$ has entries bounded by one. Each additional row times $H$ has entries at most $\sqrt{2m}$ since $|e_i|\le1$. Take any nonsingular maximal minor of $H$. Its determinant has magnitude at least $3^{-2m(2m+J_0)}$ by clearing denominators. On that minor Hadamard gives
$$
        M(P)^{m+1} 3^{-2m(2m+J_0)}\le (2m)^{2m}.
$$
Consequently $|\sum p_i\gamma_i|\le n2^{m-1}M(P)\le\exp(O(m+\log(n+1)))$. This proves the uniform estimate. Translating one witness into $m+1$ directions removes an entire power of $m$ from the logarithmic determinant cost.

Finally if $m\ge100(d_m+1)+\lceil\log_2(n+1)\rceil$, the small dependence lemma with $s=m$, $r=d_m+1$ gives a lift using at most the first $2r$ cuts. Otherwise the uniform bound is already $O(d_m+\log(n+1))$ on the logarithmic scale. This proves the first assertion. The short support is for a real representation. Passing to the integral infimum on escape may require longer support.

## 5. Why the graph cannot have very long low-rank stretches on escape

Take $r=d_m+1$. For $m$ large compared with $\log(n+1)$, either $m<100r+\lceil\log_2(n+1)\rceil$, giving a linear lower bound already, or §4 supplies (7) with $s=m$. Extend $G$ by this recurrence to a rational $G'$ with denominator $X^tD(1/X)$ and numerator of degree below $t$. Put $F'=n+(X-2)G'$. It agrees with $F$ to order at least $m+t$, is regular at 2 and satisfies $F'(2)=n$.

The actual sequence $T_k=1+2\sum_{j<k} f_j=3^{-r_k}$ satisfies
$$
                 (T_{k+1}-T_k)(3T_{k+1}-T_k)=0. \tag{8}
$$
Construct $T'$ from $F'$ in the same way. Starting at $k=1$, $T'_k$ is a linear observation of a state of dimension $t+1$ advancing by a fixed matrix. Use the $t$ consecutive coefficients of $G'$ starting at $k-1$ and the current $T'_k$, since $f'_k=\gamma'_{k-1}-2\gamma'_k$ and the recurrence supplies the next coefficient. The defect in (8) is therefore a linear observation on the symmetric square of this state, of dimension at most $(t+1)(t+2)/2$. If $m-1$ is at least this large, the initial zeros force every defect to vanish by Cayley–Hamilton. The case $k=0$ already agrees.

It follows that $T'_0=1$ and each successive ratio is 1 or $1/3$. Thus the coefficients of $F'$ belong to $\mathbb Z[1/3]$ and obey the full two-branch coefficient law. The dyadic series converges at 2 and equals $n$ by the rational identity and regularity there. The law and this one value uniquely recover every symbol. The first coefficient is $0$ or $-1/3$ according to the parity of the value. Delete it, divide the remaining value by 2 and multiply by 3 in the odd case. This restores the same coding problem at the actual next integer. Thus $F'=F$, impossible on escape by [coefficient rigidity](moving-divisor.md#why-an-algebraic-germ-cannot-escape). We have proved $d_m\gg\sqrt m$ for all sufficiently large $m$ on escape.

For completeness, an irrational series $e$ has arbitrarily large nonsingular leading Hankel squares. If the square of size $a$ is nonsingular, solve for a monic degree-$a$ polynomial $P$ with $(P(S)e)_i=0$ for $0\le i<a$. Start with $a=0$ and $P=1$. The first nonzero discrepancy occurs at some $j\ge a$, by irrationality. In the square of size $j+1$ replace the last $j+1-a$ column polynomials by $P,ZP,\ldots,Z^{j-a}P$. The upper right block vanishes, the lower right block is triangular after reversal with nonzero antidiagonal. Thus the enlarged square is nonsingular. Apply the lower bound of §3 at depth twice each such size. Along with the universal upper bound and the [integral feasibility argument](shift-lift.md#1-formal-density-with-all-integer-primes-retained), this proves (1).

## 6. Scope

The calculation uses the same one-dimensional mark in every translated relation. It is inspired by the issue of retaining information through normalized volume in [adelic comparison, §C.12](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) and by the distinction between copying a position and being able to identify it in [the Lean activation specification](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/FocusSpec.lean). The arguments above are independent of both comparison theorems. They do not require a real boundary convergence theorem. The [local tensor calculation](marked-tensor.md) tests a different use of that Lean specification.

[MarkedRigidity.branch_law](../../lean/Langlands/MarkedRigidity.lean) checks propagation for an arbitrary finite linear state and its two-branch observation, using the full tensor square of dimension $(t+1)^2$. This slightly longer sufficient length gives the same order in (1). [The companion](check_marked.py) tests (5) and several related finite identities with exact arithmetic.

The remaining gap is substantial. The upper construction permits positive exponential growth when the rank is comparable to the depth. The symmetric square controls long low-rank stretches and leaves this high-rank situation untouched. The [terminating family](two-place-volume.md#4-a-positive-test-that-defeats-a-finite-depth-comparison) also explains why a uniform finite-depth bound ignoring $n$ would fail. The [Newton-edge argument](newton-contact.md) further limits the spectra possible on long low-rank stretches. No positive escaping or nonunit periodic example is asserted.
