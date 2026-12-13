# A derivative of the moving section and its dual cost

**Written construction.** The test for the divided difference has a natural dual. It is the actual derivative of an algebra of observed integer states. We can price both operations in the same geometry. The two prices cannot both be small. The derivative here acts on a sequence algebra, with the ground integers fixed. No unpublished definition of an absolute differential is presumed.

## 1. The derivative

Assume escape of a positive odd seed. Use $e=SF=(1-2S)G$, $\pi=\sqrt3$, and the notation of [marked-volume.md](marked-volume.md). Work modulo eventually zero sequences. Let $\mathcal B$ consist of the finite-valued rational sequences, and let $Y$ have entries $Y_h=y_{h+1}$.

The algebra $\mathcal B[Y]$ is a free polynomial algebra over $\mathcal B$ on this generator. Partition any polynomial identity into finitely many classes according to the tuple of coefficients. On each infinite class an ordinary rational polynomial has infinitely many distinct integer roots. Thus all coefficients vanish there, which proves the assertion in the quotient. In particular there is a derivation $\partial$ killing $\mathcal B$ with $\partial Y=1$.

For $j\ge0$ use the row functions
$$
       A_j(h)=3^{r_{h+1}}\gamma_{h+j},\qquad
       E_j(h)=3^{r_{h+1}} e_{h+j}.
$$
Then $A_0=Y$, $E_j$ is finite-valued, and $A_j-2A_{j+1}=E_j$. Thus
$$
             \partial E_j=0,\qquad \partial A_j=2^{-j}. \tag{1}
$$
These are exact affine identities on actual rows. With $\sigma$ shifting $h$, the edge relation gives $2\partial(\sigma Y)=3^{Y\bmod 2}$. The derivative retains the named transition.

This construction follows the question suggested by the dual realization in OpenAI's [Discrepancy.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L43-L79). It uses no Schanuel theorem. Algebraic and continuous realization differ here. At any prime $p$, approximate $Y$ uniformly by the finite-valued sequence of its residues in $[0,p^t)$. The error tends to zero $p$-adically while its derivative is 1. At infinity the coefficient of $Y$ in an affine expression is recovered, modulo sequences tending to zero, by dividing by $Y$.

## 2. Finite realization

A finite evaluation on the chosen representatives $A_0,\ldots,A_m$ with weights $p_h/3^{r_{h+1}}$ realizes (1) precisely when
$$
           (p(S)G)_j=2^{-j} \quad(0\le j\le m).
$$
Equivalently $(p(S)G)_0=1$ and $(p(S)e)_j=0$ for $0\le j<m$. A finite evaluation need not descend to all sequence germs. We only prescribe it on these displayed functions.

Write $P_m$ for the infimum of $\|p\|_\pi=\sum_h |p_h|\pi^{-h}$ over such real polynomials. On escape, the [splitting argument](marked-tensor.md#1-a-test-that-works-on-a-single-escaping-section) supplies a solution over $2^{-m}\mathbb Z[1/3]$, even using only arbitrarily late cuts. The least multiplier clearing the 2-denominator is exactly $2^m$, forced by the last equation. Density along the rational kernel gives the same real infimum with that denominator allowance. In contrast, if $G$ is rational and regular at 2, no such test exists for large $m$. A recurrence $D(S)$ killing $G$ with $D(1/2)\ne0$ would have to kill the prescribed values.

## 3. The two costs interact

If $Q(S)e$ agrees with $G$ on $m$ rows and $p$ represents the derivative to order $m$, then
$$
  1=(p(S)(G-Q(S)e))_0+(Q(S)p(S)e)_0. \tag{2}
$$
This is commutation in a single shift algebra. Both residuals on the right are sampled only beyond the window where they vanish. Define
$$
  B_m^*=\sup_{j\ge m}\pi^j\max(\gamma_j,|e_j|).
$$
The [Lean boundary identity](../../lean/Langlands/MarkedDerivative.lean) verifies this cancellation for arbitrary finite lists over a commutative ring. The terms $p_i Q_j e_{i+j}$ with both $i,j\ge m$ cancel. The remaining terms give
$$
              1\le B_m^* P_m(1+\pi R_m). \tag{3}
$$
Indeed in the mixed sum only $i\ge m>j$ or $j\ge m>i$ remain, and $\inf\|Q\|_\pi=\pi R_m$. This holds for every pair before taking infima.

An elementary bound suffices. Since all states are distinct, the product of $1+1/(3y_i)$ at odd steps before time $k$ is $O((k+1)^{1/3})$ by the harmonic sum. Thus $2^j\gamma_j=O(n(j+1)^{1/3})$ and $|e_j|\le\gamma_j$. With $q=\pi/2$ this gives $B_m^*\ll n(m+1)^{1/3}q^m$. The [real endpoint input](joint-sections.md#escape-gives-a-second-point-over-2) further removes the polynomial factor for a fixed escaping seed. In particular
$$
                 P_m(1+\pi R_m)\gg_n (2/\pi)^m. \tag{4}
$$
Any real comparison forcing the sum of the two logarithmic costs below $m\log(2/\pi)-\omega(1)$ along a subsequence would rule out escape. A lower bound on the product alone is consistent with escape.

## 4. How long it takes the rank to grow

Set $d_s=\operatorname{rank}(e_{i+j})_{0\le i,j<s}$ and $T(r)=\min\{s:d_s>r\}$. On escape $T(r)$ exists and $T(r)=O_n((r+1)^2)$ by [the symmetric square](marked-volume.md#5-why-the-graph-cannot-have-very-long-low-rank-stretches-on-escape). For every fixed $\epsilon>0$, at large $m$,
$$
 \boxed{\qquad T(m)\ll m+\log(2+P_m)\ll_\epsilon T(\lceil(1+\epsilon)m\rceil).\qquad} \tag{5}
$$
So the derivative measures delays in rank growth, while the original interpolation measures rank itself.

**Upper bound.** For $r\ge m$ put $s=T(r)$. The first $r+1$ rows of the Hankel matrix of $G$ have full rank on the first $2s$ columns. Otherwise a polynomial of degree at most $r$ kills $G$ on $2s$ rows and hence $e$ on $2s-1$ rows. All columns in the $s$ square of $e$ after the first $r$ would be recurrent, a contradiction. Use the dual of the derivative minimization with the first $2s+r-m$ cuts starting at zero. A dual polynomial $D$ of degree at most $m$ obeys
$$
       |(D(S)G)_j|\le\pi^{-j}\quad(0\le j<2s+r-m)
$$
and the objective is $D(1/2)$. Apply its $r-m+1$ translates through degree $r$ to a nonsingular maximal minor of this rectangle, completing the coefficient rows orthonormally on their complement. The input volume is at least $M(D)^{r-m+1}$ for the Mahler measure $M$. The minor is at least $3^{-(r+1)(2s+r)}$ in magnitude by clearing denominators. Output entries are bounded by one on translated rows and by $\sqrt{r+1}\,n$ on the rest. For $D\ne0$, Hadamard gives
$$
             \log M(D)\ll \frac{r+1}{r-m+1}(s+\log(n+1)).
$$
Since $|D(1/2)|\le2^m M(D)$, take $r=\lceil(1+\epsilon)m\rceil$ to prove the upper bound. This also supplies real detectors of log cost $O_n(m^2)$ using $O_n(m^2)$ cuts.

**Lower bound and the exact last shift on a long interval of low rank.** Set $s=T(m)-1$. If $s<100m+\lceil\log_2(n+1)\rceil$, the bound follows for large $m$. Otherwise $d_s\le m$ and the [small dependence lemma](marked-volume.md#4-recovering-the-mark-and-going-back-from-rank-to-cost) gives an annihilator of degree $t\le2m$ through $s$ rows of $G$, nonzero at $1/2$. Extend by it to an infinite recurrent sequence $G'$. Take its primitive minimal annihilator $D$ of degree $a$. It divides the supplied polynomial over the integers, so $\log\|D\|_1=O(m)$ by multiplicativity of Mahler measure and $D(1/2)\ne0$. The sequence $e'=(1-2S)G'$ has the same minimal polynomial by coprimality.

For any infinite sequence of minimal recurrence order $a$ the leading $a$ square is nonsingular. A dependence on these first $a$ rows would propagate by the recurrence to a dependence of lower degree everywhere. Here the $a$ square of $e'$ agrees with that of $e$, hence $a\le d_s\le m$.

Let $b$ be the first discrepancy between $G$ and $G'$, finite by irrationality, and put $J=b-a$. We have $b\ge s+t$ and $J\ge s$. On $a\le u\le J$,
$$
                     d_u=\max(a,2u-J).
$$
Indeed the error for $e$ first occurs at $b-1$. In the $u$ square its matrix is zero outside a bottom-right square of size $\max(0,2u-b)$, nonsingular when nonempty by its antidiagonal. This square is disjoint from the leading $a$ rows and columns. Eliminating the leading invertible $a$ block removes the rank-$a$ part from the rest and leaves exactly the error. At $u=J$ this gives $d_J=J$, so $J>s$. Comparing $s,s+1$ gives
$$
             J\in\{2T(m)-m-2,\ 2T(m)-m-1\}.
$$
The first nonzero entry of $D(S)G$ occurs at $J$. Any detector at a depth between $a$ and $J$ therefore needs a cut at least $J$, since
$$
                D(1/2)=(p(S)D(S)G)_0 .
$$
The leading $J+1$ square of $G$ is invertible by the same block calculation, now with discrepancy index $b$. Thus $J$ is the **exact minimum last shift** at each of those depths. Using $|D(1/2)|\ge2^{-a}$, the displayed identity gives
$$
         2^{-a}\le P_m\|D\|_\pi B_J^*.
$$
The elementary exponential decay bound proves the remaining side of (5). Along any subsequence with $T(m)/m\to\infty$, the same rank formula gives $T(2m)=T(m)+O(m)$, hence $\log P_m\asymp T(m)$ there.

## 5. Higher derivatives on the integer rows

There is a finer test with more functions than the coordinate span used in §2. Fix a length $m$ and partition the indices $h$ by the next $m$ parity symbols starting at $Y_h$. Inside each class $w$ let $S_w$ be its set of states $Y_h$. Work with actual observations. In the space of functions
$$
        cY^b+\sum_{j<b} c_{w,j}Y^j
$$
let the top coefficient $c$ be shared and all lower coefficients depend on the class. This contains every product of $b$ of the $A_i$ with $i\le m$, since each is $2^{-i}Y$ plus a class-dependent constant. The top coefficient is the divided $b$-th derivative. At least one class is infinite, so it is determined by the function.

For any prime $p$ define $\nu_{p,b}(S)$ by choosing $z_0,\ldots,z_b$ in $S$ greedily. Choose $z_0$ freely, and at step $j$ minimize $v_p(\prod_{i<j}(z_j-z_i))$. Use the value at the last step and set it to infinity if $|S|\le b$. This is the [Bhargava ordering construction](https://collaborate.princeton.edu/en/publications/p-orderings-and-polynomial-functions-on-arbitrary-subsets-of-dede/).

The least exponent $a$ such that $p^a c$ is a finite $\mathbb Z_{(p)}$-linear combination of point values is exactly
$$
                  a=\min_w\nu_{p,b}(S_w). \tag{6}
$$
For the lower bound, on each class take the monic polynomial with the first $b$ chosen points as roots. On a small class include every point and fill the remaining roots arbitrarily with integers. All evaluations are divisible by $p^a$, and the common top coefficient is 1. For the upper bound choose one minimizing class. The Newton polynomials $\prod_{i<j}(Y-z_i)/\prod_{i<j}(z_j-z_i)$ take $p$-integral values by construction. Their evaluation matrix at the chosen points is triangular with unit diagonal. Inverting it over $\mathbb Z_{(p)}$ extracts the last Newton coefficient, which is $c\prod_{i<b}(z_b-z_i)$. This proves (6) and independence from greedy ties.

At 2 the length-$m$ classes are residue classes modulo $2^m$ intersected with the observed states. Indeed the valuation of a difference drops by exactly one under a common parity step. After scaling a class to integers by removing its common residue and dividing by $2^m$, (6) has the lower bound
$$
                    a\ge mb+v_2(b!).
$$
Use $b$ consecutive integer roots on the rescaled line, whose product of differences is always divisible by $b!$, and pull back to a monic polynomial. For $b=1$ equality always holds. Some length-$m$ word has both possible next symbols, since otherwise the finite word would evolve deterministically to a period. For $b=2$ equality holds precisely when one class meets at least three of its four subclasses modulo $2^{m+2}$. After rescaling, among three different residues modulo 4 one pair differs by 2 modulo 4 and the other differences are odd. Conversely with at most two residues, a monic quadratic with a root in each occupied residue vanishes modulo 4.

[The finite checks](check_marked.py) include nine synthetic delayed discrepancies, the exact last shift in §4 and the classwise derivative identities. This identifies an integral cost of higher differentiation sensitive to branching within one class. The enlarged function space in this section can be strictly bigger than the span in §2. There is no asserted upper estimate transferring these local denominators to a small real cost.
