# A three-point obstruction on a Newton edge

**Written result.** This tests the remaining possibility of a long, low-rank stretch of a hypothetical escaping section. It works with the original coordinates even when the recurrence has several Newton slopes. It excludes a family of low-rank continuations. Sustained large rank and other spectra remain open.

## 1. The statement

Use $e=SF$, $G$ and $d_s=\operatorname{rank}(e_{i+j})_{0\le i,j<s}$ from [the marked-volume argument](marked-volume.md). Put $\theta=\log_3 2$. Suppose a fixed escaping seed has a sequence of depths $s\to\infty$ with $r=d_s=o(s)$. The [small dependence lemma](marked-volume.md#4-recovering-the-mark-and-going-back-from-rank-to-cost) supplies an annihilator of $e$ through $s$ rows of degree at most $2(r+1)$. Remove any initial power of $Z$. We now have
$$
 P(S)z=0\text{ through }s\text{ rows},\quad z_i=e_{\tau+i},\quad
 P(Z)=\sum_{j=0}^d c_j Z^j,\quad c_0 c_d\ne0,\quad \tau+d\le 2(r+1).
$$
A degree-zero recurrence would force $s$ consecutive zero coefficients and is impossible here. In fact the result applies to **any** such short recurrence, regardless of the size of its coefficients.

Call $\alpha$ an edge slope when $\max_j(\alpha j-v_3(c_j))$ is attained more than once. This is the lower Newton polygon convention. Take an edge closest to $\theta$ and let $l,u$ be the first and last maximizing indices. Write $\alpha=a/b$ in lowest terms with $b>0$. Normalize
$$
    Q(Z)=P(Z/\xi)/(c_l \xi^{-l}), \qquad \xi=3^{a/b}.
$$
Use a fixed compatible root at 3. The coefficients of $Q$ are integral there, and its reduction is $Z^l R(Z)$ with $R(0)\ne0$ and $\deg R=u-l$. Indeed every maximizing index differs from $l$ by a multiple of $b$, so the surviving coefficients are rational 3-adic units. Denote by $B$ the least positive multiple of $b$ with $R\mid Z^B-1$ over $\mathbb F_3$. Such a multiple exists since $Z$ is a unit in the finite quotient by $R$.

**Theorem.** Along these depths,
$$
        |\alpha-\theta|\ll_n r/s,\qquad
        \max\{d-(u-l),\, B/r\}\longrightarrow\infty. \tag{1}
$$
Section 5 strengthens this to a restriction on the two closest slopes. In particular a dominant edge of bounded complementary length and bounded $(u-l)/b$ is impossible at such depths. Indeed $R$ is a polynomial in $Z^b$ of degree $(u-l)/b$ in that variable. With bounded degree only finitely many reduced polynomials are possible, so $B=O(b)=O(r)$.

For a single edge of reduced slope denominator $d$ one has $R=Z^d\pm1$ up to scaling and $B\le2d$. In this case the proof gives exact repetition from a length $d+2B$ test. The point of (1) is that a bounded number of dimensions off that edge can also be handled. Spectral projection need not preserve powers of 3, so we do the calculation before projecting anything.

## 2. Control from the marked integer

Write $r_i$ for the number of odd steps before $i$. Uniformly on $0\le i<s$,
$$
                     r_{i+1}=\theta i+O_n(r). \tag{2}
$$
Indeed the small dependence lemma gives $G=Q_0(S)e$ on those rows, with $\log\|Q_0\|_1=O(r+1)$. Thus
$$
 n2^{-i-1}\le\gamma_i\le\|Q_0\|_1 3^{-r_{i+1}-1}.
$$
For the other direction, $2^{i+1} y_{i+1}/3^{r_{i+1}}\ll n(i+2)^{1/3}$ by the distinct-state product in [the derivative argument](dual-marker.md#3-the-two-costs-interact). Since $y_{i+1}\ge1$ and $r\gg\sqrt s$, (2) follows. In particular on the first $L=s-\tau$ entries of $z$,
$$
        \log_3|z_i|_3=\theta i+O_n(r) \quad\text{whenever }z_i\ne0. \tag{3}
$$
The support cannot have a gap of length comparable with $s$ by (2). This also rules out the degree-zero case.

At irrational weight $\theta$ exactly one index $k$ maximizes $\theta j-v_3(c_j)$. Put $\delta=\min_\alpha|\theta-\alpha|$. The loss at another nonzero coefficient $j$ is at least $\delta|j-k|$. Indeed the line of index $k$ remains on top throughout the interval of radius $\delta$, so compare at the endpoint towards the crossing. Start at a nonzero $z_i$ within the middle third of the window. As long as $k\le i<L-d+k$, apply the recurrence at $i-k$. The $k$ term must be matched or exceeded in norm by some other term. For $i'=i+j-k$ this gives
$$
 \log_3|z_{i'}|_3-\theta i'\ \ge\
       \log_3|z_i|_3-\theta i+\delta |i'-i|.
$$
Each move strictly increases the left-hand quantity on a finite set. The walk ends at a boundary, traveling total distance $\gg s$. Equation (3) bounds its total gain by $O_n(r)$, proving the first part of (1).

## 3. Why an infinitesimal displacement must leave the interior

Normalize $x_i=\xi^i z_i$, so $Q(S)x=0$ wherever the recurrence is known. Put $y_i^*=x_{i+B}-x_i$ for $0\le i<L-B$. This new sequence obeys the same recurrence on available rows. For every eligible $i$,
$$
            |y_{i+B}^*-y_i^*|_3\ge |y_i^*|_3. \tag{4}
$$
In fact $x_i,x_{i+B},x_{i+2B}$ are, up to a common factor, zeros or powers of 3, because $b\mid B$ and all nonzero $e_j$ are negative powers of 3 with the same sign. If the first difference is nonzero, its magnitude is the maximum magnitude of its two entries. A larger third entry makes (4) immediate. Otherwise divide by a common signed power of 3 at that maximum scale. The three residues belong to $\{0,1\}$ with the first two distinct. Failure of (4) would make them a nonconstant three-term arithmetic progression in $\mathbb F_3$, which is impossible.

**Window lemma.** In any $d+B$ consecutive entries of $y^*$ with positive maximum norm, every maximizing entry is among the first $l$ or the last $d-u$ entries.

Divide by an entry of maximum magnitude and reduce the window. The reduced recurrence is $Z^l R$, so after trimming those two boundary strips the middle word satisfies the reversible recurrence $R$ on every available row. Its length is $B+u-l$. If it is nonzero, at least one of its first $u-l$ letters is nonzero. Since $R\mid Z^B-1$, the letter $B$ slots later is equal to it. This says that two entries of $y^*$ a distance $B$ apart have the same nonzero residue after normalization, contradicting (4). Thus the whole middle reduces to zero.

In the single-edge case $l=0,u=d$ there is no boundary. Already $d+2B$ entries of $z$ force $y^*$ to vanish on the corresponding window. A block of $d$ zeros propagates in both directions by $c_0c_d\ne0$, giving $z_{i+B}=3^{-aB/b}z_i$ throughout the recurrence continuation.

## 4. Moving the window when other slopes are present

Suppose towards a contradiction that $d-(u-l)$ stays bounded and $B=O(r)$ on a subsequence. If $y^*$ has $d$ consecutive zeros, they propagate throughout its available range. The support of $z$ then repeats with period $B$ on the prefix of length $L$. The integer states at times $\tau+1$ and $\tau+B+1$ have the same next $L-B$ parity symbols, so their difference is divisible by $2^{L-B}$. Their magnitudes are at most $2^{\tau+B+1} n$ using the elementary shortcut bound. Since $r=o(s)$, this forces the states to coincide, contrary to escape.

Thus a central window of length $d+B$ has a positive maximum. Write
$$
            h_i=\log_3|y_i^*|_3+\alpha i
            \quad\text{on its nonzero support}.
$$
These numbers are **integers**. For unequal entries, the logarithm of their difference norm is the larger of the two logarithms, and $\alpha B$ is integral. Equation (3) gives $h_i=\theta i+O_n(r+B)$ uniformly.

If a maximum is at offset $j<l$, shift the window left by $l-j$ slots. The old maximizing entry is now at the first interior position. It cannot still be maximal by the window lemma. Every new maximum is strictly larger and in newly exposed positions to the left. Its distance from the old one is between 1 and $l$. Repeat until a boundary of the available data prevents the next shift. A right-strip maximum gives the reverse walk, shifting it to the last interior position. Each right step has length at most $d-u$.

On the left walk each secant slope of the integer points $(i,h_i)$ is strictly below $\alpha$, since $h_i-\alpha i$ strictly increases moving left. On the right walk it is strictly above $\alpha$. The denominators of all these slopes are bounded by the assumed bound on $d-(u-l)$. Since $\alpha\to\theta$ and $\theta$ is irrational, the slopes on the left are uniformly below $\theta$ by a positive constant, and those on the right uniformly above it. Either walk covers distance $\gg s$. Summing gives a change of order at least $s$ in $h_i-\theta i$, contradicting its $O_n(r+B)$ bound. This proves (1).

This proof loses control when the residual period is large compared with $r$, or when the complementary length grows and the rational secants lose their uniform separation. The argument also requires a short recurrence in the first place. It supplies no contradiction at $d_s$ comparable to $s$.

## 5. A stronger consequence without a bound on the boundary size

In fact if $B=o(s)$, **two distinct edge slopes** must lie within $O_n(r/s)$ of $\theta$. This includes the case of arbitrarily many dimensions off the closest edge. The following argument keeps track of the size of the coefficients discarded by reduction.

Write $\alpha_-,\alpha_+$ for the immediately adjacent slopes when present. Lift $(Z^B-1)/R$ to an integral polynomial $K$ of degree $B-u+l$ and form
$$
                   D=Z^l(Z^B-1)-KQ.
$$
Every coefficient has strictly positive valuation. The two adjacent support lines additionally give
$$
 \begin{array}{ll}
 v_3(D_j)\ge (\alpha-\alpha_-)(l-j) & (j<l),\\
 v_3(D_j)\ge (\alpha_+-\alpha)(j-l-B) & (j>l+B).
 \end{array}
$$
Indeed the bounds hold for $Q$ with endpoints $l,u$, respectively, by comparing the supporting lines at $\alpha$ and the adjacent slope. Convolution with $K$ moves indices only by $0,\ldots,B-u+l$. If a side is absent, there are no coefficients beyond that endpoint.

On the available rows we have
$$
 (D(S)y^*)_t=y^*_{t+l+B}-y^*_{t+l},\qquad
 |y^*_{i+B}-y^*_i|_3=\max(|y^*_i|_3,|y^*_{i+B}|_3).
$$
The equality follows from (4) and the ultrametric inequality. The argument excluding a full block of zeros in §4 still holds for $B=o(s)$. Take a positive peak at index $i$ in a central window of $d+B$ entries and put $H_j=\log_3|y_j^*|_3$, using $-\infty$ for zero. At nonzero entries the more precise version of (3) is
$$
         H_j=(\theta-\alpha)j+O_n(r+B|\theta-\alpha|)
             =(\theta-\alpha)j+O_n(r).
$$

Suppose the peak lies in the left strip. Then $l>0$, so $\alpha_-$ exists. Put $\delta=\alpha-\alpha_-$ and choose the **leftmost** maximizer $k$ of $H_j+\delta j$ on all indices $0\le j\le i$. If $k\ge l$, apply the operator identity at $t=k-l$. The stencil ends at $k+B+d-u$, no farther than the right end of the original central window. For indices left of $k$, the leftmost choice and the first coefficient bound make every term strictly smaller in norm than $|y_k^*|_3$. From $k$ through $i$ the norms are at most $|y_k^*|_3$, and from $i$ through the stencil end the peak property gives the same bound. All coefficients are strictly small. This contradicts the displayed equality. Thus $k<l$, and
$$
             H_k-H_i\ge\delta(i-k),\qquad i-k\gg s.
$$
Substitution gives $|\alpha_- -\theta|\ll_n r/s$, using also the first assertion of (1).

If the peak lies in the right strip, put $\delta=\alpha_+-\alpha$ and take the **rightmost** maximizer of $H_j-\delta j$ over $j\ge i$. Use $t=k-l-B$, so the stencil starts no earlier than the left end of the original window. If the stencil fits, the second coefficient bound to the right of $k$ and strict smallness elsewhere contradict the same identity. Thus $k$ is within the last $d-u$ entries, $H_k-H_i\ge\delta(k-i)$ and $|\alpha_+-\theta|\ll_n r/s$. This proves the strengthening.

In particular, if $b'$ is the reduced denominator of the indicated neighbor then $bb'\gg_n s/r$ by rational separation. The two nearby slopes both require growing denominators. A single isolated edge with short residual period cannot account for a sublinear-rank sequence. The proof still allows a cluster of slopes, a long residual period, or large rank from the beginning.

[MarkedNewton.lean](../../lean/Langlands/MarkedNewton.lean) checks the finite recurrence argument on the trimmed residue word and the three-residue fact in $\mathbb F_3$. The valuation estimates, choice of the central window and weighted maximum argument above are written mathematics. [The finite checks](check_marked.py) test 270 reduced windows, including examples with either or both boundary strips present.
