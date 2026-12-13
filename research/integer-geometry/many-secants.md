# Many parity matches share one arithmetic bound

**Written result.** A family of repeated blocks identifies pairs of parity positions. Count an equality only when it joins two previously separate components. With that count, the [two-secant estimate](secant-separation.md) extends to every fixed number of matches, and to **arbitrarily many** matches whose lengths are at least a fixed fraction of the horizon. The unrestricted sum of lengths fails already for three finite matches. Section 6 gives a counterexample and a condition recovering the sum. Section 8 gives the resulting lower bound on how late the first repeat can occur. No claim of priority or resolution of Collatz is made.

The proof moves the comparison from the two individual real secants to the **one final dyadic value** of the section. An overlapping copy contributes a geometric sum over the moving character field. The carry is computed using its earlier source. The resulting bound depends on the independent equalities, even when the individual secants satisfy exact linear relations.

## 1. The theorem

Let $Y_0=x>0$ be an integer, $\epsilon_j=Y_j\bmod 2$ and $Y_{j+1}=(3^{\epsilon_j}Y_j+\epsilon_j)/2$. Set $r_h=\sum_{j<h}\epsilon_j$. Logarithms in this note are base two. A copy $(i,j,m)$ has $0\le i<j$, $j+m\le H$, and
$$
                      \epsilon_{i+t}=\epsilon_{j+t}\qquad(0\le t<m).
$$
We require $Y_i\ne Y_j$. This is automatic on escape, or when the next bits differ. The two occurrences may overlap. The later endpoint $j+m$ is called a break if the next bits differ.

Form a graph on $0,\ldots,H-1$ with one undirected edge per displayed equality. Keep multiplicities when counting edges. For $0\le h\le H$ let
$$
  R(h)=\#\{v<h:\text{some smaller vertex belongs to the component of }v\}.
$$
Use the full graph for the components even when $h<H$. Thus $R(H)=H-\#\text{components}$ is the incidence rank, and $R(h)$ counts independent identifications in the prefix, including those witnessed by paths going beyond it. Let $x^\circ=x/(2^{v_2(x)}3^{v_3(x)})$.

**Theorem.** Fix either a bound $k$ for the number of copies or a positive lower bound $\theta H$ for each copy length. Suppose
$$
        \max_{0\le t\le H}|r_t\log 3-(1+\mu)t|=o(H),\qquad
                          0\le\mu\le\log(3/2).
$$
Then, uniformly for $0\le h\le H$,
$$
 \boxed{\qquad (1+\mu)R(h)+v_2(Y_h)
             \le \log x^\circ+\mu h+o(H).\qquad}                     \tag{1}
$$
For this prime-to-six version we assume $\log x=O(H)$. The version with $\log x$ in place of $\log x^\circ$ and without $v_2(Y_h)$ needs no size condition on $x$. The positions are the bits up to but excluding $H$.

The uniform meaning is sequential, allowing $x$ and $\mu$ to vary. Equivalently, for each $\varepsilon>0$ there are $\delta>0,H_0$ so that profile error at most $\delta H$ gives error at most $\varepsilon H$ in (1) for $H\ge H_0$, with the family bound and, where needed, the seed exponent bound fixed. The thresholds are ineffective.

**Fixed source.** On an escaping trajectory with limiting speed $\mu=\lim_h h^{-1}\log Y_h$, the profile holds by the edge product. Indeed $2^tY_t/3^{r_t}$ is $x$ times a product of factors $1+1/(3Y_i)$ at odd steps, with log at most $O(\log(t+2))$ by distinctness. Thus
$$
                R(h)\le\rho h+o(H),\qquad \rho=\frac{\mu}{1+\mu}
                                 \le 1-\log_3 2.                       \tag{2}
$$
In particular, for any fixed number of disjoint later intervals the sum of their lengths satisfies (2) at their final endpoint, even if the earlier occurrences overlap. The same is true whenever the identification graph is a forest. A pair of distinct breaks always gives a forest. For larger families the rank correction is necessary.

## 2. From equalities to earlier copies

First take at most $k$ copies. Fix an integer $b\ge2$. Call a vertex covered if some smaller vertex is reachable in at most $b$ edges. Each path type is a composition of at most $b$ of the original interval translations or their inverses. Its domain is an interval, possibly empty, by intersecting translated interval constraints. Its net displacement is constant. The negative displacements therefore cover a union of at most $\sum_{i=1}^b(2k)^i$ intervals. Subdividing at all endpoints gives a bounded number of **disjoint** intervals, each a copy from an earlier position. Trim these to $[0,h)$ for the prefix under consideration. Only the endpoint comparisons have to be inside this prefix, since equality has already been transported along the paths.

Two missed vertices in one component are more than $b$ steps apart, or the larger would be covered. A missed vertex other than its component minimum has a path longer than $b$ to that minimum. Its graph ball of radius $\lfloor b/2\rfloor$ contains at least $1+\lfloor b/2\rfloor$ vertices, and these balls are disjoint across such vertices. Thus the disjoint copied intervals have total length $L$ in $[0,h)$ satisfying
$$
                L\ge R(h)-H/(1+\lfloor b/2\rfloor).                 \tag{3}
$$
The derived copies need only bit equality. We will not need distinctness of the states at their two starts.

## 3. One carry for each uncovered piece

Put
$$
 A_t=2^t/3^{r_t},\quad z_t=A_tY_t,\quad
 C_{p,q}=(z_q-z_p)/A_p=\sum_{p\le i<q}
          \frac{\epsilon_i 2^{i-p}}{3^{r_{i+1}-r_p}}.
$$
Both $C_{p,q}$ and $A_q/A_p$ depend only on the block at $[p,q)$. The carry of a concatenation is the first carry plus the second multiplied by the first ratio.

**Compression lemma.** For any bounded number of disjoint copied intervals of total length $L$ in $[0,h)$, partition their complement into a bounded number of pieces of total length $h-L$. Then $z_h$ can be written
$$
                      z_h=x+\sum_{\nu} f_\nu C_\nu,                  \tag{4}
$$
where the $C_\nu$ are carries of those pieces, the $f_\nu$ are rational functions of boundedly many actual ratios $A_q/A_p$, and the expression has bounded size. Here the partition is chosen in the proof. The bounds may depend on the number of intervals but are independent of their lengths and lags.

Indeed, suppose the copy starting at $p$ has lag $l>0$. Any requested prefix of it, of length $a=ul+v$ with $0\le v<l$, follows the periodic continuation of the preceding block $[p-l,p)$. Writing $B=A_p/A_{p-l}$, its exact carry is
$$
       C_{p,p+a}=\frac{1-B^u}{1-B}C_{p-l,p}
                       +B^u C_{p-l,p-l+v}.                           \tag{5}
$$
The ratio $B\ne1$ since $2^l$ is not a power of 3. Even if $u$ is unbounded, $B^u=A_{p+ul}/A_p$ is a single allowed ratio. The two new requests end at or before $p$. An arbitrary subinterval of a copy is handled by two prefixes and a ratio. Split requests at the original partition and apply (5) in decreasing order of the copy indices. This recursion has bounded depth and bounded branching. Refine all requests in the complement at their common endpoints. Each resulting carry appears only once in (4) after collecting coefficients. The coordinates in (4) keep their original positions and do not introduce a new seed.

## 4. Arithmetic proof of (1)

Take a putative sequence violating the claim by a fixed positive multiple of $H$. Pass to limits of $\mu$ and $\log x/H=\sigma+o(1)$. For the unrestricted-seed version a violating sequence already bounds $\log x/H$. In what follows use the limiting slope, which changes the profile error only by $o(H)$.

Uniformly over subintervals, $\log(A_q/A_p)=-\mu(q-p)+o(H)$. Thus each nonzero carry $C$ in (4) is positive, belongs to $\mathbb Z[1/3]$, and satisfies
$$
   \log |C|_\infty\le o(H),\qquad
   v_2(C)=o(H),\qquad
   \log\prod_{v\in S}|C|_v\le (1+\mu)(q-p)+o(H),\quad S=\{2,3,\infty\}.
                                                                    \tag{6}
$$
The first odd bit supplies the unique least 2-order, and an all-even run has length $o(H)$ by the profile. The power of 3 clearing the denominator is at most $3^{r_q-r_p}$. Also $v_2(x)=o(H)$ by the initial run, $z_h\ge x$ and $\log z_h=\sigma H+o(H)$.

When $\mu=\sigma=0$, all $Y_t$ through $H$ have log size $o(H)$. A copy of length $m$ with unequal starting states forces $2^m\mid Y_j-Y_i$, hence $m=o(H)$. The result holds immediately for boundedly many copies, and also for copies of length at least $\theta H$ since none exist eventually. In particular this is where the unequal-state condition avoids silently excluding long periodic returns.

For the other cases fix $b$ in (3) sufficiently large that the loss in covered length is smaller than the hypothesized violation after multiplying by $1+\mu$. Use (4) and pass to a subsequence fixing its finite expression pattern, omitting zero carries.

### The moving characters

We recall the [two-place character argument](secant-separation.md#3-a-field-in-which-the-two-measurements-must-agree) to make the proof explicit. Pass diagonally to a subsequence where each rational polynomial in the finitely many relevant sequences is eventually zero or eventually nonzero. Take fractions modulo eventual equality. Let $F$ be the field generated over $\mathbb Q$ by the ratios in (4), and $\Gamma$ their multiplicative group modulo constant rational factors. This group is free abelian of finite rank by positivity. Choose multiplicative representatives $M_\gamma$ by a basis, and pass to limits of $v_2(M_\gamma)/H$ for the basis. Each fixed representative is a rational $S$-unit of log height $O_\gamma(H)$.

Distinct representatives are linearly independent over $\mathbb Q$ as sequence germs. A shortest dependence would give a nondegenerate unit equation after division by one term. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) then fixes some ratio on an infinite subsequence, contrary to diagonalization. For every fixed nonzero Laurent polynomial in these representatives, its log norm at infinity or 2 equals the maximum log norm of its terms up to $o(H)$. An exponential loss would let one replace a maximizing coordinate by the sum at that place and apply [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4). The initial product of the forms over $S$ is one, the new product exponentially small, and the heights are at most exponential in $H$. After clearing $S$-denominators the theorem contradicts the established independence. This argument also covers $\mu=0$.

The profile gives $\log|M_\gamma|_\infty=-\mu v_2(M_\gamma)+o(H)$. For $\mu>0$ the two maxima in the preceding paragraph occur at the same least normalized dyadic order, allowing ties. For $\mu=0$ the real log norms are all sublinear. Passing to quotients gives
$$
                \log|f|_\infty=-\mu v_2(f)+o(H)\quad(0\ne f\in F).
                                                                    \tag{7}
$$

### A dyadic pivot even when the secants are dependent

Choose an $F$-basis $w_i$ from the seed and the distinct **pieces** in (4), and expand $z_h=\sum g_iw_i$. We can find an index $i_0$ with $g_{i_0}\ne0$ and $v_2(g_{i_0})\le o(H)$.

* If $\mu>0$, take a term of maximum real magnitude along a subsequence. Since $z_h\ge x$, and every $w_i$ has log magnitude at most $\log x+o(H)$, apply (7).
* If $\mu=0<\sigma$, the seed cannot lie in the $F$-span of the carries by (6)–(7). Choose it in the basis, with coefficient one by (4).

Clear a common character-polynomial denominator $D$ and write $Dz_h=\sum P_i w_i$. Select the monomial $M_{\gamma_0}$ of $P_{i_0}$ of least limiting dyadic order, breaking ties by a translation-invariant total order on the free group. The minimum rule gives
$$
 v_2(w_{i_0} M_{\gamma_0})-v_2(D)
       =v_2(w_{i_0})+v_2(g_{i_0})+o(H)\le o(H).
$$

Take a large fixed box $E\subset\Gamma$ and $E^+$ containing $E$ and every translate of $E$ by the finite supports of the $P_i$. One may take $|E^+|/|E|$ arbitrarily close to 1. Use the coordinates $w_i M_\gamma$ for $\gamma\in E^+$. They are rationally independent as sequence germs, with log heights $O_E(H)$, and integral outside $S$. Their product of absolute values over $S$ has logarithm at most
$$
            |E^+|\big(\log x^\circ+(1+\mu)(h-L)+o(H)\big).           \tag{8}
$$
Here omitting any nonzero $S$-integer costs nothing in this upper bound because its product over $S$ is at least one. Each uncovered piece is charged at most once.

At 2 replace the pivot $w_{i_0}M_{\gamma+\gamma_0}$ by $M_\gamma Dz_h$ for every $\gamma\in E$. These are fixed rational linear forms. The pivot submatrix is triangular under the order used above, with nonzero constant diagonal, as in [the translated argument](secant-separation.md#4-translating-one-small-area). Every replacement gains at least $h+v_2(Y_h)-o(H)$ bits since $z_h=A_hY_h$.

A fixed linear excess of $h+v_2(Y_h)$ over the parentheses of (8) would contradict the same Subspace Theorem. Choose the box after fixing the excess but before sending $H$ to infinity. Clearing common $S$-denominators and dividing out integer content does not increase the product of forms. In dimension one the product formula suffices. Hence
$$
            h+v_2(Y_h)\le\log x^\circ+(1+\mu)(h-L)+o(H).
$$
Rearrange and use (3) with the chosen $b$. This proves (1) for boundedly many copies. This is a finite-use version of the [Langlands translated character method](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/positive-parity-full-limit.md). The box uses a basis of the uncovered carries and seed. There is no assumption of linear independence of all the original secants.

## 5. Arbitrarily many macroscopic matches

Assume each length is at least $\theta H$ with fixed $\theta>0$. Here is a bounded selection of the **original** copies approximating every prefix rank at once. Fix $K\ge1$ and split the positions into consecutive bins of length $\lfloor\theta H\rfloor$ except possibly the last shorter one. Include both orientations of each translation. Its domain in any bin is empty, a prefix, a suffix or the whole bin. Classify a whole bin as a prefix.

In each bin and each of the two classes, keep a longest domain for each signed lag, then retain the $K$ longest among the distinct lags, or all if fewer. Retain the whole original copy whenever one of its restrictions was selected. This uses $O(K/\theta)$ copies. If an endpoint pair is absent from the retained graph (ignoring parallel copies), then each endpoint has at least $K$ distinct retained neighbors. Indeed a longer domain of the same class contains the endpoint, and a selected domain of the same lag covering it would already retain the edge. Apply this reasoning in both orientations.

Let $R_0$ be the rank function of the retained graph. Every retained component touched by a missing edge has at least $K+1$ vertices and contributes at least $K$ to $R_0(H)$. Restoring the missing adjacencies can remove at most one minimum per touched component. Hence
$$
               0\le R(h)-R_0(h)\le R_0(H)/K\le H/K .
$$
Choose $K$ large for any fixed proposed violation, then use the fixed-family theorem. This proves (1) without a bound on the number of long copies. It gives no uniform threshold for $\theta$ tending to zero.

## 6. When the full lengths add

Write $d_i=j_i+m_i$ and $l_i=j_i-p_i$ for the break and lag of each exact match $(p_i,j_i,m_i)$. Here the bits at $d_i$ and $d_i-l_i$ are observed and differ. The bit at $H$ is allowed for this test but is not a graph vertex.

**Two distinct breaks.** The two edge families form a forest. In a cycle the largest vertex has two incident downward edges, necessarily one of each type. Translate the whole cycle to the right until an edge reaches its first mismatch. For each type the first such edge is its unique edge at that largest vertex. Since the two breaks differ, exactly one edge now fails. The rest of the cycle still forces that equality, a contradiction. This also rules out parallel edges. Thus $R(H)=m_1+m_2$. Taking the horizon at the last break recovers the earlier two-match length estimate. Its separate cofactor estimate still uses [the two-secant proof](secant-separation.md).

**Three and more.** For $d_1<\cdots<d_k$ with $k\ge2$,
$$
 R(H)\ \ge\ m_1+m_2+\sum_{i=3}^k\min(m_i,d_i-d_{i-1}).               \tag{9}
$$
Each later endpoint at or beyond the previous break is a new vertex incident to an edge going left. Insert those edges in order of increasing endpoint. The forest count applies to the first two families. One can also use the full graph rank, which can be strictly better.

**A condition for adding every length.** Suppose $k$ is fixed and, for each fixed $M$, eventually there is no relation
$$
          d_a-d_b=\sum_{i=1}^k c_i l_i,\qquad
          a\ne b,\quad c_i\in\mathbb Z,\quad \sum |c_i|\le M .          \tag{10}
$$
Then $R(H)=\sum_i m_i-o(H)$. To see this, shift any cycle until the first failure. At least two edges must fail at that shift, necessarily from different matches since within a match each later endpoint occurs only once. Their later endpoints differ by $d_a-d_b$, and a path along the cycle between them yields (10) with coefficient sum at most the cycle length. Thus the shortest cycle length tends to infinity.

Here the last observation suffices because balls of radius $r$ have size at most $(2r+1)^k$ even in any induced subgraph, by counting net displacement vectors. For any $\epsilon>0$, choose a fixed $r$ such that $(1+\epsilon)^r>(2r+1)^k$. Eventually there are no cycles of length at most $2r+1$. While vertices remain, choose a ball of radius $t<r$ in the remaining graph whose one-step enlargement adds at most $\epsilon$ times its size. Such a radius exists by the growth bound. The ball induces a tree, by the shortest-cycle bound and a breadth-first spanning tree. Delete the ball, keeping its tree edges and discarding at most $2k\epsilon$ times its size in boundary edges since the maximum degree is at most $2k$. The retained forest has at least $\sum m_i-2k\epsilon H$ edges, proving the claim. In particular a linear excess over the raw-sum bound forces a bounded integer relation among the observed breaks and lags.

### Why a correction really is necessary

Set $H=8P$, $p=4P$. Use a word of ones at positions $0,\ldots,H$ except for one zero at $p$. There are three matches going from $p+1-tP$ to $p+1$ of lengths $tP-1$ for $t=2,3,4$. The earlier copy ends just before the zero and the later copy just before a one at $p+tP$. The sum is $9P-3$ with three different breaks. The profile error at $\mu=\log(3/2)$ is bounded by $\log3$. A positive realizing seed exists at most $2^{H+1}$ by inverting the odd affine numerator at each dyadic level. Consequently
$$
       (1+\mu)(9P-3)-\log x-\mu H\ \ge\ (1+\mu)(P-3)-1.
$$
This disproves the unrestricted three-term generalization of the finite seed bound. It says nothing about the existence of a fixed escaping seed.

The actual rank is $7P-2$. Within each nonzero residue modulo $P$, the edges of lags $4P,3P$ already connect all eight positions. In residue zero they connect the six positions other than $0,p$. The lag-$2P$ edges stay inside these components. This count also illustrates (9) by applying the two-break theorem just to the longest two matches. For a separate sharpness test take $H$ initial ones followed by a zero, realized by $x=2^H-1$. The lag-one match has rank $H-1$, so (1) at the last cut is sharp in its linear term.

## 7. More distinct blocks on the original finite clock

For fixed $\theta>0$ and $\theta H\le m\le H$, count the distinct length-$m$ factors $p_H(m)$ in the **first $H$ bits** of a fixed escaping trajectory of limiting speed $\mu$. Then
$$
          p_H(m)\ \ge\
          \min\{H-m+1,\ (1-\rho)H\}-o(H).                            \tag{11}
$$
The corresponding finite bound when equal blocks start at distinct states, with $\log x=O(H)$ and the profile of §1, is
$$
 p_H(m)\ge\min\left\{H-m+1,\frac{H-\log x^\circ+v_2(Y_H)}{1+\mu}\right\}-o(H).
$$

Take all pairs of equal length-$m$ blocks. Each of the $H-m+1-p_H(m)$ repeated starts is a nonminimum vertex. If there is any repeat, the last repeated start also supplies $m-1$ further nonminimum vertices beyond it. Thus $R(H)\ge H-p_H(m)$ in this case. Apply §5. For $m/H>\rho$ by a fixed margin there can be no repeat at all at large horizons, since a single such copy already contributes $m$ independent edges.

## 8. Oscillation of the first repeat

Let $\tau_m$ be the least later start of a pair of matching length-$m$ blocks, with positions numbered from zero. The proof works equally with the reset origin $Y_h=y_{h+1}$ of the derivative notes. Write
$$
          a=\liminf_m\tau_m/m,\qquad C=\limsup_m\tau_m/m.
$$
If $\mu=0$ the single-match estimate already gives $a=\infty$. For $\mu>0$ and $C<\infty$ we obtain
$$
         a>1/\mu,\qquad
         C\ge a+\frac{a}{\rho a-(1-\rho)} .                           \tag{12}
$$
In particular, allowing infinite $C$ as well,
$$
       \boxed{\displaystyle
       \limsup_m\frac{\tau_m}{m}\ge
          \frac{(1+\sqrt{1-\rho})^2}{\rho}
          =\frac{(1+\sqrt{1+\mu})^2}{\mu}
          \ge 8.723411\ldots .}                                       \tag{13}
$$
This is a bound on the starting index of the repeat, not the total length needed to see it.

**Proof.** Take $N\to\infty$ with $\tau_N/N\to a$. Pass to a diagonal subsequence on which $\tau_{\lfloor sN\rfloor}/N$ tends to $a_s$ for every positive rational $s$. Then $as\le a_s\le Cs$, $a_1=a$. Let $U$ be the union of the open intervals $(a_s,a_s+s)$ and $F(t)=|U\cap(0,t)|$, where bars denote length. For any finite list of these intervals clip the corresponding copies at horizon $\lfloor tN\rfloor$. The clipped portions are still copies, and their union length is bounded by the graph rank. Passing to the limit gives $F(t)\le\rho t$ for the finite union and then the countable union by continuity from below. We used only the fixed-family theorem, with no growing-dimensional arithmetic estimate.

Put $\beta=\inf_{t>0} F(t)/t$. For $t>0$ outside $U$, each rational $s<t/C$ supplies an interval starting strictly before $t$, hence ending by $t$. Therefore $F(t)\ge F(a_s)+s\ge(\beta a+1)s$. Let $s$ increase to $t/C$. Inside each component of $U$, $F(t)/t$ is nondecreasing since its slope numerator is the accumulated length of the complement before the component. Every component has a positive left endpoint by $\rho<1$. Taking the infimum therefore gives $\beta C\ge\beta a+1$. The interval for $s=1$ gives $\beta a+1\le F(a+1)\le\rho(a+1)$. Hence $\beta>0$ and (12) follows. To minimize its right side, set $v=\rho a-(1-\rho)>0$. Then $\rho C\ge 2-\rho+v+(1-\rho)/v\ge(1+\sqrt{1-\rho})^2$. The last numerical bound uses $\mu\le\log(3/2)$.

### Back in the derivative geometry

At real weight $0<t<2$ set $c=\ln(2/t)$. By [the full secant formula](label-extension.md#5-the-exact-rate-in-terms-of-the-first-repeated-label), (13) multiplies by $c$ to give a lower bound for $\limsup m^{-1}\ln P_m^{\rm all}$. For $\mu>0$ the same lower bound applies with only $\lceil\log_2(m\ln(m+2))\rceil$ binary factors per test, by the [fixed-ceiling comparison](label-extension.md#3-recovering-the-full-price-with-few-factors). The [unextended detector upper bound](secant-separation.md#6-consequence-for-the-actual-derivative-price) is $c/\mu$. Combining the two factor-of-two area comparisons there gives
$$
 \limsup_m\frac{1}{m}\ln\frac{A_m^{[k_m]}(t)}{A_m(t)}
     \ge c\,\frac{(1+\sqrt{1+\mu})^2-1}{\mu},
 \qquad k_m=\min(m,\lceil\log_2(m\ln(m+2))\rceil).
$$
This uses an unbounded sequence of depths. The previous two-secant bound has a different quantifier, namely all large jumps.

## 9. The determinant version with cofactor savings

There is a second generalization which keeps the prime-to-six gain in [the two-secant calculation](secant-separation.md). This one requires a rank hypothesis on the **secants**. In contrast, (1) only counts graph components.

Take $k$ exact matches with breaks $d_i=j_i+m_i$ in increasing order, earlier starts $p_i<j_i$, and
$$
      Y_{j_i}-Y_{p_i}=2^{m_i}b_i,\qquad
      U_i=A_{j_i}/A_{p_i},\qquad X_i=2^{m_i} b_i A_{j_i}
$$
in the same finite profile as (1), with $\log x=\sigma H+o(H)$. All $b_i$ are nonzero odd integers. Pass to a subsequence with the diagonal property of §4 on the $U_i,X_i$ and write $F=\mathbb Q(U_1,\ldots,U_k)$ in the sequence field. Suppose $X_1,\ldots,X_k$ are linearly independent over $F$. Put $g=\gcd_i |b_i|$ and $D=\prod_i(|b_i|/g)^\circ$. Then
$$
 \begin{aligned}
 \log D &\ge (k-1)\log x+\mu\sum_{i<k}d_i-o(H),\\
 (1+\mu)\sum_{i=1}^k m_i+\log\frac{\prod_i |b_i|}{D}
       &\le \log x+\mu d_k+o(H).                                      \tag{14}
 \end{aligned}
$$

To verify this, set $\eta=z_H$. At any time $a$ the remaining carry gives $Y_a=\eta/A_a+O(2^{o(H)})$ by (6). The normalized secant is unchanged when both starting positions advance to the end of the equal block, because both differences get the same multiplier and the additive carry cancels. Consequently
$$
        X_i=\eta(1-U_i)+O(2^{-\mu d_i+o(H)}).
$$
The real magnitude of $1-U_i$ is $2^{o(H)}$ in both directions by the minimum rule, since $U_i$ has positive dyadic order. Hence $\log|X_i|=\log x+o(H)$, including when $\sigma H+\mu d_i=o(H)$ where the integer difference gives the lower bound directly. Eliminating $\eta$ against the last secant gives
$$
     \left|\frac{X_i(1-U_k)-X_k(1-U_i)}{X_i}\right|_\infty
               \le 2^{-\log x-\mu d_i+o(H)} .
$$

Use the same fixed-box construction for the group generated by the $U_i$ modulo rational constants. Use $(X_i/g)M_\gamma$ for $\gamma\in E^+=E\cup\bigcup_i(E+[U_i])$. These are rationally independent as sequence germs by hypothesis. At infinity for every $\gamma\in E$ and $i<k$ replace the corresponding coordinate by
$$
           \frac{M_\gamma}{g}\big(X_i(1-U_k)-X_k(1-U_i)\big).
$$
Modulo the unchanged last block this gives independent triangular systems with the same translation $[U_k]$, or the nonzero constant diagonal $1-U_k$ if the class is trivial. Before replacement the product over $S$ is $D^{|E^+|}$. The gains just proved, and the Subspace Theorem as in §4, give the first line of (14). The second follows from $\log|b_i|\le\log x+\mu j_i-m_i+o(H)$. One may apply (14) to any independent subfamily, with its own common divisor.

This rank hypothesis is substantial. For any three starting positions $a<b<c$, writing $X_{ab}=A_b(Y_b-Y_a)$ gives
$$
           X_{ac}=X_{bc}+(A_c/A_b)X_{ab}.
$$
Three exact matches can therefore have distinct break positions yet only two independent secants. The graph proof avoids inferring independence from different dyadic orders.

## 10. Limits and verification

The size restriction on $x$ in (1) is needed for its prime-to-six refinement. For $H\ge3$ choose $x=15\cdot9^n\equiv-1\bmod 2^H$. This is possible since $-1/15\equiv1\bmod8$ and $9$ generates the units congruent to 1 modulo 8 by repeated squaring. One can increase $n$ arbitrarily in the same exponent class. Then $x^\circ=5$, and the first $H$ bits are ones at distinct states by $Y_i+1=(3/2)^i(x+1)$ through this run. The lag-one rank is $H-1$ with maximal slope, violating the proposed unrestricted prime-to-six estimate. This does not affect the bound with $\log x$ and without terminal correction.

The [irregular-speed estimate](irregular-secants.md) retains a weaker two-match bound on all escapes. The full graph bound uses a linear cumulative profile. The arbitrary-family extension needs macroscopic lengths, or a fixed bound on the number of copies. If one freely counts every length-one match, all zero bits and all one bits form at most two components, so the resulting rank can be $H-2$. No argument here supplies forbidden repeated blocks on every escape, a limiting speed on every escape, or a contradiction on nonunit cycles.

The [local Lean file](../../lean/Langlands/MarkedCopies.lean) verifies the missed-position bound in an ordered finite graph, the geometric carry identity, the scalar rank inequality, and the optimization from the two density inequalities. The interval extraction, moving-field proof, Subspace Theorem applications and limiting arguments remain written mathematics. The [exact finite checks](check_many_secants.py) replay the counterfamily, graph and interval counts, and backwards substitution. They do not check an asymptotic threshold.
