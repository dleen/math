# One alternating lift for the derivative, the decoder and the volume

**Written result, 12 December 2026.** A single matrix equation now represents both operations on the same cuts of the integer section. We can compute its exact dyadic denominator and its exponential cost at infinity in a regime of high rank. These two costs are compatible. This is an obstruction to several attempted upper bounds and leaves the Collatz conjecture open.

## 1. Definitions and results

Use the [moving graph](moving-divisor.md) of a positive odd seed $n$. Write $y_i$ for its shortcut states, $r_i$ for the number of odd departures before $i$, $S$ for the shift dropping the first coefficient, and
$$
 f_i=-(y_i\bmod2)3^{-r_i-1},\quad F=\sum f_i X^i,\quad
 G=(F-n)/(X-2)=\sum\gamma_iX^i,\quad
 \gamma_i=y_{i+1}3^{-r_{i+1}},\quad e=SF=(1-2S)G.
$$
All assertions about infinite ranks or asymptotic costs below assume **one hypothetical escaping seed**. Finite identities apply whenever the indicated matrices satisfy their stated hypotheses.

At depth $m\ge1$ assemble the consecutive rows $H_{ih}=\gamma_{i+h}$ for $0\le i\le m$ and cut indices $h\ge0$. Use finite support in the column index throughout. Define
$$
 w_i=2^{-i},\quad s_i=\sum_{j<i}2^j\gamma_j,\quad z_i=-2^{-i}s_i,
 \qquad J=wz^\top-zw^\top .
$$
The joint problem is to find an alternating matrix $B$ with
$$
                     H B H^\top=J . \tag{1}
$$
For $t>0$ put $\|p\|_t=\sum_h |p_h|t^{-h}$ and take the infima over finite real lists
$$
 \begin{aligned}
 P_m(t)&=\inf\{\|p\|_t:Hp=w\},\\
 L_m(t)&=\inf\{\|Q\|_t:(Q(S)e)_i=\gamma_i,\ 0\le i<m\},\\
 A_m(t)&=\inf\left\{\sum_{h<k}|B_{hk}|t^{-h-k}:\ B\text{ satisfies (1)}\right\}.
 \end{aligned}
$$
At $t=\pi=\sqrt3$, $P_m(t)$ is exactly the [derivative cost](dual-marker.md) and $L_m(t)=\pi R_m=\pi C_m$ on escape, accounting for the shift from $F$ to $e$.

**Joint comparison.** On escape, for every $m$ and $0<t<2$,
$$
 \boxed{\quad \tfrac12 P_m(t)L_m(t)\ \le\ A_m(t)\ \le\ P_m(t)L_m(t).\quad} \tag{2}
$$
At all sufficiently large $m$ the least positive integer multiplier for (1) over $\mathbb Z[1/3]$ is $2^m$. The real infimum is unchanged if $B$ is required to have entries in $2^{-m}\mathbb Z[1/3]$. A weighted Euclidean version on one fixed finite set of cuts has an exact determinant formula in §3.

**High-rank result.** Suppose $\lambda=\lim_{i\to\infty}i^{-1}\log y_i$ exists and the Hankel ranks
$$
           d_N=\operatorname{rank}_{\mathbb Q}(e_{i+j})_{0\le i,j<N}
$$
satisfy $d_N=N-o(N)$. For every fixed $0<t<2$ the following limits hold, with $c=\log(2/t)$.
$$
 \boxed{
 \begin{aligned}
  m^{-1}\log P_m(t)&\longrightarrow c,\\
  m^{-1}\log L_m(t)&\longrightarrow c+2\lambda,\\
  m^{-1}\log A_m(t)&\longrightarrow 2(c+\lambda).
 \end{aligned}} \tag{3}
$$
In particular even **subexponential state growth** would give an exponentially expensive alternating lift in this regime. The state growth contributes only to the second of the two individual rates. The high-rank hypothesis here is stronger than $d_N\gg N$. Section 6 gives bounds on either side of isolated full-rank sizes without any density assumption. Section 7 identifies a second real value recovered by nearly optimal detectors when $\lambda>0$.

## 2. The derivative and the decoder live on the same columns

Put $g=(\gamma_h)_h$ as a row, $b=(\gamma_i)_{i<m}$ as a column, $E_{ih}=e_{i+h}$ for $i<m$. Stack $g$ above $E$ to obtain $M$. Passing from $H$ to $M$ keeps the initial row and takes differences of adjacent rows with multiplier 2. This square row operation has determinant $(-2)^m$. It sends $w$ to $a=(1,0,\ldots,0)^\top$ and $z$ to $v=(0,b^\top)^\top$. Thus (1) is equivalently
$$
             M B M^\top=av^\top-va^\top. \tag{4}
$$
The [derivative](dual-marker.md#1-the-derivative) on the observed states sends the normalized shift functions to $2^{-i}$. Its finite realization is exactly $Ep=0,\ gp=1$. A reconstruction satisfies $EQ=b$, so $HQ=z+(gQ)w$. The choice
$$
                    B=pQ^\top-Qp^\top
$$
works. It is unchanged by adding any multiple of $p$ to $Q$. Conversely a solution to (4) recovers both directions. For example $Q=-BM^\top a$ solves $EQ=b$, and taking any $u$ with $u^\top a=0$, $u^\top v=1$ gives $p=BM^\top u$.

This also gives a test in the sense of [the marked tensor construction](marked-tensor.md). Put $U=E$, $C=bg$ and $Q'=Q-(gQ)p$. Then the two column operations $D=pg$, $N=Q'g$ satisfy
$$
 UD=0,\quad CD=C,\quad UN=C,\quad CN=0,\qquad
 D^2=D,\quad ND=N,\quad DN=N^2=0 .
$$
The adjustment from $Q$ to $Q'$ can be expensive separately. Equation (1) absorbs it exactly. The algebraic identities, contraction of an arbitrary solution and finite weighted norm inequalities are checked in [MarkedArea.lean](../../lean/Langlands/MarkedArea.lean).

### Proof of (2)

On a fixed finite column set on which $H$ has full row rank, use the two finite optimization problems. The displayed decomposable solution has area at most the product of the one-norms by the triangle inequality. For the other direction use duality for weighted one-norm minimization. Choose covectors $u,v'$ with
$$
 |(u^\top M)_h|,\ |((v')^\top M)_h|\le t^{-h},\quad
 u^\top a=P,\quad (v')^\top a=0,\quad (v')^\top v=L.
$$
Here $P,L$ denote the finite optima. The zero first coordinate of $v'$ reflects the free scalar $gQ$. Contract (4) against these covectors. The right side is $PL$. Each upper triangular entry of $B$ contributes at most $2t^{-h-k}|B_{hk}|$. This proves the lower bound even if $B$ is a sum of many exterior products. Exhaust the columns by increasing finite sets containing a spanning set. The three infima decrease to the claimed ones.

### Exact integral cost

On escape a finite column set splits $H$ over $\mathbb Z[1/3]$ by [the reduction and spanning argument](marked-tensor.md#1-a-test-that-works-on-a-single-escaping-section). If $HV=I$, then $VJV^\top$ is a solution. For $i<j$,
$$
                  J_{ij}=-2^{-j}\sum_{k=i}^{j-1}2^{k-i}\gamma_k .
$$
Every entry lies in $2^{-m}\mathbb Z[1/3]$. Once there is an $i<m$ with $y_{i+1}$ odd, the sum for $j=m$ at this $i$ is a unit at 2. This proves exactness since $H$ is integral there. For the real infimum, take any finite real solution and adjoin the columns supporting the integral solution just constructed. The difference is in the real kernel of a rational linear system on alternating matrices. That kernel has a basis of integer matrices after clearing denominators. Approximate its real coordinates by elements of $\mathbb Z[1/3]$. The cost is continuous on this fixed support. This argument does not control the 3-adic size of those approximants.

## 3. One exterior volume

Fix finitely many cuts with $H$ of full row rank, and scale column $h$ by $t^h$ in $H,E,M$. Denote the resulting matrices by $H_t,E_t,M_t$. For a full row rank real matrix $X$ let $\Delta(X)^2=\det(XX^\top)$. Use Euclidean costs on the weighted unknown lists and the square root of the sum of squared **upper triangular** weighted entries for $B$. Then
$$
 P_2=\frac{\Delta(E_t)}{2^m\Delta(H_t)},\qquad
 L_2^2=\frac{\Delta([E_t,b])^2}{\Delta(E_t)^2}-1,\qquad
 \boxed{A_2^2=P_2^2 L_2^2=
 \frac{\Delta([E_t,b])^2-\Delta(E_t)^2}{4^m\Delta(H_t)^2}.} \tag{5}
$$
Subscripts 2 in (5) refer only to Euclidean norms on this fixed problem. In weighted coordinates the minimal detector is the projection of the top row of $M_t$ onto the kernel of $E_t$, divided by the squared length of this projection. Its length is the reciprocal residual length in the row volume. The minimal reconstruction is orthogonal to that kernel and has squared length $b^\top(E_tE_t^\top)^{-1}b$. This proves the first two formulas. These two vectors are orthogonal, so their exterior product has area equal to the product of their lengths. To see optimality, orthogonally project any solution on both sides onto the row space of $M_t$. This preserves (4), contracts the Frobenius norm and gives the unique solution supported in that space, since $M_t$ is invertible there. Both minimal vectors are in the row space. The squared Frobenius norm is twice the squared area. This proves (5).

## 4. A volume estimate that retains the direction of a polynomial

Let $\beta=2e^\lambda$, $\ell=\log(\beta/t)=c+\lambda$, $u_i=\beta^i e_i$. If the state growth rate exists then
$$
 r_i\log3=i\log\beta+o(i),\qquad
 |u_i|\le e^{o(i)},\qquad \beta^i\gamma_i=e^{\lambda i+o(i)}. \tag{6}
$$
Indeed
$$
 2^i y_i/3^{r_i}=n\prod_{\substack{j<i\\y_j\ {\rm odd}}}(1+1/(3y_j)).
$$
The log of the product is $O(\log(i+2))$ by distinctness of the states. This proves (6) and $2^i\gamma_i\ge n/2$. In particular $\lambda\ge0$. Only this elementary estimate is needed for (3).

For $N$ with $d_N=N-o(N)$, put $K_N=(u_{i+j})_{0\le i,j<N}$. All but $o(N)$ singular values of $K_N$ exceed $e^{-\varepsilon N}$ for any fixed $\varepsilon>0$. To see this, each entry has magnitude $\le e^{o(N)}$ uniformly, so the operator norm also does. Take any nonsingular $d_N$ square of the unscaled $e$ matrix, with row set $I$ and column set $J'$. Its determinant is a nonzero rational with denominator a power of 3. To clear it use the largest denominator in a permutation term. By (6) the log of this denominator is at most
$$
       (\sum_{i\in I}i+\sum_{j\in J'}j)\log\beta +o(N^2)
$$
uniformly, since each index in the term is below $2N$. Row and column scaling pay this main term exactly. Thus the scaled minor has magnitude at least $e^{-o(N^2)}$. It is bounded above by the product of the first $d_N$ singular values. A positive fraction of exponentially small singular values would contradict this bound.

**Polynomial estimate.** Fix $0<\delta<1$. For polynomials $D$ of degree at most $(1-\delta)N$,
$$
        \|D\|_\beta\ \le\ e^{o_\delta(N)}
         \max_{0\le j<N+\lfloor\delta N/2\rfloor}
            \beta^j |(D(S)e)_j| . \tag{7}
$$
Here $o_\delta(N)/N\to0$ for fixed $\delta$, uniformly over $D$. Keeping the extra rows in (7) matters.

For a proof take $V(Z)=D(Z/\beta)$, normalized to $\|V\|_1=1$. Let $k=\lfloor\delta N/2\rfloor$ and let $T$ have columns the length-$N$ coefficient vectors of $V,ZV,\ldots,Z^{k-1}V$. These fit without truncation. For each fixed $\varepsilon>0$, $|V|\ge e^{-\varepsilon N}$ on a set of normalized circle measure bounded below by a positive number depending only on $\varepsilon$, for large $N$. In detail, the outer maximum is at least $1/(N+1)$ by coefficient extraction. At radius $\rho=e^{-\varepsilon/4}$ the maximum is at least $\rho^N/(N+1)$ by the maximum principle on the reversed polynomial. At a point of inner maximum the Poisson average of $\log|V|$ is at least $-\varepsilon N/4-\log(N+1)$ by subharmonicity. Since $\log|V|\le0$ on the circle, the good set has Poisson mass at least $1/2$ for large $N$. The kernel is bounded by $(1+\rho)/(1-\rho)$.

Call its ordinary measure $\eta$. Compress multiplication by the indicator of this good set to the first $k$ monomials. This is a positive contraction of trace $\eta k$, since every monomial has unit modulus. At least $\eta k/2$ eigenvalues are $\ge\eta/2$. On that subspace Parseval gives
$$
               \|Tx\|_2\ge e^{-\varepsilon N}\sqrt{\eta/2}\,\|x\|_2 .
$$
Its image meets the good right singular space of $K_N$ nontrivially, by the codimension bound above. Thus $\|K_N T\|_{\rm op}\ge e^{-2\varepsilon N}\sqrt{\eta/2}$. But its entry $(i,j)$ is $\beta^{i+j}(D(S)e)_{i+j}$ after normalization. Bounding the operator norm by $N$ times the largest entry and letting $\varepsilon$ be arbitrary proves (7). This proof works for real or complex lists.

## 5. Reading off both prices

Keep $N$ on a sequence with $d_N=N-o(N)$, and put
$$
 m_-=\lfloor(1-\delta)N\rfloor,\quad
 m_+=\lceil(1+\delta)N\rceil,\quad
 J_0=N+\lfloor\delta N/2\rfloor .
$$
All error terms in this section are at fixed $\delta,t$.

### Upper bounds at $m_-$

Restrict first to cuts $0,\ldots,J_0$. A feasible dual polynomial for the reconstruction has degree below $m_-$, satisfies
$$
       |(D(S)e)_j|\le t^{-j}\quad(0\le j\le J_0)
$$
and has objective $\sum_i D_i\gamma_i$. Equation (7) gives $\|D\|_\beta\le e^{\ell J_0+o(N)}$, hence
$$
         \log L_{m_-}(t)\le\ell J_0+\lambda m_-+o(N).
$$
The estimate also proves surjectivity on these cuts, since a row annihilator must vanish. The derivative dual instead has degree at most $m_-$, constraints $|(D(S)G)_j|\le t^{-j}$ and objective $D(1/2)$. Subtracting twice the next row controls $(D(S)e)_j$ by $(1+2/t)t^{-j}$ for $j<J_0$. Thus (7) still gives $\|D\|_\beta\le e^{\ell J_0+o(N)}$, and the same argument ensures surjectivity.

For $\lambda=0$, $|D(1/2)|\le\|D\|_\beta$. For $\lambda>0$, $b_i=2^i\gamma_i$ tends to a positive limit $L$, with
$$
                  b_i=L+O(e^{-\lambda i+o(i)}).
$$
Indeed $b_i-b_{i+1}=2^i e_i$. Now use the dual constraint at the **last** cut:
$$
 L |D(1/2)|\le (2/t)^{J_0}+
     e^{-\lambda J_0+o(N)}\|D\|_\beta .
$$
This cancels the growth factor and proves $\log P_{m_-}(t)\le cJ_0+o(N)$ in both cases. The use of the same polynomial at the opposite end is essential.

### Lower bounds at $m_+$

Write $h=\lfloor(1-\delta)N\rfloor-1$. For a list $V$ let $V_0$ denote its truncation through $h$. For $j\le J_0$,
$$
 \beta^j |((V-V_0)(S)e)_j|
     \le \|V\|_t\, e^{-\ell h+o(N)} . \tag{8}
$$
This is uniform over **arbitrarily distant cuts**. For every $\varepsilon\in(0,\ell)$, $|u_i|\le C_\varepsilon e^{\varepsilon i}$, so the tail supremum is at most $C_\varepsilon e^{\varepsilon j-(\ell-\varepsilon)h}$. Let $\varepsilon\downarrow0$ after taking the normalized logarithm.

For any detector $p$, $p(S)e$ vanishes on the first $m_+$ rows. Apply (7) to $p_0$ and use (8) to get
$$
             \|p_0\|_\beta\le\|p\|_t e^{-\ell h+o(N)} .
$$
Then $1=\sum p_i\gamma_i$. Up to $h$ its absolute sum is bounded by $\|p_0\|_\beta e^{\lambda h+o(N)}$. The remaining absolute sum is at most $\|p\|_t e^{-c h+o(N)}$ by the polynomial bound on $2^i\gamma_i$ following (6). Thus $\log P_{m_+}(t)\ge c h-o(N)$.

For any reconstruction $Q$, the polynomial $V=1-(1-2Z)Q_0$ has degree at most $m_-$. Through the rows tested in (7),
$$
          V(S)e=(1-2S)(G-Q_0(S)e).
$$
On the first $m_+$ rows $G-Q_0(S)e$ is exactly the discarded tail applied to $e$. Thus (7) and (8) give
$$
             \|V\|_\beta\le\|Q\|_t e^{-\ell h+o(N)} .
$$
For $\lambda=0$ use $V(1/2)=1$. For $\lambda>0$ we have
$$
 \|Q_0\|_\beta\le\frac{1+\|V\|_\beta}{1-2/\beta}.
$$
At row $N$, the scaled target $\beta^N\gamma_N\ge(n/2)e^{\lambda N}$ is at most $e^{o(N)}\|Q_0\|_\beta$ plus the bound in (8). Therefore in both cases
$$
              \log L_{m_+}(t)\ge\ell h+\lambda N-o(N) .
$$

## 6. What the hypotheses buy

When $d_N=N-o(N)$ at all large depths, apply the upper estimates with $N$ just above $m/(1-\delta)$ and the lower ones with $N$ just below $m/(1+\delta)$. Monotonicity in depth, then $\delta\downarrow0$, proves (3) by (2). It also suffices to have a sequence of such sizes with successive ratios tending to one.

If the growth rate exists but the high-rank sizes are isolated, (7) does **not** give both bounds at the same depth. For the three families $X_m=P_m(t),L_m(t),A_m(t)$ use the respective constants $a_X=c,c+2\lambda,2\ell$. At the unbounded sequence of nonsingular leading squares supplied by [coefficient rigidity and the leading-minor construction](marked-volume.md#5-why-the-graph-cannot-have-very-long-low-rank-stretches-on-escape), the preceding proof gives
$$
 \lim_{\delta\downarrow0}\limsup_N
       \frac{\log X_{\lfloor(1-\delta)N\rfloor}}{N}\le a_X,\qquad
 \lim_{\delta\downarrow0}\liminf_N
       \frac{\log X_{\lceil(1+\delta)N\rceil}}{N}\ge a_X .
$$
In particular each $a_X$ lies between the global lower and upper logarithmic growth rates. Isolated nonsingularity does not prove the limit.

## 7. Recovering a second real value

Suppose the hypotheses of (3) hold with $\lambda>0$. Any sequence of exact detectors with $\|p\|_t\le e^{cm+o(m)}$ satisfies
$$
 \|p\|_\beta=e^{-\lambda m+o(m)},\qquad
              |L p(1/2)-1|\le e^{-2\lambda m+o(m)} . \tag{9}
$$
Indeed take $N$ just below $m/(1+\delta)$ in the truncation estimate for $p_0$. The discarded tail itself has $\beta$-norm at most $e^{-\ell h}\|p\|_t$. Letting $\delta$ tend to zero gives the upper bound in the first formula. For any fixed $\epsilon>0$ the absolute contribution $\sum |p_i|\gamma_i$ beyond $(1+\epsilon)m$ is exponentially small by the $t$-bound. On earlier indices use $\beta^i\gamma_i\le e^{\lambda(1+\epsilon)m+o(m)}$ in the normalization $1=\sum p_i\gamma_i$ to get the reverse bound.

At row $m$ the detector gives $1=\sum_h p_h 2^{-h}b_{m+h}$. Subtract $L p(1/2)$ and bound the error by
$$
         C_\epsilon e^{-(\lambda-\epsilon)m}
                    \|p\|_{\beta e^{-\epsilon}} .
$$
For $0<\epsilon<\lambda$ the last norm is at most
$\|p\|_\beta^{1-\epsilon/\ell}\|p\|_t^{\epsilon/\ell}$ by Hölder. This proves (9). Also the $2$-weighted mass outside $[(1-\epsilon)m,(1+\epsilon)m]$ is at most $e^{-\epsilon\min(c,\lambda)m+o(m)}$ by the two norm bounds. These statements concern real weighted norms, with no assertion of controlled arithmetic height of the lists.

The same limit $L$ satisfies $2L=n-F(2)_{\mathbb R}$ by summing the differences of $b_i$. The dyadic value of $F$ is still $n$. To force agreement one would need further arithmetic control. In particular the denominator $2^m$ in §2 leaves uncontrolled powers of 3, and the real estimates alone do not turn (9) into such an agreement. In the absence of a limiting state growth rate the single scaling in (6) is also unavailable. The [Newton test](newton-contact.md) constrains long intervals of small rank and does not supply either missing assertion.

## Further tests

[Extension to products of labels](label-extension.md) measures the cost of asking this same alternating matrix to respect a larger part of the derivative algebra. [Mixed orders](mixed-orders.md) gives a separate obstruction at the prime 2 in higher degree. [Height at the mark](mark-height.md) looks at the arithmetic of the detector on one square and its finite analogue on cycles. [The exact companion](check_joint.py) independently minimizes on the exterior square and checks (5).
