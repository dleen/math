# Balancing the integer mark at 2 with the real endpoint

**Written result.** Let an escaping seed have a limiting state growth rate $\lambda=\lim_i\log(y_i)/i$. There is a short reconstruction with simultaneous bounds on a common denominator and the weighted size of its integer numerator. Moreover, positive $\lambda$ forces a linear lower bound on Hankel rank at **every** large size. Neither conclusion assumes that the ranks are nearly full.

Use [the joint section](joint-area.md), $e=SF=(1-2S)G$, $S$ dropping the constant coefficient, $\beta=2e^\lambda$ and $\alpha=\log_3\beta$. For a polynomial use $\|Q\|_\beta=\sum |Q_j|\beta^{-j}$. Then for each large $m$ there exist $Q\in\mathbb Z[Z]$ and a positive integer $d$ with
$$
 \boxed{
 \begin{gathered}
 Q(S)e=dG\bmod X^m,\qquad \deg Q\le m+o(m),\\
 \|Q\|_\beta\le \exp(m\log2+o(m)),\qquad
 d\le\exp((\log2-\lambda)m+o(m)).
 \end{gathered}} \tag{1}
$$
Thus the same list $Q/d$ has logarithmic height $O(m)$ including its rational denominator. This does not imply membership in $\mathbb Z[1/3]$.

## 1. A lattice adapted to the section

We have $0\le\lambda\le\log(3/2)<\log2$ and $r_i=\alpha i+o(i)$ by the edge product. Put
$$
 \Delta=\log(m+2)+\max_{i\le 3m+4}|r_i-\alpha i|,\qquad s=\lceil\sqrt{m\Delta}\rceil=o(m).
$$
More generally take $s\le D\le m+s$ for which the first $D+1$ columns of the $m$-row $e$ Hankel matrix have rank at most $D-s$. Scale column $j$ by $3^{\lfloor\alpha j\rfloor}$ and row $i$ by $3^{\lfloor\alpha i\rfloor+\lceil\Delta\rceil+4}$. The scaled entries are integers of size $\exp(O(\Delta))$, since $e_{i+j}$ is zero or $-3^{-r_{i+j+1}-1}$.

Pigeonhole on at most $D-s$ independent rows. With coefficient lists in $[0,J]^{D+1}$ of integers and maximum entry bound $M$ for the matrix, there are at most $(1+2(D+1)MJ)^{D-s}$ outputs. Taking $\log J$ a sufficiently large constant times $m\Delta/s$ gives a collision. Thus a nonzero polynomial $P$ kills $e$ on $m$ rows, with
$$
             P_j=3^{\lfloor\alpha j\rfloor}u_j,\qquad
             u_j\in\mathbb Z,\qquad \log\max|u_j|=o(m). \tag{2}
$$

## 2. Two exact cancellations from the same short polynomial

Let $v=P(S)G$. Then $v_0=2^m v_m$, and $3^{O(\Delta)}v_0$ is integral by (2), meaning one can take an integer exponent $O(\Delta)$. Thus the cleared integer is divisible by $2^m$. Its magnitude is at most $\exp(\lambda D+o(m))$ since $\gamma_j\ll_n (j+1)^{1/3}2^{-j}$. The strict gap between $\lambda$ and $\log2$ forces $v_0=0$, hence $v_i=0$ through index $m$.

A second vanishing uses the unmarked coordinate $T_i=3^{-r_{i+1}}$. Since $T_{i+1}-T_i=2e_i$, the quantity $(P(S)T)_i$ is constant through index $m$. At 0 its denominator divides $3^{O(\Delta)}$, while at $m$ it is at most $\beta^{-m}\exp(o(m))$ in magnitude. Thus it too is zero. In particular $P$ annihilates **both** coordinates of the [pure-power construction](mixed-orders.md) in degree one.

Remove all factors $1-2Z$ from $P$. After one division the quotient kills $e$ on the same rows by the $G$-vanishing, and is integral by primitivity of $1-2Z$. Division from the leading end preserves each required 3-divisibility since 2 is a unit at 3 and the prescribed exponents are nondecreasing. The total number $k$ of divisions is $o(m)$ since $2^k$ divides the original leading $u_j$. Division from the constant end using $(1-2Z)^{-k}$ increases $\|\cdot\|_\beta$ by at most $\binom{D+k}{k}=\exp(o(m))$ since $2/\beta\le1$. Thus every intermediate quotient still satisfies (2), and the two cancellation arguments apply inductively. Next remove all factors $1-Z$, using the $T$-vanishing after each division. Their number is also $o(m)$. Indeed let $\tau$ be the first nonzero index before these divisions, let $v$ be the minimum 3-order of any coefficient, and divide by $3^v Z^\tau$. The reduction modulo 3 is nonzero and has degree $o(m)$, since $v\le\lfloor\alpha\tau\rfloor+o(m)$ by (2) whereas the order at $j$ is at least $\lfloor\alpha j\rfloor$. A factor $(1-Z)^k$ survives this normalization and reduction, so $k=o(m)$. Dividing from the leading end preserves the prescribed 3-divisibilities and each division costs at most $(1-1/\beta)^{-1}\le2$ in weighted norm. Thus (2) and both cancellations persist. Retain the name $P$ for the final polynomial, with $P(1/2)P(1)\ne0$.

## 3. The second real value bounds the denominator

Write $b_i=2^i\gamma_i$. For $\lambda>0$ these converge to $L>0$ with $|L-b_i|\le e^{-\lambda i+o(i)}$ since $b_i-b_{i+1}=2^i e_i$. Read the last vanishing row,
$$
 0=\sum_j P_j2^{-j} b_{m+j},\qquad
 |L P(1/2)|\le e^{-\lambda m+o(m)}\|P\|_\beta .
$$
For $\lambda=0$ simply bound $|P(1/2)|$ by $\|P\|_2$. After changing sign if necessary we have a nonzero **integer**
$$
                1\le d=2^DP(1/2)\le e^{D\log2-\lambda m+o(m)}. \tag{3}
$$
Set $Q=(d-2^DP)/(1-2Z)$. It is integral, and the geometric sum from the constant end bounds its norm by $(D+1)(d+2^D\|P\|_\beta)$. We have $Q(S)e=dG$ on the first $m$ rows. Taking $D=m+s$ always meets the rank hypothesis, proving (1).

## 4. What this forces on high-rank squares and the gaps between them

Let $a<b$ denote consecutive nonsingular leading $e$ squares. Use [the monic annihilator](mark-height.md#1-the-normalization-on-one-square) $P_a$ and $z_a=(P_a(S)G)_0$. Its first discrepancy on $e$ is at row $b-1$. Whenever $b-a\ge\epsilon a$ for a fixed $\epsilon>0$ and $a$ is large, the filtered construction with $m=a,D=a+s$ gives a polynomial divisible by $P_a$. In fact all multiples $Z^iP_a$ through degree $D$ annihilate the $a$ rows and span the entire kernel by nonsingularity. Write the final filtered polynomial as $P=P_aV$. Then
$$
                 0=(P(S)G)_0=z_a V(1/2).
$$
Here $(P_a(S)G)_i=2^{-i}z_a$ through row $b-1$ and $\deg V\le s$. So $z_a=0$ and $P_a(1/2)\ne0$. Likewise $(P_a(S)T)_i$ is constant through row $b-1$, so $V(1)\ne0$ implies $(P_a(S)T)_0=0$ and $P_a(1)\ne0$. In particular the same rational continuation of $F$ interpolates $-1/2$ at $X=1$ and $n$ at $X=2$. Indeed $T_0=1/3$ and $f_{j+1}=(T_{j+1}-T_j)/2$, so the formal identity $2F+1=(1-X)\sum T_jX^j$ and $F-n=(X-2)G$ both persist for the common recurrence continuation. The reversed denominator is nonzero at both marks.

If $\lambda>0$, then
$$
             \limsup_{a\to\infty} b/a\le\log2/\lambda. \tag{4}
$$
Otherwise choose fixed $c>\log2/\lambda$ strictly below that limsup and take $m=\lfloor ca\rfloor$, $D=a+s$ on a subsequence with $b-m\gg a$. The translates of $P_a$ through degree $D$ annihilate the $m$ rows, giving rank at most $a=D-s$. Now (3) is impossible.

For $a\le N\le b$, the leading rank is $d_N=\max(a,2N-b)$. Change the column basis after degree $a-1$ to $P_a,ZP_a,\ldots$ and do the same on rows. The cross blocks vanish because the last discrepancy index used there is $N-2<b-1$. In the lower block all entries with $i+j<b-1-a$ in zero numbering vanish. Entries with equality, when present, are the same nonzero discrepancy by monicity. Its rank is $\max(0,2N-a-b)$. Together with (4) this proves
$$
          \boxed{\liminf_{N\to\infty}d_N/N\ \ge\
                       \frac{2\lambda}{\lambda+\log2}.} \tag{5}
$$
For $\lambda=0$ the [earlier square-root obstruction](marked-volume.md#5-why-the-graph-cannot-have-very-long-low-rank-stretches-on-escape) still applies. For either rate, two consecutive proportional gaps cannot occur at large sizes because two consecutive approximants cannot both hit the mark. All these inequalities remain compatible with an escape of nearly full rank.

[Exact checks](check_frontier.py) cover filtration-preserving division, the two mark identities, and ranks between successive nonsingular squares. They do not establish the asymptotic bounds.
