# A two-match estimate without a speed hypothesis

This is a weaker companion to the [family rank theorem](many-secants.md). It uses four unnormalized coordinates and one application of the Subspace Theorem. In exchange for a weaker constant it applies on **every fixed escaping positive orbit**, even with no asymptotic growth rate. The full family theorem still requires its profile hypothesis.

Use the shortcut clock, starting at $Y_0=x>0$, and logs to base two. Write $a=\log(3/2)$, $c=a/(1+a)$. Consider two matches of positive lengths $m,n$ beginning at $i<j$ and $I<J$ respectively, with **different** mismatch positions $j+m,J+n\le H$. Put $p=\min(j,J)$, $q=\max(j,J)$, $r=\max(m,n)$ and $s=\min(m,n)$.

**Claim.** At least one of these inequalities holds up to $o(H)$:
$$
            2(m+n)\le a(p+2q),\qquad
            m+n+r/a\le(1+a)q.                                      \tag{1}
$$
In particular
$$
               m+n\le \frac{c(3+c)}2 H+o(H)
                         = 0.621711\ldots H+o(H).                     \tag{2}
$$
For the index $\tau_m$ of the first repeat of length $m$ this yields
$$
     \liminf_{\substack{m\to\infty\\\tau_{m+1}>\tau_m}}
                \frac{\tau_{m+1}}m\ \ge\ \frac4{3a}=2.279348\ldots .  \tag{3}
$$
All constants are for this convention on the **start** of the later copy.

## 1. The determinant and the cost of a pivot

Let $V_t=3^{r_t}/2^t$ with $r_t$ the odd-step count strictly before $t$. Set $X_t=\log Y_t$. The distinct-state edge product gives $X_t=\log V_t+O_x(\log(H+2))$ through the horizon. Also $X_v-X_u\le a(v-u)+O(1)$ and $X_u-X_v\le v-u$ for $u\le v$, since adding one to the state makes the one-step increase at most a factor of $3/2$ and each step at worst halves it.

Write $\Delta_1=Y_j-Y_i=2^m k$, $\Delta_2=Y_J-Y_I=2^n l$ with odd $k,l$, and $h_1=\log|\Delta_1|$, $h_2=\log|\Delta_2|$. Consider the four terms of
$$
           B=\Delta_1(V_J-V_I)-\Delta_2(V_j-V_i).                    \tag{4}
$$
Within the two pairs of terms the least dyadic orders are $m-J$ and $n-j$. These differ by the difference of the mismatch positions. Thus $B\ne0$ and $v_2(B)$ is the unique smallest order. On the other hand
$$
                              \log|B|\le a q+O(1).
$$
Indeed expand into four determinants of the type $Y_u V_v-Y_v V_u$ with $u\le v\le q$, up to signs. Write $Y_v=(V_v/V_u)Y_u+C_{uv}$. The nonnegative affine intercept is at most $(3/2)^{v-u}-1$ by iteration from zero. Each determinant is bounded by $(3/2)^v$.

For a contradiction suppose both inequalities in (1) fail by a fixed positive multiple of $H$ along some sequence. Pass to a subsequence on which each fixed rational relation between the four terms holds eventually or fails eventually. Select a basis among these terms over $\mathbb Q$ as sequence germs, expand $B$ in it and drop unused basis members. Let $L$ be the largest real log magnitude among the participating coordinates, with $b_1,b_2$ their counts from the two respective pairs. Pass to a subsequence fixing the maximizing index and the limiting normalized log magnitudes. Then
$$
                 L-aq\le b_1(h_1-m)+b_2(h_2-n)+o(H).                \tag{5}
$$
To see this, use the participating basis coordinates over $S=\{2,3,\infty\}$. Each first-pair coordinate has product of absolute values over $S$ at most $|k|$, each second-pair coordinate at most $|l|$. Replace the maximizing coordinate at infinity by the fixed linear form for $B$. This is invertible and gains at least $L-aq-O(1)$ bits. A linear violation would contradict the [Subspace Theorem, Bilu Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4), since the heights are at most exponential in $H$, the entries are $S$-integers and the coordinates are independent as sequence germs. If just one coordinate participates, it differs from $B$ by a constant multiple and the estimate follows directly.

## 2. Two cases

If $L\ge h_1+h_2-o(H)$, then $b_1,b_2\le2$ in (5) and $h_1+h_2\le a(p+q)+O_x(1)$ give the first inequality of (1).

Otherwise, on a further subsequence $L$ falls short by a fixed positive multiple of $H$. Each pair contains a coordinate with log magnitude at least $h_1+h_2-O_x(\log(H+2))$, because the larger state dominates the absolute difference and its log agrees with $\log V_t$ to that precision. Thus $b_1,b_2\le1$.

By the exact dyadic order in (4), some participating term has order at most $v_2(B)+O(1)$, since the nonzero rational coefficients in the expansion are fixed. Hence it uses $V_t$ with either $J-t=O(1)$ in the first pair or $j-t=O(1)$ in the second. To bound its size let $M=\max_{u\le q}X_u$ and choose $u$ attaining the maximum. Then $M\ge r$ by divisibility and $u\ge r/a-O_x(1)$. At either later start $v\in\{j,J\}$,
$$
                 \max_{w\le v} X_w-X_v\le q-r/a+O_x(1).
$$
If $v\ge u$, the fall from the peak is at most $q-u$. If $v<u$, then $\max_{w\le v}X_w\le av+O_x(1)$ and $X_v\ge M-a(q-v)-O(1)$, giving a loss at most $aq-r+O_x(1)$. Since $a<1$ and $r\le aq+O_x(1)$ this also suffices.

Consequently $L\ge h_1+h_2-(q-r/a)-o(H)$. Substitution in (5) with $b_1,b_2\le1$ gives the second inequality of (1). This contradiction proves the dichotomy.

## 3. Consequences

Individually $r\le cH+O_x(1)$ by $m\le aj+O_x(1)$ and the corresponding estimate for $n$. Also $p\le H-r$ and $q\le H-s$. In the first case of (1), $2(1+a)(r+s)\le a(3H+r)+o(H)$, giving (2). The other case gives $(1+1/a)r+(2+a)s\le(1+a)H+o(H)$. Since $1+1/a>2+a$, its bound $(1+a)/(2+a)$ is smaller than $c(3+c)/2$.

For (3), take $j=\tau_m<J=\tau_{m+1}$, with the exact order $n\ge m+1$ of the second pair. Any violating sequence has $J=O(m)$ and $n\le aJ+O_x(1)$, so $H=J+n=O(m)$. The first match has exact length $m$ by the jump. The first case of (1) gives $4m\le3aJ+o(m)$ and the second gives $(2+1/a)m\le(1+a)J+o(m)$, which is stronger because $a>1/2$. This proves (3). Neither this bound nor the stronger limiting-speed result excludes escape.
