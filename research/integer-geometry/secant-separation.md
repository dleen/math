# Joint separation of two parity matches

**Written result.** Comparing two exact divided differences cancels the unknown real endpoint. The dyadic orders of the same two differences force independence over a field of moving characters. This permits an amplification using the [Langlands real-valuation and translate argument, §§2–3](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/positive-parity-full-limit.md). The conclusion is a restriction on repeats in the original trajectory, with no rank assumption.

The [family version](many-secants.md) replaces the two lengths by the rank of all matched equalities and gives a stronger limsup bound for first repeats. A [separate two-match argument](irregular-secants.md) weakens the constant while dropping the speed hypothesis.

## The two longest matches with different breaking positions

Here is the statement directly on the binary word. Suppose the positive integer orbit escapes and has a limiting base-two growth rate $\mu=\lim_{h\to\infty}\log_2(y_h)/h\ge0$. Use the shortcut parity word starting one step after the seed. At position $d$, let $R_d$ be the largest length of a block ending immediately before $d$ which already occurred at an earlier starting position, with the two following bits **different**. Set $R_d=0$ if there is no such block. Overlaps are allowed.

For every large horizon $H$, choose any two **different** positions $d,e\le H$. Then
$$
             \boxed{\quad R_d+R_e\le \frac{\mu}{1+\mu}\,H+o(H).\quad} \tag{A}
$$
In particular this bounds the sum of the largest two values at distinct positions. As $\mu\le\log_2(3/2)$, the coefficient is at most $1-\log_3 2=0.369070\ldots$. The elementary size bound gives this coefficient separately for each match. The joint bound is the extra restriction. When $\mu=0$ the individual size bound already gives (A). There is no claim about two matches breaking at the same position or a word that has been cut off before the mismatch is known.

**Finite version.** For every $\varepsilon>0$ there exist $\delta>0,H_0$ such that on *any* positive integer trajectory, even with a seed chosen separately at each horizon, the following holds for $H\ge H_0$ and $0\le\mu\le\log_2(3/2)$. Write $Y_h=y_{h+1}$, where $y_0$ is the initial seed. Then
$$
 \max_{0\le h\le H}|\log_2 Y_h-\mu h|\le\delta H
 \quad\Longrightarrow\quad
 R_d+R_e\le\left(\frac{\mu}{1+\mu}+\varepsilon\right)H
                    \quad(0\le d<e\le H). \tag{B}
$$
No escape, aperiodicity, fixed seed or growth limit is required in (B). It is qualitative. The proof gives no numeric threshold $H_0$. Conversely, two long matches violating the right side force a deviation of linear size from the specified real growth profile.

**A lower bound on the seed from the bits alone.** For this version start the word at the actual initial integer $x$, with parity bits $\epsilon_h$ from position zero. Let $r_h=\sum_{t<h}\epsilon_t$. For each $\varepsilon>0$ there are $\delta>0,H_0$ such that for $H\ge H_0$, $0\le\mu\le\log_2(3/2)$,
$$
 \max_{0\le h\le H}|r_h\log_2 3-(1+\mu)h|\le\delta H
 \quad\Longrightarrow\quad
 \boxed{\quad\log_2 x\ \ge\ (1+\mu)(R_d+R_e)-\mu e-\varepsilon H\quad}
                         \qquad (0\le d<e\le H). \tag{C}
$$
For example, for a sequence of words with $\mu=1/2$ and sublinear profile error, two matches of length at least $H/5$ breaking at distinct positions through $H$ force $\log_2 x\ge H/10-o(H)$. Neither of the single-match estimates need force even a positive linear term at those lengths, e.g. when the mismatches are at $3H/4$ and $H$. A family realizing the two word constraints is given in §5. Here $H$ is a position, so the observed word has $H+1$ bits. The seed lower bound alone supplies no upper bound on the sizes of later states of a fixed escape.

## 1. Statement in the original clock

Suppose a positive integer escapes and the shortcut states have positive limiting speed $\mu=\lim_h\log_2(y_h)/h$. Use base-two logarithms throughout this proof except in §6. Set
$$
 Y_h=y_{h+1},\qquad V_h=3^{r_{h+1}}/2^{h+1},\qquad
 \tau_m=\min\{j:\exists i<j,\ Y_i\equiv Y_j\bmod 2^m\}.
$$
Thus $\tau_m$ is the first second occurrence of a length-$m$ parity label, **indexed by its starting position**. Its growth controls the real cost of the [fully extended derivative](label-extension.md#5-the-exact-rate-in-terms-of-the-first-repeated-label). It is finite, nondecreasing and tends to infinity by distinctness. Call $m$ a jump if $j=\tau_m<J=\tau_{m+1}$. At a jump choose any witnessing $i<j$ and $I<J$, and put
$$
 Y_j-Y_i=2^m k,\qquad Y_J-Y_I=2^n l,\qquad n\ge m+1 ,
$$
with $k,l$ odd, possibly negative. The first order is exactly $m$ by the jump. We have $\tau_n=J$. The size comparison alone gives $\tau_m\ge m/\mu-o(m)$.

**Theorem.** Along the jumps,
$$
                 \boxed{\ \liminf\frac{\mu\tau_{m+1}}{m}\ \ge\ 2+\mu.\ } \tag{1}
$$
More precisely, on any sequence of jumps with $J=O(m)$, let $D$ be the prime-to-six part of $|kl|/\gcd(k,l)^2$. Then
$$
             \boxed{\quad \log_2 D\ \ge\ \mu(j+m)-o(m),
                     \qquad \mu J\ \ge\ (1+\mu)m+n-o(m).\quad} \tag{2}
$$
There is no assumption on how close the two occurrences of either word are. The assertion concerns jumps, not a lower bound by the same constant at every intervening depth.

## 2. The real endpoint secant

The edge product gives $\log_2 V_h=\mu h+o(h)$ and $Y_h/V_h\to\eta>0$. Indeed consecutive increments in $y_t 2^t/3^{r_t}$ are zero or $2^t/3^{r_t+1}=2^{-\mu t+o(t)}$. Summing the tail and multiplying by $V_h$ gives
$$
                      Y_h=\eta V_h+O(2^{o(h)}).
$$
No algebraicity of $\eta$ is needed. Uniformly for $u<v$,
$$
          \log_2 |Y_v-Y_u|=\mu v+o(v).
$$
For separated relative times the larger state dominates. If $v-u=o(v)$, use $2^{v-u}Y_v=3^aY_u+C$, where $0\le C\le(v-u)3^{v-u}$. The nonzero integer $3^a-2^{v-u}$ has magnitude at least one. This proves the estimate by passing to a subsequence of $u/v$ if needed.

We prove (A) and the jump estimates at once. For the general comparison take **any** two matches of exact lengths $m,n$ starting on their later occurrences at $j,J$ respectively, with $i<j$ and $I<J$ their earlier starts. Order them by their distinct mismatch times $d=j+m<e=J+n$. No ordering of $j,J$ or $m,n$ is required in this argument. The odd numbers $k,l$ and the prime-to-six integer $D$ are defined by the same two state differences and gcd as above. Each order is exact because the following bits differ. Take $H$ tending to infinity with $e\le H$. The elementary single-match bound is $m\le\mu j+o(H)$, i.e. $(1+\mu)m\le\mu d+o(H)$, by divisibility. It also handles a zero match length. We can assume $d\gg H$ when testing (A), since otherwise one length is $o(H)$ along a subsequence. For (2), take $H=J+n$ with $J=O(m)$, so $H\asymp m$ by the growth bound.

All errors through §4 will be relative to $H$. Uniformly through this horizon we have
$$
 \log_2|k|=\mu j-m+o(H),\qquad \log_2|l|=\mu J-n+o(H).
$$
Define the ratios and normalized secants
$$
 U=V_i/V_j,\quad V=V_I/V_J,\qquad
 x=2^m k/V_j,\quad y=2^n l/V_J .
$$
The real magnitudes of $x,y$ are $2^{o(H)}$ in both directions, and $U,V$ are bounded above by $2^{o(H)}$.

The key is to evaluate the same secant at the **end** of the matching label. There are $a$ odd departures in the common word of length $m$, so
$$
 Y_{j+m}-Y_{i+m}=3^a k,\qquad
 (V_{j+m},V_{i+m})=(3^a/2^m)(V_j,V_i).
$$
Subtract the endpoint estimates there. Since $3^a/2^m=V_{j+m}/V_j=2^{\mu m+o(H)}$, this gives
$$
  x=\eta(1-U)+O(2^{-\mu(j+m)+o(H)}),\qquad
  y=\eta(1-V)+O(2^{-\mu(J+n)+o(H)}).
$$
In particular the same error exponent is available even when $j-i$ is small. The marked area
$$
                R=x(1-V)-y(1-U)
$$
satisfies
$$
             \log_2 |R/x|_\infty\le-\mu(j+m)+o(H),
             \qquad v_2(R/x)=0 . \tag{3}
$$
For the latter assertion $U,V$ are even 2-adic integers, $v_2(x)=m+j+1$ and $v_2(y)=n+J+1>v_2(x)$. In particular the area cannot vanish.

## 3. A field in which the two measurements must agree

Suppose $\log_2D\ge\mu d-o(H)$ fails by some fixed positive multiple of $H$ on a subsequence. Diagonally pass to a further subsequence on which every rational polynomial expression in $U,V,x,y$ is either eventually zero or eventually nonzero. This is possible since the list is countable. Work modulo eventual equality and take fractions of the resulting domain. Let $F=\mathbb Q(U,V)$ in that field.

**Claim.** For each fixed nonzero $f\in F$,
$$
               \log_2 |f|_\infty=-\mu v_2(f)+o(H). \tag{4}
$$
It holds for every monomial in $U,V$ and their inverses by the common speed estimate and the exact dyadic orders. To extend to sums, take the group $\Gamma$ generated by their classes modulo nonzero rational constants. It is finitely generated and torsion-free by positivity. Choose multiplicative representatives $M_\gamma$ from a basis. They are rational $S$-units for $S=\{2,3,\infty\}$ of logarithmic height $O_\gamma(H)$.

Distinct representatives are rationally linearly independent. Otherwise take a relation of minimal support. Nonempty proper subsums are eventually nonzero by the diagonal choice. Dividing by one term gives a nondegenerate unit equation. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) gives finitely many possible ratio tuples. On an infinite subsequence two classes would have a constant ratio and hence would agree by diagonalization.

For a fixed nonzero rational sum of distinct representatives, at either $v=2$ or $v=\infty$, its log magnitude is the maximum log magnitude of its terms up to $o(H)$. Indeed a fixed linear loss along an infinite subsequence allows replacement of a maximal coordinate form by the sum at $v$, leaving all other coordinate forms at $S$ unchanged. The product of forms gains a factor $2^{-\epsilon H}$ by the unit product formula. The height is at most $2^{O(H)}$. The [Schlickewei Subspace Theorem, Bilu Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4) gives a fixed rational dependence infinitely often, impossible. For clarity, denominators supported on 2 and 3 can be cleared by an $S$-unit without changing the product over $S$, and passing to a primitive integer vector only decreases it. A one-term sum needs no theorem.

Since $\mu>0$, the maxima at the two places correspond to the same minimum of the dyadic orders up to sublinear error. This proves (4) for sums and then for quotients. In particular **$x,y$ are linearly independent over $F$**. Otherwise $R/x=(1-V)-(y/x)(1-U)$ is a nonzero member of $F$, contradicting (3). This use of both places is essential to the next step.

## 4. Translating one small area

Let $g=\gcd(|k|,|l|)$, $x'=x/g$, $y'=y/g$. The prime-to-six parts of $k/g,l/g$ multiply to $D$. Choose a finite box $E$ in the free abelian group $\Gamma$ and set
$$
       E^+=E\cup(E+[U])\cup(E+[V]).
$$
The ratio $|E^+|/|E|$ can be made arbitrarily close to 1. Fix such a box **before** letting $H$ grow. Form the rational $S$-integer vector with coordinates
$$
             x'M_\gamma,\ y'M_\gamma\qquad (\gamma\in E^+).
$$
These coordinates are independent as sequence germs by §3. Before any replacements their product of absolute values over $S$ equals $D^{|E^+|}$. At infinity replace the coordinates $x'M_\gamma$ for $\gamma\in E$ by
$$
                    M_\gamma\big(x'(1-V)-y'(1-U)\big).
$$
These are fixed rational linear forms on the larger box. If $[V]\ne0$ order the box along a linear functional positive on $[V]$. The pivot block is triangular with diagonal 1. When $[V]=0$ its diagonal is the fixed rational $1-V\ne0$ by the dyadic order. Thus the forms stay independent. Each replacement gains $|R/x|_\infty$.

If the proposed $\log_2 D$ bound fails by $\epsilon H$, choose the box with boundary fraction small compared with $\epsilon$, using $\mu(j+m)=O(H)$. The product of the new forms is then at most $2^{-\epsilon' H}$ for some $\epsilon'>0$ while the height is $2^{O_E(H)}$. A second application of the same Subspace Theorem contradicts independence. This proves $\log_2D\ge\mu d-o(H)$.

Now $\log_2 D\le\mu(j+J)-m-n+o(H)$ by the two difference estimates. Cancelling $\mu j$ proves
$$
              \mu J\ge (1+\mu)m+n-o(H),
       \qquad \mu e\ge(1+\mu)(m+n)-o(H).
$$
Taking the longest matches at the two positions proves (A). Taking $H=J+n\asymp m$ on the stated jump subsequences proves (2). Any violating subsequence for (1) would have bounded $J/m$, so $n\ge m+1$ gives (1).

## 5. Finite windows and consequences

To verify (B), suppose it fails for some fixed $\varepsilon$. Take counterexamples with $H\to\infty$ and $\delta\to0$. By compactness pass to a fixed limiting slope $\mu$, so $\log_2 Y_h=\mu h+o(H)$ uniformly for $h\le H$. The single-match bound excludes $\mu=0$. We may use the same $V_h$ as above. The initial $y_0$ is at most $2Y_0$ and has log size $o(H)$. In the edge product the total logarithmic correction through $H+1$ is $o(H)$: the first $\theta H$ terms are bounded per step and the remaining ones are exponentially small for every fixed $\theta>0$. Then let $\theta$ decrease to zero. Hence $\log_2 V_h=\mu h+o(H)$ uniformly.

Use the **finite** endpoint $\eta_H=Y_H/V_H$. For $h\le H$ one has
$$
         0\le \eta_H V_h-Y_h
             =\sum_{t=h}^{H-1}\frac{\epsilon_t V_h}{2V_{t+1}}
             \le H\,2^{o(H)},\qquad \epsilon_t=Y_t\bmod2 .
$$
For a pair ending in a mismatch the two starting states are unequal. The uniform estimate on their difference in §2 holds with error $o(H)$: pass to limits of $u/H,v/H$, using the integer lower bound 1 if $v/H\to0$, dominance for separated limiting times and the affine calculation for equal positive limiting times. These are all the profile estimates used in the proof. The same $\eta_H$ cancels from the two secants before any character field is formed. All coordinates still have height at most $2^{O(H)}$. Sections 3–4 now contradict the fixed violation, proving (B).

### Proof of (C)

If the assertion fails, take violating finite windows with profile errors $o(H)$ and limiting $\mu$ after passing to a subsequence. We may replace the varying slopes by this fixed slope at a cost $o(H)$. Write $\log_2 x=\sigma H+o(H)$ with $\sigma\ge0$ on a further subsequence, since a violation already bounds the normalized log size. Reset the time origin here so $Y_0=x$ and $V_h=3^{r_h}/2^h$. Then
$$
 \log_2 V_h=\mu h+o(H),\quad \eta_H=Y_H/V_H=2^{\sigma H+o(H)},\quad
 Y_h=\eta_H V_h+O(2^{o(H)}).
$$
The latter two estimates follow by summing the same finite edge increments from $Y_0/V_0=x$. Use two matches with $d=j+m<e=J+n$. The individual upper bounds on the states give
$$
      \log_2 D\le 2\sigma H+\mu(j+J)-m-n+o(H).
$$
A zero length is already handled by the other match alone. Also $\sigma H+\mu d$ must be bounded below by a positive multiple of $H$ on a violating subsequence. Otherwise $m=o(H)$ and the individual bound on $n$ suffices.

With $U,V,x',y'$ denoting the two ratios and the two **unscaled** secants $2^mk/V_j,2^nl/V_J$ in this paragraph, transport gives
$$
 x'=\eta_H(1-U)+O(2^{-\mu d+o(H)}),\qquad
 y'=\eta_H(1-V)+O(2^{-\mu e+o(H)}).
$$
In particular $|x'|=2^{\sigma H+o(H)}$, since $1-U$ is nonzero with real magnitude $2^{o(H)}$ in both directions by the minimum rule in §3. That rule applies independently of the size of the secants. At $\mu=0$ it still gives $\log_2|f|_\infty=o(H)$ for every nonzero $f$ in the ratio field: every monomial has this property and an exponential loss in a sum is excluded by the same Subspace Theorem. The conclusion does not require a strictly positive slope in this case.

The new area divided by $x'$ is now a dyadic unit of real magnitude at most $2^{-\sigma H-\mu d+o(H)}$. The dyadic orders of $x',y'$ are $d,e$ respectively with the reset origin. The same independence and box argument applied to $x'/g,y'/g$ forces $\log_2 D\ge\sigma H+\mu d-o(H)$. Combining the bounds gives (C), since $d=j+m$ and $e=J+n$. For two positive match lengths one can retain the nonnegative correction $\log_2(|kl|/D)$ on the right of (C), by using the exact identity $\log_2 D=\log_2|kl|-\log_2(|kl|/D)$. For this refinement take seed log size $O(H)$ and profile error $o(H)$ along the sequence. When $\sigma H+\mu d=o(H)$, the bound $\log_2 D\ge\sigma H+\mu d-o(H)$ holds simply because $D\ge1$.

### A pair of prescribed words

Take $H$ a multiple of 20. Form a concatenation $A B C A D B F$ with $|A|=|B|=H/5$, $|C|=3H/20$, $|D|=H/20$ and $|F|=1$. Choose each long block with prefix one-count within two of $\theta l$ at length $l$, $\theta=3/(2\log_2 3)$. The consecutive differences of $\lfloor\theta l\rfloor$ suffice, changing the initial bit of $D$ to differ from the initial bit of $B$ if necessary. Take the final bit different from the first bit of $C$. This gives the two required mismatches, at $3H/4$ and $H$, and profile error $O(1)$. Additional accidental repetitions are harmless. Every finite binary word specifies one residue class of positive starts modulo $2^{H+1}$, by induction since a common step removes one power of two from a difference. Thus these are realizable finite words. The example illustrates the numerical bound, without claiming an optimal seed size or exclusion by no other method.

### Jump consequences

If the first repeated label occupies a plateau from depth $m+1$ through $n$, its starting index $J$ satisfies $\mu J\ge n+(1+\mu)m-o(m)$ whenever $J=O(m)$. For example a sequence of repeats with $\mu\tau_n/n\to1$ can only occur on plateaux whose preceding jump depth is $o(n)$. To see this take the preceding jump for each such $n$. Any positive lower bound on $m/n$ gives $J=O(m)$ and contradicts (2) even if the plateau continues beyond $n$.

Also if the ordered endpoints have differences $k,l$ whose prime-to-six parts coincide up to a quotient of subexponential height, (2) forbids those consecutive jumps at comparable scales. This applies regardless of the algebraicity of the common real endpoint.

## 6. Consequence for the actual derivative price

Use natural logarithms again, with fixed $0<t<2$ and $c=\log(2/t)$. From [the secant cost](label-extension.md#5-the-exact-rate-in-terms-of-the-first-repeated-label), $\log P_m^{\rm all}=(c+o(1))\tau_m$. Hence at every large jump of a hypothetical positive-speed escape the full detector has
$$
        \liminf_{\text{jumps }m}\frac{\log P_{m+1}^{\rm all}}{m}
                                    \ \ge\ c\,\frac{2+\mu}{\mu}.
$$
The same applies to the logarithmic-degree tests of [the label interpolation theorem](label-extension.md#3-recovering-the-full-price-with-few-factors) by choosing any fixed exponential ceiling above this lower bound.

The [filtered rank estimate](filtered-mark.md#4-what-this-forces-on-high-rank-squares-and-the-gaps-between-them) gives $\limsup b/a\le1/\mu$ for consecutive nonsingular sizes $a,b$. Use the upper side of [the isolated square estimates](joint-area.md#6-what-the-hypotheses-buy) with the first nonsingular size at least $m/(1-\delta)$. By monotonicity, and then letting $\delta\downarrow0$, this yields $\limsup_m m^{-1}\log P_m(t)\le c/\mu$. Thus for $k_m=\min(m,\lceil\log_2(m\log(m+2))\rceil)$ the alternating areas on the same observations satisfy
$$
      \boxed{\quad\liminf_{\text{jumps }m}\frac1m
        \log\frac{A_{m+1}^{[k_{m+1}]}}{A_{m+1}(t)}
                       \ge c\,\frac{1+\mu}{\mu}.\quad}
$$
The factor of two in the two area comparisons disappears after division by $m$.

These are necessary conditions with a positive limiting speed. They leave open larger separation, subexponential escapes, irregular speeds and nonunit cycles. The arithmetic inputs here are precisely the two named theorems above. This is a written deduction, without a priority claim.

## Scope and checks

The individual size argument and periodic-shadow comparisons have precedents. For example [Clustered periodic defects and transcendence of Collatz itineraries](https://rstation.ai/problems/collatz/papers/169) compares two approximants for a specified periodic skeleton. The test here is the sum of lengths charged at two distinct mismatch positions, with the profile hypothesis in (B). No priority is claimed. [MarkedSecants.lean](../../lean/Langlands/MarkedSecants.lean) checks finite transport algebra, cancellation, the unit reduction, triangular pivot independence and the last numerical implication. The uniform asymptotics and Diophantine approximation arguments are written proofs. [The checker](check_frontier.py) uses actual finite parity matches to test the determinant and the two-adic orders, not the ineffective large-horizon threshold.
