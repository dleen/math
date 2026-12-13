# Recovering the incoming Collatz gap from low ternary digits

**Research notes, 12 December 2026.** This folder contains two independent arguments on the positive Collatz problem. The [second note](translated-histories.md) studies Hasse derivatives of translated histories and distinguishes reaching 1, nonunit cycles and escape. Neither argument proves convergence for every seed.

The [Lean theorem](../../lean/Langlands/SyracuseReversePrediction.lean) here concerns a **single finite path**, with no independence assumption. The conclusions for infinite or stationary paths below are written deductions. No literature priority is claimed.

## Finite theorem

Write $x_i$ for successive odd values and $g_i$ for the number of halvings on the edge out of $x_i$,

$$
2^{g_i}x_{i+1}=3x_i+1,\qquad g_i\ge1,\quad 0\le i<N.
$$

For a fixed word the real derivative of the forward map is the product of $3/2^{g_i}$. Fix integers $W\ge0$ and $h\ge1$. Suppose that **on every contiguous subpath** its inverse derivative is at most $2^W$,

$$
\max_{0\le a\le b\le N}2^{\sum_{a\le i<b}g_i}/3^{b-a}\le 2^W. \tag{1}
$$

Then a single rule $P_{W,h}(x_{i+1}\bmod3^h)$ predicts $g_i$. It sees neither $i$, the past, the height, nor the actual derivative. Put

$$
a_j=\lfloor\log_2 3^j\rfloor,\quad A=2^{3W},\quad
B=\lfloor\log_2((a_h+3W+1)(hA+1))\rfloor .
$$

For the number $M$ of mistakes on $h\le i<N$,

$$
\boxed{\quad M h(W+1)\le 2N(2W+1)B.\quad} \tag{2}
$$

For example $W=1$, $h=1000$ gives $B=23$ and $M/N\le0.069$. The first 1,000 edges are excluded. For $W=o(h)$ and $h=o(N)$ the fraction wrong, even including startup, tends to zero. If the right side gives a fraction greater than one the estimate provides no information at those parameters.

The formal hypothesis uses a rational $d_i\in[1,2^W]$ satisfying $d_i2^{g_i}\le3d_{i+1}$. From (1) take the maximum inverse derivative over subpaths ending at $i$, including the empty path, and extend $d$ by one after $N$. Equivalently $d_0=1$ and $d_{i+1}=\max(1,d_i2^{g_i}/3)$. Conversely multiply the inequalities. The formal path only needs natural states, positive gaps and the displayed edge equations, which include the odd Collatz path as a special case.

## How it works

A history $w$ is in reverse order, newest gap first. Let $K$ be its gap sum, and define $C(\varnothing)=0$, $C(e::w)=2^{K(w)}+3C(w)$. A history of length $j$ ending at $z$ obeys

$$
2^{K(w)}z=3^j x_{\rm old}+C(w).
$$

At a clock cutoff $k$ keep every positive word of length $j$ satisfying

$$
K(w)\le k,\qquad C(w)\le j A3^j,\qquad C(w)\equiv 2^{K(w)}z\pmod{3^j}.
$$

Call this list $\mathcal H(z,j,k)$. It can include candidates that fail other path restrictions. Only inclusion of the true histories and the following three facts matter.

1. **Cardinality.** The pair $(K,\lfloor C/3^j\rfloor)$ identifies the word. The residue fixes the remainder. To decode $C$ at fixed $K$ strip off the oldest gap by taking the two-adic valuation of $C-3^{j-1}$ for $j>1$. The last gap is then fixed by the total. Thus the list has at most $(k+1)(jA+1)$ elements. The implementation reuses the [Paper 11 word lemma](../../lean/Langlands/SyracuseMeasureBook/Words.lean).
2. **Extension.** On an actual edge $x\to z$ with gap $g$, prepend $g$ to every candidate at $x$. If $2^k\le A3^j$ and $l\ge k+g$, all such words belong to $\mathcal H(z,j+1,l)$. This follows by substituting $2^g z=3x+1$ and bounding the one new summand $2^{K(w)}$.
3. **A wrong vote doubles the list.** Vote for a strict majority of heads and use 1 when there is none. If the vote is wrong, the true head has at most half the new list. It already contains the whole previous list by extension. On a nonempty previous list the integer part of the binary logarithm of its size therefore increases by at least one. A correct vote costs nothing and the size cannot decrease.

The issue is keeping the cutoff $k$ from revealing the actual path. For the proof alone set $b_{i,j}=\lfloor\log_2(3^j d_i)\rfloor$. Then

$$
a_j\le b_{i,j}\le a_j+W,\qquad b_{i,j}+g_i\le b_{i+1,j+1}.
$$

Follow the cutoffs $b_{i,j}+c$ for each $c=0,\ldots,2W$. Every cutoff respects the extension cap. At any vertex their interval contains the **same** public interval $[a_j+W,a_j+2W]$. The rule uses exactly those $W+1$ public votes at each $j=1,\ldots,h$. It takes a strict majority of these $h(W+1)$ votes, again falling back to 1.

Start one diagonal at each of the $N$ times $s=0,\ldots,N-1$ at depth zero and follow it to time $\min(s+h,N)$. For each $c$ the initial list contains just the empty word and the last list has log size at most $B$. At most $B$ votes fail on this diagonal. Summing over the offsets and starts pays for every public vote after startup. Each wrong final prediction uses at least $h(W+1)/2$ wrong votes, proving (2). The Lean proof sums the same inequalities with a moving potential.

**Probability version (written refinement).** In each nonempty public list use the distribution of the head of a uniformly chosen word, then average those distributions across the panel. Use the point mass at 1 on empty lists. At a true extension write $p$ for the mass on the correct gap. Extension gives $-\log_2 p\le\log_2|\mathcal H_{\rm new}|-\log_2|\mathcal H_{\rm old}|$. The same diagonal sum with real logarithms and Jensen's inequality bounds total log loss after startup by

$$
\frac{N(2W+1)}{h(W+1)}
\log_2((a_h+3W+1)(hA+1)).
$$

An incorrect most-probable gap costs at least one bit. This variant improves the constant and bounds the empirical conditional entropy in bits of the incoming gap given the residue on the scored edges, after dividing by the number of those edges when positive. The Lean theorem uses the integer votes in (2).

## Consequences for one escaping orbit

**Arbitrarily late predictable intervals.** If any positive orbit escapes, for every $\varepsilon>0$ and all sufficiently large $h$ there are arbitrarily late intervals of length $N=\lceil Ch\rceil$ on which the rule with $W=\lceil\delta h\rceil$ is wrong on at most $\varepsilon N$ edges including startup. Here $C$ can be chosen large and $\delta$ small solely in terms of $\varepsilon$. The onset can depend on the orbit. In particular one can have the number of observed ternary digits negligible compared with both interval length and starting bit length.

To see this, set $\lambda=\log_2 3$. For fixed $m$ put $F(m)=\liminf_{s\to\infty}\sum_{s\le i<s+m}g_i$. This is finite and $\le m\lambda$. Indeed on any tail the upper limiting average gap is at most $\lambda$, by taking logarithms of the edge equations, using $x_i\to\infty$ and the vanishing average of $\log_2(1+1/(3x_i))$. A larger eventual lower bound on every $m$-block would contradict this by concatenation. The integers $F(m)$ are superadditive, so $F(m)/m\to a=\sup_m F(m)/m\le\lambda$.

Take $F(0)=0$. For fixed $N$ choose arbitrarily late $N$-blocks attaining $F(N)$ after all lengths up to $N$ have stabilized to their respective lower bounds. A subinterval of length $l$ with complementary left and right lengths $u,v$ has gap sum at most

$$
F(N)-F(u)-F(v)\le al+2\max_{r\le N}(ar-F(r))\le\lambda l+o(N)
$$

since $ar-F(r)=o(r)$. This is (1) with $W=o(N)$, hence with $\lceil\delta h\rceil$ for fixed $C,\delta$ and large $h$. By (2) the limiting upper error fraction on these intervals is at most $1/C+12\delta$. Taking a sequence $\varepsilon\downarrow0$ and choosing the intervals arbitrarily late gives the last assertion.

**The obstruction.** These intervals may be rare. An upper bound on the average of all the gaps does not control every subinterval. Moreover this inference only predicts the entering gap. It gives no matching bias on the next outgoing gap, which would be needed to force a drop.

**Whole prefixes at a moving precision.** Let $R_N$ be the binary logarithm of the maximum in (1). When $R_N=o(N)$ choose $W=\lceil R_N\rceil$ and $h=\lceil\sqrt{N(W+\log_2(2N))}\rceil$. Then the number of mistakes including startup is $O(\sqrt{N(R_N+\log(2N))})$. In particular the hypothesis holds for any escape with a limiting value of $\log_2(x_i)/i$. Indeed, the prefix excess of the gap sum over $i\lambda$ equals $\log_2(x_0/x_i)+o(i)$ by the height identity. Its linear trend has nonpositive slope, so the largest upward increment through $N$ is $o(N)$.

**Why fixed precision is different.** For a control on formal gap words, stage $r$ lists all $6^r$ words of length $r$ on $\{1,\ldots,6\}$ in any order. Prepend $8m$ copies of 1, where $m=r6^r$ is the length of the list. Concatenate the stages. The cumulative forward log slope tends to infinity even at intermediate positions, since $8(\lambda-1)>6-\lambda$.

For any fixed $h\ge2$, each position from $h$ through $r$ inside the listed words sees exactly uniform length-$h$ suffixes across the list. With independent uniform gaps in this alphabet, the endpoint modulo $3^h$ is uniform on the units. At depth one this follows by parity. At depth $h\ge2$ exactly two choices of the last gap make $(2^g z-1)/3$ a unit modulo $3^{h-1}$, since $2^g z$ must be 4 or 7 modulo 9. Induction gives equal mass to both choices. Every fixed residue-only predictor therefore misses at least $1/18-o(1)$ of all edges at stage ends. This is a formal-word example. Each finite prefix has integer realizers, but no single positive integer realizing the infinite sequence is supplied.

## Consequences for dependent stationary laws

The same proof works on $\mathbb Z_3$ for a two-sided stationary ergodic gap process with finite mean $m\le\lambda$. Write $Z_i$ for the limit of the affine compositions from its infinite past. The limit exists because each branch contracts by $1/3$ in the ternary metric. Only the congruences enter the proof. Equivalently, for a finite block one may start with a positive odd integer with those prescribed gaps and prescribed finite ternary residue, by the Chinese remainder theorem. This matches all subsequent ternary residues at the same precision.

By the ergodic theorem the maximum excess of a subinterval sum over $\lambda$ times its length in the first $N$ positions is $o(N)$ almost surely. Subtract the two prefix errors from the mean, whose maximal absolute size through $N$ is $o(N)$. For fixed $C>1,\delta>0$ apply (2) with $N=\lceil Ch\rceil$ and $W=\lceil\delta h\rceil$, paying one on a failing block. Stationarity and bounded convergence give

$$
\limsup_{h\to\infty}\Pr[P_{\lceil\delta h\rceil,h}(Z_0)\ne g_{-1}]
\le 1/C+12\delta.
$$

Here the left side is independent of $C$. It follows that the complete past is measurable from $Z_0$ almost surely. Choose a sequence of parameters with summable errors, use the eventual correct prediction, and iterate $Z_{-1}=(2^{g_{-1}}Z_0-1)/3$. Stationarity gives simultaneous correctness of this limiting rule at every negative time outside one null set.

Any two distinct such ergodic gap laws project to mutually singular measures on $\mathbb Z_3$. Use the same sequence of parameters for both, by choosing each depth sufficiently large for the two error estimates. Distinct laws disagree on some finite word probability. The limiting backward frequency of that word distinguishes the two recovered pasts. This goes beyond independence of the individual gap draws. It gives no assertion for arbitrary nonstationary mixtures with only a global mean bound.

## Check and control

From the repository root run

~~~sh
(cd lean && lake build Langlands.SyracuseReversePrediction)
python3 -B research/ternary-reverse-prediction/check.py
~~~

The Lean 4.36.0 target built locally. A separate `#print axioms` audit of `reverse_prediction`, `mistake_bound` and `endpoint_only` in that namespace returned just propext, Classical.choice and Quot.sound. The Python 3.10+ companion is independent executable code. It compared 5,460 entire branch histograms with direct word enumeration at $1\le j\le6$, $W=0,1$, offsets $0,\ldots,3W$, all residues. Its polynomial-in-$h$ enumeration for fixed $W$ can be expensive at growing $W$.

The signed odd cycle $-5\to-7\to-5$ has gaps $(1,2)$. For any $r\ge1$ the positive start $2\cdot8^r-5$ has $r$ repetitions of the same two gaps. At pair $j$ it equals $2\cdot8^{r-j}9^j-5$ and ends at $2\cdot9^r-5$. Its inverse derivative over any piece is at most $4/3$, hence $W=1$ suffices. Its endpoints after $i$ steps agree with the negative orbit modulo $3^i$. The script checks $r=120$, both signed incoming votes at depth 10, and the last positive vote at depths 8 and 16. A fixed positive seed cannot repeat this word forever, since $8^r$ would have to divide its value plus five for every $r$.

### Related work

The [October tilted decoding proof](https://github.com/dleen/collatz-conjecture/blob/6563cac68cacf8b58b12242171c3b41ec687d047/artifacts/renewal-continuation-1002/next/tilted-decoding-primary.md) uses clock and numerator quotient for independent random gaps. [Paper 11](../../preprints/11-syracuse-measure-exceptional-moments/paper.tex) controls multiplicity on restricted words. The [positive escape diagonal](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/positive-escape-diagonal.md) retains the actual real multiplier. The public interval of cutoffs in this note is what allows a vote on one deterministic path without disclosing that multiplier.
