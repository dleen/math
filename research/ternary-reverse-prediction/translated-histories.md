# Translating a Collatz history at constant points

**Written argument, 12 December 2026.** This gives a test for the fate of one positive seed. It does not establish which outcome must hold for every seed. No priority or Lean verification is claimed for this note.

## Three outcomes, detected over one variable

Take shortcut Collatz on the positive integers. At its successive odd visits write $x_i$ for the value, $t_i$ for the shortcut time, $g_i=t_{i+1}-t_i$, and $E_i=2^{t_i}x_i$. Thus

$$
2^{g_i}x_{i+1}=3x_i+1,\qquad E_{i+1}=3E_i+2^{t_i}.
$$

Let $k=\overline{\mathbb F}_2$, $K=k(z)$. For a constant $b\in k$ form the series

$$
H_b(z)=\sum_{i\ge0}\big((z+b)^{E_i}+b^{E_i}\big)\in k[[z]].
$$

The subtraction of the constant takes place **inside each summand**. The summand is divisible by $z^{2^{t_i}}$ by Frobenius, so every coefficient stabilizes. Ordinary substitution at a nonzero constant into an infinite formal series would be unjustified. The series $H_0$ is exactly the history of [Paper 16](../../preprints/16-frobenius-history-fields-collatz/paper.tex).

**Theorem.** For $L=K(H_b:b\in k)$ the following cases are exhaustive.

| Fate of the seed | Extension $L/K$ |
| --- | --- |
| Reaches 1 | All the series differ by polynomials. The degree is 4. |
| Enters a nonunit cycle | Algebraic of infinite degree. Even the degree from just the centers in $\mathbb F_{2^m}$ tends to infinity with $m$. |
| Escapes | The individual $H_b$ are algebraically independent as a family over $K$. |

One pair also suffices. For **any** distinct $b,c$, the difference $H_b+H_c$ is a polynomial, algebraic irrational, or transcendental, respectively. In particular the pair $0,1$ requires no field of constants beyond $\mathbb F_2$ for the test.

The Langlands workbench studies $W(x),W(y),W(x+y)$ with two free variables, and separately the rank of the Hasse derivatives. Algebraic independence in two variables need not survive taking a constant for one of them. Here the centers can be any fixed distinct constants, all with the **same** variable $z$.

## Which derivatives remember the positive sign?

Write $D^{[r]}F=[u^r]F(z+u)$. Every positive-order Hasse derivative of $H_b$ is a polynomial. Only the finitely many terms with $2^{t_i}\le r$ can contribute. The same holds for finite $k$-linear sums of Frobenius powers of such histories.

A rational function with this property is a polynomial. At any finite pole of order $a$, the leading term of its derivative of order $r$ has coefficient proportional to $\binom{-a}{r}$. For $r=2^l\ge a$ this is nonzero in characteristic two, since $(1+u)^{-a}=(1+u)^{2^l-a}/(1+u^{2^l})$. The pole cannot disappear.

If the seed avoids 1, infinitely many $x_i$ are $3\bmod4$. Otherwise eventually every odd step has gap at least two, hence strictly decreases the odd value. None of these $x_i$ is 3, since $3\to5\to1$ on the odd clock. At such a visit put $q=2^{t_i}$. The current contribution to $D^{[q]}(H_b+H_c)$ is

$$
(z+b)^{q(x_i-1)}+(z+c)^{q(x_i-1)}.
$$

Since $x_i-1$ has exactly one factor of two, its degree is $q(x_i-3)$ with leading coefficient $(b+c)^{2q}\ne0$. All later terms vanish. Earlier exponents are below $E_i/3$, strictly smaller than this degree since $x_i\ge7$. The difference therefore has nonzero derivatives of arbitrarily high orders. It cannot be rational.

On hitting 1 at shortcut time $t$, the tail of every $H_b$ equals $\sum_{j\ge0}z^{2^t4^j}$. This proves polynomial difference in this direction. For $U=\sum_{j\ge0}z^{4^j}$ one has $U^4+U=z$. At a place over infinity, normalized by $v(z)=-1$, this forces $v(U)=-1/4$, hence degree four. The separable extension $K(U)/K$ has the same field after replacing $U$ by its $2^t$-th power, since the intervening extension is purely inseparable.

## Why a nonunit cycle gives unbounded algebraic degree

Let $p$ be its shortcut period and $Q=2^p$. Remove the finite head polynomial from $H_b$ and call the remaining series $Y_b$. Let $I$ be the odd visits in the first lap, retaining their original times. Then

$$
Y_b^Q+Y_b=F_b(z)=\sum_{i\in I}\big((z+b)^{x_i}+b^{x_i}\big)^{2^{t_i}}.
$$

Here taking the $Q$-th power advances one lap, including the coefficients involving $b$. Every $H_b$ is algebraic. Moreover $V_b=\sum_{\ell=0}^{p-1}Y_b^{2^\ell}$ satisfies $V_b^2+V_b=F_b$.

Reduce $F_b$ modulo $\wp K=\{v^2+v:v\in K\}$. A polynomial class has a unique representative with only positive odd exponents. Remove constants over $k$, and repeatedly replace $a z^{2d}$ by $a^{1/2}z^d$. Uniqueness follows because a rational $v$ giving a polynomial $\wp v$ has no finite poles, and a nonconstant polynomial $\wp v$ has even degree.

In this reduction the outer $2^{t_i}$ powers disappear. The coefficient of $z$ becomes

$$
C(b)=\sum_{i\in I}\sum_{2^r\le x_i}
  \binom{x_i}{2^r} b^{(x_i-2^r)/2^r}.
$$

All fractional powers use the unique Frobenius roots. The largest odd state $M>1$ occurs once in a least lap. Its $r=0$ term $b^{M-1}$ is the unique highest power. For $R=\lfloor\log_2 M\rfloor$, $C(b)^{2^R}$ is thus a nonconstant polynomial of degree $D=2^R(M-1)$. Among $2^m$ centers it takes at least $2^m/D$ distinct values. These give at least that many distinct Artin–Schreier classes. If the span has dimension $d$ over $\mathbb F_2$, adjoining the corresponding roots has degree $2^d\ge 2^m/D$.

For the last assertion choose a basis of classes. The splitting group acts on their roots by an additive subgroup of $\mathbb F_2^d$. A proper subgroup would be annihilated by a nonzero linear form. That combination of roots would be rational, contradicting independence of the classes. The lower bound concerns the degree of a field containing all these roots, not the degree of a single $H_b$.

## Escape gives independence at every finite set of centers

### Reduction to additive relations

We include the argument because it matters here that the coefficients are **constants**. Suppose a finite family of these histories is dependent. Choose a relation $P(z,\mathbf Y)$ over $K$ with smallest leading monomial in graded lexicographic order, normalized to leading coefficient one. Write $\Delta_b=H_b(z+u)+H_b(z)\in uK[[u]]$. In $P(z+u,\mathbf Y+\boldsymbol\Delta)$ each positive $u$-coefficient is a relation with smaller leading monomial, so is zero.

Take any positive multivariate Hasse derivative in $\mathbf Y$ of that identity and set $\mathbf Y=\mathbf H$. Its value is invariant under $z\mapsto z+u$, hence in $k$ by examining the formal series. More explicitly, a Laurent series fixed by all translations has zero coefficients at exponents with any nonzero binary bit, by the derivatives of orders $2^j$, including at negative exponents. Minimality now implies that derivative is a constant polynomial. A mixed monomial, or a pure power with two or more binary bits, would leave a nonconstant monomial after differentiating in one bit. Terms with different multi-indices cannot cancel under that fixed derivative. Consequently

$$
\sum_{b,s} c_{b,s} H_b^{2^s}=P_0(z),\qquad c_{b,s}\in k,
$$

with some coefficient nonzero and finitely many terms. The rational right side is a polynomial by the pole argument.

### Isolating one translated power

Let $S$ be the greatest shift appearing, and $s_0$ the least. The exponents $2^s E_i$, $0\le s\le S$, are distinct since the odd states of an escape never repeat. For some $\eta>0$ any two sufficiently large distinct such exponents differ by at least $\eta$ times their maximum. Indeed, for large index gaps the factor $3$ per step beats $2^S$ outright. At each fixed positive lag $d$ the ratio $E_{i+d}/E_i\to3^d$ because $x_i\to\infty$. None of the finitely many resulting ratios $3^d2^{s-s'}$ is 1. Equal indices with different shifts cause no problem. Decrease $\eta$ if necessary to cover pairs with one bounded exponent and a large maximum.

Choose a finite field $\mathbb F_q$ containing the centers. We will use arbitrarily late strings of $S+2$ consecutive odd states each having at least $q-1$ set bits below its first $D_0$ leading binary digits and above its units bit, where $2^{1-D_0}<\eta$.

To obtain these strings, use the leading digits of the odd states. On escape, $\log_2 x_i\bmod1$ advances by $\log_2 3+o(1)$, so its empirical measures tend to Haar measure. Indeed every limit is invariant under this irrational rotation, and its nonconstant Fourier coefficients vanish. For a fixed large $B>D_0$, the proportion of length-$B$ leading patterns with fewer than $q-1$ ones after the first $D_0$ places is bounded by

$$
2^{D_0-B}\sum_{r=0}^{q-2}\binom{B-D_0}{r}.
$$

The limiting mantissa in $[1,2)$ has bounded density $1/(u\log 2)$, so the bad upper density tends to zero as $B$ grows. For each fixed $B$ the units bit is eventually below the leading block. A union bound over the fixed string length suffices.

Choose $i$ at the end of such a string and put $k_0=t_i+s_0$. When comparing coefficients outside the multiples of $2^{k_0+1}$, discard every summand whose original exponent has valuation greater than $k_0$. Let $M=2^s E_j$ be the maximum remaining exponent for a shift with nonzero coefficient vector. It is at least $2^{s_0}E_i$. Necessarily $j\le i$, and $j\ge i-S$ since $E_i>3^{i-j}E_j$ for $j<i$. Thus $x_j$ has the required bits.

Choose $q-1$ of those bits, shifted into $M$ by $t_j+s$. Every subset sum $r$ of these powers of two satisfies $0\le r<\eta M$, and $M-r$ has the same binary valuation as $M$, because the bottom set bit was excluded. The coefficient of $z^{M-r}$ in $(z+b)^M$ is $b^r$, by factoring the binary powers in characteristic two. All smaller retained exponents lie below $M-r$, and the discarded ones cannot contribute. For sufficiently late $i$ the polynomial on the right also cannot contribute. We get

$$
\sum_b c_{b,s} b^r=0
$$

for every such subset, taking $b^0=1$ even at zero.

The **nonempty** subset sums cover every residue modulo $q-1$. Each selected power of two generates this cyclic group. Successive additions enlarge the set of subset sums by at least one until it is full, since a nonempty proper subset cannot be invariant under a generator. The first $q-2$ bits suffice including the empty sum, and requiring the last bit makes every representation nonempty. This also works at $q=2$.

On the nonzero centers the equations therefore contain a full Vandermonde system. All their coefficients vanish. The empty subset kills the coefficient at zero, if present. This contradicts the choice of $s$ and proves the theorem.

## A finite rank test at one derivative order

Fix $q$ a power of two with $q\ge2$. At the $i$-th odd visit set $r_i=2^{t_i}$ and take the $k$-linear rank of the $q$ polynomials

$$
D^{[r_i]}H_b(z), \qquad b\in\mathbb F_q .
$$

On escape this rank is exactly $q$ at a set of odd indices of density one. To see this, the top translated power now has exponent $M=r_i(x_i-1)$, all earlier terms have degree below $E_i/3$ and all later ones vanish. Take $q-1$ non-unit set bits of $x_i$ beneath the top three digits, which exist at density one by the mantissa argument. They are also bits of $x_i-1$. After shifting by $t_i$, their total is less than $E_i/4$. The coefficients at degrees $M-r$ for their subset sums $r$ are clear of all earlier terms for large $x_i$. The same Vandermonde argument proves full rank.

In contrast, if the entire odd orbit stays below $2^B$, at most $B+1$ summands can survive at any such order. Indeed $t_i-t_j>B$ puts $E_j<r_i$ for $j<i$. The binary digit count of every surviving $E_j-r_i$ is at most $B$, since this is $2^{t_j}(x_j-2^{t_i-t_j})$ when nonnegative. Its translated power involves at most $2^B$ monomials. Thus every rank is at most $(B+1)2^B$ independently of $q$. The same bound applies to an eventual cycle after ignoring sufficiently early derivative orders. On the unit tail the rank is eventually one. On a nonunit cycle it is at least two infinitely often by the calculation at $x_i\equiv3\bmod4$, since the two polynomials there are distinct and monic of the same degree.

Consequently an upper bound independent of $q$ on the lower limit of the time-averaged ranks for a single source would suffice to exclude escape. This is a weaker requirement than bounding the entire field degree. There is no such upper bound established here.

## What the argument buys and where it stops

At an odd visit, the first Hasse order that sees the new term is $2^{t_i}$. The $+1$ dynamics force a factor of three between consecutive exponents and fix the limiting ratio on escape. Combining that separation with the leading bits prevents cancellation even after taking finitely many constant translates and Frobenius powers. The resulting independence is a restriction on what **one** orbit can satisfy, without sampling integer starts.

To prove convergence by this route one still needs, for example, a uniform-in-order vanishing statement for $D^{[r]}(H_1+H_0)$ on each positive seed. Merely having every such derivative in the polynomial ring is automatic. Even a proof of algebraic dependence for each pair would only settle the escape case. The two-point test and the field trichotomy are consequences of the dynamics. They do not supply the missing upper bound.

### Sources and attribution

The definitions and the algebraic-history question come from [Paper 16](../../preprints/16-frobenius-history-fields-collatz/paper.tex). The Hasse linearization is adapted from [the Langlands history workbench, especially AC3–AC6](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/history-fields.md). Its [mantissa-current calculation](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/compact-escape-current.md) motivates the bit supply. Both arguments needed here are given above.

[Alpöge's note, p. 1](https://alpo.ge/remark.pdf) and [December 1 discussion](https://x.com/__alpoge__/status/2127854463473815749) motivated the search for an accumulating multiplicity. His [December 7 announcement](https://x.com/__alpoge__/status/2130080183470411888) does not state this construction. [Scholze's discussion of arithmetic differentials](https://mathoverflow.net/questions/518553/would-a-shtuka-over-operatornamespec-bbb-z-prove-effective-results-in-numbe) concerns a different proposed setting. Here the derivatives are ordinary Hasse operators in the formal variable, with integer orbit data carried by exponents. The proof uses neither a proposed derivative on the integers nor an assumed proof of abc or Vojta.
