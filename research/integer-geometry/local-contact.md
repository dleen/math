# How much local contact can hide a vertical component?

**Written deduction.** This tests [the graph obtained by moving 2](moving-divisor.md). The result replaces one global equation by a family of finite local equations that need not be compatible. I do not know how to produce the required equations for every positive seed.

## A finite local test

Fix an odd positive integer $n$. With $x_0=n$, write $2^{g_i}x_{i+1}=3x_i+1$ for successive odd steps and $K_i=\sum_{j<i}g_j$. Use
$$
R=\mathbb Z[1/3],\qquad F=-\sum_{i\ge0}3^{-i-1}X^{K_i},\qquad G=(F-n)/(X-2).
$$
For a prime $p>3$ and depth $s\ge1$, allow a polynomial $P\in\mathbb Z_p[X,Y]$ with degree bounds $b$ in $X$ and $d$ in $Y$. The two requirements are

$$
P(X,F)\in(p,X)^s,\qquad P(2,Y)\not\equiv0\bmod p. \tag{1}
$$

The second requirement is a polynomial test. The value at $Y=n$ may be zero. For each $0\le k<s$ the first test asks for divisibility of coefficient $k$ by $p^{s-k}$. Only $s$ shortcut departures and coefficients modulo $p^s$ enter. Call such a polynomial admissible. The input to (1) is the actual integer orbit.

The power of the ideal $(p,X)$ measures order at a closed point on the arithmetic surface. The second condition tests a different point of the base, $(p,X-2)$. The two points are distinct here. This is **ordinary mixed-characteristic contact**. The weighted Witt-coordinate jets used in [the December 11 abc manuscript, §2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) inspired this test. Their theorem is not used.

**Theorem.** The following two conditions together are equivalent to this seed reaching 1.

1. At one auxiliary prime $\ell>3$, for every sufficiently large $s$, there are polynomials $a_s,b_s$ over $\mathbb F_\ell$ with $b_s\ne0$, both of degree at most $h_s$, such that
   $$a_s+b_s\overline F=0\bmod X^s,\qquad h_s+h_{s+1}<s.$$
   This condition is horizontal. It uses only the first residue field, with no primitivity test at 2.
2. For each prime $p>3$ there are arbitrarily large $s$ with admissible polynomials of bidegrees $(b,d)$ such that along the chosen depths
   $$\frac{s-b}{\max(1,d)}\longrightarrow+\infty. \tag{2}$$
   Neither a common sequence of depths nor compatibility of coefficients across depths or primes is required. For example $b\le s-\lceil s^{2/3}\rceil$, $d\le s^{1/3}$ would suffice.

**First step.** Consecutive horizontal approximants have determinant divisible by $X^s$ and degree strictly less than $s$. Thus $-a_s/b_s$ is one fixed rational function for the whole late sequence. Its order of agreement with $\overline F$ is at least $s-h_s$, unbounded along a subsequence since one of every adjacent pair of degrees is at most $s/2$. The reduction is rational.

A rational series over a finite field has eventually periodic coefficients. This follows by iterating the denominator recurrence on its finite state space. Every nonzero coefficient of $F$ remains nonzero at $\ell$. Thus its support is eventually periodic. Equal infinite gap words force equality of the corresponding odd integer states, since their difference is divisible by arbitrarily high powers of two. Hence the orbit is eventually periodic. This step uses the exact coefficients of the moved section.

**Second step.** Write $F=A/B$ in lowest terms, with $A,B\in R[X]$ and $B$ monic. By the [positive-pole calculation](moving-divisor.md#what-produces-the-vertical-component), a nonunit positive cycle would supply a prime $p>3$ dividing $B(2)$, with $A(2)=nB(2)$. The obstruction below rules out (2) at this prime. Conversely, on reaching 1 the polynomial relation $(X^2-3)Y-A_0(X)$ with $A_0\in R[X]$ works at every depth and every prime, since $2^2-3=1$.

**What can already be constructed.** The [integer shift construction](shift-lift.md) proves that the second condition holds on every hypothetical escape as well as on the unit basin. In fact one can use the same polynomial for every prime at each chosen depth. This explains the need for the first condition.

## The cost of a vertical component

This part works for any rational germ $F=A/B$ with $B(0)$ a $p$-unit, $B$ monic and $A,B$ coprime over $\mathbb Q_p$. Assume $p\mid A(2),B(2)$. Take
$$
M=\max(\deg A,\deg B),\qquad
p^e=UB+VA,\qquad U,V\in\mathbb Z_p[X].
$$
Such a finite $e$ exists by clearing denominators in the polynomial Bézout identity. The least $e$ is the local constant-ideal exponent. It measures the intersection of the two polynomial equations above $p$.

**Every admissible polynomial satisfies**
$$
\boxed{s\ \le\ b+(M+e)d.} \tag{3}
$$

Indeed $L=B^d P(X,A/B)$ is a polynomial of degree at most $b+Md$ lying in $(p,X)^s$. Each coefficient is therefore divisible by $p^k$, where $k=\max(0,s-b-Md)$. In
$$
S=\mathbb Z_p[X,Y]/(BY-A)
$$
we have $B^d[P]=L$ and $B(U+VY)=p^e$. Multiplying gives $p^{ed}[P]\in p^k S$. The ring $S$ has no $p$-torsion since $BY-A$ is nonzero modulo $p$. Explicitly, if $pH=(BY-A)Q$, reduction forces $p\mid Q$ and we may cancel $p$. If $k>ed$, then $[P]\in pS$. But $S\to\mathbb F_p[Y]$ sending $X$ to 2 is well defined, and it would kill $P(2,Y)$, contrary to (1).

The original finite graph tests lose this obstruction because $X-2$ is a unit in $\mathbb F_p[[X]]$. In (1) a bounded amount of $Y$-degree buys a bounded number of orders beyond $b$ in the presence of a vertical component. The trivial choice $P=X^s$ shows why a degree condition is essential.

## Sharpness, even with freely chosen nonlinear equations

Suppose $\deg A<M=\deg B$, $v_p(B(2))=e$, $A(2)/B(2)\in\mathbb Z_p$, and $e$ is as above. Then for **every** $d\ge1$ and $s\ge(M+e)d+M-1$ the least possible $X$-degree with $\deg_Y P\le d$ is exactly
$$
b_{\min}(s,d)=s-(M+e)d. \tag{4}
$$

Put $b=s-(M+e)d$. Start with the homogeneous representation
$$
p^{ed}X^{b+Md}=X^{b+Md}(UB+VA)^d
=\sum_{j=0}^{d}Q_j A^j B^{d-j}.
$$
For $j=d,d-1,\ldots,1$ divide $Q_j$ by the monic $B$, keep its remainder and add the quotient times $A$ to $Q_{j-1}$. These operations preserve the sum. Every $Q_j$ with $j\ge1$ now has degree at most $M-1\le b$. Comparing the remaining term $Q_0 B^d$ to the total and the other terms gives $\deg Q_0\le b$ also.

Take $P=\sum Q_jY^j$. As $B(0)$ is a unit, the substitution has order at least $ed+b+Md=s$ in $(p,X)$. At $X=2$, evaluate at the integral point $Y=A(2)/B(2)$. Then $P(2,Y)=p^{ed}2^{b+Md}/B(2)^d$ is a unit. Inequality (3) proves minimality.

### The signed cycle through $-17$

This cycle has seven odd steps and total clock eleven. Direct calculation gives
$$
B=X^{11}-2187,\qquad
A=729+243X+81X^2+27X^3+9X^5+3X^6+X^7 .
$$
Here $B(2)=-139$ and $A(2)=-17 B(2)$. At $p=139$ the least exponent $e$ is 1. An exact certificate is to invert $A$ modulo $B$ over $\mathbb Q$ and check that multiplying the inverse by 139 removes all denominators at 139. The check is in the companion. The common zero at 2 modulo 139 rules out $e=0$.

Hence $b_{\min}(s,d)=s-12d$ for $s\ge12d+10$. The first two columns below use the **same** signed orbit and allow only degree one in $Y$. The third allows quadratics.

| Depth $s$ | $p=5$, $d=1$ | $p=139$, $d=1$ | $p=139$, $d=2$ |
| ---: | ---: | ---: | ---: |
| 8 | 4 | 4 | 2 |
| 16 | 7 | 8 | 5 |
| 24 | 11 | 12 | 8 |
| 32 | 11 | 20 | 10 |
| 48 | 11 | 36 | 24 |

These are computed minima. At 5 an exact global linear equation survives. At 139 the local equations can keep passing at growing depths only by spending degree. In particular allowing degree proportional to the tested depth without specifying the constant can conceal an actual vertical line.

## A second horizontal option, using only polynomial intersections

At each sufficiently large $s$ one may instead supply nonzero polynomials over **infinitely many** residue characteristics, each giving contact at least $s$ in $X$, with bidegree bounds $b_s,d_s\ge1$ independent of the prime. Assume $d_s=o(s)$, both bounds have successive ratios tending to one and $2b_s d_s\le(1-\epsilon)s$ for some fixed $\epsilon>0$. Neither (2) nor the vertical argument changes.

For fixed $s$ the contact equations are a matrix over $R$ on the monomials in the given rectangle. A nonzero kernel in infinitely many characteristics forces a nonzero rational kernel by maximal minors. Factor one resulting polynomial over $\mathbb Q$. If a factor vanishes identically on $F$, algebraicity is proved. Otherwise the contact orders add over its irreducible factors. The sum of the weights
$$
w_s(Q)=d_s\deg_X Q+b_s\deg_Y Q
$$
over the factors with multiplicity is at most $2b_s d_s$. Some nonconstant factor $Q_s$ has contact at least $s w_s(Q_s)/(2b_s d_s)\ge w_s(Q_s)/(1-\epsilon)$. A pure $X$ factor cannot do this. For large $s$ the resultant in $Y$ of $Q_s,Q_{s+1}$ has $X$-degree at most
$$
d_{s+1}\deg_X Q_s+b_{s+1}\deg_Y Q_s,
$$
and also at most the bound with the roles reversed. Both contact orders strictly exceed the corresponding bounds since the successive budget ratios tend to one. The resultant lies in the ideal of the two polynomials, so its order is at least the lesser contact order. It must vanish. The irreducible factors are associates. Their contact is at least $s/(2d_s)$ since $\deg_Y Q_s\ge1$, hence tends to infinity, so the fixed factor vanishes identically on $F$. Algebraicity implies periodicity by the [finite-pattern proof](moving-divisor.md#why-an-algebraic-germ-cannot-escape).

## Why interpolation by itself has not solved this

At horizontal precision $s$ there are $s$ equations. The number of coefficients of a linear relation with degree $h$ is $2(h+1)$. At $s=2m$ the convenient automatic dimension guarantee begins at $h=m$. At $s=2m+1$ it also begins at $h=m$. Using those budgets on every row leaves an adjacent determinant of possible degree exactly $s$. Its entire surviving term can be a nonzero multiple of $X^s$. At a vertical prime the problem is reversed. Raising the degree can supply an equation even on an unwanted component. Neither count gives the strict gain needed on the same positive source.

The [local checker](check_local_jets.py) eliminates one linear congruence at a time over $\mathbb Z/p^s$. In the current generating list choose a column of least valuation in the tested row. Clear every other column against it and multiply the pivot by the order of its image in that row. This preserves exactly the submodule satisfying all tested conditions. A primitive combination exists if and only if some resulting generator is primitive. The program checks small examples by exhaustive coefficient substitution and verifies the signed example above. These computations only test finite cases.
