# Moving the divisor 2 through the integer section

**Written argument.** The idea is to move the *equation* obeyed by all the cuts of a single orbit. This produces an explicit arithmetic obstruction at the fibre over 2. No new derivative on $\mathbb Z$ is assumed. The construction is ours, not a reconstruction of the unpublished part of [Alpöge's announcement](https://x.com/__alpoge__/status/2130080183470411888).

## The outcome

Let $n$ be positive and odd. Take $x_0=n$, $2^{g_i}x_{i+1}=3x_i+1$ with $x_{i+1}$ odd, $K_i=\sum_{j<i}g_j$, and $R=\mathbb Z[1/3]$. Work with the entire infinite word of this one source. Replace 2 by a coordinate $X$ and consider the formal section
$$
F(X)=-\sum_{i\ge0}\frac{X^{K_i}}{3^{i+1}}\in R[[X]].
$$
The scheme-theoretic closure of its graph in the affine plane is defined by the contraction ideal
$$
I=\ker\big(R[X,Y]\longrightarrow R[[X]],\quad Y\longmapsto F(X)\big).
$$
Here “closure” means scheme-theoretic image, with all polynomial relations retained. First take this closure, **then** pull back along $X=2$. The resulting ideal $J=\{P(2,Y):P\in I\}\subseteq R[Y]$ has exactly three possibilities.

| Positive orbit | Ideal on the arithmetic fibre |
| --- | --- |
| Reaches 1 | $(Y-n)$ |
| Enters a nonunit cycle | $(D(Y-n))$ with $D$ a nonunit divisible by a prime greater than 3 |
| Escapes | $(0)$ |

The middle fibre contains the horizontal point and at least one whole vertical line. The last fibre is the entire affine line over $R$. The first fibre alone is a section. This is a scheme-theoretic distinction. Looking only over $\mathbb Q$ loses the difference between the first two cases. Looking only at the completed point over the prime 2 loses the extra vertical lines.

An equivalent geometric target is a single equation $P(X,F(X))=0$ with $P\in R[X,Y]$ such that the coefficients of $P(2,Y)$ generate the unit ideal. **No argument here supplies that equation for arbitrary positive $n$.**

## Why moving just the starting integer loses the orbit

First freeze the divisor at 2 and move the source to $n+T$. At odd cut $i$ the corresponding section is $x_i+3^iT/2^{K_i}$. Adjoining all these functions and $T$ over $\mathbb Z$ gives the ring
$$
A=\bigcup_i\mathbb Z[T/2^{K_i}]
  =\mathbb Z+T\mathbb Z[1/2][T].
$$
Indeed $3^i$ and $2^{K_i}$ are coprime, so integer linear combinations with $T$ recover $T/2^{K_i}$. The indices $K_i$ tend to infinity. As a pointed ring the result is independent of the word. The named sections carry the information that the underlying ring forgets.

At $T=0$ the conormal module is $\mathbb Z[1/2]$, by retaining the linear coefficient in the augmentation ideal modulo its square. Its integral dual is zero. More generally, in any target ring $B$ with $\bigcap_{j\ge0}2^j B=0$, the image of every $T/2^k$ vanishes, since it is divisible by every power of two. This includes integral dual numbers. The ordinary integral tangent calculation therefore collapses even for the unit orbit.

## The formal graph and its actual integer value

Moving 2 instead gives $X^{g_i}F_{i+1}=3F_i+1$, with $F_i$ defined by the shifted gap word. These equations have a unique solution in power series over $R$. Iteration determines arbitrarily many coefficients because $K_i\to\infty$.

Evaluation at $X=2$ converges in $\mathbb Z_2$. For every $m$ the affine edge equations give
$$
n=-\sum_{i<m}2^{K_i}/3^{i+1}+2^{K_m}x_m/3^m .
$$
The last term tends to zero 2-adically, so $F(2)=n$ in $\mathbb Z_2$. Every polynomial relation therefore specializes to a multiple of $Y-n$ over $R$.

There is even exact formal divisibility in the original coefficient ring. Write $y_j$ for the ordinary shortcut values starting at $n$, and $r_j$ for the number of odd departures before shortcut time $j$. Then
$$
F(X)-n=(X-2)\sum_{j\ge0}\frac{y_{j+1}}{3^{r_{j+1}}}X^j .
$$
At index $j$ the coefficient identity is the shortcut edge itself. This is the first divided difference at the arithmetic section. It is an identity of formal series, not yet a polynomial equation for $F$.

## Why an algebraic germ cannot escape

Here is a useful rigidity property of the deformation. Even a linear differential equation over $\mathbb Q(X)$ for the section forces rationality in this particular construction.

If $F$ is algebraic, $\mathbb Q(X,F)$ is finite-dimensional over $\mathbb Q(X)$ and closed under $d/dX$, by differentiating the separable minimal equation. Hence a nonzero linear combination of finitely many derivatives over $\mathbb Q(X)$ vanishes. Clear denominators. For $a_j=[X^j]F$ coefficient extraction gives eventually
$$
\sum_{j=0}^s P_j(l)a_{l+j}=0,\qquad P_j\in\mathbb Q[l]
$$
with at least one $P_j$ nonzero. Indeed terms $X^v(d/dX)^w$ at a fixed shift $w-v$ give falling factorials of distinct degrees $w$, which cannot cancel identically. Shift the index so the smallest shift is zero.

For this section every block $(a_l,\ldots,a_{l+s})$ is a scalar multiple of one of **finitely many** vectors. Its zero pattern is finite, and after dividing by the first nonzero entry the nonzero entries are $1,1/3,1/9,\ldots$ in that order. Include the zero vector. For every pattern recurring infinitely often, the polynomial obtained by applying the $P_j$ to that pattern vanishes at infinitely many integers. It vanishes identically. Only finitely many occurrences belong to the remaining patterns. Now fix one value of the argument at which the coefficient vector is nonzero. This gives a constant-coefficient recurrence for all sufficiently late blocks, proving rationality.

For clarity, the normalized vectors alone also give periodicity of the support. With the last nonzero recurrence coefficient at position $s$, the preceding $s$ entries up to common scalar determine the next entry up to that scalar. Shifting and normalizing again is deterministic on a finite set. A zero block of length $s$ would force a zero tail, impossible here. The case $s=0$ would also force a zero tail. Thus the support is eventually periodic and the gaps between its successive nonzero positions eventually repeat.

The corresponding states repeat as well. Two odd starts with the same infinite gap word have difference divisible by arbitrarily high powers of two by the exact affine identity. Apply this to the two cuts one repeating word apart. This proves the zero-ideal claim on escape and requires no independent complexity theorem. Conversely an eventually periodic word gives a rational section by summing a geometric series.

## What produces the vertical component?

Suppose the eventual cycle has $p$ odd steps and $H$ total halvings. A tail consisting of one repeated lap has the form
$$
-\frac{\sum_{j<p}3^{p-1-j}X^{h_j}}{3^p-X^H},
$$
where $h_j$ are the partial sums of the gaps of that lap. The full section differs from a nonzero monomial multiple of this by a polynomial, all with coefficients in $R$.

At the positive real point $\rho=3^{p/H}$ the numerator does not vanish. This pole survives the transient and every reduction to lowest terms. Put $b=H/\gcd(H,p)$ and $a=p/\gcd(H,p)$. The minimal polynomial of $\rho$ is $X^b-3^a$. For example if its degree is $e$, taking the field norm of $\rho^b=3^a$ gives $b\mid ae$, hence $b\mid e$ and $e=b$.

Write $F=A/B$ in lowest terms with $B$ monic. Both polynomials are in $R[X]$ by monic division starting with the displayed denominator up to a sign. The primitive linear equation $BY-A$ generates $I$, by division over $\mathbb Q(X)$ and Gauss's lemma over the unique factorization domain $R[X]$. The exact fibre is thus
$$
J=(B(2)(Y-n)).
$$
In particular an auxiliary equation of higher degree in $Y$ cannot remove a vertical component. All equations are multiples of the primitive one.

The unit lap has denominator $X^2-3$, with value 1 at 2. For a nonunit positive lap, multiplying the step ratios gives
$$
3^p<2^H=\prod_{j<p}(3+1/x_j)<4^p.
$$
Thus $3^a<2^b$ and $b<2a$. We have $b\ge3$, since $b=1$ is impossible and $b=2$ would require $a=1$. The factor $2^b-3^a$ of $B(2)$ is positive, prime to six, and cannot be 1, because then $3^a$ would be 7 modulo 8. A prime greater than 3 therefore divides $B(2)$. At that prime the numerator also vanishes on $X=2$, even after cancellation in the polynomial ring. This completes the table.

There is a genuine arithmetic distinction between existence of a rational function and regularity at the entire integer section. For instance the signed cycle $-5,-7,-5$ has deformation $(3+X)/(X^3-9)$ and $B(2)=-1$. It passes the primitive-fibre test. The positive-side inequality was essential. The signed cycle through $-17$ instead has total gap 11 and seven odd states, with $2^{11}-3^7=-139$. Its reduced denominator has that prime because the positive pole has degree 11. This detects the vertical factor without a cycle search.

## A single divided difference measures the entire failure

Let $A=R[X,F]\subset R[[X]]$ be the coordinate ring of the closure, and put
$$
G=\frac{F-n}{X-2},\qquad
\mathcal E=R[[X]]/A.
$$
The quotient here is an **additive module**, with $R[X,Y]$ acting by $Y\mapsto F$. It is not a quotient ring. Write $\mathcal E[X-2]$ for the kernel of multiplication by $X-2$. Then
$$
\mathcal E[X-2]\simeq (Y-n)R[Y]/J,\qquad [G]\longleftrightarrow Y-n \pmod J .
$$

Indeed if $(X-2)H=P(X,F)$, send $[H]$ to $P(2,Y)$ modulo $J$. Evaluation at the dyadic point shows that this is a multiple of $Y-n$. Changing either representative changes nothing modulo $J$. A zero class allows subtraction of a polynomial relation to make $P$ divisible by $X-2$ in $R[X,Y]$, so $H\in A$. Conversely a multiple $q(Y)(Y-n)$ is the image of $q(F)G$. This proves both the isomorphism and generation by one class.

Thus the annihilator of $[G]$ over $R[Y]$ is the whole ring on the unit basin, $(D)$ on a nonunit cycle and zero on escape. In particular the last case is a free rank-one **polynomial** module, despite having been computed in one completed variable.

### Allowing every later cut and integral covers

The shifted sections $F_i$ need not be in $A$ itself, but all belong to $A[1/X]$ by the edge equations. Even after allowing this localization, the following implications hold on a positive source:

$$
G\text{ integral over }A[1/X]
\quad\Longrightarrow\quad n\text{ reaches }1
\quad\Longrightarrow\quad G\in R[X]+R[X]F .
$$

For the first implication, a monic equation for $G$ of degree $m$ can be multiplied by $(X-2)^m$. Reducing in the fibre gives
$$
(Y-n)^m=0\quad\text{in}\quad R[1/2][Y]/J R[1/2][Y].
$$
Here localization at $X$ specializes to inversion of 2. This is impossible for the zero ideal. On a nonunit cycle reduction at a prime greater than 3 dividing $D$ would give $(Y-n)^m=0$ as a polynomial over the residue field, again impossible. The argument works if $G$ lies anywhere in an integral extension of $A[1/X]$ inside a common overfield. Every element of such an extension satisfies a monic equation. Merely allowing denominators at $X-2$ would instead make the test vacuous.

For the second implication write the unit-basin relation as $B(X)F=A_0(X)$ with $B(2)=1$. Then
$$
G=\frac{A_0(X)-A_0(2)}{X-2}
-\frac{B(X)-B(2)}{X-2}F .
$$
Both coefficients are polynomials in $R[X]$. An arbitrary integral lift, if it exists, therefore has a linear replacement already over the original ring. The converse is immediate.

Equivalently, the positive-source question is whether the first divided difference has a pole over any generic point of the special fibre, including the extra vertical components. At a prime divisor of $D$, the generic point of that vertical line has $X=2$ but $Y-n\ne0$. In the local ring there, $Y-n$ is a unit and $X-2$ is a nonunit. Their quotient cannot be regular. Any valuation ring of the function field dominating that local ring also detects the pole.

## The local derivative that sees a vertical line

Suppose $F=A/B$ as above. At a prime $l>3$ dividing $B(2)$, the Taylor series $F(2+T)$ cannot have all coefficients in $\mathbb Z_l$. Since $B$ is monic, $B(2+T)$ has a root $\tau$ with $|\tau|_l<1$ in a finite extension. In fact all roots have norm at most 1 and the constant coefficient has norm less than 1. Integral Taylor coefficients would give convergence at $\tau$, and then $A(2+\tau)=0$ as well, impossible by coprimality. Conversely if $B(2)$ is a unit at $l$, division gives integral coefficients there. The argument is the all-order deformation test used with a different parameter in the [December swarm](https://github.com/dleen/collatz-conjecture/tree/6563cac68cacf8b58b12242171c3b41ec687d047/artifacts/collatz-swarm-20261210), lanes/follower-3/fresh/deform/REPORT.md, Proposition A/B.

## The failure of a proposed gluing argument

There is a serious trap in trying to recover $J$ directly from the initial formal series. In $R[[X]]$ the quotient by $X-2$ is $\mathbb Z_2$. Evaluation is onto by binary expansions. For a series $\sum c_i X^i$ evaluating to zero, the successive coefficients of a proposed quotient by $X-2$ are
$$
-\frac{\sum_{i=0}^j c_i2^i}{2^{j+1}}.
$$
They belong to $R$ because the numerators lie in $2^{j+1}\mathbb Z_2\cap R=2^{j+1}R$. This proves the kernel claim. In particular at each $l>3$ the reduction of $X-2$ is already a unit in $\mathbb F_l[[X]]$. Those primes are invisible to the formal intersection. Extracting algebraic relations **before** restricting to the arithmetic fibre is essential.

Even polynomial sections through the correct positive integer at every finite order are inadequate. Let $G$ be the divided difference above. Every
$$
F_N=n+(X-2)\sum_{0\le j<N}[X^j]G\ X^j
$$
is polynomial, has $F_N(2)=n$, and agrees with $F$ modulo $X^N$. Yet
$$
F_N'(2)=\frac12\sum_{i=1}^N\frac{2^i y_i}{3^{r_i}}\ \ge\ \frac{nN}{2}.
$$
Each term in the sum before the factor $1/2$ is at least $n$, by the shortcut law. The derivatives blow up at the real place even for $n=1$, whose exact rational deformation is $1/(X^2-3)$. Thus polynomial approximation with exact passage through the marked point does not by itself justify gluing derivatives there.

The failure can be calculated without taking derivatives. For $N\ge1$ let
$$
I_N=\ker\big(R[X,Y]\to R[X]/(X^N),\quad Y\mapsto F\bmod X^N\big).
$$
The polynomial $F_N$ above gives $I_N=(Y-F_N,X^N)$ and therefore
$$
I_N|_{X=2}=(Y-n,2^N),\qquad
\bigcap_{N\ge1}(I_N|_{X=2})=(Y-n).
$$
The last equality follows by evaluating at $Y=n$ and using $\bigcap_N 2^NR=0$. On the other hand $(\bigcap_N I_N)|_{X=2}=J$. Their discrepancy is exactly the module $\mathcal E[X-2]$ computed above. Passing every finite-order test of this kind therefore loses precisely the obstruction at issue.

A reproducible case is the signed cycle through $-17$. The finite-order intersection gives $(Y+17)$, while specializing the full relation ideal gives $(139(Y+17))$. Thus the operations genuinely fail to commute for the very same affine law. A positive-source argument must use more than formal divisibility and word compatibility.

## Where the construction leaves the problem

The outstanding geometric question is an algebraization and a primitivity assertion on the **same** section. Can one prove that its formal graph lies in an algebraic curve whose fibre over 2 has no vertical component? Algebraicity alone leaves the cycle question. The integral tangent over the frozen branch, the identity $F(2)=n$ in the completion, finite polynomial approximants, and even regularity over the local ring at the prime 2 all fail to provide the two assertions together.

The notion of multiplicity suggested by [Alpöge's note](https://alpo.ge/remark.pdf) motivates looking for such an assertion. There is no appeal here to a proposed arithmetic Kodaira–Spencer map, an unpublished absolute geometry, or an assumed proof of abc. This note is a proposed model and a proved dictionary for it, not a proof of existence of the required global curve.

## Finite checks

Run `python3 -B research/integer-geometry/check_fibre.py` from the repository root. The exact polynomial calculations give reduced denominator values $1,-1,-139$ for the three specified controls and check 56 truncation and derivative identities on eight positive starts. They do not prove the infinite assertions above.
