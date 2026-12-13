# Can different integer sources supply one another's divided differences?

This is a written extension of the [one-source integrality test](moving-divisor.md). It addresses what happens if a proposed geometric construction uses other starts, including infinitely many auxiliary sections. The strongest unconditional conclusion about the construction is an obstruction. It gives no universal lift.

## Setup and conclusions

Take **any** nonempty collection $\mathcal S$ of positive odd integers. For $n\in\mathcal S$ let $F_n$ be the divisor deformation of its actual orbit, let $t=X-2$ and put

$$
B=\mathbb Z[1/3][X,X^{-1},F_n:n\in\mathcal S]\ \subset\ \mathbb Q((X)),\qquad
G_n=(F_n-n)/t .
$$

All later cuts of a given start already lie in this ring by the edge equations. The following statements use the same ring throughout.

1. If $n$ escapes, $G_n$ is not integral over $B$, even when all positive starts are allowed as auxiliaries.
2. For any collection, $G_n\in B$ **for every** $n\in\mathcal S$ if and only if every member reaches 1.
3. For a finite collection the same equivalence holds with membership replaced by integrality over $B$. More generally, if every $G_n$ is integral over $B$ yet one member fails to reach 1, all members are eventually periodic. For every prime $p>3$ dividing the value at 2 of a failing member's reduced monic denominator, the values
   $$v_p(\gcd(H_j,m_j)),\qquad j\in\mathcal S,$$
   must be unbounded. Here $m_j$ is the **least** eventual odd period and $H_j$ its total number of halvings. Repeating a lap artificially would invalidate the assertion. Thus the family would have to contain infinitely many distinct nonunit cycles.

The second and third assertions are simultaneous. Failure of a given member's own equation does not generally forbid a different member from resolving its pole.

## Escape gives a second point over 2

For the odd states $x_i$ of an escape put $u_i=2^{K_i}x_i/3^i$. The [García–Tal paper](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf#page=5), equation (6) and the proof of Corollary 1, bounds the number of distinct states of an escaping shortcut orbit in an interval of length $L$ by $O((1+\log L)L^{1-\eta})$ for some $\eta>0$. The application is also recorded in the [main repo's corrected real-place argument](https://github.com/dleen/collatz-conjecture/blob/6563cac68cacf8b58b12242171c3b41ec687d047/records/findings/20260830T061729Z--codex-realplace--real-place-bernstein-review-correction--bf71027a-9b13-4e05-b54b-43e50e58d44f.md). Summing on dyadic intervals gives $\sum_i 1/x_i<\infty$. This quoted input is only used to justify the following real boundary evaluation.

$$
u_{i+1}=u_i\left(1+\frac1{3x_i}\right),\qquad
u_{i+1}-u_i=\frac{2^{K_i}}{3^{i+1}}.
$$

Thus $u_i$ has a finite limit and the real series $F_n(2)$ converges absolutely to $n-\lim_i u_i<0$. Its dyadic evaluation is $n>0$.

There is one homomorphism $B\to\mathbb R$ sending $X$ to 2, all escaping generators to their real series values, and every periodic generator to its rational continuation at 2. To check a relation, first clear powers of $X$ and the denominators of its finitely many periodic generators. What remains is an identity of convergent series on $|X|<2$. Take the real limit from below and divide by the cleared factors, all nonzero at 2. This argument requires no common open neighborhood free of the poles of the entire family.

If $G_n$ satisfied a monic equation of degree $r$ over $B$, multiplication by $t^r$ would give $(F_n-n)^r\in tB$. The real point would have to take $F_n$ to $n$. This excludes each escaping generator individually. The obstruction survives any integral cover by transitivity of integrality.

## Membership closes under further divided differences

When all members are eventually periodic, evaluation at 2 maps $B$ to $\mathbb Z[1/6]$. Adjoin $1/2$ to $B$ for this argument. If every $G_n$ belongs to $B$, the operation
$$
\Delta f=\frac{f(X)-f(2)}{X-2}
$$
preserves $B[1/2]$. Indeed it does so on generators, with $\Delta X^{-1}=-1/(2X)$, and $\Delta(fg)=f\Delta g+g(2)\Delta f$. Thus **every** Taylor coefficient $(\Delta^r F_n)(2)$ lies in $\mathbb Z[1/6]$.

A nonunit member has a genuine pole $\alpha$ with $v_p(\alpha-2)>0$ for some prime $p>3$, by the reduced denominator argument. Its Taylor series at 2 cannot have $p$-integral coefficients, since multiplying by its denominator and evaluating at $\alpha$ would force a common root. Conversely a member reaching 1 already has $G_n\in\mathbb Z[1/3][X]+\mathbb Z[1/3][X]F_n$. This proves assertion 2.

## What integrality alone forces

Suppose every $G_j$ is integral over $B$. Escape is already excluded. Consequently each $F_j$ is rational and regular at $2$. Each $G_j$ is also regular there, so evaluating its monic equation gives
$$
F_j'(2)=G_j(2)\in\mathbb Z_p\quad(p>3)
$$
because the base values belong to $\mathbb Z_p$, which is integrally closed. One cannot just repeat this argument on derivatives of integral elements. Instead move the center of the local disk.

### A common starting disk

Fix a prime $p>3$ detecting a genuine pole $\alpha$ of one member, so $\eta=v_p(\alpha-2)>0$. Use the full lap denominators before any cancellation,
$$
D_j=X^{H_j}-3^{m_j},\qquad F_j=A_j/D_j,\qquad A_j\in\mathbb Z_p[X].
$$
The finite heads only introduce powers of 3 in the coefficients. Write $c_j=v_p(D_j(2))$ and $h_j=v_p(H_j)$. For the contradiction assume
$$
\sup_j \min(c_j,h_j)\le C<\infty. \tag{1}
$$

The asserted bounded-gcd hypothesis suffices for (1). Indeed for $a=2,3$ and positive $k$ one has
$$
v_p(a^{(p-1)k}-1)=v_p(a^{p-1}-1)+v_p(k).
$$
Expand a power of $1+p^r u$, with $u$ a unit. Exponents prime to $p$ keep the valuation and raising to $p$ increases it by one. If $\min(h_j,v_p(m_j))\le K$ and $h_j>K$, then $v_p(m_j)\le K$. For sufficiently large $h_j$ the valuation in this formula for $(2,H_j)$ exceeds the one for $(3,m_j)$. Their difference has the smaller valuation, which bounds $c_j$ from above by factorization of the difference of $(p-1)$-st powers. Bounded $h_j$ present no problem.

On the rational function field over a finite extension containing $\alpha$ take the Gauss valuation
$$
w_{a,r}\left(\sum_k b_k(X-a)^k\right)=\min_k(v_p(b_k)+kr),\qquad r>0,
$$
extended by subtraction on quotients. Multiplicativity follows by taking the first index attaining the minimum in each factor. Valuations are unchanged when the center moves by an element of valuation at least $r$, by binomial expansion in both directions. These valuations need not have discrete value group.

Around $a=2$ the constant and linear coefficients give
$$
w_{2,r}(D_j)\le\min(c_j,h_j+r)\le C+r.
$$
The polynomial $N_j=A_j-jD_j$ has zero constant term at 2 and first coefficient $D_j(2)F_j'(2)$. Here $j$ denotes the starting integer. Its other coefficients are integral, so
$$
w_{2,r}(N_j)\ge\min(c_j+r,2r)\ge w_{2,r}(D_j)\quad(r\ge C).
$$
This supplies one disk valuation containing **all** of $B$. The bound on the first derivative is essential when $c_j$ is unbounded.

### A positive margin propagates to a pole

Choose $r_0>\max(C,\eta)$. Travel from $w_{2,r_0}$ to $w_{2,\eta}$, then to $w_{\alpha,r}$ for increasing $r\ge\eta$. At the switch the valuations agree. On both legs $w(X)=0$ and $w(t)\ge\eta$. Whenever the valuation ring contains $B$, it contains every $G_j$ by integrality. This forces the **uniform** margin
$$
w(N_j)-w(D_j)=w(F_j-j)\ge\eta. \tag{2}
$$

On the first leg denominator valuations are bounded by $C+r_0$ and cannot increase as $r$ decreases. In each numerator, terms with degree $k>(C+r_0+\eta)/\eta$ already have valuation above $C+r_0+\eta$ throughout. Every other term can lose at most $k$ times the change in $r$. Taking steps shorter than $\eta/(2(1+(C+r_0+\eta)/\eta))$ therefore preserves containment, after which (2) holds again. Finitely many such steps reach the switch.

On the second leg, numerator valuations cannot decrease. Because $D_j$ is monic with integral roots, its valuation at the switch is the sum over roots $\beta$ of $\min(\eta,v_p(\alpha-\beta))$, counting multiplicities. At most $(C+\eta)/\eta$ roots can contribute any further increase. Thus denominator valuations increase at uniformly bounded speed. Another fixed positive step size preserves containment by (2). This reaches arbitrarily large $r$. But the chosen member has a pole at $\alpha$, so its valuation tends to $-\infty$ there. The contradiction proves that (1) is impossible. This proves assertion 3, including the finite-family case.

## Why the infinite-family qualification matters

The infinite-family inference would fail for general rational sections, even ones with integral expansions over $\mathbb Z[1/3]$, the same constant coefficient and distinct positive odd values above 2. Here is an explicit control. Fix a prime $p>3$ and take $j\ge1$. In this example use

$$
Q_k=t^2+\frac{3+p^k}{2}t+p^k
    = X^2+\frac{p^k-5}{2}X+1,\qquad D_j=\prod_{k=1}^j Q_k,
$$
$$
n_j=1+4pj,\qquad c_j=(1+3pj)/3,\qquad f_j=n_j-c_j t^2/D_j .
$$

Then $D_j(0)=1$, $f_j(0)=-1/3$, $f_j(2)=n_j$ and $D_j(2)=p^{j(j+1)/2}$. The denominators are monic, squarefree and reduced. The discriminant of $Q_k$ is $(p^k-1)(p^k-9)/4\ne0$, different factors can share only a root at $X=0$ which is excluded, and $Q_k(2)\ne0$. These sections do not obey the Collatz coefficient law.

Nevertheless every $-c_j t/D_j$ is integral over the joint ring generated by all $f_j$ over $\mathbb Z[1/3][X,1/X]$. In any valuation ring of the fraction field containing it put $a=v(t)\ge0$ and $b=v(p)\ge0$. For $a=0$, divide $f_j-n_j$ by a unit. For $b=0<a$ all the denominator factors are units. Otherwise $c_j$ is a unit, and $v(Q_k)\ge\min(a,b)$ gives $2a\ge j\min(a,b)$ for every $j$. Thus $a>mb$ for every positive integer $m$. In $Q_k$ the constant in the $t$ coordinate now has uniquely smallest valuation $kb$, so $v(D_j)=(1+\cdots+j)b<a$. The [valuative criterion for integral closure](https://stacks.math.columbia.edu/tag/090P) concludes the argument. Arbitrary ordered value groups are allowed. This example explains why merely passing to larger finite collections cannot prove the unrestricted infinite assertion.

**Open.** No argument above constructs even a single missing lift for an arbitrary unknown positive start. The joint ring gives more possible coefficients, but any simultaneous integral construction that still admits a counterexample would impose the unbounded common period divisibility just proved. There is no asserted global bound of that kind for Collatz cycles.
