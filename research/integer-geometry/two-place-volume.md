# From shift interpolation to a two-place volume inequality

**Written result.** This is an attempt to prove the missing upper bound in [the shift-lift problem](shift-lift.md). There is now an exact way to measure the relevant part of the real cost by a determinant and calibrate it against the same determinant at 3. It gives a single, source-independent threshold. I do not have a proof that every positive source satisfies the threshold.

The construction follows the log-volume and switch ideas of the [December 11 adelic comparison preprint, §§A.1, B.1–B.2 and C.12](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf). The results here are derived directly in the matrix case. They do not assume the manuscript's comparison theorem.

## 1. One line at the output

Use the series $F,G$ of [shift-lift.md](shift-lift.md) for one odd positive integer $n$, and let $S$ drop the first coefficient. Write
$$
 \pi=\sqrt3,\qquad W=\pi S,\qquad u=WF,\qquad g=G.
$$
The identity $SF=(1-2S)G$ becomes
$$
                 (\pi-2W)g=u. \tag{1}
$$

For a fixed jet length $m\ge1$ restrict all series below to their first $m$ coefficients **after** shifting. Denote the columns $W^j u$ by $a_j$, $j\ge0$. Thus $a_j$ is $\pi^{j+1}$ times the $(j+1)$-st unweighted cut. Use the field $K=\mathbb Q(\pi,i)$ with absolute values extending the usual ones on $\mathbb Q$. Write $V$ for the span of the columns and $r$ for its dimension. The target $g$ belongs to this span for every $m$:

* On escape, the span is full by [the integral column argument](shift-lift.md#1-formal-density-with-all-integer-primes-retained).
* On an eventual cycle, the shifted sequences satisfy a finite recurrence. The operator $\pi-2W$ on the joint cyclic span is invertible, as detailed in §3.

Take any finite spanning list $A$ from the columns. Repetitions are allowed. Work in the same coordinates on $V$ before and after adjoining the target. Define $\Delta_v(A)$ to be the Euclidean norm of the vector of all $r$-rowed maximal minors at infinity and its maximum norm at a finite place. Changing basis multiplies the two volumes in a quotient by the same scalar norm. Let $A^{\mathbf k}$ repeat column $a_j$ exactly $k_j>0$ times and let $k=\sum k_j$. Form
$$
 L_v(A,\mathbf k)=\frac{\Delta_v([A^{\mathbf k},\ k\text{ copies of }g])}{\Delta_v(A^{\mathbf k})}.
$$
Use $D_{v,m}$ for its infimum over all finite spanning choices and multiplicities. Infima at finite places are independent of the repetitions. The real value is the same at both conjugates of $\pi$, since changing sign just changes column signs. Define
$$
 R_m=\sqrt{D_{\infty,m}^2-1}, \qquad B_m=D_{3,m}.
$$
The notation 3 refers to any place above 3. The formulas below show that the choice does not matter.

### Why this gives the exact real cost

For $p_j=k_j/k$, the real squared ratio is
$$
 L_\infty^2=1+g^*\Big(\sum p_j a_j a_j^*\Big)^{-1}g. \tag{2}
$$
Cauchy–Binet turns the squared volume into a Gram determinant, and adjoining the copies adds $kgg^*$. The rank-one determinant identity gives (2). The second term is the minimum of $\sum |c_j|^2/p_j$ subject to $\sum c_j a_j=g$. To check this, with $M=\sum p_j a_j a_j^*$ take $c_j=p_j a_j^*M^{-1}g$ and use orthogonality to the kernel of the column map. For fixed $c$ the infimum over positive rational probabilities is $(\sum|c_j|)^2$, by Cauchy–Schwarz and approximation to $p_j\propto|c_j|$. Zero coefficients may be given vanishingly small probabilities. Thus $R_m$ is the exact real minimum cost as an infimum, including when the number of available cuts is unbounded. It agrees with the earlier $C_m$ whenever the integral problem is feasible, by the real relaxation in [§2 of the shift argument](shift-lift.md#2-real-cost-of-a-lift).

At a finite place a repeated column does not change the maximum absolute minor. In a basis maximizing the old minor, every old column has coordinates of norm at most one by Cramer's rule. Replacing a basis column by $g$ then gives
$$
 L_v=\max\{1,\ \min_{Ac=g}\max_j |c_j|_v\}. \tag{3}
$$
The lower bound follows by writing $g$ in this basis, the upper bound by using its coordinates directly. One can use a **common list** at infinity and any fixed finite set of finite places up to arbitrary error. Take the union of the lists chosen at the finite places and an almost optimal real list. Give the extra columns arbitrarily small but positive rational mass at infinity. Enlarging the list never hurts the finite places. These statements compare quotient volumes, not the norm of one common coefficient vector at every place.

## 2. What the pair of volumes would have to satisfy

Put
$$
 K_*=2+\sqrt3=\frac1{2-\pi},\qquad
 a=\frac{2}{\pi},\qquad \theta=\log_\pi a,\qquad
 \mathcal D_m=\frac{R_m+K_*}{B_m^\theta}.
$$

**Theorem.** A positive odd start reaches 1 if and only if
$$
              \liminf_{m\to\infty}\mathcal D_m\ \le\ 2K_*. \tag{4}
$$
The unit basin attains equality eventually. On a nonunit cycle or a transient entering one, the eventual value exceeds $2K_*$ by a uniform positive amount. On escape $B_m=1$ for every $m$ while $R_m/m\to\infty$.

The point of the quotient is to remove transient length using **one finite place**, including when a nonunit cycle has a denominator defect at some completely different prime. It does not require recognition of a period or of the first visit to 1 in the definition of the test. Taking the infimum over cuts still involves an entire orbit.

### Escape

Here $R_m=C_m$ and $R_m/m\to\infty$ by the shift-lift theorem. For fixed $m$ there are finitely many shapes of nonzero columns up to scaling. Arbitrarily late columns span $K^m$. Drop the finitely many occurrences of shapes that do not recur infinitely often and choose $m$ independent recurring shapes. For each fixed shape, normalize the first nonzero entry to one. The removed scalar has real magnitude $\pi^{j+1}3^{-h}$ for some integer $h$. This tends to zero along the shape because $\sum_k2^k|f_k|<\infty$ on escape and $\pi<2$. Its norm at 3 is exactly the reciprocal. Replacing each basis representative by sufficiently late copies therefore makes the coordinates of $g$ at 3 arbitrarily small. Formula (3) gives $B_m=1$. In particular there is no bounded 3-adic ball containing the untruncated column list.

## 3. Periodic sections and their arithmetic normalization

Suppose the eventual odd lap has $p$ odd steps and $H$ shortcut steps. Use $L$ for the nilpotent length of the cyclic shift module generated by $u$, namely the exponent of $Z$ in the minimal polynomial of $W$ on this module. After the finite head, $S^H$ multiplies the series by $3^{-p}$. Thus the minimal polynomial divides
$$
 Z^L(Z^H-\pi^{H-2p}).
$$
This follows by applying the lap relation after a sufficiently long initial shift and cancelling the redundant powers of $Z$. The same nonzero eigenvalue restriction applies to $g$, since its coefficients are $y_{k+1}/3^{r_{k+1}}$ with periodic $y$. The number $\pi/2$ cannot be a root of this polynomial, since $2^H\ne3^p$. So (1) is invertible on the joint span and $g$ is already in the cyclic span of $u$. For all sufficiently large $m$ projection to jets is injective there. Hence all volume calculations from now on reduce to **exact equality of sequences**.

The cyclic module splits into a nilpotent part of length $L$ and the periodic part. On the latter, $W^H=\pi^{H-2p}$. For any solution $g=P(W)u$ the first $L$ coefficients of $P$ are forced, by reduction of $(\pi-2Z)P(Z)=1$ modulo $Z^L$. They are
$$
                 [Z^j]P=2^j/\pi^{j+1}\qquad(0\le j<L).
$$
They contribute $K_*(a^L-1)$ at infinity and, for $L>0$, maximum norm $\pi^L$ at 3. The remaining equation for the tail $Z^L Q(Z)$ is
$$
 Q(W) W^L u=a^L(\pi-2W)^{-1} W^L u . \tag{5}
$$

On the unit basin, $L=\max(0,t-2)$ where $t$ is the first shortcut hit time, as follows from the last nonzero coefficient of $(1-3S^2)SF$ in [the unit calculation](shift-lift.md#3-finite-rank-and-the-exact-unit-cost). Now $W^2=1$ on the periodic part. An inverse there is $-\pi-2W$. Taking $Q=a^L(-\pi-2Z)$ attains the 3-adic bound $\pi^L$, including $L=0$ with the floor 1. The positive eigenvalue 1 forces the real norm of $Q$ to be at least $a^L/(2-\pi)$, attained by that same polynomial. Thus $B_m=\pi^L$ and $R_m=K_*(2a^L-1)$.

For a nonunit positive cycle,
$$
3^p<2^H=\prod_{\rm lap}(3+1/x_i)\le(22/7)^p<4^p
$$
since $1,3,5$ reach the unit cycle. Thus $H<2p$. On the periodic part the scalar $\pi^{H-2p}$ has 3-adic norm greater than one. Moving each tail term $H$ slots later and dividing its coefficient by this scalar gives another representation, with smaller 3-adic norm of the tail. Repetition gives $B_m=\pi^L$.

The positive root $\lambda=\pi\,3^{-p/H}$ occurs in the cyclic module. Indeed the lap generating function for $F$ has positive pole $3^{p/H}$ with nonzero numerator there because its nonzero summands have the same sign. Removing the constant and shifting preserves the pole. A polynomial annihilating the shift sequence must vanish at its reciprocal in the $S$ coordinate, as seen by multiplying the generating function by its reversed recurrence polynomial. In the $W$ coordinate this gives the indicated root. It survives application of $W^L$.

Here $\pi/2<\lambda\le\lambda_*=\pi\,3^{-1/\log_2(22/7)}<1$. Evaluating (5) there gives $\|Q\|_1\ge a^L/(2\lambda-\pi)$. Consequently
$$
 \mathcal D_m\ \ge\ K_*+\frac1{2\lambda_*-\pi}>2K_* .
$$
This completes the proof of (4). The real and finite-place minima need not have the same optimizing polynomial.

## 4. A positive test that defeats a finite-depth comparison

It is tempting to apply (4) at large finite depth uniformly in the source, or to bound the real switch using the simultaneous finite-prime switches for that jet. The comparison can fail by an arbitrarily large factor **through any prescribed finite number of levels**, on one terminating positive integer.

Fix $d\ge1$, let $h=1+(2v+1)3^d$ for a nonnegative integer $v$, and set
$$
 n=2^d\frac{2^h+2}{3^{d+1}}-1 .
$$
This is integral because $2^{3^d}+1$ is divisible by $3^{d+1}$, by induction using the factorization of a sum of cubes. The initial $d$ consecutive growing steps end at $(2^h-1)/3$, the next odd step has gap $h$, and the first hit is $t=d+h$. Indeed during the growing segment $y_k+1=(3/2)^k(n+1)$ has a factor 2 through $k=d$, and the next odd state after $y_d$ is 1.

For $1\le m\le d$ take the $m$ cuts **ending at $d$**, here numbered $j=d-m+1,\ldots,d$ before weighting. Since $h>d$, the first $m$ rows have
$
 f_{k+j}=\begin{cases}-3^{-k-j-1}&k+j\le d,\\0&k+j>d.\end{cases}
$
The target is $\gamma_k=y_{k+1}/3^{k+1}$, so the equations are
$$
 -\sum_{j=d-m+1}^{d-k} c_j 3^{-j}=y_{k+1}\qquad (0\le k<m).
$$
Successive differences give $c_j\in 3^j\mathbb Z$. In the weighted columns the coefficients $c_j/\pi^j$ are algebraic integers. The columns form a basis by triangularity. Consequently $D_{v,m}=1$ at **every finite place**, a conclusion that survives adjoining all later cuts.

At the real place the maximum first-coordinate size among all weighted cuts is the larger of $1/(3\pi)$ and $\pi^{d+h}/3^{d+2}$. Indeed the nonzero initial entries are $\pi^j/3^{j+1}$ for $1\le j\le d$, and the later nonzero entries, starting at $t$, have constant magnitude. The first target coordinate is $(3n+1)/6$. For fixed $d$ the resulting lower bound on $R_1$, hence on every $R_m$ through depth $d$, tends to infinity with $h$ as a positive constant times $(2/\pi)^h$. The final 3-adic contribution $\pi^{t-2}$ is completely absent from these jets.

This does not refute the limiting comparison for a fixed integer. It rules out a bound at these levels from the list of all finite switch ratios alone. In particular, taking additional copies, or using an exact rank statement for each finite prime, cannot fix that proposed bound.

## 5. What the other primes measure

On a periodic tail take $F=A/B$ reduced with $B$ monic, and put $r=\max(\deg A,\deg B)$. These polynomials are over $\mathbb Z[1/3]$ and $B$ divides $X^H-3^p$. In particular $B(0)$ is a unit away from 3. Work first with the **unweighted** generator $e=SF$. Its monic minimal polynomial for $S$ is
$$
 P(z)=z^r B(1/z)/B(0).
$$
Indeed $Be=(A-F(0)B)/X$ as a generating function, with numerator prime to $B$ and of degree at most $r-1$. A recurrence of order $a$ gives a denominator of degree at most $a$ and a numerator of degree below $a$, forcing $a\ge r$. The displayed polynomial gives the recurrence. The transient length used above is $L=r-\deg B$. The first $r$ cuts are a basis and generate the whole unweighted shift lattice over $\mathbb Z[1/3]$. The jet is faithful from length $r$ onwards.

The determinant of $1-2S$ on that lattice is $B(2)/B(0)$, and the last coordinate of $g=(1-2S)^{-1}e$ in that basis is
$$
               \frac{2^{r-1} B(0)}{B(2)} .
$$
For the coordinate, apply $(P(z)-P(1/2))/(z-1/2)$ at the operator and divide by $2P(1/2)$. Since $B(2)$ divides $2^H-3^p$ in the integers and is prime to six, the adjugate gives a matching upper denominator at every place away from 3, including integrality at 2. The weights are units at those places. Thus for $\ell\ne3$ the quotient is $\ell^{v_\ell(B(2))}$ at any place above $\ell$. This recovers the [specialization ideal](moving-divisor.md#what-produces-the-vertical-component) through the exterior volumes. It is the **reduced** denominator that counts. The argument does not assume that all $H$ cuts of a primitive symbolic lap are independent.

One can also tighten the real estimate using all conjugates of the positive pole. Put $b=H/\gcd(H,p)$ and
$$
 U_s=\frac{\sum_{j=0}^{s-1}a^j}{(2\lambda/\pi)^s-1}
 \quad(s=b,H).
$$
On a positive nonunit cycle the real price after stabilization is between
$$
 K_*(a^L-1)+\frac{a^L}{\pi}U_b
 \quad\text{and}\quad
 K_*(a^L-1)+\frac{a^L}{\pi}U_H.
$$
For the upper bound use $W^H=\lambda^H$ on the tail and invert $1-aW$ by a finite geometric sum divided by $1-(a\lambda)^H$. For the lower bound, the minimal polynomial of the unweighted shift contains the factor $z^b-3^{-p/\gcd(H,p)}$ by the positive-pole argument and the norm calculation in [the moving-divisor note](moving-divisor.md#what-produces-the-vertical-component). Thus the weighted relation on the tail contains $z^b-\lambda^b$ as a factor, even after extending scalars. Reducing a representing polynomial modulo this binomial can only decrease its coefficient one-norm, since $\lambda^b<1$. The unique reduced inverse gives the lower bound. The bounds coincide for $\gcd(H,p)=1$.

## 6. The tensor comparison attempt

Two distinct losses appear in trying to use the December comparison theorem directly.

**For the geometric functional, amplitudes disappear.** Section A.1 of [Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) measures a matrix on two points a unit distance apart by the logarithm of its rank. Appending $g$ changes no rank. The [scored exterior power formula, Appendix B](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) keeps more information, but for fixed scores and placements its optimizing expression depends on which subsets are bases. Multiplying $g$ by a nonzero scalar leaves this data unchanged. In contrast the real price changes by the absolute value of that scalar. A bound must use additional arithmetic data or a score construction that pays for that scaling.

**For the local functional, the comparison has the wrong direction for a direct subtraction.** In the matrix specialization of §B.1 the finite-dimensional log volume is proportional to the sum of logs of singular values. At a finite place the analogous sum uses the invariant factors. Our formulas (2) and (3) compute the difference of these volumes before dividing by rank or taking any limit. The product inequality for the old and new matrices separately gives two lower bounds. Their difference is not an upper bound. In our presentation every local increase is nonnegative. Even a bound on the *sum* from below by zero would hold identically.

Section C.12 of that paper uses a meromorphic extension with prescribed principal parts, a fixed allowed pole divisor and a bound on scaled operator norms. It controls normalized volume. Identifying the formal source with such an extension has not been justified. There is also a loss of scale. At rank $r$ the signal of a cost $r^2$ in the normalized ordinary log volume is $\log(1+r^4)/(2r)\to0$. An error $o(r)$ in total log volume can therefore swamp a cost that already exceeds the linear target. Repeating the same array by direct sum multiplies both signal and rank equally. The preprint's stronger comparisons for other arrangements are not ruled out by this test.

The [marked-volume argument](marked-volume.md) gives an upper estimate before normalization by translating one witness. Its exponential size still leaves (4) open.

## Checks

[check_two_place.py](check_two_place.py) works with rational Gram matrices because the square of each column weight is rational. It computes the archimedean determinant independently as a sum of squared minors, the exponent of the maximal 3-adic minor, and the effect of changing multiplicities. It checks six unit-basin starts and three signed periodic controls, plus the growing and then terminating family in §4 through $d=6$. These checks concern the finite identities. They do not bound the infinite-source comparison.
