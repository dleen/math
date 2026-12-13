# A cyclotomic test for the products of all labels

**Written result.** The [linear derivative problem](dual-marker.md) and the [full extension](label-extension.md) differ by a local field condition on one explicit sum. We obtain an exact test, a finite-precision bound and a tradeoff between real cost and local field degree. This is a different representation from the elliptic curves in the [Langlands local prescription question](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/source-selected-selmer-compatibility.md). No comparison to a Selmer class on those curves is assumed.

## 1. The two places over 3

Fix $m\ge3$, $q=2^m$, a primitive $q$-th root $\zeta$ and a primitive cube root $\xi$. Put $K=\mathbb Q(\zeta,\xi)$. For the actual states $Y_h=y_{h+1}$ retain the next $m$ parities $W_h$ and their number of ones $b_h=r_{h+m+1}-r_{h+1}$. Use the same coordinate $1+4Y_h$ as in [the divided powers](mixed-orders.md). Write
$$
                  5^{j_h}\equiv 1+4Y_h\bmod 2^{m+2},\qquad j_h\in\mathbb Z/q .
$$
This gives a bijection of the $m$-bit labels with the exponents. Indeed $v_2(5^l-1)=2+v_2(l)$ for $l>0$ by repeated squaring and the odd geometric sum. Thus 5 generates the units equal to 1 modulo 4 in this quotient. The parity word records the state modulo $2^m$ bijectively since one common step lowers the valuation of a difference by one. In particular $j_h$ has the same truncated 2-order as $Y_h$, and siblings $w0,w1$ have exponents differing by $q/2$.

For rational finite coefficients $p_h$ put
$$
 a_h=p_h 3^{-r_{h+1}},\qquad
 C_v=3^{-|v|_1}\sum_{W_h=v} a_h,\qquad
 Z=\sum_h p_h 3^{-r_{h+m+1}}\zeta^{j_h}\xi^{1+b_h}.
$$
Here $|v|_1$ counts ones. Words not observed have zero mass. The scaling is by the **terminal** power of 3 of the observation. Suppose $p$ kills the $m$ rows of $e$ as in a derivative detector. Equivalently, for $0\le i<m$,
$$
             \sum_v v_i\,3^{\sum_{j>i} v_j} C_v=0 . \tag{1}
$$
No normalization is needed for the local assertions below.

**Theorem.** In either completion above 3,
$$
        Z\in\mathbb Q_3\quad\Longleftrightarrow\quad Z=0
           \quad\Longleftrightarrow\quad C_v=0\text{ for every }v. \tag{2}
$$
Moreover, for $\delta=\max_{\mathfrak p\mid3}\operatorname{dist}_{\mathfrak p}(Z,\mathbb Q_3)$, with $|3|_3=1/3$,
$$
         \boxed{\quad 3^{-1/2}\max_v|C_v|_3\le\delta\le\max_v|C_v|_3 .\quad} \tag{3}
$$
The two completions must both be tested for this precision statement. For $p$ already normalized on $G$, (2) says precisely when that same list realizes the full product extension.

### Proof

The decomposition group at 3 acts by raising $\zeta$ to powers of 3 and independently conjugating $\xi$. The first assertion follows from simple-root lifting in the unramified extension, the second from the Eisenstein polynomial of $\xi-1$. The order of 3 modulo $q$ is $2^{m-2}$ by squaring $3^2$ repeatedly. Hence the decomposition group has index two, and its fixed field is $\mathbb Q(\sqrt{-2})$ since $\sqrt{-2}=\zeta_8+\zeta_8^3$ for $\zeta_8=\zeta^{q/8}$. These are the usual [local cyclotomic facts](https://openmaths.org/courses/NT-LOC/NT-LOC-12.html). In particular exact rationality in one completion gives exact rationality in both. In the product of the two completions, arbitrary pairs of base-field scalars have the form $c+d\sqrt{-2}$ with $c,d\in\mathbb Q_3$, because the two square roots in $\mathbb Q_3$ are distinct.

Choose such a pair nearest to $Z$ in the two factors. Expand $Z-c-d\sqrt{-2}$ in $1,\zeta,\dots,\zeta^{q/2-1}$ over $\mathbb Q_3(\xi)$. Each coefficient has norm at most $\delta$. Indeed the power matrix on all primitive $q$-th roots has unit determinant at 3 by the Vandermonde product, since their reductions are distinct. All its evaluation values have norm at most $\delta$ by conjugating within the two local fields. In each coefficient $u+v\xi$, $u,v\in\mathbb Q_3$, both components have norm at most $\sqrt3\,\delta$. Write it as $(u+v)+v(\xi-1)$ and use that the two nonzero terms have different valuations modulo one.

Let $M=\sqrt3\,\delta$. For a parent $w$ the original coefficient of $Z$ is
$$
                  \pm\xi^{1+|w|_1}(C_{w0}-\xi C_{w1}). \tag{4}
$$
The sign depends on the choice of sibling representative. The transformation of the two masses to the $1,\xi$ components is integral and invertible at 3. Except at exponents $0,q/8,3q/8$, this bounds both masses by $M$. The remaining labels begin with $m-3$ zeros, by the valuation property of the exponent. Suppress that prefix. The parents $00,01$ occupy the positions $0,q/4$ respectively. The parents $10,11$ occupy $q/8,3q/8$ in some order.

The $\xi$ component at parent $11$ bounds $C_{111}$ by $M$. In (1) at $i=m-2$ only $110$ can remain large, and its coefficient is 1. Thus $C_{110}$ has the same bound. The real-basis component at this parent now bounds $|d|_3$ by $M$, and hence both masses at parent $10$ are bounded by $M$. Equation (1) at $m-1$ bounds $C_{001}$. Finally the $\xi$ component at parent $00$ bounds $C_{000}$, since the expression there is $\pm(\xi C_{000}-\xi^2 C_{001})$. This proves the lower estimate of (3). The upper estimate uses the zero pair of scalars. The exact statement follows.

## 2. Price versus local degree

Let $d=[\mathbb Q_3(Z):\mathbb Q_3]$ and $s=\min(m,\max(3,2+\log_2 d))$. This $d$ is a power of two. In the cyclic subgroup acting by $\zeta\mapsto\zeta^3$ and fixing $\xi$, the $d$-th power fixes $Z$. For $s<m$ it follows that $Z\in\mathbb Q(\zeta_{2^s},\xi)$: when $d\ge2$, $3^d$ generates the units congruent to 1 modulo $2^{2+\log_2 d}$, and for $d=1$ one may use its square. Equation (4) and the cyclotomic basis then show
$$
            C_v=0\quad\text{unless the state is divisible by }2^{m-s}. \tag{5}
$$
Indeed only basis positions divisible by $2^{m-s}$ occur in the smaller field. Both siblings have that divisibility or neither does.

Assume escape and impose $\sum a_hY_h=1$. At $0<t<2$ write $c=\log(2/t)$, $\alpha=\log_2(3/2)$. Subtract the least nonnegative residue modulo $2^{m-s}$ from each $Y_h$ without changing the normalization, by (5). No contribution can remain for $h<(m-s)/\alpha-O_n(1)$ because $Y_h+1\le(n+1)(3/2)^{h+1}$. The remaining absolute contributions are at most the cost $\|p\|_t$ times the tail supremum of $t^h\gamma_h\ll_n(h+1)^{1/3}e^{-ch}$. Thus
$$
       \log\|p\|_t\ge \frac{c}{\alpha}(m-\log_2 d)-O_{n,t}(\log(m+2)).
$$
In particular a detector of price at most $\exp(cm+o(m))$ needs $d\ge2^{(1-\alpha)m-o(m)}$.

**With a limiting growth rate** $\lambda$, that last bound becomes $d\ge2^{m-o(m)}$. In fact $v_2(Y_h)=o(h)$: $v_2(Y_h)=k$ implies $Y_{h+k}=2^{-k}Y_h$ and $k=O_n(h+1)$, so the limiting rate gives $(\log2+\lambda)k=o(h)$. If $m-s\ge\epsilon m$ then every word arising through $h<am$ is eliminated by (5), for any fixed $1<a<1/\alpha$. On eliminated words subtract the least nonnegative residue modulo $2^m$ and leave the others unchanged. All contributions before $am$ vanish, contradicting the cost by the same tail estimate.

## 3. The size of the failure at 3

Assume $\lambda>0$, $d_N=N-o(N)$ for the Hankel ranks of $e$, and a sequence of exact rational detectors with $\|p\|_t\le e^{cm+o(m)}$. Suppose a positive integer $D_m$ makes all $D_m p_h$ belong to $\mathbb Z[1/3]$. Then
$$
                    D_m\,\delta\ \ge\ \exp((\log2+2\lambda)m-o(m)). \tag{6}
$$
To see this, use $\beta=2e^\lambda$ and the [second-value estimate](joint-area.md#7-recovering-a-second-real-value) $\|p\|_\beta=e^{-\lambda m+o(m)}$. At every complex embedding,
$$
 |Z|\le \sum_h |p_h|3^{-r_{h+m+1}}
                       \le \exp(-(\log2+2\lambda)m+o(m)).
$$
For the tail use $3^{-r_j}\le C_\epsilon(\beta e^{-\epsilon})^{-j}$ and interpolate the two norms at $t,\beta$ by Hölder before letting $\epsilon\downarrow0$. By §2 some element $\sigma$ of the decomposition group moves $Z$. The algebraic number $D_m(Z-\sigma Z)$ is nonzero and integral away from 3. Its size at each complex embedding is at most twice the bound above times $D_m$. At both places above 3 the difference before multiplication has norm at most $\delta$ because $\sigma$ fixes the approximating scalars and preserves both places in this abelian extension. The product formula gives (6).

In particular if the only denominator away from 3 is the optimal $2^m$, some class sum in (3) has 3-adic norm at least $e^{2\lambda m-o(m)}$. This is a simultaneous restriction on the **same** coefficients. Arbitrary powers of 3 are allowed by the existing construction, so there is no contradiction. One would need independent control of the degree or the 3-adic discrepancy on detectors with the stated real price. The package has not supplied that control.

## 4. Two fixed Hecke operators

In this section $K$ denotes the cyclotomic field in §1. For $(l,6)=1$ write $\sigma_l$ for the action raising both roots to the $l$th power. At 3 write $\|x\|_{(3)}=\max_{\mathfrak p\mid3}|x|_{\mathfrak p}$. Then
$$
              \delta=\max_{l\in\{19,83\}}\|(\sigma_l-1)Z\|_{(3)}. \tag{7}
$$
Both primes are 3 modulo 8, so each generates the same dyadic subgroup as 3: it has order $2^{m-2}$ by repeated squaring and consists of the residues 1 and 3 modulo 8. At the cubic root, 19 acts trivially and 83 by inversion. Hence together they generate the decomposition group at 3. The displacement of a product is at most the maximum of the individual displacements, by the ultrametric inequality and invariance of the norm. Averaging over that group is integral at 3 because the order is a power of 2. The average is a pair of local scalars and gives one inequality of (7). Subtracting any pair of scalars gives the reverse.

For the [elliptic curve from the Langlands workbench](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/native-toolkit.md)
$$
                      E_*:\quad y^2=x^3+18x^2+48x
$$
the two good-prime traces $a_l=l+1-\#E_*(\mathbb F_l)$ are $a_{19}=2$ and $a_{83}=4$ by [direct counts](check_frontier.py). Let $f$ be its weight-two eigenform by [Breuil–Conrad–Diamond–Taylor, Theorem A](https://math.stanford.edu/~conrad/papers/tswfinal.pdf#page=1). Take the labelled direct sum of the Dirichlet twists by the characters of $\Gamma=\operatorname{Gal}(K/\mathbb Q)$. On the $\chi$ line $T_l$ has eigenvalue $\chi(l)a_l$. This is the ordinary good-prime twist rule. It follows by multiplying the $r$th Fourier coefficient by $\chi(r)$ in the Hecke recurrence, with the character of the twisted form equal to $\chi^2$. One may use the imprimitive twist at modulus $3q$, formed by a finite Fourier combination of rational translates of $f$, since the two test primes avoid $3q$ and the conductor of $E_*$.

Take all embedding values $x_g=gZ$ inside $\overline{\mathbb Q}_3$ for $g\in\Gamma$. Put the coordinate $|\Gamma|^{-1}\sum_g\chi(g)^{-1} x_g$ on the $\chi$ line, using the same embedding for coefficients. This Fourier map and its inverse have norm at most one in the maximum norm since $3\nmid|\Gamma|$. Under it $\sigma_l$ becomes $T_l/a_l$. Consequently (2)–(3) measure exactly whether this vector is fixed, or nearly fixed, by **both $T_{19}/2$ and $T_{83}/4$**. The norm on the direct sum is the coefficient maximum norm in these labelled lines.

### The degree of one Hecke orbit

There is an exact formula with no local-degree estimate needed. Assume some $C_v$ is nonzero. Let $k$ be the smallest truncated order $v_2(Y_h)$ among the classes of nonzero mass, and suppose $s=m-k\ge4$. Then
$$
 \begin{aligned}
  \#\{\sigma_{19}^j Z:j\ge0\}&=2^{s-2},\\
  \dim\operatorname{span}\{(T_{19}/2)^j\widehat x:j\ge0\}
                              &\ge 2^{s-3}. \tag{8}
 \end{aligned}
$$
For the first line all dyadic exponents are divisible by $2^k$. At half the claimed order the dyadic action is multiplication by $1+2^{s-1}$ modulo $2^s$. It changes the sign precisely at the exponents of minimum valuation. Their sum is nonzero by the independent sibling coefficients (4). This proves the exact order. For the dimension claim the cyclic span of $Z$ is defined over $\mathbb Q$. Its minimal polynomial divides $X^{2^{s-2}}-1$ but not $X^{2^{s-3}}-1$, hence contains the irreducible factor $X^{2^{s-3}}+1$ (translate by one and apply Eisenstein at 2). Dimension is unchanged under scalar extension and the Fourier isomorphism. [MarkedHeckeOrbit.dimension](../../lean/Langlands/MarkedHeckeOrbit.lean) checks this rational dimension lower bound on any invariant space containing the vector, given the stated return and non-return. Thus the dimension statement holds even over $\overline{\mathbb Q}_3$.

For example a price $\|p\|_t\le e^{cm+o(m)}$ with a limiting growth rate forces $s=m-o(m)$ by §2 and hence a cyclic span of dimension at least $2^{m-o(m)}$ on **one fixed operator**. Giving the whole labelled family to the source already supplies exponentially many dimensions. The proof does not show that the vector belongs to a bounded family of twists, or identify it with the nonabelian flags at 83 in the [carrier calculation](https://github.com/dleen/langlands/blob/11e3f51fe1c00d1ae17287f6a8fada9c493094ab/results/heisenberg-carrier-bill.md). The bridge is an exact abelian realization with an explicit cost.

## 5. Finite controls

On the terminating trajectory starting at 9, take the states $(8,20,26,14,13,17,11,7)$ in lexicographic order of their three-step words. Use the following two coefficient lists $C$ before dividing by the indicated normalization:
$$
  \frac{(-12,0,1,1,12,0,-1,-1)}{288},\qquad
  \frac{(3,-1,-3,1,0,0,0,0)}{-144}.
$$
They satisfy (1) and $\sum a_h Y_h=1$. Their ratios $\delta/\max|C_v|_3$ are $1/\sqrt3$ and $1$ respectively. This demonstrates both endpoints of (3) on actual observations. The [checker](check_frontier.py) evaluates the displacements with integer coefficient pairs, including the reduction by the uniformizer $\xi-1$.

## 6. A single-prime bound without a growth limit

There are unbounded depths $m$ at which an exact rational detector supported on cuts $0,\ldots,m$ exists with the optimal dyadic allowance $2^m$. At **every sufficiently large depth where such a short detector exists**, even dropping the allowance, its normalized Hecke orbit at 19 has dimension at least
$$
                \boxed{\quad 2^{\,2m/(2+\log_2(3/2))-O_n(1)} .\quad} \tag{9}
$$
This statement assumes escape and makes no rank-density, real price or state-speed hypothesis.

For existence, take $m+1$ a nonsingular leading Hankel size of $e$ modulo two as in [the support argument](label-extension.md#4-a-separation-in-real-cost-and-in-the-length-of-the-formula). The square of $G$ reduces to the same matrix, so the system with right side $w_i=2^{-i}$ is invertible over $\mathbb Q$ and has the claimed dyadic bound.

For necessity, all $Y_h$ through $h=m$ lie strictly between zero and $2^m$ for large $m$ by $Y_h+1\le(n+1)(3/2)^{h+1}$. They are distinct, so no two corresponding masses collide. Let $k$ be the smallest $v_2(Y_h)$ where $p_h\ne0$. In row $k$ of the vanishing equations $Ep=0$, a nonzero summand occurs precisely at a supported observation with $v_2(Y_h)=k$. Thus there are at least two such observations, at $i<j\le m$. They cannot share an even run. More precisely $j\ge i+k$ since the next $k$ valuations after $i$ decrease by one up to the odd state.

Among the first $j+1$ steps from $n$ there are therefore at least $k$ even steps, and $Y_j\ge2^k$. The same edge product used in [the filtered construction](filtered-mark.md) gives
$$
 k\le\log_2 Y_j
     =r_{j+1}\log_2 3-(j+1)+O_n(1)
     \le\alpha(j+1)-(1+\alpha)k+O_n(1).
$$
Here the bounded product follows from the [summable endpoint estimate](joint-sections.md#escape-gives-a-second-point-over-2). Alternatively, a direct elementary bound suffices. Write $Y_i=2^k u$ with $u$ a positive odd integer. Between the cut at $Y_i$ and the cut $k$ steps later, $Y_i+1$ decreases to $u+1\le 2^{1-k}(Y_i+1)$. At every remaining step the state plus one grows by a factor at most $3/2$. Hence $2^k\le (n+1)2^{1-k}(3/2)^{j+1-k}$, with the same conclusion and no analytic input. Now $k\le\alpha m/(2+\alpha)+O_n(1)$ and (8) proves (9).

For comparison, if the state growth rate exists then $k=o(m)$ automatically on these grids, so the exponent in (9) improves to $m-o(m)$. The lower bound in (9) measures the orbit of the supplied vector under repeated application of a single normalized eigenoperator. It is not a lower bound on the number of coefficients in the original detector.
