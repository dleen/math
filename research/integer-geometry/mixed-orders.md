# One high-rank window at all orders, and the cost of mixed products

**Written result.** The same binary Hankel square gives short formulas for a list of pure powers at every order. Passing to arbitrary products on a shared observation can require a much longer interval of cuts, even allowing an extra linear dyadic expenditure. The [label interpolation lemma](label-extension.md#3-recovering-the-full-price-with-few-factors) brings this separation down to orders logarithmic in the depth.

## 1. A single pair of observed coordinates

On a hypothetical escape use
$$
 Y_h=y_{h+1},\quad T_h=3^{-r_{h+1}},\quad
 A_j(h)=\gamma_{h+j}/T_h,\quad
 U_h=T_h(4Y_h+1).
$$
The shortcut edge, with **either** parity, gives
$$
 U_{h+1}=T_h(2Y_h+1),\quad U_h-U_{h+1}=2\gamma_h,\quad
 2U_{h+1}-U_h=T_h .
$$
In particular the functions $U_{h+j}/T_h$ for $0\le j\le m+1$ span exactly the linear space of $1,A_0,\ldots,A_m$. For the converse inclusion use
$$
 E_j=A_j-2A_{j+1}=e_{h+j}/T_h,\qquad
 T_{h+j}/T_h=1+2\sum_{i<j}E_i,
$$
and the formula for $U_{h+1}$ for the final shift. Relative to a fixed length-$m$ label, $A_j$ for $j\le m$ is affine in $Y_h$ with slope $2^{-j}$.

For order $b\ge1$ the mixed task asks for finite rational weights $\lambda_h$ extracting the common coefficient of $Y_h^b$ on every product of $b$ elements of this space. Lower degrees can be padded by ones. This is a divided derivative. On the restricted list of pure powers of the displayed generators the task becomes, with $p_h=\lambda_h/T_h^b$,
$$
             \sum_h p_h U_{h+j}^b=4^b 2^{-bj}\qquad(0\le j\le m+1). \tag{1}
$$
Here "pure" means only this list. Allowing powers of arbitrary linear combinations in characteristic zero would already span the mixed task by polarization.

## 2. One binary minor serves all orders

Put $\kappa_b=1$ for odd $b$ and $\kappa_b=2+v_2(b)$ otherwise. Define
$$
 D^{(b)}_h=(U_h^b-U_{h+1}^b)/2^{\kappa_b}.
$$
These entries belong to $\mathbb Z[1/3]$, and their reductions are $Y_h\bmod 2$ for odd $b$ and $Y_{h+1}\bmod 2$ for even $b$. For odd powers the geometric sum of the two odd units is odd. For the first square the normalized difference is $T_h^2Y_h(3Y_h+1)/2$, with parity precisely that of $Y_{h+1}$. Thereafter squaring two odd squares contributes one more factor of 2 with unit quotient.

Take $L=m+1$ and let $s\ge4L+1$ be a nonsingular leading Hankel size of $(Y_h\bmod 2)$. There are unbounded such $s$ on escape by [the binary argument](label-extension.md#4-a-separation-in-real-cost-and-in-the-length-of-the-formula). The $s$ square of $D^{(b)}$ has rank at least $s-1$ in every order by retaining the overlapping rows in the shifted case.

**Local price of (1).** The minimum exponent $a$ with $2^a\lambda_h\in\mathbb Z_{(2)}$ for all $h$ is exactly
$$
                         a_{\rm pure}=(m-1)b+\kappa_b .
$$
The last two targets in (1) differ by a number of valuation $-(m-1)b$. Every input difference is divisible by $2^{\kappa_b}$. For sufficiency, transform to the first row and the $L$ normalized row differences. On cuts $0,\ldots,s$ the first reduces to the constant one and the others to consecutive shifts of the binary sequence, with an offset of 0 or 1. These rows are independent modulo 2. A dependence with a constant term, differenced once in the column direction, would give a nonzero relation among the first $L+2$ rows of the nonsingular binary square unless all nonconstant coefficients were zero. The constant must then vanish as well. Thus an odd minor solves the scaled system, since all transformed targets are integral at 2 with this allowance.

**A separate height bound.** There is a rational solution of (1) on cuts less than $2s+1$ with log maximum numerator size and log common denominator $O_n(bs)$. This claim does not prescribe the minimum 2-denominator simultaneously.

Choose $4L$ independent columns in the first $s$ square of $D^{(b)}$. There exists an integer combination $r$ of these columns' indices, meaning a polynomial $r(S)$ supported there, such that $W=r(S)D^{(b)}$ vanishes on the first and last $L$ rows of this square and is nonzero somewhere between. Indeed after multiplying by a common $3^{O(bs)}$, the $2L$ prescribed rows have integer entries of size $\exp(O_n(bs))$, by the edge equation. If that size is at most $M$, lists of coefficients in $\{0,\ldots,J\}^{4L}$ have at most $(8LMJ+1)^{2L}$ images. Take $J>8LM+1$ and subtract a colliding pair. Independence ensures nonzero middle output.

Let $V(X)=\sum_{h<s}W_hX^h$ and let $v$ be its order at $z=2^b$. For $0\le j\le L$,
$$
               \sum_{h<s-L}W_{h+j}X^h=X^{-j}V(X).
$$
Taking the coefficient of $(X-z)^v$ gives $z^{-j}$ times the same nonzero number $c_v$ on every row. Therefore a solution in the shift variable $Z$ is
$$
 p(Z)=\frac{4^b}{2^{\kappa_b}c_v}
   (1-Z)r(Z)\sum_{v\le h<s-L}\binom hv z^{h-v} Z^h .
$$
The binomial terms, the common clearing power of 3 and the numerator of the nonzero $c_v$ all have logarithmic size $O_n(bs)$. Returning to $\lambda_h$ preserves this bound.

## 3. An arithmetic lower bound for the mixed task

Let $H$ be one plus the last nonzero cut. Write
$$
 k=\max(1,\lfloor\log_2 N\rfloor),\qquad
 N=\#\{W_h:0\le h<H\},\quad
 K=\left\lceil\frac{H}{\lfloor m/2\rfloor+1}\right\rceil ,
$$
where $W_h$ here denotes the length-$m$ binary label as in the label note. Write $a$ for the least nonnegative integer with every $2^a\lambda_h$ integral at 2. If $b\ge k$ and $d=b-k+1$, then
$$
 \boxed{\quad a\ge mb+\max\left(v_2(b!),\
                  \max_{q\ge1,\ q\in\mathbb Z} q(d-Kq)_+\right).\quad} \tag{2}
$$
Here the factorial bound alone holds at every positive order.

**Selection on the actual support.** The values of $E_j$ are constant within each class and reduce to the $j$-th binary coordinate. The recursive isolators in [the interpolation lemma](label-extension.md#3-recovering-the-full-price-with-few-factors) work over $\mathbb F_2$ since they use no division. Hence degree-$\le k$ monomials in the $E_j$ have an evaluation matrix with an $N$-rowed odd minor on the $N$ observed words. Inverting that minor gives exact selectors $I_w$ over $\mathbb Z_{(2)}$ of degree at most $k$ on this support. Each selector is constant in $Y$ within **every** word, including those omitted from the support. This is where the number of observations replaces the number of possible labels in the degree bound.

**Congruence inside one class.** Partition the first $H$ observations into $K$ intervals as in the definition. In any interval all but at most $q$ occurrences of word $w$ have a later occurrence in the interval at distance at least $q$. For every such occurrence the next $q$ symbols after its word are fixed, independent of the interval. Indeed a displacement $p$ is a period of $w$ with $q\le p\le m/2$. The next symbols are $w_{m+j-p}$ for $0\le j<q$ using zero indexing. For two such periods $p,p'$ these symbols agree by comparing both to $w_{m+j-p-p'}$. Consequently all but at most $Kq$ observations in this class share their next $q$ symbols and their $A_m$ values are congruent modulo $2^q$. The scaling $T_{h+m}/T_h$ is the same odd unit throughout the class.

If $d>Kq$, choose for this class a monic polynomial $Q_w$ of degree $d$ with a root at every exceptional $A_m$ value, filling the remaining roots from the common residue class. If all points are exceptional, include all of them and fill arbitrarily with integral roots. Its values have valuation at least $q(d-Kq)$. In the mixed space test
$$
 A_m^b-\sum_w I_w\big(A_m^b\bmod Q_w(A_m)\big),
$$
where the remainder is taken in one polynomial variable before evaluation. The degree is at most $k+d-1=b$ and the subtracted terms have zero top coefficient since the selectors are classwise constant and $d-1<b$. The common top coefficient is $2^{-mb}$. Every tested value has valuation at least $q(d-Kq)$, proving that part of (2). The monic falling factorial of $A_m$ gives the other part, since $A_m$ is 2-integral and the product of $b$ consecutive 2-integral arguments is divisible by $2^{v_2(b!)}$ by counting residues at each power of two.

## 4. Consequence at logarithmic order

Fix $C>0$ and $\epsilon>0$. For $m$ large and $b\ge(1+\epsilon)\log_2 m$, any mixed formula with $a\le mb+Cb$ must satisfy
$$
 H\gg_{\epsilon,C} bm,\qquad
 \log^+\mathcal R+\log D\gg_{n,\epsilon,C} b^2m,\qquad
 \mathcal R=\sum_h|\lambda_h|(3^{r_{h+1}}\pi^{-h})^b ,
$$
where $D$ is a common positive integer denominator and $\pi=\sqrt3$.

For the first bound we can assume $H<bm$. Then $k\le\log_2(bm)+1$ and $d\gg_\epsilon b$ uniformly, since $\log b=o(b)$. If $K>d/4$ the result follows immediately. Otherwise $q=\lfloor d/(2K)\rfloor$ gives $q(d-Kq)\ge d^2/(8K)$. Equation (2) forces $K\gg_{\epsilon,C} b$. For the second bound, the last nonzero weight is at least $1/D$ in magnitude. The distinct-state estimate in [the joint calculation](joint-area.md#4-a-volume-estimate-that-retains-the-direction-of-a-polynomial) gives $3^{r_{h+1}}\pi^{-h}\gg_n (2/\pi)^h/(h+2)^{1/3}$.

For comparison take $m=\lfloor(s-1)/4\rfloor-1$ at the binary nonsingular sizes of §2. At the **same depths**, the pure list has a formula of length $O(m)$ at its exact minimum dyadic exponent, and separately another formula of length $O(m)$ with $\log^+\mathcal R+\log D=O_n(bm)$. Mixed products require the larger bounds above under the stated dyadic budget. The pure lists alone cannot be substituted for the mixed ones. This comparison is conditional on escape and gives no upper construction for mixed products.
