# What it costs to identify a marked shift

**Result.** Moving the label from the sum of two coordinates to a row permits an exact local test. Its obstruction over $\mathbb Z[1/3]$ is the principal ideal $(2^d)$ for a displacement $d$. On tensor powers the same exponent occurs in every new invariant factor in one flattening. The geometry can now distinguish arbitrarily many positions at fixed width. This local gain still has to be paid for globally.

The starting point is the actual Lean source at OpenAI/math revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. [MarkedTensor](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/MarkedTensor.lean) places a position label at $M$. [FocusDefs](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/FocusDefs.lean) copies it to $A,T$. [FocusAct](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/FocusAct.lean) and [FocusSpec](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Cost/FocusSpec.lean) specify a local operation and its two errors. I used these files as mathematical specifications. The two local Lean modules below import only Mathlib. The OpenAI build and comparison theorems have not been verified here.

## 1. A test that works on a single escaping section

Use the coefficients in [marked-volume.md](marked-volume.md). Work over $\mathbb Z[1/3]$. Fix $d\ge m\ge1$ and a common finite set of column indices $h$. At the $m$ rows $0\le a<m$ write
$$
 X_{ah}=\gamma_{a+h},\qquad Y_{ah}=\gamma_{a+d+h},\qquad
 C=X,\qquad U=X-2^dY.
$$
In particular $U_{ah}=\sum_{i<d}2^i f_{a+h+1+i}$. This is a finite interval of the original section and $C$ is its marked divided difference. The row $a$ is at $A$ and $h$ is at $T$.

**Splitting.** On escape, arbitrarily late finite column sets can be chosen with
$$
 XL=YR=I_m,\qquad XR=YL=0. \tag{1}
$$
To see this, take all $d+m$ consecutive rows of $G$. At every residue characteristic other than 3, its reduction is nonrational. A rational reduction would make $SF=(1-2S)G$ rational and hence its support eventually periodic. This contradicts escape as in [the column argument](shift-lift.md#1-formal-density-with-all-integer-primes-retained). The tail columns thus span modulo each maximal ideal. The maximal minors generate the unit ideal, so a finite set already gives a right inverse over $\mathbb Z[1/3]$. Select the two disjoint groups of rows. No bound on the largest column is used here.

**Exact cost.** For any nonempty row set satisfying (1), the set of multipliers $b$ for which a column operation $D$ satisfies
$$
                  UD=0,\qquad CD=bC
$$
is exactly $(2^d)$. Indeed $D=(2^d L+R)X$ works for $b=2^d$. Conversely $bX=2^d YD$, so multiplication by $L$ gives the divisibility. This is [MarkedRowDecoder.exact_ideal](../../lean/Langlands/MarkedRowDecoder.lean) over any commutative ring, with the scalar as a parameter.

At a prime other than 2 and 3, divide by $2^d$ and get a perfect local test with a single operation at $T$. For a packet of size $B$ one can take the wire of size $B$ itself, use the identity on the packet at $A$, and apply this decoder at $T$. At 2 the two inputs coincide after reduction. Even over the dyadic field, a test normalized to return $C$ must have maximum entry norm at least $2^d$, attained by the displayed construction. This conclusion uses the integrality of (1) at 2.

The nearest-row case $d=1$ also works for arbitrary $m$ with one extra bit sent from $A$. Use all $m+1$ consecutive rows and split the tests according to $a\bmod 2$. Inside each color the pairs $(a,a+1)$ are disjoint. Run the corresponding column operation with a wire of size $2B$. This yields multiplier 2 for the whole test.

## 2. A calculation on all tensor powers

Use $d\ge m$ again. Take $k\ge2$ factors, with $C$ at position $i$ and $U$ at the others. Put the label $i$ at $M$. Call the resulting tensor $Z_k$, and write $Z_k^0$ for the tensor with $U$ everywhere and the same, now constant-amplitude, label leg.

Over a field of characteristic different from 2 where (1) holds, the $2m$ rows of $U,C$ are independent. By an invertible change at $T$ and removal of unused coordinates they are two disjoint standard lists. The $T$ index of a supported term now contains the row word and the unique position $i$. Reindexing it gives
$$
 Z_k \simeq I_{m^k}^{A,T}\otimes I_k^{M,T},\qquad
 Z_k^0 \simeq I_{m^k}^{A,T}\otimes {\bf1}^M.
$$
Thus under the geometric price rules of [The abc conjecture, §9.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf), the increase is **exactly** $|MT|\log k$. In contrast $Z_k-Z_k^0$ is divisible by $2^d$. Here price statements are conditional only on the indicated price rules. The tensor identities are ordinary linear algebra.

There is an integral refinement. Flatten with $T$ on one side and $A,M$ on the other. The nonzero invariant factors over $\mathbb Z[1/3]$ are

| Factor | Multiplicity |
| --- | ---: |
| $1$ | $m^k$ |
| $2^d$ | $(k-1)m^k$ |

Indeed, the rows of $U,Y$ together are a split list by (1) and a triangular basis change. Complete to a basis over the PID. For each fixed row word the $k$ marked rows in this basis are $u+2^d v_i$, where $u$ is the all-$U$ word and $v_i$ has one $Y$. Distinct row words occupy disjoint coordinates. Subtract the first row from each of the others. The differences $v_i-v_1$ extend to a basis and the first row has a unit pivot. This proves the table. In particular repetition preserves the contact order and multiplies the number of affected directions.

### The genuine missing step

The dyadic saving and the price increment can both be large. The placewise choice result in [§9.2, Proposition 9.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) needs a **negative weighted sum** of error log norms together with positive-part budgets. Using $Z_k^0$ as the approximation everywhere cannot do it. A single nonzero entry of $Z_k-Z_k^0$ already has weighted log sum zero by the product formula. Furthermore at every prime away from 2 and 3 the normal form survives reduction. A smaller-price approximation there cannot have strictly negative error log norm, by the reduction argument in §5. The open construction concerns different approximations at infinity and at 3, with all changes of coordinates charged. In particular (1) supplies no size bound at those places. [The real cost of testing a whole string of rows](dual-marker.md) makes this issue quantitative.

## 3. Why the location of the label matters

The original attempt used $a+h$ as a separate, untouched index $r$. In the product-coordinate version of the Lean test the output on an array $Z$ is
$$
 {\cal A}(Z)_{a,r,t,b,c}=\sum_{v,h} f(a,b,v)g(t,c,v,h)Z_{a,r,h}.
$$
Any multiplier on $r$ commutes with this operation. Write $E_U={\cal A}(U)$ and $E_C={\cal A}(C)-C\otimes I_B$. If $d(r)U=p(r)C$ then
$$
              d E_U-p E_C=(pC)\otimes I_B . \tag{3}
$$
This is [MarkedShiftTensor.overlap](../../lean/Langlands/MarkedShiftTensor.lean). For example, with $U=f_r {\bf1}_{a+h=r}$ and $C=\gamma_r{\bf1}_{a+h=r}$ take $p$ to be the indicator of the nonzero support of $f_r$ and $d=-p(r)y_{r+1}$. These satisfy the equality, including the zero slots. Over characteristic zero any overlap forbids an exact test. With a geometric price $H$ on the three sites of width $w$, the ordinary sum rule gives
$$
 \max(H(E_U),H(E_C))\ \ge H(pC)+|AT|\log B-w\log 2 .
$$
This conclusion is for a price monotone under arbitrary local linear maps with the sum and product rules. A one-sided residue estimate is a separate hypothesis in the upstream Lean development.

### Separating only the holes

Take a full rectangle of pairs $(a,h)$ tagged by $a+h$. Put nonzero entries of $C$ only at the holes of $U$, filling every hole. Write $M_{ah}=1$ on holes and 0 elsewhere. An exact test on $Z=U+C$, evaluated at $t=h$, gives
$$
 \sum_v f(a,b,v)g(h,c,v,h)=M_{ah}\delta_{bc}.
$$
At fixed $a,r$ there is just one input row, so its nonzero value cancels. This factors $M\otimes I_B$ through the wire. The minimum wire dimension over a field is exactly $B\operatorname{rank} M$. The lower bound follows from matrix rank. Conversely factor $M=LD$ through its rank and use the wire $(j,b)$ with kernels $L_{aj}$ and $D_{jh}$, preserving $t=h$ and copying the packet. The [local Lean file](../../lean/Langlands/MarkedShiftTensor.lean) checks isolation, the factorization, the full-row-rank lower bound and the converse from any given factorization.

On escape, at any fixed number of rows, sufficiently many columns make the hole mask full row rank over every field simultaneously. A dependence on an infinite tail would give a recurrence for the binary sequence, hence a deterministic continuation on finitely many words and eventual periodicity. This argument works over any field. The integer maximal minors therefore generate the unit ideal, already on some finite rectangle. Thus moving to the holes alone still makes the wire cost grow with the row count.

## 4. A second test of the sum label, by folding

Let $m$ be odd and $S\subseteq\{m-1,\ldots,2m-2\}$ have $s>0$ elements. Take coefficients $c_r$ that are units at a chosen dyadic place. The tensor in question is
$$
 T=\sum_{r\in S} c_r\sum_{a=0}^{m-1}
        e_a\otimes e_{r-a}\otimes e_r.
$$
One may translate the time window when choosing the $c_r$ from the nonzero $f_j$. In characteristic zero its tensor rank is at most $3m-2$. Indeed this is the coefficient tensor of multiplication of polynomials of degrees at most $m-1,2m-2$, followed by selection and rescaling of outputs. Evaluate and interpolate using $3m-2$ distinct points. In geometric price this gives $H(T)\le w\log(3m-2)$ by restriction of a shared diagonal.

In the residue field fold the second leg modulo $m$. Over a fixed finite extension containing a primitive $m$-th root $\zeta$, apply the same Fourier matrix on both input legs. The geometric sum over $a$ leaves only equal frequencies. Up to an invertible scalar the result is
$$
        \sum_{j=0}^{m-1} e_j\otimes e_j\otimes
                  \left(\sum_{r\in S}\overline c_r \zeta^{jr}e_r\right).
$$
The first $s$ third-leg vectors are independent by the Vandermonde determinant. Project to those frequencies and change basis on the third leg to extract a shared diagonal of size $s$.

Consequently if $T=E+Y$ and $E$ vanishes in this reduction, §5 gives
$$
 H(T)-H(Y)\le w\log((3m-2)/s).
$$
For $s\ge m/2$ this is below $w\log 6$. The loss allowed in the conclusion of Proposition 9.3 of the manuscript is $w\log(3/(2^\alpha-1))$ with $\alpha<1/2$, strictly larger. Thus **this particular dense tensor cannot contradict that conclusion via a dyadic saving**, even with every other place favorable. The Lean [height menu](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Menu.lean) has its own integral hypotheses and toll. We have used the paper's constant only for the paper's test.

Dense windows are relevant. If a positive orbit avoids 1, the shortcut ratio is at most $11/7$ at odd states and $1/2$ otherwise. Since $y_j\ge1$, the lower limiting fraction of odd departures is at least $1/\log_2(22/7)>1/2$. In particular arbitrarily long odd-length prefixes qualify.

## 5. Transferring a residue restriction at a fixed prime

Here is the precise input needed for the two price comparisons above. Assume the geometric and finite-place rules of [§9, Theorem 9.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) over a totally imaginary number field. Equivalently for this deduction one can assume the price rules in [Defs](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean) and the availability for every $t>0$ of a [Sample with its upper bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/ProductFormula.lean) for the **same** cold price. A singleton place set and the integral scalar 1 suffice to request such a sample under ProductFormulaAt. This argument concerns one-sided bounds. It does not assume exact recovery of every geometric price in fixed characteristic.

Suppose $Y$ is locally integral and its reduction restricts to a standard diagonal or a product of wires $D$, possibly over a finite residue extension of degree $b$. Take power $j$ first. The same extension suffices. Expand each of the three restriction maps in a basis of that extension. Apply a ground-field linear functional taking 1 to 1 to the output entries. This recovers $D^{\otimes j}$ by an ordinary sum of at most $b^3$ ground-field restrictions of $\overline Y^{\otimes j}$, since each scalar weight can be put on one leg. Lift the maps and weights integrally at the place.

The lifted sum differs from $D^{\otimes j}$ by an error with entries in the maximal ideal. At fixed $j$ its thermal price tends to $-\infty$ as $t\to\infty$, uniformly over samples. Expand it in coordinate tensors and use the scalar rule $t\log|x|_v$ and the ordinary sum rule. Each lifted summand costs at most $j H(Y)$ by local monotonicity and the sample upper bound on integral inputs. The finite-place price of $D^{\otimes j}$ is exactly $jH(D)$ by the direct sum and product rules. Taking the soft sum with the error and letting $t\to\infty$ gives
$$
           jH(D)\le jH(Y)+3w\log b .
$$
Now let $j\to\infty$. This proves $H(Y)\ge H(D)$ without any claim of uniformity in the power or of a residue price on all tensors.

[Exact checks](check_marked.py) cover the row decoder, invariant factors, determinant bounds and the finite-field folding calculation. They are independent of the price axioms.
