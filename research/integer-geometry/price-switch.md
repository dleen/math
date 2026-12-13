# Can different local approximations exploit the dyadic saving?

**Answer for a fixed split pair.** A negative sum of error log norms is possible even on a terminating positive seed. It leaves a quantitative lower bound on the retained rank. This tests the alternative approximations proposed in [the marked tensor note](marked-tensor.md#the-genuine-missing-step). The argument is for the split pair there, with $m$ independent marked rows. In the [joint area problem](joint-area.md) the marked output has rank one, so the bound must not be imported into that problem without a new argument.

## 1. Many positions

Take the pair $U=X-2^dY$, $C=X$ from [the row construction](marked-tensor.md#1-a-test-that-works-on-a-single-escaping-section) with $m$ rows, $d\ge m$ and the integral splitting over $\mathbb Z[1/3]$. Put $k$ factors at row site $A$ and column site $T$, and label a set $S$ of $j$ marked positions at $M$, $1\le j\le k/2$. In each label use $C$ on those positions and $U$ elsewhere, with optional scalar weight $3^{b_S}$ for any integers $b_S$. Call this tensor $Z$. Flatten against $T$. The rank is $N=m^k\binom{k}{j}$ by independence of the two row lists over $\mathbb Q$.

At each rational place take an approximation $Y_v$ of flattening rank $r_v<N$. Write $F_v$ for the Frobenius norm at infinity and the maximum entry norm at finite places. For a finite menu of rational alternatives,
$$
       \prod_v F_v(Z-Y_v)<1\quad\Longrightarrow\quad
                    r_\infty+r_3\ge N/m . \tag{1}
$$
For identical label weights the conclusion strengthens to $\max(r_\infty,r_3)\ge N/m$.

Use an orthogonal decomposition at infinity and a basis change in $\mathrm{GL}(\mathbb Z_p)$ at each finite place to put the span of $U$ on the first $m$ coordinates. The latter is possible by diagonalization over the valuation ring after clearing denominators. Let $V_v$ be the projection of $C$ onto the remaining coordinates. Write $\Delta_v$ for the Euclidean or maximum norm of the maximal minors of a full-row-rank matrix. Then
$$
       \Delta_v(U)\Delta_v(V_v)=\Delta_v([U;C]).
$$
Indeed all first $m$ columns are required in a nonzero full minor in these coordinates.

Project onto column sectors with exactly $j$ complementary factors. These projections are contractive, and the surviving blocks for distinct $S$ use disjoint rows and columns. Their nonzero singular values, before label weights, are products of $k-j$ singular values of $U$ and $j$ of $V_v$, using absolute values of the invariant factors at a finite place. Partition the $m^k$ index tuples by cycling all $k$ indices simultaneously modulo $m$. Each orbit has $m$ members and geometric mean
$$
         D_v=\left(\Delta_v(U)^{k-2j}\Delta_v([U;C])^j\right)^{1/m}.
$$
Hence at least $m^{k-1}$ directions in each block have size at least $|3^{b_S}|_v D_v$. The error of a rank-$r$ approximation dominates the $(r+1)$-st singular value in decreasing order. Restrict to the span of the largest $r+1$ directions and take a unit vector killed by the approximation. This works over the nonarchimedean completions using diagonalization and the maximum norm as well.

At 2 all projected singular values have size $2^{-dj}$ since $[U;Y]$ splits and $C=U+2^dY$. At other primes except 3 they have size 1. These are precisely $D_v$. At infinity and 3, discard a label if its threshold exceeds the error norm. At most $r_v/m^{k-1}$ labels can be discarded by the singular-value count. If the rank sum in (1) were smaller than $N/m$, one label would remain at both places. Its two weights cancel. For identical weights it suffices for one label to remain separately at each place. Finally $\prod_vD_v\ge1$ by applying the rational product formula to one nonzero maximal minor in each of $U$ and $[U;C]$. Here $k-2j\ge0$ is essential. This proves (1).

### Conditional geometric interpretation

Under the rules of [the tensor comparison manuscript, §9](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf), with width $w$ on the three sites, a tensor $Y$ in this layout with flattening rank $r>0$ satisfies
$$
                       H(Y)\ge H(Z)-w\log(N/r).
$$
Here is a proof over the same characteristic-zero field. At $T$ retain a basis of $r$ columns, echelonized on row-label pairs ordered lexicographically. Assign distinct additive integer weights to the pairs in this order. Scale each basis column by the inverse monomial of its leading weight and scale rows and labels by their respective monomials. All powers are nonnegative in the output. The constant coefficient is a coordinate tensor on the $r$ pivot pairs with distinct $T$ labels. Its price is at most $H(Y)$, because on the $q$-th tensor power one can interpolate the constant coefficient using $O(q)$ nonzero scalar evaluations. The sum rule costs $O(w\log(q+1))$ before division by $q$.

On the $q$-fold grid, independent permutations of the row and label alphabets move that subset of size $r^q$ transitively in the sense that each point has the same chance of coverage. Taking $\lceil(N/r)^q(1+q\log N)\rceil$ random translates gives expected uncovered count below one. Choose a cover, retain a single representative of each point at $T$, and map to the full grid by an ordinary sum of local restrictions. The full grid is locally equivalent to $Z^{\otimes q}$ since the flattening has full rank. Apply the sum rule and divide by $q$. Thus a negative-error choice leaves some approximation within $w\log(2m)$ of the original price, independently of the number of positions. This is a bound on the available gain. It does not assert the other hypotheses of the manuscript's placewise choice proposition.

## 2. A switch that actually saves norm

For seed $7$, take $m=d=2$ and $h=1,\ldots,4$. Directly from the section,
$$
 243U=\begin{pmatrix}-9&-6&-3&0\\-6&-3&0&-2\end{pmatrix},\qquad
 243C=\begin{pmatrix}459&234&117&60\\234&117&60&30\end{pmatrix}.
$$
The determinant of $[X;Y]$ is $3^{-16}$. Use one marked position and equal weights. At infinity in one label block let the **error** be the orthogonal projection onto the row-index direction formed as the tensor product of $(-1,2)$ at the marked slot and $(-3,5)$ at the others. At 3 use as error just the first coordinate row of a label block. In each case the approximation is what remains, of rank $N-1$. At 2 approximate by $U$ everywhere, retaining the label index. At other places take the zero approximation.

The real squared directional norms of $C,U$, respectively, times $81^2$ are $2,199/306$. The 3-adic error has norm $81^k$. At 2 the difference has norm $1/4$ by the split basis. At the remaining primes the error norm is one. Hence
$$
            \prod_v F_v(Z-Y_v)=
            \frac{\sqrt2}{4}(199/306)^{(k-1)/2}.
$$
This tends to zero exponentially, but the permitted geometric price loss at infinity and 3 is at most $w\log(N/(N-1))$. The example refutes an unconditional nonnegative error bound for all rank-lowering switches. It does not contradict the geometric price estimate.
