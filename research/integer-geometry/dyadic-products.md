# Recovering products from one extra dyadic digit

This note gives a finite transfer in the direction missing from [the mixed-order calculation](mixed-orders.md). Its hypothesis concerns a finite periodic continuation of the binary prefix. Its conclusion concerns the original weighted shifts over the rationals. No periodicity of the actual orbit is assumed. The transfer retains one digit after division.

## 1. A finite statement

Use $Y_h=y_{h+1}$, $\epsilon_h=Y_h\bmod 2$, $T_h=3^{-r_{h+1}}$, $e_h=(T_{h+1}-T_h)/2$. Suppose $\epsilon_0,\ldots,\epsilon_{2s-2}$ agree with a binary sequence of odd period $P$ with Fourier expansion
$$
       \epsilon_h=c_0+\sum_{\alpha\in A}c_\alpha\alpha^h
               \quad\text{in }\overline{\mathbb F}_2,
$$
where $A$ comprises its nonconstant frequencies with nonzero coefficients. It is stable under squaring. Suppose all products of subsets of $A$ of size at most $b\ge1$, including the empty product, are distinct. Write $N_b=\sum_{j=0}^b\binom{|A|}{j}\le s$.

Then for any product $M_h$ of at most $b$ of the labels $\epsilon_{h+i}$ with offsets $0\le i<s$, there are a bit $c$ and integers $0\le p_i<2^b$ with
$$
          2^{b-1} M_h \equiv 2^{b-1} c+
              \sum_{i<N_b}p_i e_{h+i}\pmod{2^b}, \qquad 0\le h<s. \tag{1}
$$
The same coefficients work with $E_i(h)=e_{h+i}/T_h$ because $T_h$ is odd in the local ring. In particular the rational Hankel rank of $(e_{h+i})_{h,i<s}$ is at least $N_b-1$.

## 2. Why the digit survives

Continue the bits periodically for the proof and extend $T$ by its actual law $T_{h+1}=(1-2\epsilon_h/3)T_h$. Work in an unramified extension of $\mathbb Z_2$ containing the lifts of the $P$th roots of unity. The odd period makes Fourier inversion integral. Write $W$ for the number of ones in the period and choose the odd unit $u$ with $u^P=3^{-W}$ by simple-root lifting. The following sequences are periodic and integral:
$$
 t_h=u^{-h}T_h,\qquad x_h=(t_h-1)/2,\qquad g_h=(t_h^2-1)/8 .
$$
The identities
$$
 x^2+x=2g,\qquad
 (u^2S-1)g=(1-u^2)/8-\epsilon(1+8g)/9
$$
follow by expanding the square before reducing.

Let $d(q)$ be the shortest length of a product of frequencies in $A$ representing $q$, infinite if absent. A shortest list has no repetitions since squaring preserves $A$, and $d(q^2)=d(q)$. For $f=\epsilon,g,x$, each coefficient visible modulo $2^k$ has $d(q)\le k$. For $\epsilon$ start with the binary Fourier expansion. In the square $\epsilon^2=\epsilon$, a diagonal term keeps the same frequency degree and doubles the coefficient valuation. A cross term of valuations $a,c$ costs $a+c+1$ and has degree at most $(a+1)+(c+1)$ by induction. This proves the assertion at every precision. The equation for $g$ gives it next, since $u^2q-1$ is a unit for a nonconstant frequency and the product $\epsilon g$ gains three powers of two. Finally reduce $u(1+2Sx)=(1-2\epsilon/3)(1+2x)$ modulo 4 to get the initial step for $x$. Then use $x=2g-x^2$ and the same square argument for higher digits.

For a subset $I$ of size $1\le j\le b$ let $q_I$ denote its product. With the usual identification of roots and their reductions,
$$
               2^{1-j}\widehat x(q_I)\bmod2
                   =\prod_{\alpha\in I}\frac{c_\alpha}{\alpha-1}. \tag{2}
$$
The initial step follows from the displayed transition modulo 4. At degree $j\ge2$, $2g$ and the diagonal square term vanish modulo $2^j$. The cross terms surviving after division by $2^{j-1}$ come exactly from partitions of $I$ into two nonempty unordered parts. Indeed degrees must add to $j$, no repeated factor can occur and the representation of length $j$ is unique by hypothesis. Each partition contributes the same product by induction. Their count $2^{j-1}-1$ is odd, proving (2).

Now $u^{-h} e_h=(uS-1)x_h+(u-1)/2$. The multiplier at any nonconstant frequency is a unit. Thus the exact coefficient valuation there is $j-1$ for each $q_I$ above, and all frequencies of degree greater than $b$ disappear modulo $2^b$. The constant coefficient need not be a unit.

## 3. Interpolation and its limit

Expand $M$ in the binary frequency basis, lift its coefficients and multiply by $2^{b-1}$. At each nonconstant visible frequency divide this target by the corresponding coefficient of $u^{-h}e_h$, an integral quotient by (2). Interpolate a polynomial on the nodes $u q_I$ with those values and value zero at $u$. Its degree is below $N_b$ by the unit Vandermonde determinant. Applying it to $e$ leaves only the constant target to be added, since $2^{b-1}u^h\equiv2^{b-1}\bmod 2^b$. Project to the coefficient of 1 in an integral basis over $\mathbb Z_2$ containing 1 and take integer residues. This proves (1) including its range, since all used indices are below $2s-1$.

Over the residue splitting field, shifts of the binary sequence together with 1 span each single frequency by Vandermonde inversion. Products span the $N_b$ displayed characters, which are independent through $s$ observations. Rank descends to $\mathbb F_2$ by minors. Divide (1) by $2^{b-1}$ to get locally integral columns in the rational span of 1 and the weighted cuts whose reductions span the mixed products. An odd minor proves the rational lower bound.

For example, take the trace sequence from a primitive root of order $2^r-1$ over $\mathbb F_2$. Its frequencies are the successive squares of that root, so the condition holds for $b<r$ by binary expansion. Already order two can require rational rank $r(r+1)/2$ on a prefix of binary rank $r$. This example describes permitted finite prefixes. The argument does not put a fixed escaping source in this spectral family. Nor does it identify the resulting rational columns with the exact products beyond the recovered digit.

[Exact finite checks](check_frontier.py) use local diagonalization modulo powers of 2 to test the mixed target columns for trace sequences in binary dimensions 3 through 6.
