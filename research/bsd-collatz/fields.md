# Point ranks over the fields in Papers 05, 15, 38, 40 and 41

20 December 2026 · Written deductions for review, conditional on the specified external inputs. See the [single-orbit calculation](README.md) for the separate rational CM twists.

## Which theorem applies?

For the non-CM curve $E:y^2-18xy+1950y=x^3$ in [Paper 05](../../preprints/05-cubic-rank-gains-collatz/paper.tex#L65-L112), the decisive input is the [companion corollary on descent after base change](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L1395-L1412). For every number field $K$ it gives
$$
 \operatorname{corank}_{\mathbb Z_3}\mathrm{Sel}_{3^\infty}(E/K)
 =\operatorname{rank}E(K).
$$
The Kummer sequence gives this implication from finiteness of $\Sha(E/K)$. Apply it over **both** fields in any rank difference. The [Lean finiteness conclusion](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L106-L119) uses an abelian-variety model and continuous cohomology. No comparison of that model with the local Selmer constructions has been formalized here.

Over a pure cubic $\mathbb Q(\sqrt[3]a)$ the permutation representation is $1\oplus\tau_a$, with $\tau_a$ the standard two-dimensional representation of $S_3$. The additional $L$-factor for $E$ has degree four. Neither rational elliptic BSD nor the corollary above identifies its analytic order with its algebraic multiplicity. The [rank paper's sign-character argument](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L62002-L62068) applies to quadratic characters.

## 1. Direct consequences for the cubic fields

Put $k=\mathbb Q(\zeta_3)$. Use the [parity and root numbers of Paper 05](../../preprints/05-cubic-rank-gains-collatz/paper.tex#L160-L228), including the local calculations as written inputs. For a rational cubeclass space $V$ write $F=k(\sqrt[3]{V})$. A projective line $\ell=[a]\subset V$ gives a standard representation with multiplicity
$$
 m_\ell=\operatorname{rank}E(\mathbb Q(\sqrt[3]a))-\operatorname{rank}E(\mathbb Q),
 \qquad (-1)^{m_\ell}=w(E,\tau_a).
$$
Its contribution over $k$ is $2m_\ell$. This uses the companion corollary to convert the paper's Selmer multiplicity. In the real compositum the contribution over $\mathbb Q$ is $m_\ell$, because complex conjugation fixes one dimension of each standard representation.

| Setting | Resulting lower bound on point-rank gain |
|---|---|
| Paper 05, $m$ scheduled pairs, normal compositum over $k$ | $3^{2m-1}-1+4m$, and half as much for the real compositum over $\mathbb Q$ |
| [Paper 40, Theorem B](../../preprints/40-simultaneous-elliptic-division-towers/paper.tex#L151-L163), $N$ principal classes | $3^N-1$ over $k$ |
| [Paper 40, general line count](../../preprints/40-simultaneous-elliptic-division-towers/paper.tex#L605-L691), classes locally cubes at two and three | $3^{\dim V^0}-1+4m_+$, with $V^0=\ker(v_5\bmod 3)$ and $m_+$ marked positive lines carrying nontorsion trace-zero points |
| [Paper 15, literal mark field](../../preprints/15-cubic-brauer-weight-one-collatz/paper.tex#L190-L213), $d$ independent labels over $L\supset F_0$ | $3^d-1$ over $L$ by direct substitution, strengthened to $111(3^d-1)$ in Proposition 6.6 |

Thus any separate estimate $\dim V=h-o(h)$ for the principal classes along the run from $2^h-1$ gives point-rank gain at least $3^{h-o(h)}-1$. The kernel at five costs at most one dimension and cannot silently be omitted for even $h$. The estimate on $\dim V$ is an additional hypothesis here. The starting integer varies with $h$.

## 2. Counting the extra twists already present in Paper 15

The [refinement in Proposition 6.6](../../preprints/15-cubic-brauer-weight-one-collatz/paper.tex#L971-L1046) uses one additional local sign calculation at two. It applies to **any** $d$ rational classes independent in $L^\times/L^{\times3}$ where $L$ is a number field containing the fixed field $F_0$ defined by
$$
 C=\langle [2],[3],[5],[7],[11]\rangle,\qquad
 F_0=k(\sqrt[3]{C})
$$
with $C$ a space of rational cubeclasses. Set $V=C+\langle[q_1],\dots,[q_d]\rangle$, $F=k(\sqrt[3]{V})$ and $M=FL$. I obtain
$$
                 \operatorname{rank}E(M)-\operatorname{rank}E(L)
                       \ \ge\ 111(3^d-1). \tag{1}
$$

**Field comparison.** Rational cubeclasses inject into those over $k$ by the degree argument. Independence over $L$ gives $\dim V=5+d$ and $[F:F_0]=[M:L]=3^d$ by Kummer theory. Hence $F\cap L=F_0$. Inside $E(M)\otimes\mathbb Q$, the subspaces from $F$ and $L$ intersect in the one from $F_0$, since a common rationalized point has a nonzero multiple defined over both. Thus the gain for $F/F_0$ is a lower bound for $M/L$. This allows non-Galois $L$.

**Counting lifts.** Fix a nonzero vector on one line of $V/C$ and a lift $a$. Its $3^5$ multiples by the constants in $C$ represent different projective lines in $V$, each projecting to that line. Locally the relevant data are
$$
 (v_2\bmod3,\ v_3\bmod3,\ \text{unit at three modulo }\{\pm1\}\bmod9,\ v_5\bmod3).
$$
Every tuple occurs three times. The classes of $2,3,7,35$ suffice for surjectivity, since $7$ generates the unit coordinate and $35\equiv-1\bmod9$. At two and five every unit is a cube.

**Local signs.** The [local factors in Paper 05](../../preprints/05-cubic-rank-gains-collatz/paper.tex#L169-L180) give $+1$ off $2,3,5$, including at the archimedean place. The computations at primes other than two and three do not use local cubeness at two or three. At five the signs in valuation classes $0,1,2$ are $(-,+,+)$. At three we use only the cube case $+1$ from the paper, allowing either sign independently for every other local class.

At two the signs are $(+,-,-)$. Paper 05 gives the first sign. In both noncube cases the cubic local field is $K=\mathbb Q_2(t)$, $t^3=2$. The substitution $x=t^2X,y=t^3Y$ gives integral coefficients $-18/t,1950/t^3$ and unit discriminant $\Delta/t^{12}$, so $w(E/K)=+1$. Over $\mathbb Q_2$ the valuation triple of $c_4,c_6,\Delta$ is $(4,5,4)$, and $c_4/16\equiv3$, $c_6/32\equiv1\bmod4$. This gives $w(E/\mathbb Q_2)=-1$ by [Cowland Kellock–Dokchitser, Appendix A](https://arxiv.org/pdf/2303.07883#page=27). In the [local induction formula](https://arxiv.org/pdf/0906.1815#page=22) the permutation representation $1\oplus\tau_a$ has unramified determinant $\epsilon_{-3}$, so its root number squared is $\epsilon_{-3}(-1)=1$. The sign of the twist is therefore $w(E/K)/w(E/\mathbb Q_2)=-1$.

**Sum.** For any one local class at three, of the nine choices at two and five, five give global sign $-1$ if the sign at three is positive and four give it otherwise. There are at least $3(5+8\cdot4)=111$ negative lines per quotient line. Each contributes at least two dimensions. Multiplying by $(3^d-1)/2$ proves (1). The same improvement for Selmer coranks uses [Paper 15's rational control](../../preprints/15-cubic-brauer-weight-one-collatz/paper.tex#L797-L894) without the finiteness claim.

**Terminating control.** The [63-step trajectory from 1,132,923](../../preprints/15-cubic-brauer-weight-one-collatz/paper.tex#L371-L384) supplies the two labels $q_A(1699385)$ and $q_B(1911809)$. Their valuation columns together with the five constants have rank seven modulo three. Hence over $F_0$ their field has relative degree nine and the predicted relative point-rank gain is at least **888**. The [finite check](check.py) verifies the trajectory, column rank, local tuple counts and minimum over the unknown signs. It does not compute 888 independent points or verify the local theorems.

**One fixed start.** For $m$ distinct middles take all $q_A$ and the fixed base $F_0$. Their rational classes have unbounded cardinality with $m$ even without Vojta. For a fixed class the two coprime odd numbers $b,b+2$ have finitely many allocations of their cube-free parts, then Evertse applies to the difference two. Under [the three-coordinate estimate](README.md#4-three-coordinates-give-a-uniform-bound-with-an-extra-input) their number is at least $m/C_0$ for an absolute constant $C_0$. If their image modulo the constants spans dimension $d$, then $3^{5+d}\ge m/C_0$. A basis of this image stays independent over $F_0$ by Kummer theory. Formula (1) therefore gives at least $111(m/(243C_0)-1)$ new dimensions. The field grows even with the curve fixed. No contradiction with finiteness of the rank over each individual number field follows.

## 3. A direct use of rational BSD for the binary fields

The [depth-one radicands of Paper 38](../../preprints/38-product-formula-trace-tensors/paper.tex#L720-L751) are $D(y)=16y^2+16y+6=4(2y+1)^2+2$. Along the shortcut run $y_i=2^{h-i}3^i-1$, $0\le i<h$, take the multiquadratic field $K$ generated by their square roots over a consecutive block of length at least 36. For $E_*:y^2+y=x^3-x$,
$$
                          \operatorname{rank} E_*(K)\ge [K:\mathbb Q]/2.
$$
Indeed $\Delta=37$ and $c_4=48$, so the conductor is 37. The numbers $-2$ and $6$ are nonsquares modulo 37. Thus no $D(y)$ is divisible by 37, and some $D(y_i)$ is a nonsquare there because $3/2$ has order 36 modulo 37 and hence some $y_i$ vanishes modulo 37. Evaluation at 37 is a nontrivial sign character of the squareclass span. All radicands are positive. By the [quadratic twist sign formula](https://arxiv.org/pdf/2303.07883#page=9) exactly half the twists have negative sign. Each contributes at least one point-rank dimension by rational BSD and the eigenspace decomposition. For a block of length $s$ starting at $i=0$ with $128s(s+1)\le\log_2(2^h-1)$, [Paper 38's specialization theorem](../../preprints/38-product-formula-trace-tensors/paper.tex#L778-L784) gives $[K:\mathbb Q]=2^s$. Again the seed changes with the window.
