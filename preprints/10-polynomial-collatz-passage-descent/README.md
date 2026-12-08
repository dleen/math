# [First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For each nonconstant integer polynomial $P$ with positive leading coefficient, the ordinary Collatz orbit reaches a polylogarithmic target in $O(\log M)$ steps outside any prescribed negative power of $\log M$, and reaches $P(m)^\varepsilon$ outside a power-saving fraction. Both statements hold for integer and prime parameters in $[M,2M)$.

The new written statistical results are:

- A functional Brownian first-passage clock for integer parameters on $[0,s_0]$, where $s_0<(1-\tfrac12\log_2 3)/\deg P$. Finite-bit $L^1$ approximation of the polynomial Haar density preserves the fair-bit invariance principle. The whole normalized path is set to zero on failure to reach the upper depth, an event of power-saving probability; thus it is always a finite element of $\ell^\infty$.
- On any $[s_1,s_0]$ with $s_1>0$, the joint law of shortcut logarithmic mantissas and forward parity words, uniformly over mantissa intervals, and the geometric product law for every $L^2$ Syracuse valuation-block test. These hold for integer and prime parameters. Brun–Titchmarsh transfers small bad-event probabilities to primes; it is not used to claim a prime Brownian limit.
- Through the first attained minimum, matched-base discrepancies $O_P((\log M)^{-1/8.616}(\log\log M)^2)$ in bases $3$, $6$, and $2$ for the shortcut, ordinary, and Syracuse maps. Exceptions have power-saving probability for both parameter populations. The proof uses initial power descent, three separately justified sample-length lower bounds, and [Paper 23](../23-whole-descent-benford-ergodicity/paper.pdf)'s deterministic distinct-segment theorem.

The paper retains uniform short-interval descent on odd progressions, the nominal ballot estimate, the two-square fibre bound, and fixed-shift polynomial synchronization with exception fraction $O_{P,D,R}((\log M)^{-1/(2k_P)})$, where $k_P$ is the maximum local degree on $\mathbb Z_2$. The synchronization exponent is $1/4$ for squares, using [Paper P07](https://doi.org/10.5281/zenodo.23268755).

## Hensel and downstream checks

The corrected Proposition 3.1 uses two distinct depths: derivative divisibility by $2^h$ is counted in input classes modulo $2^\ell$. With $e=\deg P'=d-1$ and $v=\nu_2(\operatorname{lc}(P'))$, its source leading-coefficient hypothesis is $h>e(\ell-1)+v$ (natural subtraction conventions as stated in the paper). The resulting bound is $e(\lfloor N/2^\ell\rfloor+1)$. The supplied control $P=X^3$, $h=\ell=6$, $N=64$ has **8** singular inputs, whereas the former false bound gives **4**.

Source inspection of `poly_derivative_excision_card_le`, `poly_dyadic_startup_bound`, `poly_dyadic_startup_power_bound`, and `polynomial_descent_sample` confirms that their two-depth hypothesis is already retained. Startup chooses $\ell=j+1$, $h=dj+v+1$, with the explicit budget $4q_0(dj+v+1)\le k$; the manuscript now shows why this implies the corrected condition. No Lean source was edited or rebuilt for this writing task.

The short-interval theorem now uses the exact source restriction $\beta<g\eta/(1+g)$, $g=1-\tfrac12\log_2 3$, rather than an upward-rounded decimal. Both short-interval source theorems carry that strict restriction.

## Stopping and valuation checks

All new passage clocks use the first visit **at or below** the threshold. On first crossing the final shortcut step is even, so the logarithmic overshoot is bounded by $\log2$. Functional tightness of centered partial sums, together with this overshoot, supplies the $O_{\Pr}(\sqrt{\log M})$ inverse-clock error. The bit horizon $K+j$ fits a fixed enlarged $c'\log_2 M$ with $c'<1$.

Syracuse starts at the odd part of $n$; the initial halving exponent is not a Syracuse valuation. Forward blocks may extend beyond the cut. The strict budget $e_0+\sum_{i\le R_M+j}a_i<K$ observes every required terminal odd arrival among bits $0,\ldots,K-1$. Budget failure is a finite-bit bad event. The $L^2$ maximal inequality uses independence within each residue class of block indices modulo $j$; it does not assume independence between those classes.

For whole descent, initial descent below $\sqrt n$ puts the minimum after a prefix of $K_0=\lfloor\tfrac14\log_2 M\rfloor$ shortcut steps, because every value in that prefix exceeds $\sqrt n$. A separate Chernoff estimate, pulled back through $P$ and transferred to primes, ensures at least $K_0/3$ odd departures there with power-saving exceptions. Each is a Syracuse step before the minimum, proving the needed independent logarithmic lower bound on Syracuse sample length.

## Sources and limitations

Bibliography and dependency checks include [Shaik v4.0.2](https://shaikidris.github.io/polylog/paper/), [rStation 191 v2](https://rstation.ai/problems/collatz/papers/191/v2), [rStation 298 v1](https://rstation.ai/problems/collatz/papers/298/v1), the named deterministic theorem in Paper 23, Billingsley's invariance principle, and Montgomery–Vaughan's interval Brun–Titchmarsh bound. The new source-population arguments do not infer polynomial conclusions from an ambient density-one set. The rStation papers concern translated intervals and periodic missing-digit shells, respectively, and are cited as comparisons, not substituted as polynomial source laws.

The new probabilistic arguments are written proofs, without a new Lean build or axiom audit. The Brownian result is confined to integer parameters and the displayed first window, with no claimed functional rate. The joint and valuation laws are first-window results; the complete-descent conclusion here is matched-base discrepancy. None proves convergence to 1 for every polynomial input, or excludes cycles or divergence. The existing next-step question about arbitrary diverging polynomial targets remains open in this manuscript.

## Existing Lean verification scope

The descent development is in [`PassageDescentBook.lean`](../../lean/Langlands/PassageDescentBook.lean), [`WeylAndCorollaries.lean`](../../lean/Langlands/PassageDescentBook/WeylAndCorollaries.lean), [`PolynomialCorollaries.lean`](../../lean/Langlands/PassageDescentBook/PolynomialCorollaries.lean), and [`Ballot.lean`](../../lean/Langlands/PassageDescentBook/Ballot.lean). The conditional balanced-merger transport is in [`TwoSquareSynchronization.lean`](../../lean/Langlands/TwoSquareSynchronization.lean). The repository's existing audit entry point is [`AuditCollatzSuites.lean`](../../lean/AuditCollatzSuites.lean); its presence is not a fresh verification run. The written synchronization argument composes Paper P07 with the critical-annulus pullback estimate.

## Build and writing checks

```sh
tectonic -X compile paper.tex
```

The PDF has 12 pages. Tectonic completes without warnings. Citation/reference keys, JSON syntax, local links, Markdown newlines, and `git diff --check` pass. The four existing uncited background bibliography entries are retained. No Git mutations, commits, or pushes are part of this bounded writing assignment.

## Citation

```bibtex
@misc{Leen2026PolynomialPassageDescent,
  author = {Leen, David},
  title = {{First-Passage Descent for Polynomial Collatz Starts at Integer and Prime Parameters}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/10-polynomial-collatz-passage-descent/paper.pdf}},
  year = {2026}
}
```
