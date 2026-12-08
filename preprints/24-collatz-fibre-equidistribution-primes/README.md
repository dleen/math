# [Collatz Fibre Equidistribution, Ternary Moduli, Primes and Semiprimes, and Explicit Excursion Exponents](paper.pdf)

David Leen · Preprint · CC BY 4.0

## Results

For almost all prime moduli in polynomial shells below exponent $0.17185550924272541579\ldots$, every residue class reproduces the finite octave’s joint law of landing value and parity-word type with a power saving. For powers of three, the individual-residue comparison holds through height exponent $0.03443517062847203308\ldots$.

For every prescribed nonnegative integer schedule $s(X)=o(\log X/\log\log X)$, every sufficiently large octave $[X,2X)$ contains at least $X^{1/(1+b_*)-o(1)}$ basin starts with

$$
M(n)\ge n^{1+\Delta}(3/2)^{s(X)},\qquad
1+\Delta=1.01287259467561071468\ldots.
$$

Here $b_*=0.02250099947504736460\ldots$ and $1/(1+b_*)=0.97799415405305286603\ldots$. Taking $u=\lceil b_*\log_2(2X)/(1+b_*)\rceil+s(X)$ gives $(h+o(1))X/2^u$ such starts in the all-odd cylinder. The endpoint margin is $u-b_*k=(1+b_*)s(X)+O(\log\log X)=o(k/\log k)$.

For each fixed odd unit node $v$ in [Paper 19’s root-1 predecessor tree](../19-terminal-residue-cantor-support/paper.pdf), every admissible forced cylinder contains $(m_v+o(1))X/2^u$ starts visiting $v$. The prefixes through the comparison landing stay above $v$. The density $m_v$ is among all starts; conditional on the basin it is $m_v/h$. The inverse fibre uses $-Q_w$ for the positive map and $+Q_w$ for the negative map. The positive-map target densities do not transfer between signs.

A separate early-window excursion count has exponent $1-\delta$ through $\delta=0.00549699071633650347\ldots$. Progression transfer also gives polynomially bounded basin representatives in every residue class of every modulus.

The Brownian descent-path/minimum product law holds unconditionally for uniform $E_2$ semiprimes, including squarefree semiprimes, and under RH for uniform primes. Unconditionally, primes satisfy closed-set domination. [Paper 23, Theorem 1.7](../23-whole-descent-benford-ergodicity/paper.pdf) uses the translated-source bounds to prove unconditional whole-descent Benford, joint mantissa–parity and valuation-block ergodic laws for both populations. Those empirical limits are deterministic; the prime Brownian product limit here still assumes RH.

## Sources and scope

The basin conclusions use [P01](https://doi.org/10.5281/zenodo.23046896) and its [Mazur positivity input](https://proofatlas.ai/formalizations/positive-density-log-time-collatz/). The Brownian law comes from [P02](https://doi.org/10.5281/zenodo.23269488), and the balanced coalescence estimates from [P05](https://doi.org/10.5281/zenodo.23268751) and [P07](https://doi.org/10.5281/zenodo.23268755). These are written deductions relative to the cited companion inputs.

- [rStation 215, Theorems 2 and 8](https://rstation.ai/problems/collatz/papers/215/v1) concerns capped-tree high crossings and prescribed synchronous target attachments.
- [255, Theorem 2](https://rstation.ai/problems/collatz/papers/255/v1), [260, Theorem 2](https://rstation.ai/problems/collatz/papers/260/v1), and [263, Theorem 3](https://rstation.ai/problems/collatz/papers/263/v1) treat numerator equidistribution for moduli coprime to 6. Our conditional quotient law includes powers of 3.
- [209](https://rstation.ai/problems/collatz/papers/209/v1), [221](https://rstation.ai/problems/collatz/papers/221/v1), and [233](https://rstation.ai/problems/collatz/papers/233/v1) study prime meeting clocks, additive visit marks and factorization marks. Their prime hypotheses are distinguished in the manuscript.
- [Bondurant-David, aiXiv:2611.01542](https://aixiv.online/abs/2611.01542), [Theorems P and R](https://zenodo.org/records/24286158/files/tao_primes.pdf), gives almost-bounded minima with logarithmic prime weights $(\log p)/p$.
- [Evans, Theorem 1.3 and §9](https://doi.org/10.1017/S0305004122000251), supplies unrestricted $E_2$ correlations; [Cully-Hugill–Dudek, Theorem 1](https://arxiv.org/html/2206.00433v2), supplies the RH prime mean-square estimate.

Related progression and invariant-set results appear in [Petojević–Tamura, §§12.11–12.14](https://arxiv.org/html/2611.39424v1#S12.SS11). The polynomial basin-witness bound complements [Hallqvist’s explicit all-target bound](https://github.com/Sio-MLST/qx1-density-dichotomy/blob/d157f6a2c4566e4e66ad6fd41579a609b3657c74/Effective_Remainder_Everywhere_2026-11-01.pdf).

## Numerical check

The manuscript gives rational logarithm bounds certifying the printed decimals. For a short numerical evaluation:

```python
from decimal import Decimal as D, getcontext

getcontext().prec = 64
L = D(3).ln() / D(2).ln()
a, kappa = 1/L - D("0.5"), 1 - L/2
b = a*a / (2*a + D("0.5"))
theta, rho = kappa/(1+kappa), b*L/(1+b*L)
excursion = 1 + b/(1+b)*(L-1)
delta_c = b*(D("0.75")*L-1)/(D("0.75")+b)
count_exponent = 1/(1+b)
for name in ("theta", "b", "rho", "excursion", "delta_c", "count_exponent"):
    print(name, locals()[name])
assert D("1.01287259467561071468") < excursion < D("1.01287259467561071469")
assert D("0.97799415405305286603") < count_exponent < D("0.97799415405305286604")
```

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026CollatzFibreEquidistribution,
  author = {Leen, David},
  title = {{Collatz Fibre Equidistribution, Ternary Moduli, Primes and Semiprimes, and Explicit Excursion Exponents}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/24-collatz-fibre-equidistribution-primes/paper.pdf}},
  year = {2026}
}
```
