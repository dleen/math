# [Collatz Fibre Equidistribution, Ternary Moduli, Primes and Semiprimes, and Explicit Excursion Exponents](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

For almost all prime moduli in each polynomial shell below exponent $0.17185550924272541579\ldots$, every residue class has the finite octave’s joint distribution of landing value and parity-word type up to a power saving. For powers of three, conditioning on the type leaves the extra ternary digits asymptotically uniform in word-weighted mean. This gives vanishing error in every source residue up to the height exponent $0.03443517062847203308\ldots$. A marked version transfers the Brownian descent law on each progression strictly below that exponent.

Every sufficiently large octave contains starts in the basin of 1 with $M(n)\ge n^{1+\Delta}$, where $1+\Delta=1.01287259467561071468\ldots$. A separate early-window count has order $X^{1-\delta}$ up to $\delta=0.00549699071633650347\ldots$. Progression transfer gives a polynomial bound for the least basin member in each class of an arbitrary modulus.

## Proof dependencies

The two finite-octave fibre theorems use parity coding, the additive large sieve, and ternary digit entropy. The basin conclusions use positive natural density from [P01](https://doi.org/10.5281/zenodo.23046896), including its Mazur positivity input. The path laws use [P02](https://doi.org/10.5281/zenodo.23269488). The progression and thin-start couplings use the balanced-pair dictionary and tail bound in [P05](https://doi.org/10.5281/zenodo.23268751) and [P07](https://doi.org/10.5281/zenodo.23268755).

Paper 24 derives the Brownian product law for uniform semiprime starts using [Evans's unconditional correlation theorem (Theorem 1.3)](https://doi.org/10.1017/S0305004122000251) and the coalescence coupling. For prime starts the same limit follows under RH. Unconditionally, Brun–Titchmarsh gives closed-set domination away from depth zero, and the upper prime-pair sieve gives domination on the whole path. Related invariant-set results appear in [Petojević–Tamura, §§12.11–12.14](https://arxiv.org/html/2611.39424v1#S12.SS11). The polynomial witness bound for the basin complements [Hallqvist’s explicit all-target bound for $3\nmid w$](https://github.com/Sio-MLST/qx1-density-dichotomy/blob/d157f6a2c4566e4e66ad6fd41579a609b3657c74/Effective_Remainder_Everywhere_2026-11-01.pdf).

## Numerical check

Run with Python 3.11 or later. The paper gives exact formulas for all five exponents.

```python
from decimal import Decimal as D, getcontext

getcontext().prec = 64
L = D(3).ln() / D(2).ln()
a, kappa = 1/L - D("0.5"), 1 - L/2
b = a*a / (2*a + D("0.5"))
theta, rho, r = kappa/(1+kappa), b*L/(1+b*L), b/(1+b)
excursion = 1 + r*(L-1)
p = D(3)/4
delta_c = b*(p*L-1)/(p+b)
for name in ("theta", "b", "rho", "excursion", "delta_c"):
    print(name, locals()[name])
assert D("1.01287259467561071468") < excursion < D("1.01287259467561071469")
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
