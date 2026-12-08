# [Odd Amplitude, Exact Strip Entropy, and Sparse Defects in Positive Collatz Cycles](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Summary

Every nontrivial positive Collatz cycle has odd maximum divided by odd minimum strictly greater than $243/100$, at every odd period. The only cycle admitting a floor-normalized profile of height at most one with cyclic separation at least seven between distinct unit defects is the cycle through 1. Both results use forward parity prefixes and an explicit linear-form estimate derived from Salikhov’s integral. The proof includes its own small-state check through $399327$.

For positive exponent words in a strip of irrational slope $a>1$ and width $1\le B\le\min(a,2)$, the unique column of minimum discrepancy gives an exact count at every word length. Its entropy is $(B-1)\log 2$. In Witteveen’s notation this gives $\rho(A)=\log_3(A/2)$ for $2\le A\le3$. [Witteveen’s preprint](https://doi.org/10.5281/zenodo.21613666)

## Verification and replay

[Appendix B](paper.pdf#nameddest=appendix.B) identifies each finite premise and its use in the proof. The amplitude replay covers 62,635 individual periods by packing or the small-state bound, another 2,595 by exact phase counts, and 2,654 grouped inequalities up to the exclusive endpoint $2^{60}$. Continued-fraction bounds cover the octaves up to $2^{2380}$, where the infinite-tail proof starts. The spacing replay checks 31,797 groups, and the row replay verifies all 24 rational systems. The global theorems are written deductions. Existing Lean 4 checks cover the rotation identities and local lift statements. [Archived verification scope](https://github.com/dleen/collatz-conjecture/blob/33a072da5ff87f5286db9edbdd2dbdf93f8ed5da/artifacts/halo-amplitude-splice/README.md)

Run all four listings directly from the [LaTeX source](paper.tex) using Python 3.10 or later and its standard library.

```sh
python3 - <<'PY'
from pathlib import Path
import subprocess
import sys

source = Path("paper.tex").read_text()
for name in ("amplitude", "arc", "spacing", "rows"):
    block = source.split(f"% BEGIN PYTHON {name}\n", 1)[1]
    code = block.split("\n% END PYTHON", 1)[0]
    subprocess.run([sys.executable, "-B", "-"], input=code, text=True, check=True)
PY
```

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026OddAmplitude,
  author = {Leen, David},
  title = {{Odd Amplitude, Exact Strip Entropy, and Sparse Defects in Positive Collatz Cycles}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/20-flat-collatz-cycles-amplitude/paper.pdf}},
  year = {2026}
}
```
