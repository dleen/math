# [Two-Sided Sharpening of Chenevier’s Hypersurface Constant via Reshaped Weil Windows, Rankin–Selberg Positivity, and Level-One Symplectic Witnesses](paper.pdf)

David Leen

December 8, 2026 · Preprint 32 · CC BY 4.0

Let $R=n(d-2)/d$ for degree $d$ in $\mathbb P^{n-1}$.

| Result | Scope | Bound |
|---|---|---|
| Theorem A | Odd $n$, standard and dual Hasse–Weil analytic hypotheses and purity | $R>772$ |
| Theorem B | Pure data with compatible level-one isobaric automorphy, including repeated and nonregular cuspidal constituents | $R>859$ for odd $n$ and $R>751$ in the even range $R\ge555$ |
| Theorem C | Hypersurfaces smooth over $\mathbb Z$ satisfying $\mathrm{HW}(Z)$ | $R>1100$ for odd $n$ and $R>907$ for even $n$ |
| Theorem D | Odd Hodge data supplied by the named symplectic tables and singleton and pair families | Minimum $865800/937=924.0128068303\ldots$, attained by $\Pi_{925,1874,6}$ |

Theorem A widens and reshapes the original window at $(L,a)=(0.85,-0.04)$ and charges the full purity allowance at 2. Theorem B adds the Rankin–Selberg constraint, retaining the pole coefficient $\sum_j m_j^2$. Theorem C uses point counts over finite fields. Theorem D gives an automorphic witness with 513 supports and all 462 positive Hodge multiplicities. The upper bound for Chenevier’s motivic constant additionally requires realization of the chosen cuspidals by motives of the predicted Hodge type with everywhere good reduction. [Chenevier, arXiv:2611.41105v1](https://arxiv.org/abs/2611.41105v1)

## Verify

Use Python 3.12 with [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/) for Arb ball arithmetic and GMP integers. The scripts use Python assertions and require optimization to be off. The replay runs offline with the dependency available and does not require a solver or MPmath.

~~~sh
python3.12 -B verify/weil.py
python3.12 -B verify/hodge.py
python3.12 -B verify/lower.py
python3.12 -B verify/check_tensor.py
python3.12 -B verify/verify_upper.py
python3.12 -B verify/minimum.py
~~~

The first four commands check the window boundaries, two Hodge coefficient formulas, 11 uniform lower-bound sweeps, and two direct cubic tensor controls. The upper check reconstructs the 513-support profile from exact nonsingleton multiplicities and residual singleton multiplicities. It checks the submitted manifest, both Hodge formulas, the rank, and the SHA-256 of the expanded profile. The minimum check tests all 2,654,881 positive table entries, the 44 supports in Chenevier’s Table 3, the singleton and pair families, and 2,981 Fourier interval evaluations. Its largest accepted upper endpoint is below $-7.06\cdot10^{-8}$. [Verifier output](verify/replay.log)

| Certificate file | Contents |
|---|---|
| [profile-925-1874.tsv.gz](verify/profile-925-1874.tsv.gz) | Exact multiplicities for the 57 nonsingleton supports |
| [profile-925-1874.sources.tsv](verify/profile-925-1874.sources.tsv) | Source and positive count or existence rule for every support |
| [supplier-supports.bin.gz](verify/supplier-supports.bin.gz) | Every positive machine-table support, in original row order |
| [supplier-rows.tsv](verify/supplier-rows.tsv) | Source row totals, cited positive counts, and Chenevier’s Table 3 |
| [suppliers.sha256](verify/suppliers.sha256) | SHA-256 digests of the original inputs |

The support stream stores unsigned base-128 differences of the colexicographic ranks, resetting at each table. For increasing positive odd weights $i_1,\ldots,i_s$ the rank is $\sum_{j=1}^s\binom{(i_j-1)/2}{j}$. The row totals give each block’s length. This retains the original table rows’ positions and weights in about 7 KiB. The compressed multiplicity certificate is about 81 KiB.

The default manifest check is read-only. Use an explicit output path when regenerating a copy.

~~~sh
python3.12 -B verify/verify_upper.py --write-manifest --manifest regenerated.sources.tsv
~~~

To audit the bundled supplier data against the publications, place the v1 TeX source as `chenevier.tex` in the originals directory, with the eight `sympl_N.txt` listings from §4 and `complete_irr.tar.gz` in its `tables/` subdirectory. The command checks the input hashes, verifies every original row’s positive count and decoded support, matches the cited witness counts, and reruns the minimum check. [Chenevier v1 source](https://arxiv.org/src/2611.41105v1), [Chenevier–Taïbi rank 2–16 tables](https://otaibi.perso.math.cnrs.fr/levelone/), [Taïbi’s archive](https://otaibi.perso.math.cnrs.fr/dimtrace/complete_irr.tar.gz)

~~~sh
python3.12 -B verify/minimum.py --originals /path/to/originals
~~~

## Build

~~~sh
tectonic -X compile paper.tex
~~~

## Citation

~~~bibtex
@misc{Leen2026HypersurfaceConstant,
  author = {Leen, David},
  title = {{Two-Sided Sharpening of Chenevier’s Hypersurface Constant via Reshaped Weil Windows, Rankin--Selberg Positivity, and Level-One Symplectic Witnesses}},
  howpublished = {Preprint 32, \url{https://github.com/dleen/math/blob/main/preprints/32-hypersurface-constant-sharpening/paper.pdf}},
  year = {2026}
}
~~~
