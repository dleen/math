# [Unconditional Automorphic Descent from GL₇ to G₂ via Residual Spherical Unitarity](paper.pdf)

David Leen

December 7, 2026 · Preprint · License: CC BY 4.0

## Result

An untwisted partial exterior-cube pole at one for a cuspidal representation Π of GL₇ forces its central character ω to satisfy ω³ = 1. By [Hundley–Liu, Lemma 4.2.9](https://doi.org/10.4171/JEMS/1282), the explicit twist Π₀ = Π ⊗ (ω⁻¹ ∘ det) is self-contragredient with trivial central character and the same exterior-cube L-function. Corollary 1.2 applies the manuscript's main theorem to Π₀: its Satake classes lie in the seven-dimensional G₂ image at every unramified finite place, and Π₀ is the weak transfer of a globally generic cuspidal representation of split G₂, without Ramanujan or Arthur's classification. If ω = 1, this applies to Π itself; a nontrivial cubic ω prevents Π itself from being such a weak transfer.

## Prior work and scope

Gan–Lapid's image characterization was announced at UMD on **October 15, 2024** ([RTLG program, pp. 7, 14](https://bpb-us-e1.wpmucdn.com/blog.umd.edu/dist/e/1233/files/2025/07/RTLG_Program_v5-with-poster-1.pdf)), before the [February 28, 2025 Tsinghua lecture](https://ymsc.tsinghua.edu.cn/info/1056/4210.htm). The manuscript claims no priority for that characterization; it presents an explicit argument using residual spherical unitarity, with the stated conclusion at every unramified finite place. The announcement abstracts do not supply precise hypotheses or proofs for a theorem-level comparison.

[Gan–Savin](https://doi.org/10.1017/fmp.2023.27) establish the local Langlands correspondence for p-adic G₂ in characteristic zero. [Takanashi, arXiv:2609.19439v3](https://arxiv.org/abs/2609.19439v3), supplies tempered endoscopic character identities and a global multiplicity formula for the PGL₃-derived spectrum; Remark 0.3 states a twisted weighted fundamental lemma hypothesis. These are contextual references and are not inputs to the descent argument.

## Lean 4 Verification

The finite exclusion and real face coverage are formalized in [`lean/DleenMath/E7UnitarityCertificate.lean`](../../lean/DleenMath/E7UnitarityCertificate.lean) (Mathlib-only, Lean `v4.33.1`, zero `sorry`, zero custom axioms). The manuscript proves the reduction to these checks, the constant-rank deformation, and the global descent.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ResidualSphericalUnitarity,
  author = {Leen, David},
  title = {{Unconditional Automorphic Descent from $\mathrm{GL}_7$ to $G_2$ via Residual Spherical Unitarity}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/13-gl7-g2-residual-unitarity/paper.pdf}},
  year = {2026}
}
```
