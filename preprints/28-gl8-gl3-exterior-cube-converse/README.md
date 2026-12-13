# [Exterior-Cube Pole Bounds for GL₈, Converse Characterization of Ad(GL₃), and Proper Twisted Endoscopic Transfer to PGSO₈](paper.pdf)

David Leen

December 2026 · Preprint · License: CC BY 4.0

## Exterior-cube pole bounds

**Theorem A** bounds the pole order at one by the number of distinct unitary orthogonal cuspidal summands in a determinant-one isobaric representation of $\mathrm{GL}_8$. The table covers all 22 partitions of eight. Equality occurs in $8$, $2+6$, $3+5$, $4+4$, $2+3+3$, and $2^4$. The proofs give strict inequalities on the other sixteen shapes.

**Theorem B** gives standalone unconditional weak adjoint converses for $2^4$, $2+3+3$, and $2+6$. For $4+4$, equality unconditionally reconstructs a projective Artin parameter with image $H_{36}=C_3^2\rtimes C_4$. For a finite linear lift, §5 adapts Lapid’s comparison to an arbitrary scalar extension. Automorphy requires a weak adjoint lift for the determinant-matched quadratic descent. [Wang v2, §1](https://arxiv.org/abs/2609.38231v2) discusses this route for the smaller Hessian groups. His main theorem concerns $H_{216}$.

**Theorem D** proves the $3+5$ converse for matching common compact parameters with the pole–invariant correspondence. The general automorphic question asks whether the mixed pole with a determinant-one quintic forces it to be the normalized symmetric fourth of the plane underlying the cubic. The general cuspidal converse in shape $8$ remains open. [Preprint 14](../14-exceptional-residual-unitarity/) gives the local $E_8/A_7$ spherical unitarity theorem and holomorphy for regular $C$-algebraic and common rational-Satake coefficient-field inputs.

## Proper twisted endoscopic transfer

**Theorem C** constructs weak lifts to split $\mathrm{PGSO}_8$ for proper parabolic sources and ordinary proper elliptic source families in [Gan v3, Proposition 7.6](https://arxiv.org/abs/2512.08307v3). The first-stage groups are split $G_2$, $\mathrm{SL}_3$ and $\mathrm{SO}_4$. The conclusion matches Spin conjugacy classes at almost all finite places. It permits induced automorphic subquotients. The ordinary block argument uses [Xu v2, Theorems 4.1 and 4.5 and Lemma 9.1](https://arxiv.org/abs/2103.15300v2), including repeated constituents.

**The unrestricted adjoint conclusion is conditional.** Section 10 states the spectral support and realization input (S) and the triality noncancellation input (N). [Halleck-Dubé §1.14](https://arxiv.org/abs/2611.26750v1) explains why the good-characteristic weighted lemmas suffice for stabilization. Arthur’s Proposition 3.5.1 is formulated for a different family of compatible tests. [Takanashi v4, Remark 23.2](https://arxiv.org/abs/2609.19439v4) already invokes adjoint lifting. Neither reference by itself supplies (N).

Given a weak lift, the bound for a unitary-central-character source is $|a_v|\le 1/4-1/130=63/260$ at **almost all unramified finite places**. For this argument to cover every unramified place, one needs the remaining local matches. The subject bears on [ProofAtlas](https://www.proofatlas.ai/open-problems/) #005 (global functoriality) and #023 (generalized Ramanujan) in the December 2026 ranking. Both general problems remain outside the conclusions.

## Lean vs. written proof dependency map

| Layer | Checked in [Lean](../../lean/Langlands/ExteriorCubeConverse/) | Supplied or proved in the paper |
|---|---|---|
| A, B and D | Partitions, identities, finite averages, four-plane rigidity, Hessian matrices and dimension calculations | Analytic pole inputs, automorphic realizations, compact parameter argument |
| C | Root and lattice calculations and case split on `TransferInputs` | All three transfer fields and the Spin refinement. `WeakLiftOf` compares only multisets |
| Bound | Exponent arithmetic and elementary trace and twist inequalities | `WeakAdjointInputs.gan_reduction` supplies cofinite local `AdjointLRSData`, including LRS. It constructs no global representation |
| Linear Hessian lift | Conditional application of `LapidInputs.lapid` | The formal target `Cusp4` has no degree constraint. The written comparison is on $\mathrm{GL}_3$ |

## Exact Python verification

Run from this directory with Python 3.12 and assertions enabled. The scripts use the Python standard library.

```sh
cd verify
python3.12 -B verify_partitions.py
python3.12 -B four_pairs.py
python3.12 -B verify_roots.py
```

- [Partition census](verify/verify_partitions.py) checks 13,952 labelled sums across 15 group models and covers all 22 shapes.
- [Four-plane controls](verify/four_pairs.py) check all 91,390 quadruples in the $(\mathbb Z/9)^2$ census, including its unique fourfold saturation, and independently check character traces and cubic Frobenius examples.
- [Root and lattice checks](verify/verify_roots.py) verify the folded and ordinary root systems, Levi isogenies, cubic and quadratic Weil actions, and the Spin central kernel.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026ExteriorCubeConverse,
  author = {Leen, David},
  title = {{Exterior-Cube Pole Bounds for $\mathrm{GL}_8$, Converse Characterization of $\operatorname{Ad}(\mathrm{GL}_3)$, and Proper Twisted Endoscopic Transfer to $\mathrm{PGSO}_8$}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/28-gl8-gl3-exterior-cube-converse/paper.pdf}},
  year = {2026}
}
```
