# [Exterior-Cube Pole Bounds for GL₈, Converse Characterization of Ad(GL₃), and Proper Twisted Endoscopic Transfer to PGSO₈](paper.pdf)

David Leen

December 8, 2026 · Preprint · License: CC BY 4.0

## Exterior-cube pole bounds

**Theorem A** bounds the pole order at one by the number of distinct unitary orthogonal cuspidal summands in a determinant-one isobaric representation of $\mathrm{GL}_8$. The table covers all 22 partitions of eight. Equality occurs in $8$, $2+6$, $3+5$, $4+4$, $2+3+3$, and $2^4$. The proofs give strict inequalities on the other sixteen shapes.

**Theorem B** gives standalone unconditional weak adjoint converses for $2^4$, $2+3+3$, and $2+6$. For $4+4$, equality unconditionally reconstructs a projective Artin parameter with image $H_{36}=C_3^2\rtimes C_4$. Automorphy of a linear lift uses Lapid's criterion with unrestricted weak adjoint lifting, supplied by Theorem C and Gan's §7.4 reduction.

**Theorem D** proves the $3+5$ converse for matching common compact parameters with the pole–invariant correspondence. The general automorphic question asks whether the mixed pole with a determinant-one quintic forces it to be the normalized symmetric fourth of the plane underlying the cubic. The general cuspidal converse in shape $8$ remains open. [Preprint 14](../14-exceptional-residual-unitarity/) gives the local $E_8/A_7$ spherical unitarity theorem and holomorphy for regular $C$-algebraic and common rational-Satake coefficient-field inputs.

## Proper twisted endoscopic transfer

**Theorem C** proves the proper-source statement in Gan's deferred Proposition 7.6 for the first-stage groups $G_2$, $\mathrm{SL}_3$, and $\mathrm{SO}_4$ of split $(\mathrm{PGSO}_8,\theta)$. It covers subquotients induced from proper parabolics and transfers from proper ordinary elliptic endoscopic groups. The ordinary $4+4$ factorization uses Bin Xu's similitude transfer and matches the Satake classes in $\mathrm{Spin}_8$.

Combined with Gan's §7.4 and Halleck-Dubé's weighted fundamental lemma results, Theorem C removes the finite-place discrete-series hypothesis from weak adjoint lifting. It gives $|a|\le 1/4-1/130$ for the $\mathrm{GL}_3$ Satake exponents at almost all unramified places. The bound at every unramified place requires a separate compatibility argument at the finitely many excluded places. [Gan v3](https://arxiv.org/abs/2512.08307v3) · [Halleck-Dubé](https://arxiv.org/abs/2611.26750) · [Bin Xu](https://arxiv.org/abs/2103.15300)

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
