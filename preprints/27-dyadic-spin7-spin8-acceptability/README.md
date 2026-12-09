# [Dyadic Parameters for Spin(7) and Elementwise Conjugacy in Spin(8)](paper.pdf)

David Leen

December 8, 2026 · Preprint · License: CC BY 4.0

## Result

Discrete stable unacceptable Spin(7) Weil parameters exist exactly over dyadic fields. For an arbitrary source group, a discrete stable unacceptable parameter must be of type IIIb. Discrete type II parameters exist over every dyadic field and have unbounded finite image. Over ℚ₂, explicit polynomials and a quadratic twist give the vector data of an order-384 type IIIb spin image with exact real spinor generators.

For compact Spin(8), the quotient `L(r)/D(r)` classifies the locally conjugate partners of a fixed morphism from any source. The three eight-dimensional character functions determine local conjugacy, although their values at a single element fail to separate conjugacy classes. An order-72 subgroup is absolutely irreducible in all three modules and has unacceptable partners arising from a sign twist, a surjective central twist and an exterior Pin reflection.

## Prior work and scope

[Chenevier–Gan](https://doi.org/10.1007/s42543-023-00083-3) give the Spin(7) type classification, the odd-residue-characteristic exclusions and abstract tetrahedral type IIIb examples. The dyadic constructions supply the existence directions complementary to their two exclusions. The toral control exhausts the specified two-generator sources at denominators 4, 6 and 8.

## Python Verification

The [verification scripts](verify/) use only the Python 3.12 standard library. They check the polynomials, Clifford matrices, finite groups and conjugacy comparisons. They also reproduce the three toral counts.

```sh
cd verify
python3.12 -B clifford.py
python3.12 -B polynomial.py
python3.12 -B spin7.py
python3.12 -B spin8.py
for n in 4 6 8; do
  python3.12 -B torus.py "$n"
done
```

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026DyadicSpin,
  author = {Leen, David},
  title = {{Dyadic Parameters for $\mathrm{Spin}(7)$ and Elementwise Conjugacy in $\mathrm{Spin}(8)$}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/27-dyadic-spin7-spin8-acceptability/paper.pdf}},
  year = {2026}
}
```
