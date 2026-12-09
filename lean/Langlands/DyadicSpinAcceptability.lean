import Langlands.DyadicSpinAcceptability.Engine
import Langlands.DyadicSpinAcceptability.Spin7
import Langlands.DyadicSpinAcceptability.Polynomial
import Langlands.DyadicSpinAcceptability.Spin8
import Langlands.DyadicSpinAcceptability.Torus

/-!
# Preprint 27: Dyadic Parameters for Spin(7) and Elementwise Conjugacy in Spin(8)

Umbrella module assembling the Lean 4 (`v4.36.0`) formalization of Preprint 27
(`preprints/27-dyadic-spin7-spin8-acceptability/`):

- `Engine`: Exact `ℤ[√d]/4` arithmetic and transport to real `Matrix (Fin n) (Fin n) ℝ`
  with kernel-verified group closure and multiplication-table certificates.
- `Spin7` & `Spin7Data`: Exact `Cl_7` Clifford algebra relations (`E_i² = -I`,
  anticommutation, volume `-I`), the order-384 type IIIb spin image and its
  order-192 `SO(7)` vector image, exact character distributions, local twist
  conjugacy, ambient centralizer `{±I}`, and global twist obstruction.
- `Polynomial`: Exact `ℚ₂` witness quartic/degree-24 polynomial identities,
  discriminants, residue planes/traces, quadratic twist data, and Section 2–3
  stability/type-IIIb/type-II unbounded-image structural theorems (with
  Chenevier–Gan / local-field classification inputs kept as explicit hypotheses).
- `Spin8` & `Spin8Data`: Abstract `L(r)/D(r)` locally-conjugate partner quotient,
  triality & three 8-dimensional character functions (determining local conjugacy
  while failing at a single element: exterior-square traces `-4` and `0`), and
  the order-72 subgroup proved absolutely irreducible in all three 8-dimensional
  modules with its sign-twist, surjective-central-twist, and exterior-Pin partners.
- `Torus`: Exact `D_4` Weyl/torus conjugacy control at denominators `4, 6, 8`
  reproducing the exact counts `664`, `24`, and `2,968`.
-/
