import Langlands.FixedFlagTwistedGerms.Partitions
import Langlands.FixedFlagTwistedGerms.PartitionChecks
import Langlands.FixedFlagTwistedGerms.Flags
import Langlands.FixedFlagTwistedGerms.Germ
import Langlands.FixedFlagTwistedGerms.FiniteFieldChecks
import Langlands.FixedFlagTwistedGerms.SO5Flags
import Langlands.FixedFlagTwistedGerms.SO5Bridge
import Langlands.FixedFlagTwistedGerms.PurePair
import Langlands.FixedFlagTwistedGerms.Speh

/-!
# Preprint 33: Fixed-Flag Twisted Character Germs, Bi-Torsor Wavefront Collapse, and the
`GL_5` Speh Quotient for Every Odd Residual Characteristic

Umbrella module.  Theorem-by-theorem coverage:

## Theorem A (`th:flags`)

* `Flags` — over an arbitrary field, for a nondegenerate reflexive form: the outer
  involution `(U, W) ↦ (W^⊥, U^⊥)` (`perpFlag_perpFlag`), its fixed flags `(U, U^⊥)`
  (`perpFlag_fixed_iff`), the twisted action with square `h^2`
  (`twistedFlag_twistedFlag`), and the identification of `hθ_B`-fixed flags with the
  `h`-stable totally isotropic `U` (`twistedFlag_fixed_iff_isotropic`, with the
  pro-`p`/odd-order root hypothesis `twistedFlag_fixed_iff_of_odd_order`); full
  stabilizers of a Lagrangian in the split even form have determinant `1`
  (`det_eq_one_of_stabilizes_lagrangian`).
* `Germ` — tangent determinants (`det_one_sub_sq`, `abs_det_one_sub_sq_of_unit`,
  `padicInt_one_add_isUnit`), the descent Jacobian (`jacobian_identity`,
  `det_one_sub_eq`), the flip trace `tr((D⊗E)∘flip) = tr(DE)`
  (`trace_kronecker_flip`), and the summation formulas (eq:flags)/(eq:ordinary), the
  two-orbit split case and the vanishing case, conditional on `TwistedDescentData`
  (Lemaire descent + ordinary induced character formula).
* `FiniteFieldChecks`, `SO5Flags` — kernel checks of `verify.py`: `(q+1)(q^2+1)`
  Lagrangians for the alternating form, `2(q+1)` (two families of `q+1`) for split and
  `0` for nonsplit symmetric forms in dimension four, and the dimension-five fixed-flag
  identification for a unipotent isometry over `𝔽_3, 𝔽_5, 𝔽_7`
  (`FiniteField.check_flags_dimension_five`, chunked for `𝔽_5, 𝔽_7` with a proved
  decomposition and bridge `SO5Bridge`).

## Theorem B (`th:pair`)

* `Partitions`, `PartitionChecks` — transposes of unions, `(p ∪ p)^t = 2p^t`,
  `(p ∪ p ∪ [1])^t = 2p^t + [1]`, symplectic self-collapse of `2λ`, uniqueness and
  enumerated soundness of collapses, and all `verify.py` checks through `GL_15`.
* `PurePair` — the pinned table (`pinned_table`), the induced orbit as the collapse of
  the transpose (`induced_eq_collapse_transpose`), the wavefront singleton conditional
  on `PurePairGermData` (`PurePairGermData.wavefront_singleton`), and the determinant
  obstruction (`no_full_degree_pure_pair`).

## Theorem C (`th:speh`)

* `Speh` — the subregular fibre over any field of characteristic `≠ 2`
  (`normalizedFibre_ncard`: two points if `D_X` split, none otherwise), uniqueness of the
  split class (`split_class_unique`), the coefficient `-2d(ρ)/d(St_2)·1_{split}`
  (`SubregularData.coeff_formula`), the Aubert sign algebra (`stable_identity`), the
  separating test and `𝔭^m(S) = {[3,1,1]}` (`SpehGermData.wavefront_eq`), with the
  `p`-adic inputs as explicit hypothesis structures; the rank-two chains and dimensions
  are in `PartitionChecks` and the finite fibre counts in `FiniteFieldChecks`.
-/

