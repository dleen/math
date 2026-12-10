import Langlands.WhittakerTwistedBZSV.Abstract
import Langlands.WhittakerTwistedBZSV.Twisted
import Langlands.WhittakerTwistedBZSV.Examples
import Langlands.WhittakerTwistedBZSV.WeightRepBridge

/-! Formalization of Preprint 31, *Abstract Two-Level Weight Cuts and the
Whittaker-Twisted Ben-Zvi–Sakellaridis–Venkatesh Conjecture*.

* `Abstract`: Theorem A, Lemma `lem:strings`, the two-level closure argument, invariant
  alternating forms, both action conventions.
* `Twisted`: Theorem B (§4.3 from explicit geometric input; §4.4 separating cover,
  boundary terms, coincident color counting).
* `Examples`: Theorem C (Tables `tab:geom`, `tab:spin`) by verified certificates.
* `WeightRepBridge`: Bridge C. Paper 29 `WeightRep` cuts are Paper 31 constituents
  (`CutData.Constituent.ofWeightRep`), so Theorem A applies to genuine irreducible weight
  representations (`WeightRepBridge.theoremA_ofWeightRep`), with linear crossing
  isomorphisms (`WeightRepBridge.crossingIso`, `crossing_linear`).
-/

