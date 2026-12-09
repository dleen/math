import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cubic Artin local projector and signed Hecke packets

This module proves the algebra and infinite-sum bookkeeping of the local
coefficient table.  The four local types and their trace/determinant data are
an explicit model, not a construction of a Galois representation.  An
application to Artin representations, inertia, or Hecke eigenforms must supply
`ArtinHeckeIdentification`; no such arithmetic identification is asserted here.
In particular, no theorem asserts automorphy, a fixed level, or a Collatz bound.

The square coefficient is the degree-two Euler-factor recurrence
`a(p²) = a(p)² - det`.  Its difference with `a(p)` is the unramified indicator.
Consequently `1 + a(p) - a(p²)` projects onto the ramified types.  All packet
identities allow arbitrary signed real weights; no positivity is assumed.
-/

open scoped BigOperators

namespace Langlands.HeckeSeamPacket

noncomputable section

/-- The four types in the cubic dihedral local table.  The ramified case is
the case with zero inertia-invariant space, so its local Euler factor is `1`.
Whether an arithmetic object has this type is an external identification. -/
inductive CubicArtinLocalType where
  | splitIdentity
  | splitOrderThree
  | inert
  | ramified
  deriving DecidableEq

namespace CubicArtinLocalType

/-- The trace in the four-case model. -/
def aP : CubicArtinLocalType → ℝ
  | .splitIdentity => 2
  | .splitOrderThree => -1
  | .inert => 0
  | .ramified => 0

/-- The determinant in the local Euler denominator.  At the zero-dimensional
ramified type both nonconstant denominator coefficients are zero. -/
def determinant : CubicArtinLocalType → ℝ
  | .splitIdentity => 1
  | .splitOrderThree => 1
  | .inert => -1
  | .ramified => 0

/-- The coefficient of the square in the reciprocal local Euler factor. -/
def aPSq (t : CubicArtinLocalType) : ℝ := aP t ^ 2 - determinant t

/-- Indicator for the three unramified types. -/
def unramified (t : CubicArtinLocalType) : ℝ :=
  if t = .ramified then 0 else 1

/-- Indicator for the ramified type. -/
def ramifiedIndicator (t : CubicArtinLocalType) : ℝ :=
  if t = .ramified then 1 else 0

@[simp] theorem splitIdentity_table :
    (aP .splitIdentity, aPSq .splitIdentity) = (2, 3) := by
  norm_num [aP, aPSq, determinant]

@[simp] theorem splitOrderThree_table :
    (aP .splitOrderThree, aPSq .splitOrderThree) = (-1, 0) := by
  norm_num [aP, aPSq, determinant]

@[simp] theorem inert_table :
    (aP .inert, aPSq .inert) = (0, 1) := by
  norm_num [aP, aPSq, determinant]

@[simp] theorem ramified_table :
    (aP .ramified, aPSq .ramified) = (0, 0) := by
  norm_num [aP, aPSq, determinant]

/-- The exact local difference, including the ramified zero-space case. -/
theorem square_sub_prime (t : CubicArtinLocalType) :
    aPSq t - aP t = unramified t := by
  cases t <;> norm_num [aP, aPSq, determinant, unramified]
  all_goals decide

/-- The complementary ramification projector. -/
theorem ramified_projector (t : CubicArtinLocalType) :
    1 + aP t - aPSq t = ramifiedIndicator t := by
  cases t <;> norm_num [aP, aPSq, determinant, ramifiedIndicator]
  all_goals decide

theorem aP_abs_le (t : CubicArtinLocalType) : |aP t| ≤ 2 := by
  cases t <;> norm_num [aP]

theorem aPSq_abs_le (t : CubicArtinLocalType) : |aPSq t| ≤ 3 := by
  cases t <;> norm_num [aP, aPSq, determinant]

theorem weighted_ramified_projector (t : CubicArtinLocalType) (w : ℝ) :
    (if t = .ramified then w else 0) = w + w * aP t - w * aPSq t := by
  calc
    _ = w * ramifiedIndicator t := by
      by_cases ht : t = .ramified <;> simp [ramifiedIndicator, ht]
    _ = _ := by rw [← ramified_projector]; ring

end CubicArtinLocalType

variable {ι : Type*}

/-- The imported arithmetic content, kept as an assumption: the actual
prime and prime-square coefficients have the stated local Artin table.
Proving this interface for Galois/Hecke objects is outside this module. -/
structure ArtinHeckeIdentification (localType : ι → CubicArtinLocalType)
    (primeCoefficient primeSquareCoefficient : ι → ℝ) : Prop where
  prime_eq : ∀ i, primeCoefficient i = (localType i).aP
  primeSquare_eq : ∀ i, primeSquareCoefficient i = (localType i).aPSq

/-- The local difference for imported coefficients, conditional on their
identification with the explicit Artin model. -/
theorem identified_square_sub_prime
    {localType : ι → CubicArtinLocalType}
    {primeCoefficient primeSquareCoefficient : ι → ℝ}
    (h : ArtinHeckeIdentification localType primeCoefficient primeSquareCoefficient)
    (i : ι) :
    primeSquareCoefficient i - primeCoefficient i = (localType i).unramified := by
  rw [h.primeSquare_eq i, h.prime_eq i]
  exact (localType i).square_sub_prime

/-- Uniformly bounded multipliers preserve summability of real signed weights.
The comparison uses Mathlib's absolute-summability and norm comparison results. -/
theorem summable_weight_mul_of_abs_le {weight coefficient : ι → ℝ}
    (hweight : Summable weight) {C : ℝ}
    (hcoefficient : ∀ i, |coefficient i| ≤ C) :
    Summable (fun i => weight i * coefficient i) := by
  apply (hweight.abs.mul_left C).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hcoefficient i) (abs_nonneg (weight i))).trans_eq
    (mul_comm _ _)

theorem summable_weight_aP (localType : ι → CubicArtinLocalType)
    {weight : ι → ℝ} (hweight : Summable weight) :
    Summable (fun i => weight i * (localType i).aP) :=
  summable_weight_mul_of_abs_le hweight fun i => (localType i).aP_abs_le

theorem summable_weight_aPSq (localType : ι → CubicArtinLocalType)
    {weight : ι → ℝ} (hweight : Summable weight) :
    Summable (fun i => weight i * (localType i).aPSq) :=
  summable_weight_mul_of_abs_le hweight fun i => (localType i).aPSq_abs_le

/-- The coefficient at `1` for a packet of normalized constituents. -/
def B1 (weight : ι → ℝ) : ℝ := ∑' i, weight i

/-- The packet's prime coefficient in the explicit local model. -/
def Bp (localType : ι → CubicArtinLocalType) (weight : ι → ℝ) : ℝ :=
  ∑' i, weight i * (localType i).aP

/-- The packet's prime-square coefficient in the explicit local model. -/
def BpSq (localType : ι → CubicArtinLocalType) (weight : ι → ℝ) : ℝ :=
  ∑' i, weight i * (localType i).aPSq

/-- Exact ramified packet mass.  Its summands retain their original signs. -/
def ramifiedMass (localType : ι → CubicArtinLocalType) (weight : ι → ℝ) : ℝ :=
  ∑' i, if localType i = .ramified then weight i else 0

theorem summable_ramified_weight (localType : ι → CubicArtinLocalType)
    {weight : ι → ℝ} (hweight : Summable weight) :
    Summable (fun i => if localType i = .ramified then weight i else 0) := by
  have h := (hweight.add (summable_weight_aP localType hweight)).sub
    (summable_weight_aPSq localType hweight)
  exact h.congr fun i => (CubicArtinLocalType.weighted_ramified_projector
    (localType i) (weight i)).symm

/-- The signed summable packet identity.  It is valid for every index type
and every summable real family of weights, including empty and finite packets. -/
theorem ramifiedMass_eq (localType : ι → CubicArtinLocalType)
    {weight : ι → ℝ} (hweight : Summable weight) :
    ramifiedMass localType weight = B1 weight + Bp localType weight - BpSq localType weight := by
  unfold ramifiedMass B1 Bp BpSq
  calc
    _ = ∑' i, (weight i + weight i * (localType i).aP -
        weight i * (localType i).aPSq) :=
      tsum_congr fun i => (localType i).weighted_ramified_projector (weight i)
    _ = _ := by
      rw [(hweight.add (summable_weight_aP localType hweight)).tsum_sub
        (summable_weight_aPSq localType hweight)]
      rw [hweight.tsum_add (summable_weight_aP localType hweight)]

/-- The same identity for actual coefficients supplied through the imported
Galois/Hecke identification.  The conclusion does not establish that import. -/
theorem identified_ramifiedMass_eq
    {localType : ι → CubicArtinLocalType}
    {primeCoefficient primeSquareCoefficient weight : ι → ℝ}
    (h : ArtinHeckeIdentification localType primeCoefficient primeSquareCoefficient)
    (hweight : Summable weight) :
    ramifiedMass localType weight = (∑' i, weight i) +
      (∑' i, weight i * primeCoefficient i) -
      (∑' i, weight i * primeSquareCoefficient i) := by
  simp_rw [h.prime_eq, h.primeSquare_eq]
  exact ramifiedMass_eq localType hweight

/-- A finite panel multiplies the local projectors and selects constituents
ramified at every place in that panel. -/
theorem finite_panel_projector {P : Type*} (panel : Finset P)
    (localType : P → CubicArtinLocalType) :
    (∏ p ∈ panel, (1 + (localType p).aP - (localType p).aPSq)) =
      if ∀ p ∈ panel, localType p = .ramified then 1 else 0 := by
  classical
  induction panel using Finset.induction_on with
  | empty => simp
  | @insert p panel hp ih =>
    rw [Finset.prod_insert hp, ih]
    rw [(localType p).ramified_projector]
    simp only [CubicArtinLocalType.ramifiedIndicator, Finset.mem_insert,
      forall_eq_or_imp]
    split_ifs <;> simp_all

end

end Langlands.HeckeSeamPacket
