import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-!
# Calibrated windows and primitive quotient certificates

Sources: `results/window-book.md` §§3–6.1, `results/individual-division.md`
§§3.2, 3.4, 5, `results/frozen-window-content.md` §§1–2, 5.2, and
`results/window-transport.md` §§4–5.

The finite owner condition, banded area calculation, full-sum detection and
pair-block independence are proved here. The area is encoded by its actual
alternating coordinate evaluations. Point admission, clean-prime covectors,
density one and the actual-fiber H27 theorem are separate arithmetic inputs;
the transfer to a primitive point quotient retains its exact kernel hypothesis.
The abstract group statements do not construct an elliptic curve or a point field.
-/

namespace Langlands.Window

open scoped BigOperators

abbrev F3 := ZMod 3

section Area

/-- A state coordinate, evaluated at a private covector normalized to one. -/
def coordinate (j i : ℕ) : F3 := if i = j then 1 else 0

/-- The coordinate of `t_(i+1) - t_i` at the owner `j`. -/
def delta (i j : ℕ) : F3 := coordinate j (i + 1) - coordinate j i

/-- Evaluation of `delta_i ∧ delta_(i+1)` on the private pair `(j,k)`. -/
def areaTerm (i j k : ℕ) : F3 :=
  delta i j * delta (i + 1) k - delta i k * delta (i + 1) j

theorem areaTerm_middle (i a : ℕ) :
    areaTerm i (a + 1) (a + 2) =
      (if i = a then 1 else 0) + (if i = a + 1 then 1 else 0) := by
  unfold areaTerm delta coordinate
  split_ifs <;> norm_num <;> omega

theorem areaTerm_distance_two (i a : ℕ) :
    areaTerm i a (a + 2) = -(if i = a then 1 else 0) := by
  unfold areaTerm delta coordinate
  split_ifs <;> norm_num <;> omega

theorem areaTerm_zero_of_gap (i j k : ℕ) (h : j + 2 < k) :
    areaTerm i j k = 0 := by
  unfold areaTerm delta coordinate
  split_ifs <;> norm_num <;> omega

/-- There are `m = n-2` coefficients for `n` states. -/
abbrev Coefficients (m : ℕ) := Fin m → F3

/-- Coefficients outside the full point list are zero. -/
def coeffAt {m : ℕ} (c : Coefficients m) (i : ℕ) : F3 :=
  if h : i < m then c ⟨i, h⟩ else 0

theorem sum_indicator {m : ℕ} (c : Coefficients m) (a : ℕ) :
    (∑ i : Fin m, c i * (if i.val = a then 1 else 0)) = coeffAt c a := by
  classical
  by_cases ha : a < m
  · rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin m)]
    · simp [coeffAt, ha]
    · intro i _ hi
      have hia : i.val ≠ a := fun h => hi (Fin.ext h)
      simp [hia]
    · simp
  · have hia (i : Fin m) : i.val ≠ a := by omega
    simp [hia, coeffAt, ha]

/-- The actual full weighted area evaluated on two coordinate covectors. -/
def area {m : ℕ} (c : Coefficients m) (j k : ℕ) : F3 :=
  ∑ i : Fin m, c i * areaTerm i.val j k

theorem area_middle {m : ℕ} (c : Coefficients m) (a : ℕ) :
    area c (a + 1) (a + 2) = coeffAt c a + coeffAt c (a + 1) := by
  simp only [area, areaTerm_middle, mul_add, Finset.sum_add_distrib, sum_indicator]

theorem area_distance_two {m : ℕ} (c : Coefficients m) (a : ℕ) :
    area c a (a + 2) = -coeffAt c a := by
  simp only [area, areaTerm_distance_two, mul_neg, Finset.sum_neg_distrib, sum_indicator]

theorem area_zero_of_gap {m : ℕ} (c : Coefficients m) (j k : ℕ)
    (h : j + 2 < k) : area c j k = 0 := by
  simp [area, areaTerm_zero_of_gap _ _ _ h]

/-- Normalized private covectors on actual, possibly dependent state classes
give exactly the coordinate area used below. No independence of all states is assumed. -/
theorem normalized_covectors_evaluate_area {m : ℕ} {V : Type*}
    [AddCommGroup V] [Module F3 V] (t : ℕ → V) (ell₁ ell₂ : V →ₗ[F3] F3)
    (j k : ℕ) (hleft : ∀ i, i < m + 2 → ell₁ (t i) = coordinate j i)
    (hright : ∀ i, i < m + 2 → ell₂ (t i) = coordinate k i) (c : Coefficients m) :
    (∑ i : Fin m, c i *
      (ell₁ (t (i.val + 1) - t i.val) * ell₂ (t (i.val + 2) - t (i.val + 1)) -
        ell₁ (t (i.val + 2) - t (i.val + 1)) * ell₂ (t (i.val + 1) - t i.val))) =
      area c j k := by
  unfold area
  apply Finset.sum_congr rfl
  intro i _
  have hi₀ : i.val < m + 2 := by omega
  have hi₁ : i.val + 1 < m + 2 := by omega
  have hi₂ : i.val + 2 < m + 2 := by omega
  simp only [map_sub, hleft _ hi₀, hleft _ hi₁, hleft _ hi₂, hright _ hi₀, hright _ hi₁,
    hright _ hi₂, areaTerm, delta, Nat.add_assoc]
  ring

/-- Ordered owner pairs inside the same complete `m+2`-state window. -/
def OwnerPair (m : ℕ) (C : ℕ → Prop) :=
  {p : Fin (m + 2) × Fin (m + 2) // C p.1.val ∧ C p.2.val ∧ p.1 < p.2}

/-- Restriction of the full weighted area to private owner coordinates. -/
def privateAreaMap (m : ℕ) (C : ℕ → Prop) :
    Coefficients m →ₗ[F3] (OwnerPair m C → F3) where
  toFun c p := area c p.val.1.val p.val.2.val
  map_add' c d := by
    funext p
    simp only [area, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext p
    simp only [area, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply]

/-- The arithmetic supplier in Book §5 supplies exactly this combinatorial condition. -/
def GoodOwners (m : ℕ) (C : ℕ → Prop) : Prop :=
  ∀ j, j + 1 < m + 2 → C j ∨ C (j + 1)

theorem four_state_owner_cases (C : ℕ → Prop) (a : ℕ)
    (h₀ : C a ∨ C (a + 1)) (h₁ : C (a + 1) ∨ C (a + 2))
    (h₂ : C (a + 2) ∨ C (a + 3)) :
    (C (a + 1) ∧ C (a + 2)) ∨
      (C a ∧ C (a + 2)) ∨ (C (a + 1) ∧ C (a + 3)) := by
  tauto

/-- The full `+1` coefficient list; no terms are selected or discarded. -/
def fullCoefficients (m : ℕ) : Coefficients m := fun _ => 1

/-- Every good window with at least four states detects its full area. -/
theorem full_area_ne_zero {m : ℕ} (hm : 2 ≤ m) (C : ℕ → Prop)
    (hC : GoodOwners m C) : privateAreaMap m C (fullCoefficients m) ≠ 0 := by
  intro hzero
  have hc := four_state_owner_cases C 0 (hC 0 (by omega))
    (hC 1 (by omega)) (hC 2 (by omega))
  rcases hc with h | h | h
  · let p : OwnerPair m C :=
      ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), h.1, h.2, by change (1 : ℕ) < 2; omega⟩
    have hp := congrFun hzero p
    change area (fullCoefficients m) (0 + 1) (0 + 2) = 0 at hp
    rw [area_middle] at hp
    norm_num [coeffAt, fullCoefficients, show 0 < m by omega,
      show 1 < m by omega] at hp
    exact (by decide : (2 : F3) ≠ 0) hp
  · let p : OwnerPair m C :=
      ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), h.1, h.2, by change (0 : ℕ) < 2; omega⟩
    have hp := congrFun hzero p
    change area (fullCoefficients m) 0 (0 + 2) = 0 at hp
    rw [area_distance_two] at hp
    norm_num [coeffAt, fullCoefficients, show 0 < m by omega] at hp
  · let p : OwnerPair m C :=
      ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), h.1, h.2, by change (1 : ℕ) < 3; omega⟩
    have hp := congrFun hzero p
    change area (fullCoefficients m) 1 (1 + 2) = 0 at hp
    rw [area_distance_two] at hp
    norm_num [coeffAt, fullCoefficients, show 1 < m by omega] at hp

/-- Ownership in the larger paid window remains ownership in each subwindow. -/
theorem GoodOwners.subwindow {m : ℕ} {C : ℕ → Prop} (hC : GoodOwners m C)
    (t L : ℕ) (hfit : t + L ≤ m) : GoodOwners L (fun j => C (t + j)) := by
  intro j hj
  have h := hC (t + j) (by omega)
  simpa only [Nat.add_assoc] using h

/-- Every complete subinterval with at least four states is detected
simultaneously by the same larger-window ownership certificate. -/
theorem all_subwindow_full_areas_ne_zero {m : ℕ} (C : ℕ → Prop)
    (hC : GoodOwners m C) :
    ∀ t L, 2 ≤ L → t + L ≤ m →
      privateAreaMap L (fun j => C (t + j)) (fullCoefficients L) ≠ 0 := by
  intro t L hL hfit
  exact full_area_ne_zero hL _ (hC.subwindow t L hfit)

/-- All coefficients equal to a common nonzero residue retain full-window detection. -/
theorem constant_weights_area_ne_zero {m : ℕ} (hm : 2 ≤ m) (C : ℕ → Prop)
    (hC : GoodOwners m C) (r : F3) (hr : r ≠ 0) :
    privateAreaMap m C (fun _ => r) ≠ 0 := by
  have heq : (fun _ : Fin m => r) = r • fullCoefficients m := by
    funext i
    simp [fullCoefficients]
  rw [heq, map_smul]
  exact smul_ne_zero hr (full_area_ne_zero hm C hC)

/-- The coefficient vector of `q_(2b) + q_(2b+1)`. -/
def pairBlock (m : ℕ) (b : Fin (m / 2)) : Coefficients m :=
  fun i => if i.val = 2 * b.val ∨ i.val = 2 * b.val + 1 then 1 else 0

/-- A weighted sum of pair blocks repeats each weight on its two coefficients. -/
theorem pairBlock_sum_coeff {m : ℕ} (g : Fin (m / 2) → F3) (b : Fin (m / 2))
    (e : ℕ) (he : e ≤ 1) :
    coeffAt (∑ a, g a • pairBlock m a) (2 * b.val + e) = g b := by
  classical
  have hbound : 2 * b.val + e < m := by have := b.isLt; omega
  rw [coeffAt, dif_pos hbound]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · have he' : e = 0 ∨ e = 1 := by omega
    rcases he' with rfl | rfl <;> simp [pairBlock]
  · intro a _ hab
    have hav : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hnot : ¬ (2 * b.val + e = 2 * a.val ∨
        2 * b.val + e = 2 * a.val + 1) := by omega
    simp [pairBlock, hnot]
  · simp

/-- Book §6.1: the detecting matrix is diagonal although state intervals overlap. -/
theorem pairBlock_privateArea_linearIndependent {m : ℕ} (C : ℕ → Prop)
    (hC : GoodOwners m C) :
    LinearIndependent F3 (fun b : Fin (m / 2) => privateAreaMap m C (pairBlock m b)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hrel b
  let c : Coefficients m := ∑ a, g a • pairBlock m a
  have hc : privateAreaMap m C c = 0 := by
    simpa only [c, map_sum, map_smul] using hrel
  have hb : 2 * b.val + 1 < m := by have := b.isLt; omega
  have h₀ : coeffAt c (2 * b.val) = g b := by
    simpa only [c, Nat.add_zero] using pairBlock_sum_coeff g b 0 (by omega)
  have h₁ : coeffAt c (2 * b.val + 1) = g b :=
    pairBlock_sum_coeff g b 1 (by omega)
  have howners := four_state_owner_cases C (2 * b.val)
    (hC (2 * b.val) (by omega)) (hC (2 * b.val + 1) (by omega))
    (hC (2 * b.val + 2) (by omega))
  rcases howners with h | h | h
  · let p : OwnerPair m C :=
      ⟨(⟨2 * b.val + 1, by omega⟩, ⟨2 * b.val + 2, by omega⟩), h.1, h.2, by
        change 2 * b.val + 1 < 2 * b.val + 2
        omega⟩
    have hp := congrFun hc p
    change area c (2 * b.val + 1) (2 * b.val + 2) = 0 at hp
    rw [area_middle, h₀, h₁] at hp
    have hg : (2 : F3) * g b = 0 := by simpa only [two_mul] using hp
    exact (mul_eq_zero.mp hg).resolve_left (by decide)
  · let p : OwnerPair m C :=
      ⟨(⟨2 * b.val, by omega⟩, ⟨2 * b.val + 2, by omega⟩), h.1, h.2, by
        change 2 * b.val < 2 * b.val + 2
        omega⟩
    have hp := congrFun hc p
    change area c (2 * b.val) (2 * b.val + 2) = 0 at hp
    rw [area_distance_two, h₀] at hp
    exact neg_eq_zero.mp hp
  · let p : OwnerPair m C :=
      ⟨(⟨2 * b.val + 1, by omega⟩, ⟨2 * b.val + 3, by omega⟩), h.1, h.2, by
        change 2 * b.val + 1 < 2 * b.val + 3
        omega⟩
    have hp := congrFun hc p
    change area c (2 * b.val + 1) ((2 * b.val + 1) + 2) = 0 at hp
    rw [area_distance_two, h₁] at hp
    exact neg_eq_zero.mp hp

end Area

section Sharpness

/-- The extremal owner pattern in Book §6.1; no orbit realization is claimed. -/
def oddOwners (j : ℕ) : Prop := j % 2 = 1

theorem oddOwners_good (m : ℕ) : GoodOwners m oddOwners := by
  intro j _
  unfold oddOwners
  omega

/-- For the odd-owner pattern, the private restriction detects exactly the
odd-indexed coefficients, rather than all coefficients. -/
theorem oddOwners_privateArea_zero_iff {m : ℕ} (c : Coefficients m) :
    privateAreaMap m oddOwners c = 0 ↔
      ∀ i : Fin m, i.val % 2 = 1 → c i = 0 := by
  constructor
  · intro hzero i hi
    let p : OwnerPair m oddOwners :=
      ⟨(⟨i.val, by omega⟩, ⟨i.val + 2, by omega⟩), hi, by
        dsimp [oddOwners]
        omega, by change i.val < i.val + 2; omega⟩
    have hp := congrFun hzero p
    change area c i.val (i.val + 2) = 0 at hp
    rw [area_distance_two] at hp
    simpa only [coeffAt, dif_pos i.isLt, neg_eq_zero] using hp
  · intro hc
    funext p
    change area c p.val.1.val p.val.2.val = 0
    have hjodd : p.val.1.val % 2 = 1 := p.prop.1
    have hkodd : p.val.2.val % 2 = 1 := p.prop.2.1
    have hjk : p.val.1.val < p.val.2.val := p.prop.2.2
    by_cases hnear : p.val.2.val = p.val.1.val + 2
    · rw [hnear, area_distance_two]
      by_cases hj : p.val.1.val < m
      · simp only [coeffAt, dif_pos hj, hc ⟨p.val.1.val, hj⟩ hjodd, neg_zero]
      · simp only [coeffAt, dif_neg hj, neg_zero]
    · apply area_zero_of_gap
      omega

/-- The extremal pattern sees precisely one coefficient per pair block. -/
theorem oddOwners_area_eq_pairBlock_sum {m : ℕ} (c : Coefficients m) :
    privateAreaMap m oddOwners c =
      ∑ b : Fin (m / 2), coeffAt c (2 * b.val + 1) •
        privateAreaMap m oddOwners (pairBlock m b) := by
  classical
  let g : Fin (m / 2) → F3 := fun b => coeffAt c (2 * b.val + 1)
  let s : Coefficients m := ∑ b, g b • pairBlock m b
  have hz : privateAreaMap m oddOwners (c - s) = 0 := by
    rw [oddOwners_privateArea_zero_iff]
    intro i hi
    have hbound : i.val / 2 < m / 2 := by have := i.isLt; omega
    let b : Fin (m / 2) := ⟨i.val / 2, hbound⟩
    have hindex : 2 * b.val + 1 = i.val := by dsimp [b]; omega
    have hs := pairBlock_sum_coeff g b 1 (by omega)
    rw [hindex] at hs
    have hgb : g b = c i := by
      dsimp [g]
      rw [hindex]
      simp only [coeffAt, dif_pos i.isLt]
    rw [hgb] at hs
    have hsi : s i = c i := by
      simpa only [s, coeffAt, dif_pos i.isLt] using hs
    simp only [Pi.sub_apply, hsi, sub_self]
  have heq : privateAreaMap m oddOwners c = privateAreaMap m oddOwners s :=
    sub_eq_zero.mp (by simpa only [map_sub] using hz)
  simpa only [s, g, map_sum, map_smul] using heq

/-- All private areas in the extremal pattern are spanned by the pair blocks. -/
theorem oddOwners_privateArea_range (m : ℕ) :
    LinearMap.range (privateAreaMap m oddOwners) =
      Submodule.span F3 (Set.range (fun b : Fin (m / 2) =>
        privateAreaMap m oddOwners (pairBlock m b))) := by
  classical
  apply le_antisymm
  · rintro x ⟨c, rfl⟩
    rw [oddOwners_area_eq_pairBlock_sum c]
    apply Submodule.sum_mem
    intro b _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨b, rfl⟩
    exact ⟨pairBlock m b, rfl⟩

/-- Thus `floor((n-2)/2)` is optimal for adjacent-pair ownership alone.
This is a combinatorial sharpness theorem, with no actual-orbit realization. -/
theorem oddOwners_privateArea_finrank (m : ℕ) :
    Module.finrank F3 (LinearMap.range (privateAreaMap m oddOwners)) = m / 2 := by
  rw [oddOwners_privateArea_range]
  simpa only [Fintype.card_fin] using finrank_span_eq_card
    (pairBlock_privateArea_linearIndependent oddOwners (oddOwners_good m))

end Sharpness

section PrimitiveQuotient

variable {U V W : Type*} [AddCommGroup U] [Module F3 U]
  [AddCommGroup V] [Module F3 V] [AddCommGroup W] [Module F3 W]

/-- An area quotient can detect relations among point classes without classifying
every zero-area class. Only the stated direction of kernel containment is used. -/
theorem linearIndependent_of_ker_le {ι : Type*} [Fintype ι]
    (v : ι → U) (f : U →ₗ[F3] V) (A : U →ₗ[F3] W)
    (hker : LinearMap.ker f ≤ LinearMap.ker A)
    (hA : LinearIndependent F3 (fun i => A (v i))) :
    LinearIndependent F3 (fun i => f (v i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hrel i
  have hf : (∑ j, g j • v j) ∈ LinearMap.ker f := by
    change f (∑ j, g j • v j) = 0
    simpa only [map_sum, map_smul] using hrel
  have harea := hker hf
  change A (∑ j, g j • v j) = 0 at harea
  exact Fintype.linearIndependent_iff.mp hA g
    (by simpa only [map_sum, map_smul] using harea) i

/-- An admitted actual area map and its coordinate evaluations imply the exact
kernel premise consumed by the combinatorial theorem. -/
theorem private_kernel_of_area_admission {m : ℕ} (C : ℕ → Prop)
    (f : Coefficients m →ₗ[F3] V) (A : Coefficients m →ₗ[F3] W)
    (evaluate : W →ₗ[F3] (OwnerPair m C → F3))
    (hcoordinates : evaluate.comp A = privateAreaMap m C)
    (hH27 : LinearMap.ker f ≤ LinearMap.ker A) :
    LinearMap.ker f ≤ LinearMap.ker (privateAreaMap m C) := by
  intro c hc
  change privateAreaMap m C c = 0
  rw [← hcoordinates]
  change evaluate (A c) = 0
  have hAc : A c = 0 := hH27 hc
  rw [hAc, map_zero]

/-- The full-list point class is nonzero after the separate actual-fiber admission. -/
theorem full_primitive_class_ne_zero {m : ℕ} (hm : 2 ≤ m) (C : ℕ → Prop)
    (hC : GoodOwners m C) (f : Coefficients m →ₗ[F3] V)
    (hker : LinearMap.ker f ≤ LinearMap.ker (privateAreaMap m C)) :
    f (fullCoefficients m) ≠ 0 := by
  intro hf
  exact full_area_ne_zero hm C hC (hker hf)

/-- The `floor((n-2)/2)` primitive classes are independent, conditional only on
the explicitly separate point/area kernel admission. -/
theorem pairBlock_primitive_linearIndependent {m : ℕ} (C : ℕ → Prop)
    (hC : GoodOwners m C) (f : Coefficients m →ₗ[F3] V)
    (hker : LinearMap.ker f ≤ LinearMap.ker (privateAreaMap m C)) :
    LinearIndependent F3 (fun b : Fin (m / 2) => f (pairBlock m b)) :=
  linearIndependent_of_ker_le (pairBlock m) f (privateAreaMap m C) hker
    (pairBlock_privateArea_linearIndependent C hC)

/-- A finite generated subspace, with no finite-rank assumption on the full
arithmetic point group. -/
theorem pairBlock_primitive_span_finrank {m : ℕ} (C : ℕ → Prop)
    (hC : GoodOwners m C) (f : Coefficients m →ₗ[F3] V)
    (hker : LinearMap.ker f ≤ LinearMap.ker (privateAreaMap m C)) :
    Module.finrank F3
      (Submodule.span F3 (Set.range (fun b : Fin (m / 2) => f (pairBlock m b)))) =
        m / 2 := by
  simpa only [Fintype.card_fin] using
    finrank_span_eq_card (pairBlock_primitive_linearIndependent C hC f hker)

/-- The coordinate area factors through the coefficient space modulo relations
of the admitted primitive point classes. -/
def primitiveAreaFactor {m : ℕ} (C : ℕ → Prop)
    (f : Coefficients m →ₗ[F3] V)
    (hker : LinearMap.ker f ≤ LinearMap.ker (privateAreaMap m C)) :
    (Coefficients m ⧸ LinearMap.ker f) →ₗ[F3] (OwnerPair m C → F3) :=
  (LinearMap.ker f).liftQ (privateAreaMap m C) hker

theorem primitiveAreaFactor_mk {m : ℕ} (C : ℕ → Prop)
    (f : Coefficients m →ₗ[F3] V)
    (hker : LinearMap.ker f ≤ LinearMap.ker (privateAreaMap m C))
    (c : Coefficients m) :
    primitiveAreaFactor C f hker (Submodule.Quotient.mk c) = privateAreaMap m C c :=
  rfl

end PrimitiveQuotient

section CMReturn

variable {M : Type*} [AddCommGroup M]

/-- Divisibility modulo every torsion error, expressed without a chosen translate. -/
def DivisibleModTorsion (J : M →+ M) (q : M) : Prop :=
  ∃ z, IsOfFinAddOrder (q - J z)

/-- Individual-division §3.4: the literal return needs the kernel inclusion.
For the actual curve this is supplied by `E[J] = J E[3]` and rational full 3-torsion. -/
theorem negative_J_divisible_twice_iff (J : M →+ M)
    (hker : J.ker ≤ J.range) (q : M) :
    (∃ z, J (J z) = -J q) ↔ ∃ z, J z = q := by
  constructor
  · rintro ⟨z, hz⟩
    have hk : q + J z ∈ J.ker := by
      change J (q + J z) = 0
      rw [map_add, hz, add_neg_cancel]
    obtain ⟨w, hw⟩ := hker hk
    refine ⟨w - z, ?_⟩
    rw [map_sub, hw, add_sub_cancel_right]
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by simp⟩

/-- The CM identity itself proves that a J-preimage of torsion is torsion. -/
theorem J_preimage_torsion (J : M →+ M)
    (hJ : ∀ x, J (J x) = -(3 • x)) {x : M}
    (hx : IsOfFinAddOrder (J x)) : IsOfFinAddOrder x := by
  have hxx := J.isOfFinAddOrder hx
  rw [hJ] at hxx
  have hthree : IsOfFinAddOrder (3 • x) := by simpa using hxx.neg
  exact hthree.of_nsmul (by decide : (3 : ℕ) ≠ 0)

/-- The return modulo all torsion follows from `J² = [-3]`, without the stronger
literal kernel-in-image premise. -/
theorem negative_J_divisible_twice_modTorsion_iff (J : M →+ M)
    (hJ : ∀ x, J (J x) = -(3 • x)) (q : M) :
    DivisibleModTorsion (J.comp J) (-J q) ↔ DivisibleModTorsion J q := by
  constructor
  · rintro ⟨z, hz⟩
    have htor : IsOfFinAddOrder (J (q + J z)) := by
      have heq : J (q + J z) = -((-J q) - (J.comp J) z) := by
        simp only [map_add, AddMonoidHom.comp_apply]
        abel
      rw [heq]
      exact hz.neg
    have ht := J_preimage_torsion J hJ htor
    refine ⟨-z, ?_⟩
    simpa only [map_neg, sub_neg_eq_add] using ht
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    have ht := (J.isOfFinAddOrder hz).neg
    have heq : -J (q - J z) = -J q - (J.comp J) (-z) := by
      simp only [map_sub, map_neg, AddMonoidHom.comp_apply]
      abel
    rwa [heq] at ht

/-- Exact depth one modulo torsion from a primitive division point. -/
theorem primitive_negative_J_depth_one (J : M →+ M)
    (hJ : ∀ x, J (J x) = -(3 • x)) (q : M)
    (hq : ¬ DivisibleModTorsion J q) :
    (∃ z, J z = -J q) ∧ ¬ DivisibleModTorsion (J.comp J) (-J q) := by
  refine ⟨⟨-q, by simp⟩, ?_⟩
  exact fun h => hq ((negative_J_divisible_twice_modTorsion_iff J hJ q).mp h)

/-- The same return respects every full finite integer linear combination.
This transfers independent primitive classes to the next J-layer. -/
theorem negative_J_finite_relation {ι : Type*} [Fintype ι] (J : M →+ M)
    (hJ : ∀ x, J (J x) = -(3 • x)) (q : ι → M) (c : ι → ℤ) :
    DivisibleModTorsion (J.comp J) (∑ i, c i • (-J (q i))) ↔
      DivisibleModTorsion J (∑ i, c i • q i) := by
  have heq : (∑ i, c i • (-J (q i))) = -J (∑ i, c i • q i) := by
    simp only [map_sum, map_zsmul, smul_neg, Finset.sum_neg_distrib]
  rw [heq]
  exact negative_J_divisible_twice_modTorsion_iff J hJ _

end CMReturn

section ConstructedPrimitiveQuotient

variable {M : Type*} [AddCommGroup M]

/-- The CM group-law input. Constructing this action on the admitted elliptic
point group is a separate arithmetic obligation. -/
structure NormThreeAction (M : Type*) [AddCommGroup M] where
  J : M →+ M
  square : ∀ x, J (J x) = -(3 • x)

/-- The literal subgroup `JM + Tor(M)`, containing every torsion error. -/
def primitiveRelations (A : NormThreeAction M) : AddSubgroup M :=
  A.J.range ⊔ AddCommGroup.torsion M

/-- The actual abstract group quotient, rather than an assumed primitive vector space. -/
abbrev PrimitivePointQuotient (A : NormThreeAction M) := M ⧸ primitiveRelations A

theorem three_nsmul_mem_primitiveRelations (A : NormThreeAction M) (x : M) :
    3 • x ∈ primitiveRelations A := by
  apply AddSubgroup.mem_sup_left
  exact ⟨-A.J x, by rw [map_neg, A.square, neg_neg]⟩

/-- `3 = -J²` proves the scalar structure used in Book §6. -/
instance primitivePointQuotientModule (A : NormThreeAction M) :
    Module F3 (PrimitivePointQuotient A) :=
  QuotientAddGroup.zmodModule (three_nsmul_mem_primitiveRelations A)

def primitivePointClass (A : NormThreeAction M) : M →+ PrimitivePointQuotient A :=
  QuotientAddGroup.mk' (primitiveRelations A)

/-- Zero of the constructed quotient means precisely division modulo all torsion. -/
theorem primitivePointClass_zero_iff (A : NormThreeAction M) (q : M) :
    primitivePointClass A q = 0 ↔ DivisibleModTorsion A.J q := by
  change (q : M ⧸ primitiveRelations A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, primitiveRelations, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, t, ht, hsum⟩
    refine ⟨z, ?_⟩
    have hqt : q - A.J z = t := by rw [← hsum]; abel
    rw [hqt]
    exact ht
  · rintro ⟨z, hz⟩
    exact ⟨A.J z, ⟨z, rfl⟩, q - A.J z, hz, by abel⟩

/-- The full coefficient-to-point-class map is constructed by linear combination. -/
def pointClassMap {m : ℕ} (A : NormThreeAction M) (q : Fin m → M) :
    Coefficients m →ₗ[F3] PrimitivePointQuotient A :=
  Fintype.linearCombination F3 (fun i => primitivePointClass A (q i))

/-- The constructed linear combination has the literal representative obtained
from residues `0,1,2`; no unproved well-definedness premise is needed. -/
theorem pointClassMap_representative {m : ℕ} (A : NormThreeAction M)
    (q : Fin m → M) (c : Coefficients m) :
    pointClassMap A q c = primitivePointClass A (∑ i, (c i).val • q i) := by
  simp only [pointClassMap, Fintype.linearCombination_apply, map_sum, map_nsmul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    c i • primitivePointClass A (q i) =
        ((c i).val : F3) • primitivePointClass A (q i) := by
      rw [ZMod.natCast_zmod_val]
    _ = (c i).val • primitivePointClass A (q i) := by
      simp only [Nat.cast_smul_eq_nsmul]

theorem pointClassMap_zero_iff {m : ℕ} (A : NormThreeAction M)
    (q : Fin m → M) (c : Coefficients m) :
    pointClassMap A q c = 0 ↔
      DivisibleModTorsion A.J (∑ i, (c i).val • q i) := by
  rw [pointClassMap_representative, primitivePointClass_zero_iff]

def pairLeftIndex {m : ℕ} (b : Fin (m / 2)) : Fin m :=
  ⟨2 * b.val, by have := b.isLt; omega⟩

def pairRightIndex {m : ℕ} (b : Fin (m / 2)) : Fin m :=
  ⟨2 * b.val + 1, by have := b.isLt; omega⟩

theorem pairBlock_eq_singles {m : ℕ} (b : Fin (m / 2)) :
    pairBlock m b = Pi.single (pairLeftIndex b) 1 + Pi.single (pairRightIndex b) 1 := by
  funext i
  simp only [pairBlock, Pi.add_apply, Pi.single_apply, Fin.ext_iff,
    pairLeftIndex, pairRightIndex]
  split_ifs <;> norm_num <;> omega

/-- These are the actual pair sums in the constructed quotient. -/
theorem pointClassMap_pairBlock {m : ℕ} (A : NormThreeAction M)
    (q : Fin m → M) (b : Fin (m / 2)) :
    pointClassMap A q (pairBlock m b) =
      primitivePointClass A (q (pairLeftIndex b) + q (pairRightIndex b)) := by
  unfold pointClassMap
  rw [pairBlock_eq_singles, map_add, Fintype.linearCombination_apply_single,
    Fintype.linearCombination_apply_single]
  simp only [one_smul, map_add]

theorem pointClassMap_full {m : ℕ} (A : NormThreeAction M) (q : Fin m → M) :
    pointClassMap A q (fullCoefficients m) = primitivePointClass A (∑ i, q i) := by
  simp only [pointClassMap, Fintype.linearCombination_apply, fullCoefficients,
    one_smul, map_sum]

/-- The actual-fiber obstruction is the remaining named admission. Its input
is a literal relation among the supplied points, not desired independence. -/
theorem pointClassMap_kernel_of_H27 {m : ℕ} (A : NormThreeAction M)
    (q : Fin m → M) (C : ℕ → Prop)
    (hH27 : ∀ c : Coefficients m,
      DivisibleModTorsion A.J (∑ i, (c i).val • q i) → privateAreaMap m C c = 0) :
    LinearMap.ker (pointClassMap A q) ≤ LinearMap.ker (privateAreaMap m C) := by
  intro c hc
  exact hH27 c ((pointClassMap_zero_iff A q c).mp hc)

/-- Book §6.1 in `M/(JM+Tor)`: the quotient, scalar structure and actual pair
representatives are constructed; arithmetic ownership and H27 stay explicit. -/
theorem actual_pairBlock_classes_linearIndependent {m : ℕ} (A : NormThreeAction M)
    (q : Fin m → M) (C : ℕ → Prop) (hC : GoodOwners m C)
    (hH27 : ∀ c : Coefficients m,
      DivisibleModTorsion A.J (∑ i, (c i).val • q i) → privateAreaMap m C c = 0) :
    LinearIndependent F3 (fun b : Fin (m / 2) =>
      primitivePointClass A (q (pairLeftIndex b) + q (pairRightIndex b))) := by
  simpa only [pointClassMap_pairBlock] using pairBlock_primitive_linearIndependent
    C hC (pointClassMap A q) (pointClassMap_kernel_of_H27 A q C hH27)

/-- The full same-window sum has exact J-depth one after precisely the declared
CM/point, clean-owner and actual-fiber admissions. -/
theorem actual_full_window_depth_one {m : ℕ} (hm : 2 ≤ m) (A : NormThreeAction M)
    (q : Fin m → M) (C : ℕ → Prop) (hC : GoodOwners m C)
    (hH27 : ∀ c : Coefficients m,
      DivisibleModTorsion A.J (∑ i, (c i).val • q i) → privateAreaMap m C c = 0) :
    (∃ z, A.J z = -A.J (∑ i, q i)) ∧
      ¬ DivisibleModTorsion (A.J.comp A.J) (-A.J (∑ i, q i)) := by
  apply primitive_negative_J_depth_one A.J A.square
  intro hdiv
  have hclass := (primitivePointClass_zero_iff A (∑ i, q i)).mpr hdiv
  have hnonzero := full_primitive_class_ne_zero hm C hC (pointClassMap A q)
    (pointClassMap_kernel_of_H27 A q C hH27)
  exact hnonzero ((pointClassMap_full A q).trans hclass)

/-- The next division subgroup, still retaining every torsion error. -/
def deepRelations (A : NormThreeAction M) : AddSubgroup M :=
  (A.J.comp A.J).range ⊔ AddCommGroup.torsion M

abbrev DeepPointQuotient (A : NormThreeAction M) := M ⧸ deepRelations A

instance deepPointQuotientModule (A : NormThreeAction M) :
    Module F3 (DeepPointQuotient A) :=
  QuotientAddGroup.zmodModule fun x =>
    AddSubgroup.mem_sup_left
      ⟨-x, by simp only [AddMonoidHom.comp_apply, map_neg, A.square, neg_neg]⟩

def deepPointClass (A : NormThreeAction M) : M →+ DeepPointQuotient A :=
  QuotientAddGroup.mk' (deepRelations A)

theorem deepPointClass_zero_iff (A : NormThreeAction M) (q : M) :
    deepPointClass A q = 0 ↔ DivisibleModTorsion (A.J.comp A.J) q := by
  change (q : M ⧸ deepRelations A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, deepRelations, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, t, ht, hsum⟩
    refine ⟨z, ?_⟩
    have hqt : q - (A.J.comp A.J) z = t := by rw [← hsum]; abel
    rw [hqt]
    exact ht
  · rintro ⟨z, hz⟩
    exact ⟨(A.J.comp A.J) z, ⟨z, rfl⟩, q - (A.J.comp A.J) z, hz, by abel⟩

theorem negativeJ_preserves_relations (A : NormThreeAction M) :
    primitiveRelations A ≤ (deepRelations A).comap (-A.J) := by
  apply sup_le
  · rintro x ⟨z, rfl⟩
    change -A.J (A.J z) ∈ deepRelations A
    apply AddSubgroup.mem_sup_left
    exact ⟨-z, by simp only [AddMonoidHom.comp_apply, map_neg]⟩
  · intro t ht
    change -A.J t ∈ deepRelations A
    apply AddSubgroup.mem_sup_right
    exact (A.J.isOfFinAddOrder ht).neg

/-- The map induced by `-J` is constructed on the quotients. Its image is the
next J-layer inside the ambient quotient by `J²M+Tor`. -/
def negativeJClassMap (A : NormThreeAction M) :
    PrimitivePointQuotient A →ₗ[F3] DeepPointQuotient A :=
  (QuotientAddGroup.map (primitiveRelations A) (deepRelations A) (-A.J)
    (negativeJ_preserves_relations A)).toZModLinearMap 3

theorem negativeJClassMap_mk (A : NormThreeAction M) (q : M) :
    negativeJClassMap A (primitivePointClass A q) = deepPointClass A (-A.J q) := rfl

/-- No primitive relation is lost under `-J`, because J-preimages of torsion
are torsion. This proves the second quotient claim of Book §6.1. -/
theorem negativeJClassMap_ker (A : NormThreeAction M) :
    LinearMap.ker (negativeJClassMap A) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro q hq
  change deepPointClass A (-A.J q) = 0 at hq
  change primitivePointClass A q = 0
  apply (primitivePointClass_zero_iff A q).mpr
  exact (negative_J_divisible_twice_modTorsion_iff A.J A.square q).mp
    ((deepPointClass_zero_iff A (-A.J q)).mp hq)

/-- The actual `-J(q_(2b)+q_(2b+1))` representatives are independent in the
next J-layer; independence is checked in its ambient `M/(J²M+Tor)` quotient. -/
theorem actual_pairBlock_next_layer_linearIndependent {m : ℕ} (A : NormThreeAction M)
    (q : Fin m → M) (C : ℕ → Prop) (hC : GoodOwners m C)
    (hH27 : ∀ c : Coefficients m,
      DivisibleModTorsion A.J (∑ i, (c i).val • q i) → privateAreaMap m C c = 0) :
    LinearIndependent F3 (fun b : Fin (m / 2) =>
      deepPointClass A (-A.J (q (pairLeftIndex b) + q (pairRightIndex b)))) := by
  have h := (actual_pairBlock_classes_linearIndependent A q C hC hH27).map'
    (negativeJClassMap A) (negativeJClassMap_ker A)
  simpa only [Function.comp_def, negativeJClassMap_mk] using h

end ConstructedPrimitiveQuotient

section FrozenWindow

variable {M : Type*} [AddCommGroup M]

/-- The commutator criterion of frozen-window §1. Involutivity is unnecessary
for this implication; additivity and the stated torsion image suffice. -/
theorem commutator_primitive_mod_torsion (c : M →+ M) (g p : M)
    (hp : c p = p)
    (hTor : ∀ t, IsOfFinAddOrder t → ∃ z, 2 • z = c t - t)
    (hg : ¬ ∃ z, 2 • z = c g - g) :
    ¬ ∃ z, IsOfFinAddOrder ((g - p) - 2 • z) := by
  rintro ⟨z, ht⟩
  let t := (g - p) - 2 • z
  obtain ⟨y, hy⟩ := hTor t ht
  have hid : c t - t = (c g - g) - 2 • (c z - z) := by
    simp only [t, map_sub, map_nsmul, hp]
    abel
  apply hg
  refine ⟨y + (c z - z), ?_⟩
  rw [nsmul_add, hy, hid, sub_add_cancel]

/-- The actual involution gives the exact same-window trace. -/
theorem frozen_difference_trace (τ : M →+ M) (v₀ v₁ : M)
    (h₀ : τ v₀ = v₀) (h₁ : τ v₁ = -v₁) :
    (v₀ - v₁) + τ (v₀ - v₁) = 2 • v₀ := by
  simp only [map_sub, h₀, h₁, two_nsmul]
  abel

/-- A primitive fixed-field mark excludes a second half of the actual difference.
No existence of a first half is assumed or concluded. -/
theorem frozen_difference_not_four_divisible (τ : M →+ M)
    (hτ : ∀ x, τ (τ x) = x) (v₀ v₁ : M)
    (h₀ : τ v₀ = v₀) (h₁ : τ v₁ = -v₁)
    (hprimitive : ¬ ∃ z, τ z = z ∧ IsOfFinAddOrder (v₀ - 2 • z)) :
    ¬ ∃ z, IsOfFinAddOrder ((v₀ - v₁) - 4 • z) := by
  rintro ⟨z, ht⟩
  let t := (v₀ - v₁) - 4 • z
  have htrace := ht.add (τ.isOfFinAddOrder ht)
  have htraceEq : t + τ t = 2 • (v₀ - 2 • (z + τ z)) := by
    simp only [t, map_sub, map_nsmul, h₀, h₁]
    abel
  change IsOfFinAddOrder (t + τ t) at htrace
  rw [htraceEq] at htrace
  apply hprimitive
  refine ⟨z + τ z, ?_, htrace.of_nsmul (by decide : (2 : ℕ) ≠ 0)⟩
  rw [map_add, hτ, add_comm]

/-- Galois-invariant bilinearity makes the fixed and anti-fixed marks orthogonal. -/
theorem invariant_pairing_cross_zero (τ : M →+ M) (B : M →+ (M →+ ℝ))
    (hB : ∀ x y, B (τ x) (τ y) = B x y) (v₀ v₁ : M)
    (h₀ : τ v₀ = v₀) (h₁ : τ v₁ = -v₁) : B v₀ v₁ = 0 := by
  have h := hB v₀ v₁
  rw [h₀, h₁, map_neg] at h
  linarith

/-- The full difference energy splitting, without a positive-definiteness,
finite-rank or symmetry hypothesis. Actual height admission remains separate. -/
theorem frozen_difference_energy (τ : M →+ M) (B : M →+ (M →+ ℝ))
    (hB : ∀ x y, B (τ x) (τ y) = B x y) (v₀ v₁ : M)
    (h₀ : τ v₀ = v₀) (h₁ : τ v₁ = -v₁) :
    B (v₀ - v₁) (v₀ - v₁) = B v₀ v₀ + B v₁ v₁ := by
  have h₀₁ := invariant_pairing_cross_zero τ B hB v₀ v₁ h₀ h₁
  have h₁₀ : B v₁ v₀ = 0 := by
    have h := hB v₁ v₀
    simp only [h₁, h₀, map_neg, AddMonoidHom.neg_apply] at h
    linarith
  simp only [map_sub, AddMonoidHom.sub_apply, h₀₁, h₁₀]
  ring

end FrozenWindow

section ExteriorTransport

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The local expansion underlying every band coefficient in Book §3. -/
theorem exterior_delta_expansion (a b c : V) :
    ExteriorAlgebra.ι R (b - a) * ExteriorAlgebra.ι R (c - b) =
      ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b +
      ExteriorAlgebra.ι R b * ExteriorAlgebra.ι R c -
      ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R c := by
  simp only [map_sub, sub_mul, mul_sub, ExteriorAlgebra.ι_sq_zero]
  abel

/-- Transport T5 is an identity in the actual exterior algebra, not Milnor K₂. -/
theorem glued_area_factorization (α β ξ : V) :
    ExteriorAlgebra.ι R α * ExteriorAlgebra.ι R β +
      ExteriorAlgebra.ι R ξ * ExteriorAlgebra.ι R (-α) =
      ExteriorAlgebra.ι R α * ExteriorAlgebra.ι R (β + ξ) := by
  have hswap : ExteriorAlgebra.ι R ξ * ExteriorAlgebra.ι R α =
      -(ExteriorAlgebra.ι R α * ExteriorAlgebra.ι R ξ) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ξ α)
  simp only [map_neg, mul_neg, map_add, mul_add, hswap, neg_neg]

end ExteriorTransport

section SlidingWindow

variable {M : Type*} [AddCommGroup M]

/-- One fixed recipient and all terms in the same window. -/
def windowSum (f : ℕ → M) (t L : ℕ) : M :=
  ∑ i ∈ Finset.Ico t (t + L), f i

/-- Exact T7 boundary terms, equally valid for physical points, division points
and exterior areas once their common field and recipient have been admitted. -/
theorem sliding_window_boundary (f : ℕ → M) (t L : ℕ) :
    windowSum f (t + 1) L - windowSum f t L = f (t + L) - f t := by
  rw [windowSum, windowSum, Finset.sum_Ico_eq_sub f (by omega),
    Finset.sum_Ico_eq_sub f (by omega)]
  have hshift : t + 1 + L = (t + L) + 1 := by omega
  rw [hshift]
  simp only [Finset.sum_range_succ]
  abel

end SlidingWindow

section FrozenCoordinates

variable {R : Type*} [CommRing R]

/-- The same-word carry fixes the literal frozen curve parameter. -/
theorem same_word_frozen_parameter (P Q n endpoint carry : R)
    (h : P * endpoint = Q * n + carry) :
    P * (2 * endpoint + 1) - Q * (2 * n + 1) = P - Q + 2 * carry := by
  linear_combination 2 * h

/-- The reference frozen-window H lies on the displayed labelled cubic. -/
theorem frozen_H_on_curve (P Q S : R) :
    (4 * (P - Q) * (P + Q) * S) ^ 2 =
      (-4 * (P + Q) ^ 2) * (-4 * (P + Q) ^ 2 + 16 * P * Q) *
        (-4 * (P + Q) ^ 2 + (S ^ 2 + 4 * (P + Q) ^ 2)) := by
  ring

/-- The actual positive-sheet chart satisfies the elliptic equation. The sheet
choice is additional real data; this identity needs only its square relation. -/
theorem frozen_chart_on_curve (P Q S z w δ : R)
    (hS : S = P * w - Q * z) (hδ : δ ^ 2 = (z ^ 2 + 4) * (w ^ 2 + 4)) :
    let X := 2 * P * Q * (z * w - 4 - δ)
    let Y := 2 * Q * (X + 4 * (P + Q) ^ 2) * z + S * (X + 8 * Q * (P + Q))
    Y ^ 2 = X * (X + 16 * P * Q) * (X + (S ^ 2 + 4 * (P + Q) ^ 2)) := by
  dsimp only
  rw [hS]
  linear_combination
    (4 * P ^ 2 * Q ^ 2 * (2 * P * Q * (δ - z * w) - 4 * (P ^ 2 + Q ^ 2))) * hδ

/-- At literal closure the source point is the labelled two-torsion point T_A. -/
theorem frozen_closed_coordinates (P Q z : R) :
    let X := 2 * P * Q * (z * z - 4 - (z ^ 2 + 4))
    let Y := 2 * Q * (X + 4 * (P + Q) ^ 2) * z +
      ((P - Q) * z) * (X + 8 * Q * (P + Q))
    X = -16 * P * Q ∧ Y = 0 := by
  dsimp only
  constructor <;> ring

end FrozenCoordinates

section IndividualArithmetic

/-- The Eisenstein cube expansion used in individual-division §3.2. -/
theorem eisenstein_cube_expansion {R : Type*} [CommRing R] (a b ζ : R)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (a + b * ζ) ^ 3 =
      (a ^ 3 + b ^ 3 - 3 * a * b ^ 2) + (3 * a * b * (a - b)) * ζ := by
  linear_combination (3 * a * b ^ 2 + b ^ 3 * (ζ - 1)) * hζ

/-- An integral Eisenstein cube cannot have zeta coefficient -1. -/
theorem eisenstein_cube_coefficient_ne_neg_one (a b : ℤ) :
    3 * a * b * (a - b) ≠ -1 := by
  intro h
  have hmod := congrArg (fun x : ℤ => x % 3) h
  norm_num [Int.mul_emod] at hmod

/-- The `3 v³` norm branch is excluded by the already formalized cubic Fermat theorem. -/
theorem quadratic_norm_ne_three_cubes {k v : ℕ} (hk : 2 ≤ k) (hv : 0 < v) :
    k ^ 2 + k + 1 ≠ 3 * v ^ 3 := by
  intro h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  apply fermatLastTheoremThree (a + 1) (3 * v) (a + 4)
    (by omega) (by omega) (by omega)
  nlinarith [h]

private theorem mersenne_norm_residues :
    ∀ a : Fin 6, ∀ b : ZMod 63,
      ((2 : ZMod 63) ^ a.val) ^ 2 + (2 : ZMod 63) ^ a.val + 1 ≠ b ^ 3 := by
  decide

/-- A single mod-63 certificate combines the mod-9 and mod-7 arguments in §5.
It proves the auxiliary norm obstruction, not Kummer admission of the actual point. -/
theorem pow_two_quadratic_norm_ne_cube (m v : ℕ) :
    (2 ^ m) ^ 2 + 2 ^ m + 1 ≠ v ^ 3 := by
  intro h
  have hperiod : (2 : ZMod 63) ^ 6 = 1 := by decide
  have hpow : (2 : ZMod 63) ^ m = (2 : ZMod 63) ^ (m % 6) := by
    conv_lhs => rw [← Nat.mod_add_div m 6]
    rw [pow_add, pow_mul, hperiod, one_pow, mul_one]
  have hcast := congrArg (fun n : ℕ => (n : ZMod 63)) h
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow] at hcast
  exact mersenne_norm_residues ⟨m % 6, Nat.mod_lt _ (by decide)⟩ (v : ZMod 63) hcast

end IndividualArithmetic

/-!
The following source obligations are not promoted by this module:

* Book: arithmetic clean-owner covectors, their density-one supply, the actual
  H27 cover/field/torsion theorem, and the actual point-quotient admission.
* Individual division: Kummer kernels and twists, conjugation return, the
  Eisenstein integral-closure and norm dichotomy, and actual I1–I3/Mersenne
  point admission. The norm obstructions above are proved auxiliary arithmetic.
* Frozen windows: the actual `2G=H` identity, nonsquares, field automorphisms
  and torsion hypotheses, finite-extension degree fees, canonical-height
  admission/asymptotics/quantum, and the generalized-Jacobian scalar price.
* Transport: the Prym construction, genus, integral factor and its arithmetic
  membership. Exterior T5 and the complete T7 boundary terms are proved here.
-/

end Langlands.Window
