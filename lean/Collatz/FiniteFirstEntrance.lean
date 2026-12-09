import Collatz.Rank
import Collatz.Terras.Parity.Word

/-!
# First entrance and the exact finite correction product

A first hit of an endpoint makes the entire finite orbit segment injective.
For positive shortcut trajectories, the rational correction product relates the
actual endpoint to its nominal parity-word weight. No infinite-orbit or density
hypothesis is used here.
-/

open Function
open scoped BigOperators

namespace Collatz.FiniteFirstEntrance

/-- A collision before a first hit would reproduce the endpoint earlier. -/
theorem firstHit_injOn {α : Type*} (f : α → α) (u : α) (L : ℕ)
    (hfirst : ∀ i < L, f^[i] u ≠ f^[L] u) :
    Set.InjOn (fun i => f^[i] u) (↑(Finset.range (L + 1)) : Set ℕ) := by
  have no_collision : ∀ i j, i < j → j ≤ L → f^[i] u ≠ f^[j] u := by
    intro i j hij hj hcollision
    have heq := congrArg (f^[L - j]) hcollision
    rw [← iterate_add_apply, ← iterate_add_apply] at heq
    have hright : L - j + j = L := by omega
    rw [hright] at heq
    exact hfirst (L - j + i) (by omega) heq
  intro i hi j hj hij
  have hi' : i < L + 1 := Finset.mem_range.mp hi
  have hj' : j < L + 1 := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (no_collision i j hlt (by omega) hij)
  · exact heq
  · exact False.elim (no_collision j i hgt (by omega) hij.symm)

/-- The adopted accelerated map is definitionally the repository shortcut map. -/
theorem accelerated_eq_shortcutStep : Terras.accelerated = shortcutStep := rfl

/-- Every state of a positive accelerated trajectory remains positive. -/
theorem iterate_pos (u L : ℕ) (hu : 0 < u) : 0 < Terras.accelerated^[L] u := by
  induction L with
  | zero => simpa using hu
  | succ L ih =>
      rw [iterate_succ_apply', accelerated_eq_shortcutStep]
      exact shortcutStep_pos ih

/-- The exact correction at an odd state; even states contribute one. -/
def oddCorrection (n : ℕ) : ℚ :=
  if Even n then 1 else 1 + 1 / (3 * (n : ℚ))

/-- The correction over all inputs to the first `L` accelerated steps. -/
def correctionProduct (u L : ℕ) : ℚ :=
  ∏ i ∈ Finset.range L, oddCorrection (Terras.accelerated^[i] u)

/-- The nominal multiplier of one accelerated step. -/
def nominalFactor (n : ℕ) : ℚ :=
  if Even n then 1 / 2 else 3 / 2

/-- The product of the nominal multipliers in the first `L` steps. -/
def nominalProduct (u L : ℕ) : ℚ :=
  ∏ i ∈ Finset.range L, nominalFactor (Terras.accelerated^[i] u)

lemma oddCorrection_one_le (n : ℕ) : 1 ≤ oddCorrection n := by
  unfold oddCorrection
  split_ifs
  · exact le_rfl
  · exact le_add_of_nonneg_right (by positivity)

lemma correctionProduct_one_le (u L : ℕ) : 1 ≤ correctionProduct u L := by
  unfold correctionProduct
  induction Finset.range L using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (oddCorrection_one_le _) ih

/-- The one-step rational identity includes the additive odd-branch correction. -/
lemma accelerated_eq_mul_nominal_correction (n : ℕ) (hn : 0 < n) :
    (Terras.accelerated n : ℚ) = (n : ℚ) * nominalFactor n * oddCorrection n := by
  by_cases he : Even n
  · have hnat := Terras.two_mul_accelerated_eq_of_even he
    have hrat : (2 : ℚ) * (Terras.accelerated n : ℚ) = (n : ℚ) := by
      exact_mod_cast hnat
    simp only [nominalFactor, oddCorrection, ite_eq_left he]
    linarith
  · have hnat := Terras.two_mul_accelerated_eq_of_not_even he
    have hrat : (2 : ℚ) * (Terras.accelerated n : ℚ) = 3 * (n : ℚ) + 1 := by
      exact_mod_cast hnat
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp only [nominalFactor, oddCorrection, ite_eq_right he]
    field_simp
    nlinarith

/-- The exact endpoint is the starting value times both finite products. -/
theorem iterate_eq_products (u L : ℕ) (hu : 0 < u) :
    (Terras.accelerated^[L] u : ℚ) =
      (u : ℚ) * nominalProduct u L * correctionProduct u L := by
  induction L with
  | zero => simp [nominalProduct, correctionProduct]
  | succ L ih =>
      rw [iterate_succ_apply', accelerated_eq_mul_nominal_correction _ (iterate_pos u L hu)]
      rw [ih]
      simp only [nominalProduct, correctionProduct, Finset.prod_range_succ]
      ring

/-- The nominal product is exactly the usual parity-word weight. -/
theorem nominalProduct_eq (u L : ℕ) :
    nominalProduct u L =
      (3 : ℚ) ^ Terras.numOdd (Terras.parityPrefix L u) / (2 : ℚ) ^ L := by
  unfold nominalProduct
  rw [← Fin.prod_univ_eq_prod_range]
  have hfactor : ∀ i : Fin L,
      nominalFactor (Terras.accelerated^[i.val] u) =
        (if Terras.parityPrefix L u i then (3 : ℚ) else 1) / 2 := by
    intro i
    by_cases he : Even (Terras.accelerated^[i.val] u)
    · simp [nominalFactor, Terras.parityPrefix, Terras.parityBit, he]
    · simp [nominalFactor, Terras.parityPrefix, Terras.parityBit, he]
  simp_rw [hfactor]
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Terras.numOdd, ← Finset.prod_filter]
  simp

/-- Exact rational nominal-to-actual conversion along every positive finite orbit. -/
theorem iterate_eq_nominal_mul_correction (u L : ℕ) (hu : 0 < u) :
    (Terras.accelerated^[L] u : ℚ) =
      (u : ℚ) * ((3 : ℚ) ^ Terras.numOdd (Terras.parityPrefix L u) / (2 : ℚ) ^ L) *
        correctionProduct u L := by
  rw [← nominalProduct_eq]
  exact iterate_eq_products u L hu

#print axioms firstHit_injOn
#print axioms accelerated_eq_shortcutStep
#print axioms iterate_pos
#print axioms correctionProduct_one_le
#print axioms iterate_eq_nominal_mul_correction

end Collatz.FiniteFirstEntrance
