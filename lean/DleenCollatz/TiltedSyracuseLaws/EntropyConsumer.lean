import DleenCollatz.TiltedSyracuseLaws.Transfer

/-!
# Finite entropy consumer (P12, Lemma `lem:consumer`(a))

The exact entropy increment is between zero and the actual refinement
information. These finite statements do not assert the martingale/density
conclusion in part (b). Adapted from `N03CylinderEntropy`.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace Collatz.TiltedSyracuseLaws.EntropyConsumer
open Arithmetic Information DataProcessing Transfer

section Finite
variable {α : Type*} [Fintype α]

def relativeEntropy (p q : α → ℝ) : ℝ :=
  ∑ x, p x * (Real.log (p x) - Real.log (q x))

theorem entropy_term_upper {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupport : q = 0 → p = 0) :
    p * (Real.log p - Real.log q) ≤ (p - q) ^ 2 / q + p - q := by
  by_cases hq0 : q = 0
  · rw [hq0, hsupport hq0]
    norm_num
  have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  by_cases hp0 : p = 0
  · rw [hp0]
    field_simp
    ring_nf
    exact le_rfl
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hl := Real.log_le_sub_one_of_pos (div_pos hpp hqp)
  rw [Real.log_div hp0 hq0] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp
  have he : p * (p / q - 1) = (p - q) ^ 2 / q + p - q := by
    field_simp
    ring
  exact hm.trans_eq he

theorem entropy_term_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsupport : q = 0 → p = 0) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  by_cases hp0 : p = 0
  · simp only [hp0, zero_mul, zero_sub]
    exact neg_nonpos.mpr hq
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq0 : q ≠ 0 := fun h => hp0 (hsupport h)
  have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  have hl := Real.log_le_sub_one_of_pos (div_pos hqp hpp)
  rw [Real.log_div hq0 hp0] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp
  have he : p * (q / p - 1) = q - p := by field_simp
  rw [he] at hm
  nlinarith only [hm]

theorem relativeEntropy_nonneg {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsupport : ∀ x, q x = 0 → p x = 0)
    (hmass : (∑ x, p x) = ∑ x, q x) : 0 ≤ relativeEntropy p q := by
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset α)) =>
    entropy_term_lower (hp x) (hq x) (hsupport x))
  simpa only [Finset.sum_sub_distrib, hmass, sub_self, relativeEntropy] using h

theorem relativeEntropy_le_relativeEnergy {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hsupport : ∀ x, q x = 0 → p x = 0)
    (hmass : (∑ x, p x) = ∑ x, q x) :
    relativeEntropy p q ≤ relativeEnergy p q := by
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset α)) =>
    entropy_term_upper (hp x) (hq x) (hsupport x))
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmass,
    add_sub_cancel_right, relativeEntropy, relativeEnergy] using h

end Finite


theorem reference_mass (p : PMF ℕ+) (n : ℕ) :
    (∑ y, reference p n y) = 1 := by
  change (∑ y, uniformLift n (mass p n) y) = 1
  rw [uniformLift_mass, mass_sum]

/-- Actual cylinder KL against its uniform ternary law. -/
def cylinderEntropy (p : PMF ℕ+) (n : ℕ) : ℝ :=
  (∑ u : Residue n, mass p n u * Real.log (mass p n u)) + (n : ℝ) * Real.log 3

/-- Projectivity transports any coarse observable with the original masses. -/
theorem weighted_projectivity (p : PMF ℕ+) (n : ℕ) (f : Residue n → ℝ) :
    (∑ v : Residue (n + 1), mass p (n + 1) v * f (reduceResidue n v)) =
      ∑ u : Residue n, mass p n u * f u := by
  calc
    _ = ∑ v : Residue (n + 1), ∑ u : Residue n,
        if reduceResidue n v = u then mass p (n + 1) v * f u else 0 := by simp
    _ = ∑ u : Residue n, ∑ v : Residue (n + 1),
        if reduceResidue n v = u then mass p (n + 1) v * f u else 0 := Finset.sum_comm
    _ = ∑ u : Residue n,
        (∑ v : Residue (n + 1), if reduceResidue n v = u then mass p (n + 1) v else 0) * f u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp
    _ = ∑ u : Residue n, mass p n u * f u := by
      simp only [mass, CylinderLaw.law_child_real_mass p]

theorem cylinderEntropy_increment (p : PMF ℕ+) (n : ℕ) :
    cylinderEntropy p (n + 1) - cylinderEntropy p n =
      relativeEntropy (mass p (n + 1)) (reference p n) := by
  have hterm (v : Residue (n + 1)) :
      mass p (n + 1) v * Real.log (reference p n v) =
        mass p (n + 1) v * Real.log (mass p n (reduceResidue n v)) -
          mass p (n + 1) v * Real.log 3 := by
    by_cases hz : mass p n (reduceResidue n v) = 0
    · have hp0 := zero_reference_mass p n v (by simp [reference, hz])
      simp [hp0]
    · rw [reference, Real.log_div hz (by norm_num)]
      ring
  have hsum : (∑ v : Residue (n + 1), mass p (n + 1) v * Real.log (reference p n v)) =
      (∑ u : Residue n, mass p n u * Real.log (mass p n u)) - Real.log 3 := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib,
      weighted_projectivity p n (fun u => Real.log (mass p n u)), ← Finset.sum_mul,
      mass_sum, one_mul]
  unfold relativeEntropy
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hsum]
  unfold cylinderEntropy
  push_cast
  ring


/-- Lemma `lem:consumer`(a), with the exact cylinder entropies of the source. -/
theorem cylinderEntropy_increment_bounds (p : PMF ℕ+) (n : ℕ) :
    0 ≤ cylinderEntropy p (n + 1) - cylinderEntropy p n ∧
    cylinderEntropy p (n + 1) - cylinderEntropy p n ≤ information p n := by
  rw [cylinderEntropy_increment]
  exact ⟨relativeEntropy_nonneg (mass_nonneg p (n + 1)) (reference_nonneg p n)
      (zero_reference_mass p n) ((mass_sum p (n + 1)).trans (reference_mass p n).symm),
    relativeEntropy_le_relativeEnergy (mass_nonneg p (n + 1)) (reference_nonneg p n)
      (zero_reference_mass p n) ((mass_sum p (n + 1)).trans (reference_mass p n).symm)⟩

theorem cylinderEntropy_zero (p : PMF ℕ+) : cylinderEntropy p 0 = 0 := by
  let : Subsingleton (Residue 0) := ZMod.subsingleton_iff.mpr (by norm_num)
  have hm (u : Residue 0) : mass p 0 u = 1 := by
    have hu : u = 0 := Subsingleton.elim _ _
    simp only [mass, hu, CylinderLaw.law_zero, ENNReal.toReal_one]
  simp [cylinderEntropy, hm]

theorem cylinderEntropy_monotone (p : PMF ℕ+) : Monotone (cylinderEntropy p) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (cylinderEntropy_increment_bounds p n).1
  linarith

theorem cylinderEntropy_eq_sum (p : PMF ℕ+) (n : ℕ) :
    cylinderEntropy p n = ∑ k ∈ Finset.range n,
      (cylinderEntropy p (k + 1) - cylinderEntropy p k) := by
  induction n with
  | zero => simp [cylinderEntropy_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

/-- Summable refinement information controls all finite cylinder entropies. -/
theorem cylinderEntropy_le_tsum_information (p : PMF ℕ+) (h : Summable (information p)) (n : ℕ) :
    cylinderEntropy p n ≤ ∑' k, information p k := by
  rw [cylinderEntropy_eq_sum]
  exact (Finset.sum_le_sum fun k _ => (cylinderEntropy_increment_bounds p k).2).trans
    (h.sum_le_tsum (Finset.range n) fun k _ => information_nonneg p k)

/-- Finite-cylinder portion of Lemma `lem:consumer`(b). The remaining density
conclusion requires the Haar martingale construction, not supplied here. -/
theorem cylinderEntropy_converges (p : PMF ℕ+) (h : Summable (information p)) :
    Filter.Tendsto (cylinderEntropy p) Filter.atTop
      (nhds (∑' k, (cylinderEntropy p (k + 1) - cylinderEntropy p k))) := by
  have hs : Summable (fun k => cylinderEntropy p (k + 1) - cylinderEntropy p k) :=
    h.of_nonneg_of_le (fun k => (cylinderEntropy_increment_bounds p k).1)
      (fun k => (cylinderEntropy_increment_bounds p k).2)
  simpa only [← cylinderEntropy_eq_sum] using hs.hasSum.tendsto_sum_nat

end Collatz.TiltedSyracuseLaws.EntropyConsumer
