import DleenCollatz.WholeDescentBenford.Matched
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Deterministic ingredients for matched-base discrepancy

These lemmas are independent of any probabilistic window input. In particular,
packing is by cardinality, so its constants do not depend on the starting value.
-/

namespace Collatz.WholeDescentBenford

open Finset
open scoped Classical

/-- Reciprocal packing for a finite set of positive, δ-separated real numbers. -/
theorem separated_reciprocal_sum (s : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ x ∈ s, δ ≤ x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x < y → δ ≤ y - x) :
    ∑ x ∈ s, 1 / x ≤ (1 / δ) * (harmonic s.card : ℝ) := by
  let e := s.orderEmbOfFin rfl
  have he (i : Fin s.card) : e i ∈ s := s.orderEmbOfFin_mem rfl i
  have hbound : ∀ k (hk : k < s.card), δ * (k + 1 : ℕ) ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa using hpos _ (he ⟨0, hk⟩)
    | succ k ih =>
        intro hk
        have hk' : k < s.card := by omega
        have hstep := hsep _ (he ⟨k, hk'⟩) _ (he ⟨k + 1, hk⟩)
          (e.strictMono (show (⟨k, hk'⟩ : Fin s.card) < ⟨k + 1, hk⟩ by simp))
        have hprev := ih hk'
        push_cast at hprev ⊢
        linarith
  have hsum : (∑ x ∈ s, 1 / x) = ∑ i : Fin s.card, 1 / e i := by
    rw [← s.sum_attach]
    exact (Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv (fun x : s => 1 / (x : ℝ))).symm
  rw [hsum]
  calc
    ∑ i : Fin s.card, 1 / e i ≤ ∑ i : Fin s.card, (1 / δ) * (1 / ((i.val + 1 : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro i hi
      calc
        1 / e i ≤ 1 / (δ * ((i.val + 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (hbound i.val i.isLt)
        _ = _ := by ring
    _ = (1 / δ) * (harmonic s.card : ℝ) := by
      rw [← mul_sum]
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [one_div]

/-- Distinct positive integer states have at most harmonic reciprocal mass. -/
theorem distinct_reciprocal_packing {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < v i) (hinj : Set.InjOn v s) :
    ∑ i ∈ s, 1 / (v i : ℝ) ≤ (harmonic s.card : ℝ) := by
  let t : Finset ℝ := s.image (fun i => (v i : ℝ))
  have hi : Set.InjOn (fun i => (v i : ℝ)) s := by
    intro i hi j hj hij
    exact hinj hi hj (Nat.cast_injective hij)
  have hc : t.card = s.card := card_image_of_injOn hi
  have hp : ∀ x ∈ t, (1 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact_mod_cast hpos i hi
  have hs : ∀ x ∈ t, ∀ y ∈ t, x < y → (1 : ℝ) ≤ y - x := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hv : v i < v j := by exact_mod_cast hxy
    have hv' : v i + 1 ≤ v j := hv
    have : (v i : ℝ) + 1 ≤ v j := by exact_mod_cast hv'
    linarith
  have h := separated_reciprocal_sum t (by norm_num : (0 : ℝ) < 1) hp hs
  simpa only [t, sum_image hi, hc, div_one, one_mul] using h

/-- Logarithmic reciprocal packing, uniform in the location of the states. -/
theorem distinct_reciprocal_log_bound {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < v i) (hinj : Set.InjOn v s) :
    ∑ i ∈ s, 1 / (v i : ℝ) ≤ 1 + Real.log s.card :=
  (distinct_reciprocal_packing s v hpos hinj).trans (harmonic_le_one_add_log _)

/-- Total correction on distinct positive states is logarithmic. A subset of
odd correction sites can be used as `s`. -/
theorem distinct_logCorrection_sum {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    {B : ℝ} (hB : 1 < B) (hpos : ∀ i ∈ s, 0 < v i) (hinj : Set.InjOn v s) :
    ∑ i ∈ s, logCorrection B (v i) ≤ (1 + Real.log s.card) / (3 * Real.log B) := by
  calc
    ∑ i ∈ s, logCorrection B (v i) ≤ ∑ i ∈ s, (1 / (v i : ℝ)) / (3 * Real.log B) := by
      apply sum_le_sum
      intro i hi
      convert (logCorrection_bounds hB (hpos i hi)).2 using 1; ring
    _ = (∑ i ∈ s, 1 / (v i : ℝ)) / (3 * Real.log B) := (sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right (distinct_reciprocal_log_bound s v hpos hinj)
      (by positivity [Real.log_pos hB])

/-- The geometric/Weyl bound in its chord-distance form. -/
theorem geometric_sum_bound (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ k ∈ range N, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  have heq : (∑ k ∈ range N, z ^ k) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hnorm : ‖∑ k ∈ range N, z ^ k‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, heq]
    calc
      ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr hnorm

/-- Abel summation with bounded partial sums and explicit coefficient variation. -/
theorem abel_sum_bound (a b : ℕ → ℂ) (N : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hpartial : ∀ m ≤ N, ‖∑ k ∈ range m, a k‖ ≤ A)
    (hb : ‖b (N - 1)‖ ≤ 1) :
    ‖∑ k ∈ range N, a k * b k‖ ≤
      A * (1 + ∑ k ∈ range (N - 1), ‖b (k + 1) - b k‖) := by
  have heq := sum_range_by_parts' a b N
  simp only [smul_eq_mul] at heq
  rw [heq]
  calc
    _ ≤ ‖(∑ k ∈ range N, a k) * b (N - 1)‖ +
        ‖∑ k ∈ range (N - 1), (∑ j ∈ range (k + 1), a j) * (b (k + 1) - b k)‖ := norm_sub_le _ _
    _ ≤ A + ∑ k ∈ range (N - 1), A * ‖b (k + 1) - b k‖ := by
      apply add_le_add
      · rw [norm_mul]
        exact (mul_le_mul (hpartial N le_rfl) hb (norm_nonneg _) hA).trans_eq (mul_one A)
      · apply (norm_sum_le ..).trans
        apply sum_le_sum
        intro k hk
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hpartial (k + 1) (by have := mem_range.mp hk; omega)) (norm_nonneg _)
    _ = _ := by rw [← mul_sum]; ring

/-- An explicit integer cutoff within a factor of two of every real cutoff. -/
theorem integer_cutoff (X : ℝ) (hX : 1 ≤ X) :
    0 < ⌊X⌋₊ ∧ (⌊X⌋₊ : ℝ) ≤ X ∧ X / 2 ≤ (⌊X⌋₊ : ℝ) ∧ X < (⌊X⌋₊ : ℝ) + 1 := by
  have hpos : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hX
  have hfloor := Nat.floor_le (by linarith : 0 ≤ X)
  have hlt := Nat.lt_floor_add_one X
  have hone : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hpos
  exact ⟨hpos, hfloor, by linarith, hlt⟩

/-- Distance of a rotation multiple to the nearest integer. -/
noncomputable def rotationDistance (ω : ℝ) (h : ℕ) : ℝ :=
  |(h : ℝ) * ω - (round ((h : ℝ) * ω) : ℤ)|

private theorem signed_distance (ω : ℝ) (h : ℕ) :
    ∃ u a : ℤ, u.natAbs = h ∧ rotationDistance ω h = (u : ℝ) * ω - a := by
  by_cases hz : 0 ≤ (h : ℝ) * ω - (round ((h : ℝ) * ω) : ℤ)
  · exact ⟨h, round ((h : ℝ) * ω), by simp, abs_of_nonneg hz⟩
  · refine ⟨-(h : ℤ), -round ((h : ℝ) * ω), by simp, ?_⟩
    rw [rotationDistance, abs_of_neg (lt_of_not_ge hz)]
    push_cast
    ring

/-- Nearest-integer distances for frequencies `1,…,H` are separated at the
same scale as signed rotation multiples through `2H`. -/
theorem small_divisor_spacing (ω δ : ℝ) (H : ℕ) (_hδ : 0 < δ)
    (hlower : ∀ u : ℤ, u ≠ 0 → u.natAbs ≤ 2 * H → ∀ a : ℤ,
      δ ≤ |(u : ℝ) * ω - a|) :
    (∀ h ∈ Icc 1 H, δ ≤ rotationDistance ω h) ∧
    (∀ h ∈ Icc 1 H, ∀ k ∈ Icc 1 H, h ≠ k →
      δ ≤ |rotationDistance ω h - rotationDistance ω k|) := by
  constructor
  · intro h hh
    exact hlower h (by have := (mem_Icc.mp hh).1; omega)
      (by simpa using (show h ≤ 2 * H by have := (mem_Icc.mp hh).2; omega)) _
  · intro h hh k hk hhk
    obtain ⟨u, a, hu, hdu⟩ := signed_distance ω h
    obtain ⟨v, b, hv, hdv⟩ := signed_distance ω k
    have huv : u - v ≠ 0 := by
      intro he
      have heq : u = v := sub_eq_zero.mp he
      exact hhk (hu.symm.trans ((congrArg Int.natAbs heq).trans hv))
    have hab : (u - v).natAbs ≤ 2 * H := by
      have := Int.natAbs_sub_le u v
      have hH := (mem_Icc.mp hh).2
      have hkH := (mem_Icc.mp hk).2
      omega
    convert hlower (u - v) huv hab (a - b) using 1
    rw [hdu, hdv]
    push_cast
    ring_nf

/-- Harmonic summation of all small divisors, with no unproved ordering or
multiplicity assumption. -/
theorem small_divisor_sum (ω δ : ℝ) (H : ℕ) (hδ : 0 < δ)
    (hlower : ∀ u : ℤ, u ≠ 0 → u.natAbs ≤ 2 * H → ∀ a : ℤ,
      δ ≤ |(u : ℝ) * ω - a|) :
    ∑ h ∈ Icc 1 H, 1 / rotationDistance ω h ≤ (1 / δ) * (1 + Real.log H) := by
  obtain ⟨hpos, hsep⟩ := small_divisor_spacing ω δ H hδ hlower
  have hinj : Set.InjOn (rotationDistance ω) (Icc 1 H : Finset ℕ) := by
    intro h hh k hk heq
    by_contra hne
    have := hsep h hh k hk hne
    rw [heq, sub_self, abs_zero] at this
    linarith
  let s := (Icc 1 H).image (rotationDistance ω)
  have hcard : s.card = H := by simp only [s, card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hspos : ∀ x ∈ s, δ ≤ x := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    exact hpos h hh
  have hssep : ∀ x ∈ s, ∀ y ∈ s, x < y → δ ≤ y - x := by
    intro x hx y hy hxy
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    have hne : k ≠ h := by intro he; subst k; exact lt_irrefl _ hxy
    simpa only [abs_of_pos (sub_pos.mpr hxy)] using hsep k hk h hh hne
  have h := separated_reciprocal_sum s hδ hspos hssep
  rw [hcard, sum_image hinj] at h
  exact h.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log H) (by positivity))

/-- Integer-frequency estimates extend to real cutoffs by taking the floor.
The `H+1` term makes this step lossless. -/
theorem real_cutoff_of_integer (D C N L η : ℝ) (hC : 0 ≤ C) (hN : 0 < N)
    (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hcut : ∀ H : ℕ, 0 < H → D ≤ C * (1 / ((H : ℝ) + 1) + (H : ℝ) ^ η * L / N))
    (X : ℝ) (hX : 1 ≤ X) :
    D ≤ C * (1 / X + X ^ η * L / N) := by
  obtain ⟨hpos, hfloor, _, hlt⟩ := integer_cutoff X hX
  apply (hcut ⌊X⌋₊ hpos).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply add_le_add
  · exact one_div_le_one_div_of_le (by linarith) hlt.le
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hfloor hη) hL) hN.le

end Collatz.WholeDescentBenford
