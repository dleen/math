import DleenCollatz.GaoCountRigidity.Core

open scoped BigOperators

namespace Collatz.GaoCountRigidity

open Collatz.Terras

theorem le_two_mul_shortcut (u : ℕ) : u ≤ 2 * accelerated u := by
  by_cases he : Even u
  · exact (two_mul_accelerated_eq_of_even he).ge
  · have hh := two_mul_accelerated_eq_of_not_even he; omega

theorem le_pow_mul_shortcut (u j : ℕ) : u ≤ 2 ^ j * accelerated^[j] u := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hh := Nat.mul_le_mul_left (2 ^ j) (le_two_mul_shortcut (accelerated^[j] u))
      rw [Function.iterate_succ_apply', pow_succ]
      nlinarith only [ih, hh]

theorem odd_image_growth {u k : ℕ} (ho : ¬Even u) (hk : 0 < k) :
    3 * u + 1 ≤ 2 ^ k * accelerated^[k] u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := Nat.mul_le_mul_left 2 (le_pow_mul_shortcut (accelerated u) j)
  rw [two_mul_accelerated_eq_of_not_even ho] at hh
  simpa [Function.iterate_succ_apply, pow_succ, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using hh

/-- The source's one- or two-time charge, and zero at every unselected state. -/
noncomputable def chargeLength (u : ℕ) : ℕ :=
  if 18 ≤ u ∧ ¬Even u then
    if (u : ℝ) < 12 * (2 : ℝ) ^ dyadicSize u then 1 else 2
  else 0

noncomputable def chargedTime (n i j : ℕ) : ℕ :=
  i + (dyadicSize (accelerated^[i] n)).toNat + j

theorem charge_selected {u j : ℕ} (hj : j < chargeLength u) : 18 ≤ u ∧ ¬Even u := by
  by_contra hh
  simp only [chargeLength, ite_eq_right hh] at hj
  omega

theorem charge_time_cast {n i j : ℕ} (hj : j < chargeLength (accelerated^[i] n)) :
    (chargedTime n i j : ℤ) = dyadicClock n i + j := by
  have hh := dyadicSize_high (charge_selected hj).1
  simp only [chargedTime, dyadicClock, Nat.cast_add,
    Int.toNat_of_nonneg (show 0 ≤ dyadicSize (accelerated^[i] n) by omega)]

theorem charge_clock_gap {n i j : ℕ} (hj : j < chargeLength (accelerated^[i] n)) :
    (chargedTime n i j : ℤ) < dyadicClock n (i + 1) := by
  obtain ⟨hu, ho⟩ := charge_selected hj
  have ha := dyadicSize_odd_advance hu ho
  rw [charge_time_cast hj]
  simp only [dyadicClock, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
  simp only [chargeLength, ite_eq_left (show 18 ≤ accelerated^[i] n ∧ ¬Even (accelerated^[i] n) from ⟨hu, ho⟩)] at hj
  split_ifs at ha hj <;> omega

theorem chargedTime_lt {n τ i j : ℕ} (hn : 0 < n)
    (hend : accelerated^[τ] n = 1) (hi : i < τ)
    (hj : j < chargeLength (accelerated^[i] n)) : chargedTime n i j < τ := by
  have hgap := charge_clock_gap hj
  have hmono := dyadicClock_monotone hn (show i + 1 ≤ τ by omega)
  have hlast := dyadicClock_before_endpoint hend
  omega

theorem chargedTime_inj {n : ℕ} (hn : 0 < n) {i j i' j' : ℕ}
    (hj : j < chargeLength (accelerated^[i] n))
    (hj' : j' < chargeLength (accelerated^[i'] n))
    (heq : chargedTime n i j = chargedTime n i' j') : i = i' ∧ j = j' := by
  have hc := charge_time_cast hj
  have hc' := charge_time_cast hj'
  have hg := charge_clock_gap hj
  have hg' := charge_clock_gap hj'
  have hii : i = i' := by
    rcases lt_trichotomy i i' with h | h | h
    · have hm := dyadicClock_monotone hn (show i + 1 ≤ i' by omega); omega
    · exact h
    · have hm := dyadicClock_monotone hn (show i' + 1 ≤ i by omega); omega
  subst i'
  exact ⟨rfl, by unfold chargedTime at heq; omega⟩

theorem charged_image_high {n i j : ℕ} (hj : j < chargeLength (accelerated^[i] n)) :
    18 ≤ accelerated^[chargedTime n i j] n := by
  let u := accelerated^[i] n
  let k := (dyadicSize u).toNat
  obtain ⟨hu, ho⟩ := charge_selected hj
  change 18 ≤ u at hu
  change ¬Even u at ho
  have hkI := dyadicSize_high hu
  have hk : 0 < k := by dsimp [k]; omega
  have hkcast : (k : ℤ) = dyadicSize u := Int.toNat_of_nonneg (by omega)
  have hpcast : (2 : ℝ) ^ dyadicSize u = (2 : ℝ) ^ k := by rw [← hkcast, zpow_natCast]
  have hlo : 9 * 2 ^ k ≤ u := by
    have hh := dyadicSize_lower (show 0 < u by omega)
    rw [hpcast] at hh
    have : (9 : ℝ) * (2 : ℝ) ^ k ≤ u := by linarith
    exact_mod_cast this
  have hg := odd_image_growth ho hk
  have hlarge : 27 < accelerated^[k] u := by
    by_contra hh
    have hm := Nat.mul_le_mul_left (2 ^ k) (show accelerated^[k] u ≤ 27 by omega)
    omega
  have htime : accelerated^[chargedTime n i j] n = accelerated^[j] (accelerated^[k] u) := by
    change accelerated^[i + k + j] n = accelerated^[j] (accelerated^[k] (accelerated^[i] n))
    rw [show i + k + j = j + (k + i) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply]
  rw [htime]
  change j < chargeLength u at hj
  simp only [chargeLength, ite_eq_left (show 18 ≤ u ∧ ¬Even u from ⟨hu, ho⟩)] at hj
  change j < (if (u : ℝ) < 12 * (2 : ℝ) ^ dyadicSize u then 1 else 2) at hj
  split_ifs at hj with hb
  · have : j = 0 := by omega
    subst j
    simpa using (show 18 ≤ accelerated^[k] u by omega)
  · have hupper : 12 * 2 ^ k ≤ u := by
      rw [hpcast] at hb
      have : (12 : ℝ) * (2 : ℝ) ^ k ≤ u := by linarith
      exact_mod_cast this
    have hv : 36 < accelerated^[k] u := by
      by_contra hh
      have hm := Nat.mul_le_mul_left (2 ^ k) (show accelerated^[k] u ≤ 36 by omega)
      omega
    interval_cases j
    · simpa using (show 18 ≤ accelerated^[k] u by omega)
    · have hh := le_two_mul_shortcut (accelerated^[k] u)
      simpa using (show 18 ≤ accelerated (accelerated^[k] u) by omega)

/-- Sum of the disjoint actual image intervals is bounded by actual image mass. -/
theorem actual_image_budget {n τ : ℕ} (hn : 0 < n) (hend : accelerated^[τ] n = 1) :
    (∑ i ∈ Finset.range τ, ∑ j ∈ Finset.range (chargeLength (accelerated^[i] n)),
      (accelerated^[chargedTime n i j] n : ℝ)⁻¹) ≤
      ∑ t ∈ Finset.range τ,
        if 18 ≤ accelerated^[t] n then (accelerated^[t] n : ℝ)⁻¹ else 0 := by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ => chargedTime n p.1 p.2)
  · intro p hp p' hp' heq
    have h₀ := (Finset.mem_sigma.mp hp).2
    have h₁ := (Finset.mem_sigma.mp hp').2
    obtain ⟨hi, hj⟩ := chargedTime_inj hn (Finset.mem_range.mp h₀) (Finset.mem_range.mp h₁) heq
    exact Sigma.ext hi (heq_of_eq hj)
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_range.mpr (chargedTime_lt hn hend (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
  · intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hp
    rw [ite_eq_left (charged_image_high (Finset.mem_range.mp hj))]
  · intro t ht hnot
    split_ifs <;> positivity

end Collatz.GaoCountRigidity
