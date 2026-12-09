import Langlands.CrossingThreeReceivers

/-!
# Three consecutive arrows cannot cross three distinct high dyadic levels

On every positive odd orbit, a Syracuse arrow grows the shifted state
by at most a factor of \(3/2\). Three such arrows cannot run from at or
below \(Y\) to strictly above \(4Y\) when \(Y \ge 4\).
-/

namespace Langlands.RecordPivotNoTriple

open Langlands.Collision Langlands.CrossingThreeReceivers

theorem oddState_succ_add_one_bound {n : ℕ} (hn : Odd n) (i : ℕ) :
    2 * (oddState n (i + 1) + 1) ≤ 3 * (oddState n i + 1) := by
  have hpow : (2 : ℕ) ≤ 2 ^ oddClock n i := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by decide : 0 < 2) (oddClock_pos hn i)
  have hmul : 2 * oddState n (i + 1) ≤ 2 ^ oddClock n i * oddState n (i + 1) :=
    Nat.mul_le_mul_right _ hpow
  rw [odd_edge] at hmul
  omega

/-- The maximal three-arrow growth bound, with no assumption that any
of the three clocks is one. -/
theorem oddState_add_three_bound {n : ℕ} (hn : Odd n) (i : ℕ) :
    8 * (oddState n (i + 3) + 1) ≤ 27 * (oddState n i + 1) := by
  have h₀ := oddState_succ_add_one_bound hn i
  have h₁ : 2 * (oddState n (i + 2) + 1) ≤ 3 * (oddState n (i + 1) + 1) :=
    oddState_succ_add_one_bound hn (i + 1)
  have h₂ : 2 * (oddState n (i + 3) + 1) ≤ 3 * (oddState n (i + 2) + 1) :=
    oddState_succ_add_one_bound hn (i + 2)
  omega

/-- Even without a middle exit, the first and third arrows cannot be
first exits at thresholds differing by a factor of at least four. -/
theorem not_firstExit_fourfold_three {n i : ℕ} {Y Z : ℝ}
    (hn : Odd n) (hY : 4 ≤ Y) (hYZ : 4 * Y ≤ Z)
    (hfirst : FirstExit n Y (i + 1)) : ¬ FirstExit n Z (i + 3) := by
  intro hlast
  have hg : 8 * ((oddState n (i + 3) : ℝ) + 1) ≤ 27 * ((oddState n i : ℝ) + 1) := by
    exact_mod_cast oddState_add_three_bound hn i
  have hlow := hfirst.2 i (Nat.lt_succ_self i)
  linarith only [hg, hlow, hlast.1, hY, hYZ]

/-- Three distinct dyadic levels starting at \(2^j \ge 4\) cannot have
their actual first exits on three consecutive odd arrows. -/
theorem no_three_consecutive_dyadic_exits {n i j k l : ℕ}
    (hn : Odd n) (hj : 2 ≤ j) (hjk : j < k) (hkl : k < l)
    (h₁ : FirstExit n ((2 : ℝ) ^ j) (i + 1))
    (_h₂ : FirstExit n ((2 : ℝ) ^ k) (i + 2))
    (h₃ : FirstExit n ((2 : ℝ) ^ l) (i + 3)) : False := by
  have hY : (4 : ℝ) ≤ 2 ^ j := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hj
  have hYZ : 4 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ l := by
    calc
      _ = (2 : ℝ) ^ (2 + j) := by rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact not_firstExit_fourfold_three hn hY hYZ h₁ h₃

/-- The equivalent indexing by the positive time of the first exit. -/
theorem no_three_consecutive_dyadic_exit_times {n t j k l : ℕ}
    (hn : Odd n) (ht : 0 < t) (hj : 2 ≤ j) (hjk : j < k) (hkl : k < l)
    (h₁ : FirstExit n ((2 : ℝ) ^ j) t)
    (h₂ : FirstExit n ((2 : ℝ) ^ k) (t + 1))
    (h₃ : FirstExit n ((2 : ℝ) ^ l) (t + 2)) : False := by
  cases t with
  | zero => omega
  | succ i => exact no_three_consecutive_dyadic_exits hn hj hjk hkl h₁ h₂ h₃

/-- Later first exits on the same orbit have strictly higher thresholds. -/
theorem firstExit_threshold_lt_of_time_lt {n t u : ℕ} {Y Z : ℝ}
    (htu : t < u) (h₁ : FirstExit n Y t) (h₂ : FirstExit n Z u) : Y < Z :=
  h₁.1.trans_le (h₂.2 t htu)

theorem firstExit_dyadic_exponent_lt_of_time_lt {n t u j k : ℕ} (htu : t < u)
    (h₁ : FirstExit n ((2 : ℝ) ^ j) t) (h₂ : FirstExit n ((2 : ℝ) ^ k) u) : j < k := by
  have hY := firstExit_threshold_lt_of_time_lt htu h₁ h₂
  by_contra! hkj
  have hk : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hkj
  exact (not_lt_of_ge hk) hY

/-- Genuine cut windows start three arrows before the first exit. The
exponent order follows from the literal first-exit witnesses. -/
theorem no_three_genuine_starts {n : ℕ} (hn : Odd n) {s : Finset ℕ}
    (hactual : ∀ i ∈ s, ∃ j ≥ 2, FirstExit n ((2 : ℝ) ^ j) (i + 3)) :
    ∀ i, i ∈ s → i + 1 ∈ s → i + 2 ∉ s := by
  intro i hi hi₁ hi₂
  obtain ⟨j, hj, h₁⟩ := hactual i hi
  obtain ⟨k, _, h₂⟩ := hactual (i + 1) hi₁
  obtain ⟨l, _, h₃⟩ := hactual (i + 2) hi₂
  have hjk := firstExit_dyadic_exponent_lt_of_time_lt
    (by omega : i + 3 < i + 1 + 3) h₁ h₂
  have hkl := firstExit_dyadic_exponent_lt_of_time_lt
    (by omega : i + 1 + 3 < i + 2 + 3) h₂ h₃
  exact no_three_consecutive_dyadic_exit_times hn (by omega : 0 < i + 3) hj hjk hkl h₁ h₂ h₃

end Langlands.RecordPivotNoTriple
