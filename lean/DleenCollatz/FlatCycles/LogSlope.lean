import DleenCollatz.FlatCycles.Entropy

/-! # Paper 20: irrational Collatz slope and Witteveen's entropy normalization -/

namespace Collatz.FlatCycles

open scoped Topology
open Filter

/-- The irrational odd-step slope `β = log₂ 3`. -/
theorem irrational_log_two_three : Irrational (Real.log 3/Real.log 2) := by
  rintro ⟨q, hq⟩
  have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hqR : (0 : ℝ) < q := by rw [hq]; exact div_pos hL3 hL2
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqR
  have hnpos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hcast : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast (Int.toNat_of_nonneg hnpos.le)
  have hqcast : (q : ℝ) = (q.num.toNat : ℝ)/(q.den : ℝ) := by
    rw [Rat.cast_def, hcast]
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast (Rat.pos q).ne'
  rw [hqcast] at hq
  have hmul := (div_eq_div_iff hd hL2.ne').mp hq
  have hlog : Real.log ((3 : ℝ)^q.den) = Real.log ((2 : ℝ)^q.num.toNat) := by
    rw [Real.log_pow, Real.log_pow]
    nlinarith
  have hpowR : (3 : ℝ)^q.den = (2 : ℝ)^q.num.toNat :=
    Real.log_injOn_pos (by change 0 < (3 : ℝ)^q.den; positivity)
      (by change 0 < (2 : ℝ)^q.num.toNat; positivity) hlog
  have hpow : (3 : ℕ)^q.den = (2 : ℕ)^q.num.toNat := by exact_mod_cast hpowR
  have hdiv : 3 ∣ (2 : ℕ)^q.num.toNat := hpow ▸ dvd_pow_self 3 (Rat.pos q).ne'
  have hbad : (3 : ℕ) ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdiv
  norm_num at hbad

/-- The slope lies strictly between one and two. -/
theorem log_two_three_bounds : (1 : ℝ) < Real.log 3/Real.log 2 ∧
    Real.log 3/Real.log 2 < 2 := by
  have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h23 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
  have h34 := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2^2)
  rw [Real.log_pow] at h34
  norm_num only [Nat.cast_ofNat] at h34
  constructor
  · exact (lt_div_iff₀ hL2).mpr (by linarith)
  · exact (div_lt_iff₀ hL2).mpr h34

/-- Section 2: Witteveen's exact base-three entropy on the full interval `2≤A≤3`. -/
theorem witteveen_entropy {A : ℝ} (hA2 : 2 ≤ A) (hA3 : A ≤ 3) :
    Tendsto (fun m : ℕ =>
      (Real.log (Nat.card (Strip.Word (Real.log 3/Real.log 2) (Real.log A/Real.log 2) m) : ℝ)/(m : ℝ))/Real.log 3)
      atTop (𝓝 (Real.log (A/2)/Real.log 3)) := by
  have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 < A := by linarith
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hA2
  have hhi := Real.log_le_log hA hA3
  have hB1 : (1 : ℝ) ≤ Real.log A/Real.log 2 := (le_div_iff₀ hL2).mpr (by linarith)
  have hBa : Real.log A/Real.log 2 ≤ Real.log 3/Real.log 2 := div_le_div_of_nonneg_right hhi hL2.le
  have hB2 : Real.log A/Real.log 2 ≤ 2 := hBa.trans log_two_three_bounds.2.le
  have ht := (Entropy.exact_strip_entropy irrational_log_two_three log_two_three_bounds.1 hB1 hBa hB2).div_const (Real.log 3)
  have he : (Real.log A/Real.log 2-1)*Real.log 2 = Real.log (A/2) := by
    rw [Real.log_div hA.ne' (by norm_num)]
    field_simp
  simpa only [he] using ht

end Collatz.FlatCycles
