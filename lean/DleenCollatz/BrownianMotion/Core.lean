import DleenCollatz.TaoBridge

/-! Deterministic definitions and exact constants for the shortcut clock. -/
namespace Collatz.BrownianMotion

open Function WholeDescentBenford

noncomputable section

def d : ℝ := Real.log (4 / 3 : ℝ)
def beta : ℝ := d / Real.log 2
def mu : ℝ := 2 / d
def sigmaSq : ℝ := 2 * (Real.log 3) ^ 2 / d ^ 3
def sigmaJSq : ℝ := 2 * (Real.log 2) ^ 2 / d ^ 3
def sigma : ℝ := Real.sqrt sigmaSq
def sigmaJ : ℝ := Real.sqrt sigmaJSq

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
theorem d_pos : 0 < d := Real.log_pos (by norm_num)
theorem beta_pos : 0 < beta := div_pos d_pos log_two_pos
theorem mu_pos : 0 < mu := div_pos (by norm_num) d_pos
theorem sigmaSq_pos : 0 < sigmaSq := by unfold sigmaSq; exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos log_three_pos)) (pow_pos d_pos _)
theorem sigmaJSq_pos : 0 < sigmaJSq := by unfold sigmaJSq; exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos log_two_pos)) (pow_pos d_pos _)
theorem sigma_pos : 0 < sigma := Real.sqrt_pos.mpr sigmaSq_pos
theorem sigmaJ_pos : 0 < sigmaJ := Real.sqrt_pos.mpr sigmaJSq_pos

theorem d_eq : d = 2 * Real.log 2 - Real.log 3 := by
  rw [d, Real.log_div (by norm_num) (by norm_num)]
  have h := Real.log_pow (2 : ℝ) 2
  norm_num at h
  linarith

theorem beta_eq : beta = 2 - Real.log 3 / Real.log 2 := by
  rw [beta, d_eq]
  field_simp [d_pos.ne', log_two_pos.ne']

theorem mu_dictionary : mu = (Real.log 3 / Real.log 2) / d + 1 / Real.log 2 := by
  unfold mu
  have hd := d_eq
  field_simp [d_pos.ne', log_two_pos.ne']
  nlinarith

theorem variance_dictionary : sigmaSq = (Real.log 3 / Real.log 2) ^ 2 * sigmaJSq := by
  unfold sigmaSq sigmaJSq
  field_simp [d_pos.ne', log_two_pos.ne']

theorem sigma_sq : sigma ^ 2 = sigmaSq := Real.sq_sqrt sigmaSq_pos.le
theorem sigmaJ_sq : sigmaJ ^ 2 = sigmaJSq := Real.sq_sqrt sigmaJSq_pos.le

theorem sigma_dictionary : sigma = (Real.log 3 / Real.log 2) * sigmaJ := by
  have h := variance_dictionary
  rw [← sigma_sq, ← sigmaJ_sq] at h
  have hp := div_pos log_three_pos log_two_pos
  have he : sigma ^ 2 = ((Real.log 3 / Real.log 2) * sigmaJ) ^ 2 := by nlinarith
  exact (sq_eq_sq₀ sigma_pos.le (mul_pos hp sigmaJ_pos).le).mp he

theorem passage_variance : sigmaJSq * d ^ 3 = 2 * (Real.log 2) ^ 2 := by
  unfold sigmaJSq
  field_simp [d_pos.ne', log_two_pos.ne']

theorem shortcut_variance : sigmaSq * d ^ 3 = 2 * (Real.log 3) ^ 2 := by
  unfold sigmaSq
  field_simp [d_pos.ne', log_two_pos.ne']

/-- Whole-orbit attained minimum. This exists even for a nonconvergent orbit. -/
abbrev m := WholeDescentBenford.minimum
/-- First shortcut visit to the attained minimum. -/
abbrev tauStar := WholeDescentBenford.stop

private theorem capped_exists (n : ℕ) (s : ℝ) :
    ∃ k : ℕ, (orbit n k : ℝ) ≤ (n : ℝ) ^ (1 - s) ∨ k = tauStar n :=
  ⟨tauStar n, Or.inr rfl⟩

/-- First level descent, capped at the first minimum. The `∨` makes the
convention at an unattainable level precise, without an infinite clock. -/
def tau (n : ℕ) (s : ℝ) : ℕ := Nat.find (capped_exists n s)

/-- The centered shortcut descent process; the total-field convention defines
its value also at `n = 0,1`. Limit assertions concern positive large starts. -/
def ZHat (n : ℕ) (s : ℝ) : ℝ :=
  ((tau n s : ℝ) - mu * s * Real.log n) / (sigma * Real.sqrt (Real.log n))

/-- Ordinary Collatz invariance above a finite threshold. -/
def InvariantAbove (R : ℕ) (A : Set ℕ) : Prop :=
  ∀ n, R < n → (n ∈ A ↔ Collatz.step n ∈ A)

/-- Finite shortcut entrance into the bottom interval. -/
def Enters (R n : ℕ) : Prop := ∃ k, orbit n k ≤ R

def enteredPart (R : ℕ) (A : Set ℕ) : Set ℕ := {n | n ∈ A ∧ Enters R n}

theorem m_attained (n : ℕ) : orbit n (tauStar n) = m n := orbit_stop n

theorem m_le (n k : ℕ) : m n ≤ orbit n k := minimum_le n k

theorem tau_le_tauStar (n : ℕ) (s : ℝ) : tau n s ≤ tauStar n :=
  Nat.find_min' (capped_exists n s) (Or.inr rfl)

theorem tau_spec (n : ℕ) (s : ℝ) :
    (orbit n (tau n s) : ℝ) ≤ (n : ℝ) ^ (1 - s) ∨ tau n s = tauStar n :=
  Nat.find_spec (capped_exists n s)

theorem tau_zero (n : ℕ) : tau n 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min' (capped_exists n 0)
  exact Or.inl (by simp)

theorem tau_one {n : ℕ} (hn : 0 < n) : tau n 1 = tauStar n := by
  apply le_antisymm (tau_le_tauStar n 1)
  rcases tau_spec n 1 with h | h
  · have hp := minimum_pos hn
    have hm := minimum_le n (tau n 1)
    have hval : orbit n (tau n 1) = minimum n := by
      simp only [sub_self, Real.rpow_zero] at h
      have hh : orbit n (tau n 1) ≤ 1 := by exact_mod_cast h
      omega
    exact Nat.find_min' (minimum_attained n) hval
  · exact h.ge

theorem ZHat_zero (n : ℕ) : ZHat n 0 = 0 := by simp [ZHat, tau_zero]

theorem ZHat_one {n : ℕ} (hn : 0 < n) :
    ZHat n 1 = ((tauStar n : ℝ) - mu * Real.log n) /
      (sigma * Real.sqrt (Real.log n)) := by rw [ZHat, tau_one hn, mul_one]

theorem enters_iff_m_le (R n : ℕ) : Enters R n ↔ m n ≤ R := by
  constructor
  · rintro ⟨k, hk⟩; exact (m_le n k).trans hk
  · intro h; exact ⟨tauStar n, (m_attained n).le.trans h⟩

theorem enteredPart_eq (R : ℕ) (A : Set ℕ) :
    enteredPart R A = A ∩ {n | m n ≤ R} := by
  ext n
  exact and_congr_right (fun _ => enters_iff_m_le R n)

/-- The whole-orbit minimum splits into the initial point and the tail. -/
theorem m_step (n : ℕ) : m n = min n (m (Collatz.step n)) := by
  have hmin (v : ℕ) : TaoCollatz.colMin v ≤ v := Nat.sInf_le ⟨0, rfl⟩
  have htail : TaoCollatz.colMin n ≤ TaoCollatz.colMin (TaoCollatz.col n) := by
    obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty (fun k => TaoCollatz.col^[k] (TaoCollatz.col n)))
    exact Nat.sInf_le ⟨k + 1, by change TaoCollatz.col^[k + 1] n = _; rw [iterate_succ_apply]; exact hk⟩
  simp only [TaoBridge.col_eq_step, TaoBridge.colMin_eq_attainedMin] at hmin htail
  apply le_antisymm (le_min (hmin n) htail)
  obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty (fun k => TaoCollatz.col^[k] n))
  change TaoCollatz.col^[k] n = TaoCollatz.colMin n at hk
  cases k with
  | zero =>
    simpa only [iterate_zero_apply, TaoBridge.colMin_eq_attainedMin] using
      (min_le_left n (m (Collatz.step n))).trans_eq hk
  | succ k =>
    have ht : TaoCollatz.colMin (TaoCollatz.col n) ≤ TaoCollatz.col^[k + 1] n := by
      rw [iterate_succ_apply]
      exact Nat.sInf_le ⟨k, rfl⟩
    rw [hk, TaoBridge.colMin_eq_attainedMin, TaoBridge.col_eq_step,
      TaoBridge.colMin_eq_attainedMin] at ht
    exact (min_le_right _ _).trans ht

theorem m_le_step_iff {R n : ℕ} (hn : R < n) : m n ≤ R ↔ m (Collatz.step n) ≤ R := by
  rw [m_step]
  omega

theorem enteredPart_invariant {R : ℕ} {A : Set ℕ} (hA : InvariantAbove R A) :
    InvariantAbove R (enteredPart R A) := by
  intro n hn
  simp only [enteredPart_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr (hA n hn) (m_le_step_iff hn)

end
end Collatz.BrownianMotion
