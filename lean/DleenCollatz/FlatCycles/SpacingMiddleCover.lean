import DleenCollatz.FlatCycles.SpacingMiddleLog

/-! # Paper 20: the middle spacing-seven interval

The continued-fraction brackets cover the entire interval. Only the pieces below
`2^128` need grouped counts. A uniform octave estimate handles every larger piece.
-/

namespace Collatz.FlatCycles.SpacingMiddle

open Spacing

set_option maxRecDepth 50000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 100000
set_option Elab.async false

def Link.cap (s : Link) : ℕ := 1+2*(s.q+s.next)

def Link.checkSmall (s : Link) : Bool :=
  checkGroups (min s.next (2^128)-1) s.cap 16 (max s.q 65537)

/-- Check every link and only the groups below the octave cutoff. -/
def checkLinks : ℕ → Link → Bool
  | 0, s => decide (2^20088 ≤ s.q)
  | fuel+1, s => decide s.Good && s.checkSmall && s.checkAdvance (checkLinks fuel)

theorem checkLinks_sound {S : ℝ} (hS : 0 < S) (fuel : ℕ) :
    ∀ {s β p p'}, s.Encloses S β p p' → checkLinks fuel s = true →
      ∀ R : ℕ, s.q ≤ R → R < 2^20088 → ∀ K : ℤ,
        ∃ t : Link, t.Good ∧ t.q ≤ R ∧ R < t.next ∧ t.checkSmall = true ∧
          1/((t.q+t.next : ℕ) : ℝ) ≤ |(K : ℝ)-R*β| := by
  induction fuel with
  | zero =>
    intro s β p p' he h R hlo hhi K
    have := of_decide_eq_true h
    omega
  | succ fuel ih =>
    intro s β p p' he h R hlo hhi K
    have hc : (decide s.Good = true ∧ s.checkSmall = true) ∧
        checkLinks fuel s.advance = true := by
      simpa only [checkLinks, Link.checkAdvance_eq, Bool.and_eq_true] using h
    by_cases hlt : R < s.next
    · have hg : s.Good := of_decide_eq_true hc.1.1
      exact ⟨s, hg, hlo, hlt, hc.1.2, s.gap hS he hg hlo hlt K⟩
    · obtain ⟨t, hg, hq, hq', hcheck, hgap⟩ :=
        ih (s.encloses_advance he) hc.2 R (Nat.le_of_not_gt hlt) hhi (-K)
      have heq : ((-K : ℤ) : ℝ)-R*(-β) = -((K : ℝ)-R*β) := by push_cast; ring
      rw [heq, abs_neg] at hgap
      exact ⟨t, hg, hq, hq', hcheck, hgap⟩

/-- The chain starts at denominator 1 and its last upper denominator exceeds
the required cutoff. The grouped tests and all interval checks are included. -/
theorem links_checked : checkLinks 11763 initialLink = true := by
  decide +kernel

private theorem near_slope {R K : ℕ} (hR : 65537 ≤ R)
    (hnear : 3^R < 2^K) (hHi : 2^K < 2*3^R) :
    0 < (K : ℝ)-R*(Real.log 3/Real.log 2) ∧
      1054*R < 665*K ∧ 200*K ≤ 317*R := by
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRlo : (65537 : ℝ) ≤ R := by exact_mod_cast hR
  have hlo : (3 : ℝ)^R < (2 : ℝ)^K := by exact_mod_cast hnear
  have hhi : (2 : ℝ)^K < 2*(3 : ℝ)^R := by exact_mod_cast hHi
  have h₁ := Real.log_lt_log (by positivity : (0 : ℝ) < 3^R) hlo
  have h₂ := Real.log_lt_log (by positivity : (0 : ℝ) < 2^K) hhi
  rw [Real.log_pow, Real.log_pow] at h₁
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₂
  have hloLog : (1054/665 : ℝ)*Real.log 2 < Real.log 3 := by
    nlinarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hhiLog : Real.log 3 < (317/200-1/65537 : ℝ)*Real.log 2 := by
    nlinarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hβlo := (lt_div_iff₀ hL).mpr hloLog
  have hβhi := (div_lt_iff₀ hL).mpr hhiLog
  have hδ : (K : ℝ)-R*(Real.log 3/Real.log 2) < 1 := by
    have hh : (K : ℝ) < (R*Real.log 3+Real.log 2)/Real.log 2 :=
      (lt_div_iff₀ hL).mpr (by linarith only [h₂])
    rw [add_div, div_self hL.ne', mul_div_assoc] at hh
    linarith only [hh]
  have hrlo := mul_lt_mul_of_pos_left hβlo hRpos
  have hrhi := mul_lt_mul_of_pos_left hβhi hRpos
  have hδpos : 0 < (K : ℝ)-R*(Real.log 3/Real.log 2) := by
    rw [sub_pos, ← mul_div_assoc]
    exact (div_lt_iff₀ hL).mpr h₁
  refine ⟨hδpos, ?_, ?_⟩
  · exact_mod_cast (show (1054 : ℝ)*R < 665*K by linarith only [hrlo,hδpos])
  · exact_mod_cast (show (200 : ℝ)*K ≤ 317*R by linarith only [hRlo,hrhi,hδ])

private theorem Link.ratio_bound {s : Link} {R K : ℕ}
    (hq : 0 < s.q) (hnear : 3^R < 2^K)
    (hg : 1/((s.q+s.next : ℕ) : ℝ) ≤ (K : ℝ)-R*(Real.log 3/Real.log 2)) :
    2^K ≤ s.cap*(2^K-3^R) := by
  let A := (2 : ℝ)^K
  let B := (3 : ℝ)^R
  let Q := ((s.q+s.next : ℕ) : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hQ : 0 < Q := Nat.cast_pos.mpr (Nat.add_pos_left hq _)
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hL₂ : (1/2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog : Real.log (A/B) =
      ((K : ℝ)-R*(Real.log 3/Real.log 2))*Real.log 2 := by
    dsimp [A,B]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    field_simp
  have hg' := mul_le_mul_of_nonneg_right hg hL.le
  have hlin := Real.add_one_le_exp (Real.log (A/B))
  rw [Real.exp_log (div_pos hA hB)] at hlin
  have h₁ : (1/Q)*Real.log 2 ≤ A/B-1 := by
    rw [hlog] at hlin
    linarith only [hg', hlin]
  have h₂ := (div_le_iff₀ hQ).mp (calc
    Real.log 2/Q = (1/Q)*Real.log 2 := by ring
    _ ≤ A/B-1 := h₁)
  have h₃ : B ≤ 2*Q*(A-B) := by
    have h := mul_le_mul_of_nonneg_right (hL₂.trans h₂) hB.le
    have he : (A/B-1)*Q*B = Q*(A-B) := by field_simp
    rw [he] at h
    linarith
  have h₄ : A ≤ (1+2*Q)*(A-B) := by nlinarith only [h₃]
  have hcast : (s.cap : ℝ) = 1+2*Q := by simp [Link.cap, Q]
  rw [← hcast] at h₄
  dsimp [A,B] at h₄
  exact_mod_cast (by push_cast [Nat.cast_sub hnear.le]; exact h₄ :
    ((2^K : ℕ) : ℝ) ≤ ((s.cap*(2^K-3^R) : ℕ) : ℝ))

private theorem window_clock_and_count {R K n : ℕ}
    (hR : 0 < R) (hKR : R ≤ K) (hlo : 1054*R < 665*K) (hhi : 200*K ≤ 317*R)
    (hbudget : groupBudget R n = true) :
    (n+1)*R ≤ window n*K ∧
      window n*min (fGc 7 (window n))
        (fGc (6*(K-R)/R+1) ((window n-1)*(K-R)/R+2)) < R := by
  let M := window n
  have hwin : 665*(n+1) < 1054*M := by dsimp [M, window, tailWindow]; omega
  have hK : 0 < K := hR.trans_le hKR
  have hw₁ := Nat.mul_lt_mul_of_pos_right hwin hK
  have hw₂ := Nat.mul_lt_mul_of_pos_left hlo (show 0 < n+1 by omega)
  refine ⟨by change (n+1)*R ≤ M*K; nlinarith only [hw₁,hw₂], ?_⟩
  have hdiff := Nat.sub_add_cancel hKR
  have hGap : 4 ≤ 6*(K-R)/R+1 := by
    have h := (Nat.le_div_iff_mul_le hR).mpr (show 3*R ≤ 6*(K-R) by omega)
    omega
  have hLen : (M-1)*(K-R)/R+2 ≤ ranks M := by
    have h₁ := Nat.div_mul_le_self ((M-1)*(K-R)) R
    have h₂ := Nat.mul_le_mul_left (M-1) (show 200*(K-R) ≤ 117*R by omega)
    have h₃ : ((M-1)*(K-R)/R)*200 ≤ (M-1)*117 := by
      apply Nat.le_of_mul_le_mul_right (c := R) _ hR
      nlinarith only [Nat.mul_le_mul_left 200 h₁, h₂]
    exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by decide)).mpr h₃) 2
  have hcount : fGc (6*(K-R)/R+1) ((M-1)*(K-R)/R+2) ≤ fGc 4 (ranks M) := by
    simp only [fGc_eq]
    exact (fG_antitone_gap hGap _).trans (fG_monotone 4 hLen)
  exact (Nat.mul_le_mul_left M ((min_le_right _ _).trans hcount)).trans_lt
    (of_decide_eq_true hbudget)

/-- The characteristic-root bound gives a half-bit per rank, with one extra
bit for its prefactor. -/
private theorem rank_budget {t L : ℕ} (hL : L ≤ 2*t) : fGc 4 L ≤ 2^(t+1) := by
  rw [fGc_eq]
  by_contra! hn
  have hc : (2 : ℝ)^(t+1) < fG 4 L := by exact_mod_cast hn
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 2^(t+1)) hc
  rw [Real.log_pow] at hl
  have hf := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    (log_four_majorant L)
  have hcast : (L : ℝ) ≤ 2*t := by exact_mod_cast hL
  have h := mul_le_mul_of_nonneg_right (show 1+(15/32)*(L : ℝ) ≤ (t : ℝ)+1 by linarith)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  push_cast at hl
  nlinarith only [hl, hf, h]

/-- A single estimate replaces all grouped count checks from octave 128 on. -/
private theorem octave_budget {ell R : ℕ} (hell : 128 ≤ ell) (hR : 2^ell ≤ R) :
    groupBudget R (2*ell+20) = true := by
  let M := window (2*ell+20)
  let t := ell/2
  have hL : ranks M ≤ 2*t := by dsimp [ranks, M, window, tailWindow, t]; omega
  have hM : M < 2^(t-1) := by
    have hh := linear_lt_pow (ell := t-1) (by dsimp [t]; omega)
    have hwin : M ≤ 6*(t-1)+66 := by dsimp [M, window, tailWindow, t]; omega
    exact hwin.trans_lt hh
  have htotal : M*fGc 4 (ranks M) < 2^ell := by
    calc
      _ ≤ M*2^(t+1) := Nat.mul_le_mul_left _ (rank_budget hL)
      _ < 2^(t-1)*2^(t+1) := Nat.mul_lt_mul_of_pos_right hM (by positivity)
      _ = (2 : ℕ)^(2*t) := by rw [← pow_add]; congr 1; dsimp [t]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  exact decide_eq_true (htotal.trans_le hR)

private theorem Link.octave_size {s : Link} {R ell : ℕ} (hg : s.Good)
    (hq : s.q ≤ R) (hhi : R < 2^(ell+1)) : 4*R*s.cap ≤ 3*2^(2*ell+20) := by
  have hc : s.cap ≤ 32769*R := by
    have := hg.2.2.2.2
    have := hg.1
    unfold Link.cap
    omega
  calc
    _ ≤ 4*R*(32769*R) := Nat.mul_le_mul_left _ hc
    _ = 131076*(R*R) := by ring
    _ ≤ 131076*(2^(ell+1)*2^(ell+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hhi.le hhi.le)
    _ = 524304*2^(2*ell) := by
      rw [pow_succ, show 2*ell = ell+ell by omega, pow_add]
      ring
    _ ≤ 3*2^(2*ell+20) := by
      rw [pow_add, show 3*(2^(2*ell)*2^20) = (3*2^20)*2^(2*ell) by ring]
      exact Nat.mul_le_mul_right _ (by decide)

theorem finite_witness {R K : ℕ} (hLo : 65537 ≤ R) (hHi : R < 2^20088)
    (hKR : R ≤ K) (hnear : 3^R < 2^K) (hupper : 2^K < 2*3^R) : Witness R K := by
  obtain ⟨hδ, hslopeLo, hslopeHi⟩ := near_slope hLo hnear hupper
  obtain ⟨s, hg, hq, hq', hcheck, hgap⟩ := checkLinks_sound errorScale_pos 11763
    initialLink_encloses links_checked R (by change 1 ≤ R; omega) hHi (K : ℤ)
  simp only [Int.cast_natCast, abs_of_pos hδ] at hgap
  have hR : 0 < R := by omega
  have hratio := s.ratio_bound hg.1 hnear hgap
  have hex : ∃ n, 4*R*s.cap ≤ 3*2^n ∧ groupBudget R n = true := by
    by_cases hsmall : R < 2^128
    · exact checkGroups_sound (by unfold Link.cap; positivity) 16 hcheck
        (max_le hq hLo) (by omega : R ≤ min s.next (2^128)-1)
    · let ell := Nat.log 2 R
      have hlo : 2^ell ≤ R := Nat.pow_log_le_self 2 hR.ne'
      have hhi : R < 2^(ell+1) := Nat.lt_pow_succ_log_self (by decide) R
      have hell : 128 ≤ ell := (Nat.le_log_iff_pow_le (by decide) hR.ne').mpr (by omega)
      exact ⟨2*ell+20, s.octave_size hg hq hhi, octave_budget hell hlo⟩
  obtain ⟨n, hn, hb⟩ := hex
  obtain ⟨hw, hc⟩ := window_clock_and_count hR hKR hslopeLo hslopeHi hb
  refine ⟨n, window n, ?_, hw, hc⟩
  calc
    _ ≤ 4*R*(s.cap*(2^K-3^R)) := Nat.mul_le_mul_left _ hratio
    _ = (4*R*s.cap)*(2^K-3^R) := by simp only [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hn

end Collatz.FlatCycles.SpacingMiddle

namespace Collatz.FlatCycles

/-- The exact finite arithmetic obligation for the middle spacing interval. -/
structure MiddleSpacingCover : Prop where
  valid : ∀ R K : ℕ, 65537 ≤ R → R < 2^20088 →
    R ≤ K → K ≤ 2*R → 3^R < 2^K → 2^K < 2*3^R →
    ∃ n M : ℕ, 4*R*2^K ≤ 3*2^n*(2^K-3^R) ∧ (n+1)*R ≤ M*K ∧
      M*min (Spacing.fGc 7 M)
        (Spacing.fGc (6*(K-R)/R+1) ((M-1)*(K-R)/R+2)) < R

/-- Every middle-period near level has a certified spacing-seven budget. -/
theorem middleSpacingCover : MiddleSpacingCover :=
  ⟨fun _ _ hLo hHi hKR _ hnear hupper =>
    SpacingMiddle.finite_witness hLo hHi hKR hnear hupper⟩

end Collatz.FlatCycles
