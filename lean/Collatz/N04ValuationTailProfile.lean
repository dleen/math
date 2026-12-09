import Collatz.N04ValuationTailControl
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyadic layers of the source high-valuation profile

The cutoff is strict: F_k(j)=(3+u_j) 1_{3+u_j>k}, with j=0
handled by the separate low-level payment. The dyadic layers count literal
integer divisibility. No probabilistic high-tail premise is introduced.
-/

namespace Collatz.N04ValuationTailProfile

noncomputable section

open Collatz.N04ValuationTailControl Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04EpochTransition Filter
open scoped Topology
open scoped BigOperators Classical

def adjacentValuation (j : ℕ) : ℕ := padicValNat 2 j + padicValNat 2 (j + 1)

def tailProfile (k j : ℕ) : ℝ :=
  if j = 0 then 0 else if k < 3 + adjacentValuation j then (3 + adjacentValuation j : ℕ) else 0

def dyadicIndicator (i j : ℕ) : ℝ :=
  if (2 : ℕ) ^ i ∣ j ∨ (2 : ℕ) ^ i ∣ j + 1 then 1 else 0

theorem adjacentValuation_one_zero (j : ℕ) :
    padicValNat 2 j = 0 ∨ padicValNat 2 (j + 1) = 0 := by
  simp only [Nat.padicValNat_def]
  by_cases hj : 2 ∣ j
  · right
    apply multiplicity_eq_zero_of_not_dvd
    intro hs
    have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_left hj).mpr (by simpa [Nat.add_comm] using hs)
    norm_num at h1
  · exact Or.inl (multiplicity_eq_zero_of_not_dvd hj)

/-- At a positive chart level, one adjacent valuation is zero. Therefore
the dyadic disjunction is exactly the superlevel set of their sum. -/
theorem dyadicIndicator_eq (i j : ℕ) (hj : 0 < j) :
    dyadicIndicator i j = if i ≤ adjacentValuation j then 1 else 0 := by
  have hdj : (2 : ℕ) ^ i ∣ j ↔ i ≤ padicValNat 2 j := by
    rw [Nat.padicValNat_def]; exact multiplicity_dvd_iff_le (by omega)
  have hds : (2 : ℕ) ^ i ∣ j + 1 ↔ i ≤ padicValNat 2 (j + 1) := by
    rw [Nat.padicValNat_def]; exact multiplicity_dvd_iff_le (by omega)
  have heq : (i ≤ padicValNat 2 j ∨ i ≤ padicValNat 2 (j + 1)) ↔
      i ≤ adjacentValuation j := by
    obtain hz | hz := adjacentValuation_one_zero j <;> unfold adjacentValuation <;> omega
  simp only [dyadicIndicator, hdj, hds, heq]

theorem tailProfile_nonneg (k j : ℕ) : 0 ≤ tailProfile k j := by
  unfold tailProfile
  split_ifs <;> positivity

theorem tailProfile_zero (k : ℕ) : tailProfile k 0 = 0 := by simp [tailProfile]

/-- Exact source layer decomposition. The finite interval ends at u_j;
all higher layers vanish by the valuation/divisibility equivalence. -/
theorem tailProfile_layers (k j : ℕ) (hk : 3 ≤ k) (hj : 0 < j) :
    tailProfile k j = (k : ℝ) * dyadicIndicator (k - 2) j +
      ∑ i ∈ Finset.Icc (k - 2) (adjacentValuation j), dyadicIndicator i j := by
  have hsum : (∑ i ∈ Finset.Icc (k - 2) (adjacentValuation j), dyadicIndicator i j) =
      ((adjacentValuation j + 1 - (k - 2) : ℕ) : ℝ) := by
    calc
      _ = ∑ _i ∈ Finset.Icc (k - 2) (adjacentValuation j), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [dyadicIndicator_eq i j hj, ite_eq_left (Finset.mem_Icc.mp hi).2]
      _ = _ := by simp
  rw [hsum, dyadicIndicator_eq _ _ hj]
  have hguard : k < 3 + adjacentValuation j ↔ k - 2 ≤ adjacentValuation j := by omega
  unfold tailProfile
  rw [ite_eq_right (by omega : j ≠ 0)]
  simp only [hguard]
  by_cases hu : k - 2 ≤ adjacentValuation j
  · rw [ite_eq_left hu, ite_eq_left hu, mul_one]
    have heq : k + (adjacentValuation j + 1 - (k - 2)) = 3 + adjacentValuation j := by omega
    exact_mod_cast heq.symm
  · rw [ite_eq_right hu, ite_eq_right hu, mul_zero]
    have hz : adjacentValuation j + 1 - (k - 2) = 0 := by omega
    simp [hz]

theorem multiples_prefix (q J : ℕ) :
    (∑ j ∈ Finset.range J, if q ∣ j + 1 then (1 : ℝ) else 0) = (J / q : ℕ) := by
  simp [Nat.card_multiples]

theorem multiples_shifted_prefix (q J : ℕ) (hq : 2 ≤ q) :
    (∑ j ∈ Finset.range J, if q ∣ j + 2 then (1 : ℝ) else 0) = ((J + 1) / q : ℕ) := by
  have hnot : ¬q ∣ 1 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num : 0 < 1) hd
    omega
  have h := multiples_prefix q (J + 1)
  rw [Finset.sum_range_succ'] at h
  simpa only [Nat.zero_add, hnot, ite_false, add_zero, Nat.add_assoc] using h

/-- Exact floor count of a dyadic layer in j=1,...,J. For i>=1 the two
divisibility events are disjoint, including all interval endpoints. -/
theorem dyadic_prefix_count (i J : ℕ) (hi : 1 ≤ i) :
    (∑ j ∈ Finset.range J, dyadicIndicator i (j + 1)) =
      (J / 2 ^ i : ℕ) + ((J + 1) / 2 ^ i : ℕ) := by
  have hq : 2 ≤ (2 : ℕ) ^ i := by
    calc
      2 = (2 : ℕ) ^ 1 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hsplit (j : ℕ) : dyadicIndicator i (j + 1) =
      (if (2 : ℕ) ^ i ∣ j + 1 then (1 : ℝ) else 0) +
        (if (2 : ℕ) ^ i ∣ j + 2 then (1 : ℝ) else 0) := by
    have hnot : ¬((2 : ℕ) ^ i ∣ j + 1 ∧ (2 : ℕ) ^ i ∣ j + 2) := by
      rintro ⟨h0, h1⟩
      have hdiv : (2 : ℕ) ^ i ∣ 1 :=
        (Nat.dvd_add_iff_left h0).mpr (by
          rw [show 1 + (j + 1) = j + 2 by omega]
          exact h1)
      have := Nat.le_of_dvd (by norm_num : 0 < 1) hdiv
      omega
    unfold dyadicIndicator
    have heq : j + 1 + 1 = j + 2 := by omega
    rw [heq]
    by_cases h0 : (2 : ℕ) ^ i ∣ j + 1 <;>
      by_cases h1 : (2 : ℕ) ^ i ∣ j + 2 <;> simp_all
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, multiples_prefix, multiples_shifted_prefix _ _ hq]

/-- Each floor differs from its real quotient by less than one. -/
theorem real_division_error (q J : ℕ) (hq : 0 < q) :
    -1 ≤ (J / q : ℕ) - (J : ℝ) / q ∧
      (J / q : ℕ) - (J : ℝ) / q ≤ 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrem0 : (0 : ℝ) ≤ ((J % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem : ((J % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt J hq
  have heq : (q : ℝ) * (J / q : ℕ) + (J % q : ℕ) = J := by
    exact_mod_cast Nat.div_add_mod J q
  have heq0 : (J : ℝ) / q = (J / q : ℕ) + (J % q : ℕ) / (q : ℝ) := by
    apply (div_eq_iff hqR.ne').2
    rw [add_mul, div_mul_cancel₀ _ hqR.ne']
    linarith
  have hfrac0 : (0 : ℝ) ≤ (J % q : ℕ) / (q : ℝ) := div_nonneg hrem0 hqR.le
  have hfrac1 : ((J % q : ℕ) : ℝ) / q ≤ 1 := (div_le_iff₀ hqR).2 (by simpa using hrem.le)
  rw [heq0]
  constructor <;> linarith

theorem dyadic_prefix_discrepancy (i J : ℕ) (hi : 1 ≤ i) :
    |(∑ j ∈ Finset.range J, dyadicIndicator i (j + 1)) -
      2 * (J : ℝ) / ((2 : ℕ) ^ i)| ≤ 2 := by
  rw [dyadic_prefix_count i J hi]
  have hq : 0 < (2 : ℕ) ^ i := by positivity
  have hqR : (0 : ℝ) < ((2 : ℕ) ^ i) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ ((2 : ℕ) ^ i) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity : (2 : ℕ) ^ i ≠ 0))
  obtain ⟨hl0, hu0⟩ := real_division_error (2 ^ i) J hq
  obtain ⟨hl1, hu1⟩ := real_division_error (2 ^ i) (J + 1) hq
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hl0 hu0 hl1 hu1
  have hinv : (1 : ℝ) / ((2 : ℕ) ^ i) ≤ 1 := (div_le_iff₀ hqR).2 (by simpa using hq1)
  have hsplit : ((J + 1 : ℕ) : ℝ) / ((2 : ℕ) ^ i) =
      (J : ℝ) / ((2 : ℕ) ^ i) + 1 / ((2 : ℕ) ^ i) := by push_cast; ring
  simp only [Nat.cast_ofNat] at hsplit hinv hqR ⊢
  rw [hsplit] at hl1 hu1
  have htw : 2 * (J : ℝ) / (2 : ℝ) ^ i = 2 * ((J : ℝ) / (2 : ℝ) ^ i) := by ring
  rw [htw]
  rw [abs_le]
  constructor <;> linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hqR.le]

def layerMean (i : ℕ) : ℝ := 2 / ((2 : ℕ) ^ i)

/-- The exact density of the source strict valuation tail. -/
def tailMean (k : ℕ) : ℝ := ((k : ℝ) + 2) * layerMean (k - 2)

theorem layerMean_nonneg (i : ℕ) : 0 ≤ layerMean i := by unfold layerMean; positivity

theorem layerMean_sum (r n : ℕ) :
    (∑ i ∈ Finset.Icc r (r + n), layerMean i) =
      2 * layerMean r - layerMean (r + n) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [show r + (n + 1) = (r + n) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : r ≤ (r + n) + 1), ih]
    unfold layerMean
    rw [pow_succ]
    push_cast
    field_simp
    ring

theorem tailMean_finite_layers (k H : ℕ) (hH : k - 2 ≤ H) :
    (k : ℝ) * layerMean (k - 2) +
      (∑ i ∈ Finset.Icc (k - 2) H, layerMean i) = tailMean k - layerMean H := by
  have h := layerMean_sum (k - 2) (H - (k - 2))
  rw [show k - 2 + (H - (k - 2)) = H by omega] at h
  rw [h]
  unfold tailMean
  ring

theorem adjacentValuation_log_bound (j J : ℕ) (_hj : 0 < j) (hjJ : j + 1 ≤ J + 1) :
    adjacentValuation j ≤ Nat.log 2 (J + 1) := by
  have h0 : padicValNat 2 j ≤ Nat.log 2 (J + 1) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_le_nat_log (p := 2) j).trans
      (Nat.log_mono_right (show j ≤ J + 1 by omega))
  have h1 : padicValNat 2 (j + 1) ≤ Nat.log 2 (J + 1) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_le_nat_log (p := 2) (j + 1)).trans (Nat.log_mono_right hjJ)
  obtain hz | hz := adjacentValuation_one_zero j <;> unfold adjacentValuation <;> omega

theorem tailProfile_finite_layers (k j H : ℕ) (hk : 3 ≤ k) (hj : 0 < j)
    (hu : adjacentValuation j ≤ H) :
    tailProfile k j = (k : ℝ) * dyadicIndicator (k - 2) j +
      ∑ i ∈ Finset.Icc (k - 2) H, dyadicIndicator i j := by
  rw [tailProfile_layers k j hk hj]
  congr 1
  apply Finset.sum_subset
  · intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hu⟩
  · intro i hi hnot
    have hu0 : ¬i ≤ adjacentValuation j := by
      intro hh
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hh⟩)
    rw [dyadicIndicator_eq _ _ hj, ite_eq_right hu0]

/-- A quantitative centered-prefix bound with a deliberately loose constant.
Its logarithmic order, rather than the leading constant, pays the raw
direction-capped corrector increments. -/
theorem tailProfile_prefix_bound (k J : ℕ) (hk : 3 ≤ k) :
    |centeredPrefix (tailProfile k) (tailMean k) J| ≤
      4 * (k : ℝ) + 2 * (Nat.log 2 (J + 1) : ℝ) + 6 := by
  let r := k - 2
  let H := r + Nat.log 2 (J + 1)
  let P (i : ℕ) := ∑ j ∈ Finset.range J, dyadicIndicator i (j + 1)
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hrH : r ≤ H := by dsimp [H]; omega
  have hfinite (j : ℕ) (hj : j ∈ Finset.range J) :
      tailProfile k (j + 1) = (k : ℝ) * dyadicIndicator r (j + 1) +
        ∑ i ∈ Finset.Icc r H, dyadicIndicator i (j + 1) := by
    apply tailProfile_finite_layers k (j + 1) H hk (by omega)
    have hj0 := Finset.mem_range.mp hj
    have hl := adjacentValuation_log_bound (j + 1) J (by omega) (by omega)
    dsimp [H]
    omega
  have hsum : (∑ j ∈ Finset.range J, tailProfile k (j + 1)) =
      (k : ℝ) * P r + ∑ i ∈ Finset.Icc r H, P i := by
    rw [Finset.sum_congr rfl hfinite]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hmean := tailMean_finite_layers k H hrH
  have hid : centeredPrefix (tailProfile k) (tailMean k) J =
      (k : ℝ) * (P r - layerMean r * J) +
        (∑ i ∈ Finset.Icc r H, (P i - layerMean i * J)) - layerMean H * J := by
    unfold centeredPrefix
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp [r] at hmean ⊢
    nlinarith [congrArg (fun y : ℝ => y * (J : ℝ)) hmean]
  have hP (i : ℕ) (hi : 1 ≤ i) : |P i - layerMean i * J| ≤ 2 := by
    have h := dyadic_prefix_discrepancy i J hi
    simpa only [P, layerMean, div_mul_eq_mul_div, mul_comm 2 (J : ℝ)] using h
  have hsumB : |∑ i ∈ Finset.Icc r H, (P i - layerMean i * J)| ≤
      2 * ((H + 1 - r : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.Icc r H, |P i - layerMean i * J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Icc r H, (2 : ℝ) := Finset.sum_le_sum
        (fun i hi => hP i (hr.trans (Finset.mem_Icc.mp hi).1))
      _ = _ := by simp; ring
  have hJ : J ≤ 2 ^ (H + 1) := by
    have hL := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (J + 1)
    have hpow : 2 ^ (Nat.log 2 (J + 1) + 1) ≤ 2 ^ (H + 1) :=
      Nat.pow_le_pow_right (by omega) (by dsimp [H]; omega)
    omega
  have htail : layerMean H * J ≤ 4 := by
    have hpow : (0 : ℝ) < ((2 : ℕ) ^ H) := by positivity
    have hcast : (J : ℝ) ≤ 2 * ((2 : ℕ) ^ H : ℕ) := by
      have hJ' : J ≤ 2 * 2 ^ H := by simpa [pow_succ, Nat.mul_comm] using hJ
      exact_mod_cast hJ'
    push_cast at hcast
    unfold layerMean
    rw [div_mul_eq_mul_div]
    simp only [Nat.cast_ofNat] at hpow ⊢
    apply (div_le_iff₀ hpow).2
    linarith
  have htail0 : 0 ≤ layerMean H * (J : ℝ) := mul_nonneg (layerMean_nonneg H) (Nat.cast_nonneg J)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmain : |(k : ℝ) * (P r - layerMean r * J)| ≤ 2 * k := by
    rw [abs_mul, abs_of_nonneg hk0]
    nlinarith [hP r hr]
  rw [hid]
  have ha := abs_sub_le ((k : ℝ) * (P r - layerMean r * J) +
    ∑ i ∈ Finset.Icc r H, (P i - layerMean i * J)) 0 (layerMean H * J)
  have hb := abs_add_le ((k : ℝ) * (P r - layerMean r * J))
    (∑ i ∈ Finset.Icc r H, (P i - layerMean i * J))
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg htail0] at ha
  have hcard : H + 1 - r = Nat.log 2 (J + 1) + 1 := by dsimp [H]; omega
  rw [hcard] at hsumB
  push_cast at hsumB
  linarith

theorem rawCorrector_at_odd (f : ℕ → ℝ) (a : ℝ) (p : State) (J : ℕ)
    (hs : p.level = 2 * J + 1) : rawCorrector f a p = levelCorrector f a J := by
  have heq : p = ⟨2 * J + 1, p.offset⟩ := by
    cases p
    simp only [State.mk.injEq]
    exact ⟨hs, trivial⟩
  rw [heq]
  exact waitingValue_odd _ _ _

theorem rawCorrector_at_even (f : ℕ → ℝ) (a : ℝ) (p : State) (J : ℕ)
    (hs : p.level = 2 * J + 2) :
    rawCorrector f a p = (levelCorrector f a J + levelCorrector f a (J + 1)) / 2 := by
  have heq : p = ⟨2 * J + 2, p.offset⟩ := by
    cases p
    simp only [State.mk.injEq]
    exact ⟨hs, trivial⟩
  rw [heq]
  exact waitingValue_even _ _ _

/-- Only the prefix increments enter the raw noise. The potential's own
size, which is quadratic in the horizon, is irrelevant to this bound. -/
theorem rawCorrector_step_bound (f : ℕ → ℝ) (a : ℝ) (m : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ j ≤ m, |centeredPrefix f a j| ≤ B)
    (p : State) (hp : p.level ≤ 2 * m + 2) (b : Bool) :
    |rawCorrector f a (excursionStep p b) - rawCorrector f a p| ≤ 2 * B := by
  by_cases hz : p.level = 0
  · simp only [excursionStep, hz, ite_true, sub_self, abs_zero]
    positivity
  · by_cases hd : p.offset % 2 = 0
    · rw [rawCorrector_holding f a p hd b, sub_self, abs_zero]
      positivity
    · have hs0 : 0 < p.level := by omega
      have hf := Holding.advance_level_odd_false hd
      have ht := Holding.advance_level_odd_true hs0 hd
      simp only [excursionStep, hz, ite_false]
      by_cases ho : p.level % 2 = 1
      · obtain ⟨J, hs⟩ : ∃ J : ℕ, p.level = 2 * J + 1 :=
          ⟨(p.level - 1) / 2, by omega⟩
        have hJ : J ≤ m := by omega
        rw [rawCorrector_at_odd f a p J hs]
        cases J with
        | zero =>
          have hzero : rawCorrector f a (advance p true) = 0 := by
            unfold rawCorrector waitingValue
            have hl : (advance p true).level = 0 := by omega
            simp [hl]
          have hfalse : rawCorrector f a (advance p false) = 0 := by
            rw [rawCorrector_at_even f a (advance p false) 0 (by omega),
              levelCorrector_zero, levelCorrector_one]
            norm_num
          cases b <;> simp [hzero, hfalse, levelCorrector_zero, hB]
        | succ j =>
          have hup : rawCorrector f a (advance p false) =
              (levelCorrector f a (j + 1) + levelCorrector f a (j + 2)) / 2 :=
            rawCorrector_at_even f a (advance p false) (j + 1) (by omega)
          have hdown : rawCorrector f a (advance p true) =
              (levelCorrector f a j + levelCorrector f a (j + 1)) / 2 :=
            rawCorrector_at_even f a (advance p true) j (by omega)
          have dUp : rawCorrector f a (advance p false) - levelCorrector f a (j + 1) =
              2 * centeredPrefix f a (j + 1) := by
            rw [hup]
            simp only [levelCorrector]
            ring
          have dDown : rawCorrector f a (advance p true) - levelCorrector f a (j + 1) =
              -2 * centeredPrefix f a j := by
            rw [hdown]
            simp only [levelCorrector]
            ring
          cases b
          · rw [dUp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith [hP (j + 1) hJ]
          · rw [dDown, abs_mul]
            norm_num
            nlinarith [hP j (by omega)]
      · let J := p.level / 2 - 1
        have hs : p.level = 2 * J + 2 := by
          have hm := Nat.mod_lt p.level (by norm_num : 0 < 2)
          dsimp [J]
          omega
        have hJ : J ≤ m := by omega
        rw [rawCorrector_at_even f a p J hs]
        have hup : rawCorrector f a (advance p false) = levelCorrector f a (J + 1) :=
          rawCorrector_at_odd f a (advance p false) (J + 1) (by omega)
        have hdown : rawCorrector f a (advance p true) = levelCorrector f a J :=
          rawCorrector_at_odd f a (advance p true) J (by omega)
        cases b <;> simp only [hup, hdown, levelCorrector]
        all_goals
          have h := hP J hJ
          rw [abs_le] at h ⊢
          constructor <;> linarith

def incrementBudget (k m : ℕ) : ℝ :=
  8 * k + 4 * (Nat.log 2 (m + 1) : ℝ) + 12

/-- Actual high-profile raw direction increment bound of order log m,
uniform in offset. Horizontal increments have already been proved zero. -/
theorem tailProfile_raw_increment_bound (k m : ℕ) (hk : 3 ≤ k) (p : State)
    (hp : p.level ≤ 2 * m + 2) (b : Bool) :
    |rawCorrector (tailProfile k) (tailMean k) (excursionStep p b) -
      rawCorrector (tailProfile k) (tailMean k) p| ≤ incrementBudget k m := by
  have hP : ∀ j ≤ m, |centeredPrefix (tailProfile k) (tailMean k) j| ≤
      4 * (k : ℝ) + 2 * (Nat.log 2 (m + 1) : ℝ) + 6 := by
    intro j hj
    have h := tailProfile_prefix_bound k j hk
    have hlog : (Nat.log 2 (j + 1) : ℝ) ≤ Nat.log 2 (m + 1) := by
      exact_mod_cast Nat.log_mono_right (Nat.add_le_add_right hj 1)
    linarith
  have h := rawCorrector_step_bound (tailProfile k) (tailMean k) m (by positivity)
    hP p hp b
  unfold incrementBudget
  linarith

theorem tailMean_shift_tendsto_zero :
    Tendsto (fun k : ℕ => tailMean (k + 3)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 0
    (by norm_num : (1 : ℝ) < 2)).const_mul 5
  have h := h1.add h0
  simp only [pow_one, pow_zero, zero_add, mul_zero] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun k => by
    have hsub : k + 3 - 2 = k + 1 := by omega
    unfold tailMean layerMean
    dsimp only
    rw [hsub, pow_succ]
    push_cast
    field_simp
    ring)

end
end Collatz.N04ValuationTailProfile
