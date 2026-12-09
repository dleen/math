import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
Arithmetic valuation and holding-potential estimates for the shortcut pair process.
All statements concern integer arithmetic; no probabilistic or recurrence premise is used.
-/

noncomputable section

namespace Collatz.ShortcutPair.Valuation

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The two-adic valuation, with the library's value zero at zero. -/
def v (D : ℤ) : ℕ := padicValInt 2 D

/-- A bounded potential which treats zero as having valuation at least `e`. -/
def holdingBound (e : ℕ) (D : ℤ) : ℕ :=
  if D = 0 ∨ e ≤ v D then e + 2 else v D + 1

lemma holdingBound_pos {e : ℕ} (he : 0 < e) (D : ℤ) : 1 ≤ holdingBound e D := by
  unfold holdingBound
  split <;> omega

lemma holdingBound_le (e : ℕ) (D : ℤ) : holdingBound e D ≤ e + 2 := by
  unfold holdingBound
  split <;> omega

lemma holdingBound_of_low {e : ℕ} {D : ℤ} (hD : D ≠ 0) (hv : v D < e) :
    holdingBound e D = v D + 1 := by
  simp [holdingBound, hD, Nat.not_le.mpr hv]

lemma holdingBound_of_high {e : ℕ} {D : ℤ} (h : D = 0 ∨ e ≤ v D) :
    holdingBound e D = e + 2 := by
  simp [holdingBound, h]

lemma v_eq_zero_of_odd {D : ℤ} (hD : Odd D) : v D = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro hd
  have he : Even D := even_iff_two_dvd.mpr hd
  exact (Int.not_even_iff_odd.mpr hD) he

lemma holdingBound_of_odd {e : ℕ} (he : 0 < e) {D : ℤ} (hD : Odd D) :
    holdingBound e D = 1 := by
  have hne : D ≠ 0 := by intro h; simp [h] at hD
  rw [holdingBound_of_low hne (by rw [v_eq_zero_of_odd hD]; omega), v_eq_zero_of_odd hD]

lemma pow_dvd_iff (k : ℕ) (D : ℤ) : (2 : ℤ) ^ k ∣ D ↔ D = 0 ∨ k ≤ v D :=
  padicValInt_dvd_iff k D

lemma pow_v_dvd (D : ℤ) : (2 : ℤ) ^ v D ∣ D := padicValInt_dvd D

lemma pow_succ_v_not_dvd {D : ℤ} (hD : D ≠ 0) : ¬(2 : ℤ) ^ (v D + 1) ∣ D := by
  rw [pow_dvd_iff]
  omega

lemma v_eq_of_dvd_not_dvd {D : ℤ} {k : ℕ}
    (hd : (2 : ℤ) ^ k ∣ D) (hn : ¬(2 : ℤ) ^ (k + 1) ∣ D) : v D = k := by
  rw [pow_dvd_iff] at hd hn
  omega

lemma v_add_eq_of_dvd {x y : ℤ} (hx : x ≠ 0)
    (hy : (2 : ℤ) ^ (v x + 1) ∣ y) : v (x + y) = v x := by
  have hy' : (2 : ℤ) ^ v x ∣ y :=
    dvd_trans (pow_dvd_pow _ (by omega : v x ≤ v x + 1)) hy
  apply v_eq_of_dvd_not_dvd (dvd_add (pow_v_dvd x) hy')
  intro h
  have : (2 : ℤ) ^ (v x + 1) ∣ x := by
    simpa using dvd_sub h hy
  exact pow_succ_v_not_dvd hx this

lemma add_ne_zero_of_dvd {x y : ℤ} (hx : x ≠ 0)
    (hy : (2 : ℤ) ^ (v x + 1) ∣ y) : x + y ≠ 0 := by
  intro h
  apply pow_succ_v_not_dvd hx
  have hd : (2 : ℤ) ^ (v x + 1) ∣ x + y := by simp [h]
  simpa using dvd_sub hd hy

lemma v_three_mul (D : ℤ) : v (3 * D) = v D := by
  by_cases hD : D = 0
  · simp [hD]
  have ht : padicValInt 2 (3 : ℤ) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by norm_num)
  simp [v, padicValInt.mul (by norm_num : (3 : ℤ) ≠ 0) hD, ht]

lemma half_ne_zero {D : ℤ} (hD : D ≠ 0) (he : Even D) : D / 2 ≠ 0 := by
  have hd : (2 : ℤ) ∣ D := even_iff_two_dvd.mp he
  have hc := Int.ediv_mul_cancel hd
  intro hz
  rw [hz] at hc
  simp at hc
  exact hD hc.symm

lemma v_half {D : ℤ} (hD : D ≠ 0) (he : Even D) : v (D / 2) + 1 = v D := by
  have hd : (2 : ℤ) ∣ D := even_iff_two_dvd.mp he
  have hm := padicValInt_mul_eq_succ (p := 2) (D / 2) (half_ne_zero hD he)
  simpa [v, Int.ediv_mul_cancel hd] using hm.symm

lemma one_le_v_of_even {D : ℤ} (hD : D ≠ 0) (he : Even D) : 1 ≤ v D := by
  have hd : (2 : ℤ) ^ 1 ∣ D := by simpa using even_iff_two_dvd.mp he
  rw [pow_dvd_iff] at hd
  omega

/-- One even holding step is paid by the average decrease in `holdingBound`. -/
theorem holding_inequality {e : ℕ} (he : 0 < e) {A D : ℤ}
    (hA : A ≠ 0) (hvA : v A = e) (hD : Even D) :
    holdingBound e (D / 2) + holdingBound e ((3 * D + A) / 2) + 2 ≤
      2 * holdingBound e D := by
  have heA : Even A := by
    apply even_iff_two_dvd.mpr
    have : (2 : ℤ) ^ 1 ∣ A := (pow_dvd_iff 1 A).mpr (Or.inr (by omega))
    simpa using this
  have heB : Even (3 * D + A) := (hD.mul_left 3).add heA
  by_cases hhigh : D = 0 ∨ e ≤ v D
  · rw [holdingBound_of_high hhigh]
    by_cases heq : D ≠ 0 ∧ v D = e
    · have hh := v_half heq.1 hD
      have hlo : v (D / 2) < e := by omega
      rw [holdingBound_of_low (half_ne_zero heq.1 hD) hlo]
      have hb := holdingBound_le e ((3 * D + A) / 2)
      omega
    · have hdvd : (2 : ℤ) ^ (v A + 1) ∣ 3 * D := by
        apply (pow_dvd_iff _ _).mpr
        rcases hhigh with hz | hv
        · left; simp [hz]
        · right
          rw [v_three_mul]
          by_cases hz : D = 0
          · simp [hz, v] at hv
            omega
          · omega
      have hB : 3 * D + A ≠ 0 := by
        simpa [add_comm] using add_ne_zero_of_dvd hA hdvd
      have hvB : v (3 * D + A) = e := by
        simpa [add_comm, hvA] using v_add_eq_of_dvd hA hdvd
      have hh := v_half hB heB
      have hlo : v ((3 * D + A) / 2) < e := by omega
      rw [holdingBound_of_low (half_ne_zero hB heB) hlo]
      have hb := holdingBound_le e (D / 2)
      omega
  · have hnD : D ≠ 0 := by tauto
    have hvD : v D < e := by omega
    have hdvd : (2 : ℤ) ^ (v (3 * D) + 1) ∣ A := by
      apply (pow_dvd_iff _ _).mpr
      right
      rw [v_three_mul, hvA]
      omega
    have hn3 : 3 * D ≠ 0 := mul_ne_zero (by norm_num) hnD
    have hB := add_ne_zero_of_dvd hn3 hdvd
    have hvB : v (3 * D + A) = v D := by
      simpa [v_three_mul] using v_add_eq_of_dvd hn3 hdvd
    have hh0 := v_half hnD hD
    have hh1 := v_half hB heB
    rw [holdingBound_of_low hnD hvD,
      holdingBound_of_low (half_ne_zero hnD hD) (by omega),
      holdingBound_of_low (half_ne_zero hB heB) (by omega)]
    omega

/-- The valuation of the nonzero level coefficient `3^j - 1`. -/
def levelExponent (j : ℕ) : ℕ := padicValNat 2 (3 ^ j - 1)

lemma three_pow_gt_one {j : ℕ} (hj : 0 < j) : 1 < (3 : ℕ) ^ j := by
  exact one_lt_pow₀ (by norm_num) (by omega)

lemma levelExponent_pos {j : ℕ} (hj : 0 < j) : 1 ≤ levelExponent j := by
  unfold levelExponent
  rw [Nat.padicValNat_def]
  apply one_le_multiplicity_of_dvd (by have := three_pow_gt_one hj; omega)
  apply Nat.dvd_of_mod_eq_zero
  have hm : (3 : ℕ) ^ j % 2 = 1 := by norm_num [Nat.pow_mod]
  omega

lemma levelExponent_of_odd {j : ℕ} (hj : Odd j) : levelExponent j = 1 := by
  rcases hj with ⟨k, hk⟩
  have hpos : 0 < j := by omega
  have hmod : (3 : ℕ) ^ j % 4 = 3 := by
    have hh : j = 2 * k + 1 := by omega
    rw [hh, pow_add, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  have hn : 3 ^ j - 1 ≠ 0 := by have := three_pow_gt_one hpos; omega
  have hlo := levelExponent_pos hpos
  have hnot : ¬(2 : ℕ) ^ 2 ∣ 3 ^ j - 1 := by
    norm_num only [show (2 : ℕ) ^ 2 = 4 by norm_num]
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [Nat.pow_dvd_iff_le_multiplicity (by norm_num) hn] at hnot
  unfold levelExponent at hlo ⊢
  rw [Nat.padicValNat_def] at hlo ⊢
  omega

lemma levelExponent_le {j : ℕ} (hj : 0 < j) :
    levelExponent j ≤ 2 + padicValNat 2 j := by
  rcases Nat.even_or_odd j with hev | hod
  · have ht := Nat.multiplicity_pow_two_sub_one (x := 3) (n := j)
      (by norm_num) (by norm_num) (by omega) hev
    have hv4 : multiplicity 2 4 = 2 := by
      change multiplicity 2 (2 ^ 2) = 2
      exact Nat.multiplicity_prime_pow (p := 2) 2
    have hv2 : multiplicity 2 2 = 1 := Nat.multiplicity_self (by norm_num)
    norm_num only [show (3 : ℕ) + 1 = 4 by norm_num,
      show (3 : ℕ) - 1 = 2 by norm_num, hv4, hv2] at ht
    unfold levelExponent
    rw [Nat.padicValNat_def, Nat.padicValNat_def]
    omega
  · rw [levelExponent_of_odd hod]
    omega

lemma levelExponent_le_linear {j : ℕ} (hj : 0 < j) : levelExponent j ≤ j + 2 := by
  have h := levelExponent_le hj
  have hlog := multiplicity_le_nat_log (p := 2) j
  have hself := Nat.log_le_self 2 j
  rw [Nat.padicValNat_def] at h
  omega

lemma sum_v_factorial (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, padicValNat 2 j = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp [Nat.padicValNat_def]
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]
      simp only [Nat.padicValNat_def]
      rw [Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero n)]
      omega

/-- A linear aggregate bound, including the empty interval at `H = 1`. -/
theorem sum_levelExponent (H : ℕ) (hH : 1 ≤ H) :
    ∑ j ∈ Finset.Icc 1 (H - 1), (levelExponent j + 2) ≤ 5 * H := by
  have hb : (∑ j ∈ Finset.Icc 1 (H - 1), (levelExponent j + 2)) ≤
      ∑ j ∈ Finset.Icc 1 (H - 1), (padicValNat 2 j + 4) := by
    apply Finset.sum_le_sum
    intro j hj
    have hp := (Finset.mem_Icc.mp hj).1
    have := levelExponent_le (by omega : 0 < j)
    omega
  apply hb.trans
  rw [Finset.sum_add_distrib, sum_v_factorial, Nat.padicValNat_def]
  have hf := multiplicity_factorial_le (p := 2) (H - 1)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_id]
  omega

lemma levelCoefficient_ne_zero {j : ℕ} (hj : 0 < j) : (1 : ℤ) - 3 ^ j ≠ 0 := by
  have hn := three_pow_gt_one hj
  have hz : (1 : ℤ) < 3 ^ j := by exact_mod_cast hn
  omega

lemma v_levelCoefficient {j : ℕ} (hj : 0 < j) :
    v ((1 : ℤ) - 3 ^ j) = levelExponent j := by
  have hle : (1 : ℕ) ≤ 3 ^ j := by have := three_pow_gt_one hj; omega
  have heq : (1 : ℤ) - 3 ^ j = -((3 ^ j - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  unfold v levelExponent
  rw [padicValInt, heq, Int.natAbs_neg, Int.natAbs_natCast, Nat.padicValNat_def]

end Collatz.ShortcutPair.Valuation
