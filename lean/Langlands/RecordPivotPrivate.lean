import Langlands.CatalogueCrossingSupport
import Langlands.RecordPivotCore
import Langlands.RecordPivotPath
import Mathlib.Data.Nat.Factorization.Basic

/-! # Private primes on the clock-one prefix

A common divisor at distance `d` divides the actual carry `3^d - 2^d`.
Consequently a prime of valuation one outside the collision modulus gives a
coordinate of value `-1` at its cut and zero at every strictly later cut.
The cut index is the earliest denominator owner, two positions before the
departure. This is the arithmetic step used in Theorem A of
`results/cubic-fields-at-collatz-records.md`.
-/

namespace Langlands.RecordPivotPrivate

open scoped BigOperators
open Langlands.RecordPivotCore Langlands.RecordPivotPath

/-- The fixed factors 2 and 3 and all possible nonzero carries on a prefix of
length `h`. The exponent ranges from 1 to `h`. -/
def collisionModulus (h : ℕ) : ℕ :=
  6 * ∏ d ∈ Finset.range h, ((3 : ℕ) ^ (d + 1) - 2 ^ (d + 1))

theorem collisionModulus_pos (h : ℕ) : 0 < collisionModulus h := by
  unfold collisionModulus
  apply Nat.mul_pos (by decide : 0 < (6 : ℕ))
  apply Finset.prod_pos
  intro d _
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide : (2 : ℕ) < 3) (Nat.succ_ne_zero d))

theorem collisionModulus_le (h : ℕ) : collisionModulus h ≤ 6 * 3 ^ (h * h) := by
  have hprod : (∏ d ∈ Finset.range h, ((3 : ℕ) ^ (d + 1) - 2 ^ (d + 1))) ≤
      ∏ _ ∈ Finset.range h, (3 : ℕ) ^ h := by
    apply Finset.prod_le_prod'
    intro d hd
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hd))
  unfold collisionModulus
  calc
    _ ≤ 6 * ∏ _ ∈ Finset.range h, (3 : ℕ) ^ h := Nat.mul_le_mul_left 6 hprod
    _ = _ := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]

/-- Explicit quadratic budget for the modulus used by the prime sieve. -/
theorem log_collisionModulus_le (h : ℕ) :
    Real.log (collisionModulus h : ℝ) ≤ Real.log 6 + (h : ℝ) ^ 2 * Real.log 3 := by
  have hpos : (0 : ℝ) < collisionModulus h := by exact_mod_cast collisionModulus_pos h
  have hle : (collisionModulus h : ℝ) ≤ 6 * 3 ^ (h * h) := by
    exact_mod_cast collisionModulus_le h
  calc
    _ ≤ Real.log (6 * 3 ^ (h * h)) := Real.log_le_log hpos hle
    _ = _ := by
      rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0)
        (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), Real.log_pow, Nat.cast_mul, pow_two]

theorem gap_dvd_collisionModulus {h d : ℕ} (hd : 0 < d) (hdh : d ≤ h) :
    (3 : ℕ) ^ d - 2 ^ d ∣ collisionModulus h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun j => (3 : ℕ) ^ (j + 1) - 2 ^ (j + 1))
      (Finset.mem_range.mpr (by omega : k < h))) 6

theorem three_lt_of_prime_not_dvd_collisionModulus {h q : ℕ} (hq : q.Prime)
    (hM : ¬ q ∣ collisionModulus h) : 3 < q := by
  by_contra hn
  have htwo := hq.two_le
  have hsmall : q = 2 ∨ q = 3 := by omega
  rcases hsmall with rfl | rfl
  · exact hM (dvd_mul_of_dvd_left (by decide : 2 ∣ (6 : ℕ)) _)
  · exact hM (dvd_mul_of_dvd_left (by decide : 3 ∣ (6 : ℕ)) _)

/-- The clock-one equation, multiplied through across a gap. -/
theorem clockOne_gap {x : ℕ → ℕ} {h i d : ℕ}
    (hstep : ∀ j < h, 2 * x (j + 1) = 3 * x j + 1) (hd : i + d ≤ h) :
    2 ^ d * (x (i + d) + 1) = 3 ^ d * (x i + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : 2 * (x (i + d.succ) + 1) = 3 * (x (i + d) + 1) := by
      have he := hstep (i + d) (by omega)
      change 2 * x (i + d.succ) = 3 * x (i + d) + 1 at he
      omega
    calc
      _ = 2 ^ d * (2 * (x (i + d.succ) + 1)) := by rw [pow_succ, mul_assoc]
      _ = 3 * (2 ^ d * (x (i + d) + 1)) := by rw [hs]; ac_rfl
      _ = _ := by rw [ih (by omega), pow_succ]; ac_rfl

/-- A common divisor of two literal states divides the carry between them. -/
theorem dvd_gap_of_hits {x : ℕ → ℕ} {h i d q : ℕ}
    (hstep : ∀ j < h, 2 * x (j + 1) = 3 * x j + 1) (hd : i + d ≤ h)
    (hi : q ∣ x i) (hj : q ∣ x (i + d)) : q ∣ 3 ^ d - 2 ^ d := by
  have he := clockOne_gap hstep hd
  simp only [Nat.mul_add, Nat.mul_one] at he
  have hc : 3 ^ d - 2 ^ d = 2 ^ d * x (i + d) - 3 ^ d * x i := by omega
  rw [hc]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hi _)

theorem affine_dvd_gap_of_hits {h u i d q : ℕ} (hu : 0 < u) (hd : i + d ≤ h)
    (hi : q ∣ state h u i) (hj : q ∣ state h u (i + d)) : q ∣ 3 ^ d - 2 ^ d :=
  dvd_gap_of_hits (fun _ hj' => state_edge hu hj') hd hi hj

/-- Divisibility by a number outside the collision modulus determines the
owner within the given clock-one prefix. -/
theorem eq_of_hits_of_not_dvd_collisionModulus {x : ℕ → ℕ} {h i j q : ℕ}
    (hstep : ∀ k < h, 2 * x (k + 1) = 3 * x k + 1)
    (hi : i ≤ h) (hj : j ≤ h) (hM : ¬ q ∣ collisionModulus h)
    (hqi : q ∣ x i) (hqj : q ∣ x j) : i = j := by
  have hnot {a b : ℕ} (hab : a < b) (hb : b ≤ h) (haq : q ∣ x a) (hbq : q ∣ x b) :
      False := by
    have he : a + (b - a) = b := Nat.add_sub_of_le hab.le
    have hg : q ∣ 3 ^ (b - a) - 2 ^ (b - a) :=
      dvd_gap_of_hits hstep (by simpa only [he] using hb) haq (by simpa only [he] using hbq)
    exact hM (dvd_trans hg (gap_dvd_collisionModulus (by omega) (by omega)))
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (hnot hlt hj hqi hqj).elim
  · exact heq
  · exact (hnot hgt hi hqj hqi).elim

/-- An actual prime outside the collision modulus with valuation exactly one. -/
def HasPrivatePrime (h x : ℕ) : Prop :=
  ∃ q, q.Prime ∧ ¬ q ∣ collisionModulus h ∧ x.factorization q = 1

theorem hasPrivatePrime_iff_dvd_not_sq {h x : ℕ} (hx : x ≠ 0) :
    HasPrivatePrime h x ↔
      ∃ q, q.Prime ∧ ¬ q ∣ collisionModulus h ∧ q ∣ x ∧ ¬ q ^ 2 ∣ x := by
  constructor
  · rintro ⟨q, hq, hM, hv⟩
    refine ⟨q, hq, hM, (hq.dvd_iff_one_le_factorization hx).mpr (by omega), ?_⟩
    intro hs
    have hb := (hq.pow_dvd_iff_le_factorization hx).mp hs
    omega
  · rintro ⟨q, hq, hM, hd, hs⟩
    have hl := (hq.dvd_iff_one_le_factorization hx).mp hd
    have hu : ¬ 2 ≤ x.factorization q := fun hle =>
      hs ((hq.pow_dvd_iff_le_factorization hx).mpr hle)
    exact ⟨q, hq, hM, by omega⟩

/-- The arithmetic coordinate at a site, projected away from 2 and 3. -/
def ownerValuation (x : ℕ → ℕ) (q n : ℕ) : ZMod 3 :=
  if 3 < q then ((x n).factorization q : ZMod 3) else 0

/-- The physical four-state ratio, in the orientation of the cut. -/
def ratio (x : ℕ → ℕ) (n : ℕ) : ℚ :=
  ((x (n + 3) : ℚ) * x (n + 4)) / ((x n : ℚ) * x (n + 1))

/-- The calibrated radicand for clock-one states. -/
def radicand (x : ℕ → ℕ) (n : ℕ) : ℚ := (8 / 27) * ratio x n

theorem ratio_ne_zero {x : ℕ → ℕ} {n : ℕ} (hx : ∀ j ≤ n + 4, x j ≠ 0) :
    ratio x n ≠ 0 := by
  have hn (j : ℕ) (hj : j ≤ n + 4) : (x j : ℚ) ≠ 0 := by exact_mod_cast hx j hj
  unfold ratio
  exact div_ne_zero (mul_ne_zero (hn (n + 3) (by omega)) (hn (n + 4) le_rfl))
    (mul_ne_zero (hn n (by omega)) (hn (n + 1) (by omega)))

theorem radicand_ne_zero {x : ℕ → ℕ} {n : ℕ} (hx : ∀ j ≤ n + 4, x j ≠ 0) :
    radicand x n ≠ 0 :=
  mul_ne_zero (by norm_num : (8 / 27 : ℚ) ≠ 0) (ratio_ne_zero hx)

theorem padicValRat_ratio_eq_arithmeticCut {x : ℕ → ℕ} {n q : ℕ}
    (hx : ∀ j ≤ n + 4, x j ≠ 0) (hq : q.Prime) (ht : 3 < q) :
    (padicValRat q (ratio x n) : ZMod 3) = arithmeticCut (ownerValuation x) n q := by
  let : Fact q.Prime := ⟨hq⟩
  have hn (j : ℕ) (hj : j ≤ n + 4) : (x j : ℚ) ≠ 0 := by exact_mod_cast hx j hj
  have h₀ := hn n (by omega)
  have h₁ := hn (n + 1) (by omega)
  have h₃ := hn (n + 3) (by omega)
  have h₄ := hn (n + 4) le_rfl
  unfold ratio
  rw [padicValRat.div (mul_ne_zero h₃ h₄) (mul_ne_zero h₀ h₁),
    padicValRat.mul h₃ h₄, padicValRat.mul h₀ h₁]
  simp only [padicValRat.of_nat, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    ← Nat.factorization_def _ hq, arithmeticCut, ownerValuation, if_pos ht]
  ring

theorem padicValRat_radicand_eq_arithmeticCut {x : ℕ → ℕ} {n q : ℕ}
    (hx : ∀ j ≤ n + 4, x j ≠ 0) (hq : q.Prime) (ht : 3 < q) :
    (padicValRat q (radicand x n) : ZMod 3) = arithmeticCut (ownerValuation x) n q := by
  let : Fact q.Prime := ⟨hq⟩
  have h₂ : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h₃ : ¬ q ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) ht
  have hc : padicValRat q (8 / 27 : ℚ) = 0 := by
    have he : (8 / 27 : ℚ) = ((2 : ℕ) : ℚ) ^ 3 / ((3 : ℕ) : ℚ) ^ 3 := by norm_num
    rw [he, padicValRat.div (by norm_num : ((2 : ℕ) : ℚ) ^ 3 ≠ 0)
      (by norm_num : ((3 : ℕ) : ℚ) ^ 3 ≠ 0)]
    simp only [padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h₂,
      padicValNat.eq_zero_of_not_dvd h₃, Nat.cast_zero, mul_zero, sub_zero]
  rw [radicand, padicValRat.mul (by norm_num : (8 / 27 : ℚ) ≠ 0) (ratio_ne_zero hx), hc, zero_add]
  exact padicValRat_ratio_eq_arithmeticCut hx hq ht

/-- The projected four-state coordinates are precisely those of the calibrated
rational radicand at primes above three. -/
theorem arithmeticCut_eq_projected_padicValRat_radicand {x : ℕ → ℕ} {n : ℕ}
    (hx : ∀ j ≤ n + 4, x j ≠ 0) :
    arithmeticCut (ownerValuation x) n =
      fun q => if q.Prime ∧ 3 < q then (padicValRat q (radicand x n) : ZMod 3) else 0 := by
  funext q
  by_cases hq : q.Prime
  · by_cases ht : 3 < q
    · simpa only [if_pos (show q.Prime ∧ 3 < q from ⟨hq, ht⟩)] using
        (padicValRat_radicand_eq_arithmeticCut hx hq ht).symm
    · simp [arithmeticCut, ownerValuation, ht]
  · simp [arithmeticCut, ownerValuation, hq, Nat.factorization_eq_zero_of_not_prime _ hq]

/-- The calibrated physical ratio is the exact specialization on the
clock-one receiver row. The departure is two states after the earliest owner. -/
theorem radicand_eq_twoTwo_ratio {x : ℕ → ℕ} {h n : ℕ}
    (hstep : ∀ j < h, 2 * x (j + 1) = 3 * x j + 1) (hn : n + 4 ≤ h)
    (hx : ∀ j ≤ n + 4, x j ≠ 0) :
    radicand x n = CrossingThreeReceivers.Row.twoTwo.ratio (x (n + 2) : ℚ) := by
  have he (j : ℕ) (hj : j < h) : (2 : ℚ) * x (j + 1) = 3 * x j + 1 := by
    exact_mod_cast hstep j hj
  have e₀ := he n (by omega)
  have e₁ : (2 : ℚ) * x (n + 2) = 3 * x (n + 1) + 1 := by
    simpa only [Nat.add_assoc] using he (n + 1) (by omega)
  have e₂ : (2 : ℚ) * x (n + 3) = 3 * x (n + 2) + 1 := by
    simpa only [Nat.add_assoc] using he (n + 2) (by omega)
  have e₃ : (2 : ℚ) * x (n + 4) = 3 * x (n + 3) + 1 := by
    simpa only [Nat.add_assoc] using he (n + 3) (by omega)
  have hd₀ : (2 : ℚ) * 2 * x (n + 2) - 2 - 3 = 9 * x n := by linarith only [e₀, e₁]
  have hd₁ : (2 : ℚ) * x (n + 2) - 1 = 3 * x (n + 1) := by linarith only [e₁]
  have hn₂ : (9 : ℚ) * x (n + 2) + 5 = 4 * x (n + 4) := by linarith only [e₂, e₃]
  have hz₀ : (x n : ℚ) ≠ 0 := by exact_mod_cast hx n (by omega)
  have hz₁ : (x (n + 1) : ℚ) ≠ 0 := by exact_mod_cast hx (n + 1) (by omega)
  change (8 / 27 : ℚ) * (((x (n + 3) : ℚ) * x (n + 4)) / ((x n : ℚ) * x (n + 1))) =
    (2 : ℚ) / 2 * ((3 * x (n + 2) + 1) * (9 * x (n + 2) + 5)) /
      ((2 * x (n + 2) - 1) * (2 * 2 * x (n + 2) - 2 - 3))
  rw [← e₂, hn₂, hd₁, hd₀]
  field_simp [hz₀, hz₁]
  ring

/-- The affine radicand is the paper's receiver value on the seed's actual
Syracuse departure. -/
theorem affine_radicand_eq_twoTwo_ratio {h u n : ℕ} (hu : 0 < u) (hn : n + 4 ≤ h) :
    radicand (state h u) n = CrossingThreeReceivers.Row.twoTwo.ratio
      (Collision.oddState (seed h u) (n + 2) : ℚ) := by
  rw [oddState_eq_state hu (by omega : n + 2 ≤ h)]
  exact radicand_eq_twoTwo_ratio (fun _ hj => state_edge hu hj) hn
    (fun j hj => (state_odd hu (hj.trans hn)).pos.ne')

private theorem dvd_of_factorization_one {x q : ℕ} (hv : x.factorization q = 1) : q ∣ x := by
  by_contra hn
  have hz := Nat.factorization_eq_zero_of_not_dvd hn
  omega

private theorem ownerValuation_eq_zero_of_other {x : ℕ → ℕ} {h n j q : ℕ}
    (hstep : ∀ k < h, 2 * x (k + 1) = 3 * x k + 1)
    (hn : n ≤ h) (hj : j ≤ h) (hnj : n ≠ j)
    (hM : ¬ q ∣ collisionModulus h) (hq : q ∣ x n) : ownerValuation x q j = 0 := by
  have hnd : ¬ q ∣ x j := fun hqj =>
    hnj (eq_of_hits_of_not_dvd_collisionModulus hstep hn hj hM hq hqj)
  simp [ownerValuation, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- A valuation-one prime at the earliest owner reads `-1` on this cut. -/
theorem arithmeticCut_at_privatePrime {x : ℕ → ℕ} {h n q : ℕ}
    (hstep : ∀ k < h, 2 * x (k + 1) = 3 * x k + 1) (hn : n + 4 ≤ h)
    (hq : q.Prime) (hM : ¬ q ∣ collisionModulus h) (hv : (x n).factorization q = 1) :
    arithmeticCut (ownerValuation x) n q = -1 := by
  have hqgt := three_lt_of_prime_not_dvd_collisionModulus hq hM
  have hone : ownerValuation x q n = 1 := by simp [ownerValuation, hqgt, hv]
  have hz (j : ℕ) (hnj : n ≠ j) (hj : j ≤ h) : ownerValuation x q j = 0 :=
    ownerValuation_eq_zero_of_other hstep (by omega) hj hnj hM (dvd_of_factorization_one hv)
  simp only [arithmeticCut, hz (n + 3) (by omega) (by omega),
    hz (n + 4) (by omega) (by omega), hone, hz (n + 1) (by omega) (by omega),
    add_zero, zero_sub, sub_zero]

/-- Overlapping windows are allowed: all owners of a later cut are strictly
later than the chosen earliest owner. -/
theorem arithmeticCut_laterPivot_of_privatePrime {x : ℕ → ℕ} {h : ℕ}
    (hstep : ∀ k < h, 2 * x (k + 1) = 3 * x k + 1) {s : Finset ℕ}
    (hvalid : ∀ n ∈ s, n + 4 ≤ h) {n : ℕ} (hn : n ∈ s)
    (hp : HasPrivatePrime h (x n)) :
    LaterPivot (fun q m => arithmeticCut (ownerValuation x) m q) s n := by
  obtain ⟨q, hq, hM, hv⟩ := hp
  have hn' := hvalid n hn
  refine ⟨q, ?_, ?_⟩
  · simp [arithmeticCut_at_privatePrime hstep hn' hq hM hv]
  · intro m hm hnm
    have hm' := hvalid m hm
    have hz (j : ℕ) (hnj : n ≠ j) (hj : j ≤ h) : ownerValuation x q j = 0 :=
      ownerValuation_eq_zero_of_other hstep (by omega) hj hnj hM (dvd_of_factorization_one hv)
    simp only [arithmeticCut, hz (m + 3) (by omega) (by omega),
      hz (m + 4) (by omega) (by omega), hz m (by omega) (by omega),
      hz (m + 1) (by omega) (by omega), add_zero, sub_zero]

/-- The private-prime criterion for the projected cuts on the affine prefix. -/
theorem affine_arithmeticCut_linearIndependent {h u : ℕ} (hu : 0 < u) (s : Finset ℕ)
    (hvalid : ∀ n ∈ s, n + 4 ≤ h)
    (hprivate : ∀ n ∈ s, HasPrivatePrime h (state h u n)) :
    LinearIndependent (ZMod 3) (fun n : s => arithmeticCut (ownerValuation (state h u)) n.val) := by
  apply arithmeticCut_linearIndependent_of_laterPivots s
  intro n hn
  exact arithmeticCut_laterPivot_of_privatePrime
    (fun _ hk => state_edge hu hk) hvalid hn (hprivate n hn)

/-- Identify the projected affine cut with the previously defined projected
four-state valuation of the genuine Syracuse orbit. -/
theorem raw_eq_affine_arithmeticCut {h u n : ℕ} (hu : 0 < u) (hn : n + 4 ≤ h) :
    (CatalogueCrossingSupport.raw (seed h u) n : ℕ → ZMod 3) =
      arithmeticCut (ownerValuation (state h u)) n := by
  funext q
  by_cases hq : 3 < q
  · rw [CatalogueCrossingSupport.raw_apply_of_tame _ _ _ hq]
    simp only [arithmeticCut, ownerValuation, if_pos hq,
      oddState_eq_state hu (by omega : n + 3 ≤ h),
      oddState_eq_state hu (by omega : n + 4 ≤ h),
      oddState_eq_state hu (by omega : n ≤ h),
      oddState_eq_state hu (by omega : n + 1 ≤ h)]
  · simp [CatalogueCrossingSupport.raw, arithmeticCut, ownerValuation, hq]

/-- Physical raw valuation columns agree with the projected valuations of
the actual calibrated rational radicands. -/
theorem raw_eq_projected_affine_radicand {h u n : ℕ} (hu : 0 < u) (hn : n + 4 ≤ h) :
    (CatalogueCrossingSupport.raw (seed h u) n : ℕ → ZMod 3) =
      fun q => if q.Prime ∧ 3 < q then (padicValRat q (radicand (state h u) n) : ZMod 3) else 0 :=
  (raw_eq_affine_arithmeticCut hu hn).trans (arithmeticCut_eq_projected_padicValRat_radicand
    (fun _ hj => (state_odd hu (hj.trans hn)).pos.ne'))

/-- Actual oriented cuts on the seed's orbit are independent once each
earliest owner has the stated private prime. -/
theorem raw_linearIndependent_of_privatePrimes {h u : ℕ} (hu : 0 < u) (s : Finset ℕ)
    (hvalid : ∀ n ∈ s, n + 4 ≤ h)
    (hprivate : ∀ n ∈ s, HasPrivatePrime h (state h u n)) :
    LinearIndependent (ZMod 3)
      (fun n : s => (CatalogueCrossingSupport.raw (seed h u) n.val : ℕ → ZMod 3)) := by
  have heq : (fun n : s => (CatalogueCrossingSupport.raw (seed h u) n.val : ℕ → ZMod 3)) =
      (fun n : s => arithmeticCut (ownerValuation (state h u)) n.val) := by
    funext n
    exact raw_eq_affine_arithmeticCut hu (hvalid n.val n.property)
  rw [heq]
  exact affine_arithmeticCut_linearIndependent hu s hvalid hprivate

end Langlands.RecordPivotPrivate
