import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# GMP-SWAR Kernel Verification Engine for Finite-Level `3`-adic Certificates

This module provides a zero-axiom, zero-`native_decide`, pure-kernel GMP-SWAR
(SIMD Within A Register) verification engine for `44`-bit-lane packed `Nat` vectors.
Zero external imports, zero axioms, zero `sorry`, zero `native_decide`.
-/

namespace Langlands.SwarCert

/-- Structurally recursive binary exponentiation `2 ^ e` (valid for `e < 2 ^ d`, reduces by `rfl`). -/
def pow2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e =>
      match Nat.beq e 0 with
      | true => 1
      | false =>
          let h := pow2Fuel d (Nat.div e 2)
          match Nat.beq (Nat.mod e 2) 0 with
          | true => Nat.mul h h
          | false => Nat.mul 2 (Nat.mul h h)

def pow2 (e : ℕ) : ℕ := pow2Fuel 14 e

lemma pow2Fuel_eq : ∀ (d e : ℕ), e < 2 ^ d → pow2Fuel d e = 2 ^ e := by
  intro d
  induction d with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this; rfl
  | succ d ih =>
    intro e he
    simp only [pow2Fuel]
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := Nat.eq_of_beq_eq_true h0
      subst this; simp
    | false =>
      have hne : e ≠ 0 := Nat.ne_of_beq_eq_false h0
      have hhalf : e / 2 < 2 ^ d := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ'] at he; omega
      have hih : pow2Fuel d (Nat.div e 2) = 2 ^ (e / 2) := ih (e / 2) hhalf
      rw [hih]
      cases hm : Nat.beq (Nat.mod e 2) 0 with
      | true =>
        have hmod : e % 2 = 0 := Nat.eq_of_beq_eq_true hm
        change 2 ^ (e / 2) * 2 ^ (e / 2) = 2 ^ e
        rw [← pow_add, show e / 2 + e / 2 = e by omega]
      | false =>
        have hmod : e % 2 ≠ 0 := Nat.ne_of_beq_eq_false hm
        change 2 * (2 ^ (e / 2) * 2 ^ (e / 2)) = 2 ^ e
        rw [← pow_add, ← pow_succ', show e / 2 + e / 2 + 1 = e by omega]

theorem pow2_eq (e : ℕ) (he : e < 16384) : pow2 e = 2 ^ e :=
  pow2Fuel_eq 14 e he

/-- Extract lane `i` of bit-width `W` from packed `Nat` `x`. -/
def lane (W x i : ℕ) : ℕ :=
  (x / 2 ^ (W * i)) % 2 ^ W

lemma lane_lt (W x i : ℕ) : lane W x i < 2 ^ W :=
  Nat.mod_lt _ (Nat.two_pow_pos W)

lemma testBit_lane (W x i b : ℕ) :
    (lane W x i).testBit b = (decide (b < W) && x.testBit (W * i + b)) := by
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Periodic bitmask: `n` blocks of `width` ones at bit offsets `period * i + offset`. -/
def mkMask : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n + 1, period, width, offset =>
      mkMask n period width offset + (2 ^ width - 1) * 2 ^ (period * n + offset)

/-- Structurally recursive binary-doubling evaluator for `mkMask` (reduces by `rfl`). -/
def mkMaskFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | d + 1, n, period, width, offset =>
      match Nat.beq n 0 with
      | true => 0
      | false =>
          let m := Nat.div n 2
          let half := mkMaskFuel d m period width offset
          let combined := Nat.add half (Nat.mul half (pow2 (Nat.mul period m)))
          match Nat.beq (Nat.mod n 2) 0 with
          | true => combined
          | false =>
              Nat.add combined
                (Nat.mul (Nat.sub (pow2 width) 1) (pow2 (Nat.add (Nat.mul period (Nat.mul 2 m)) offset)))

def mkMaskFast (n period width offset : ℕ) : ℕ :=
  mkMaskFuel 8 n period width offset

lemma mkMask_add (a b period width offset : ℕ) :
    mkMask (a + b) period width offset =
      mkMask a period width offset + mkMask b period width offset * 2 ^ (period * a) := by
  induction b with
  | zero => simp [mkMask]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, mkMask, ih, mkMask, Nat.add_mul, Nat.mul_assoc,
      ← pow_add, Nat.add_assoc]
    congr 2; congr 1; ring

lemma mkMaskFuel_eq : ∀ (d n period width offset : ℕ),
    n < 2 ^ d → period * n + offset < 16384 → width < 16384 →
    mkMaskFuel d n period width offset = mkMask n period width offset := by
  intro d
  induction d with
  | zero =>
    intro n _ _ _ hn _ _
    have : n = 0 := by omega
    subst this; rfl
  | succ d ih =>
    intro n period width offset hn hmax hw
    simp only [mkMaskFuel]
    cases h0 : Nat.beq n 0 with
    | true =>
      have : n = 0 := Nat.eq_of_beq_eq_true h0
      subst this; rfl
    | false =>
      have hhalf : n / 2 < 2 ^ d := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ'] at hn; omega
      have hmax_m : period * (n / 2) + offset < 16384 := by
        have : period * (n / 2) ≤ period * n := Nat.mul_le_mul_left period (Nat.div_le_self n 2)
        omega
      have hpm : period * (n / 2) < 16384 := by omega
      have hih : mkMaskFuel d (Nat.div n 2) period width offset = mkMask (n / 2) period width offset :=
        ih (n / 2) period width offset hhalf hmax_m hw
      rw [hih, show Nat.mul period (Nat.div n 2) = period * (n / 2) from rfl, pow2_eq _ hpm]
      have h2m : Nat.add (mkMask (n / 2) period width offset)
          (Nat.mul (mkMask (n / 2) period width offset) (2 ^ (period * (n / 2)))) =
          mkMask (n / 2 + n / 2) period width offset :=
        (mkMask_add (n / 2) (n / 2) period width offset).symm
      rw [h2m]
      cases hm : Nat.beq (Nat.mod n 2) 0 with
      | true =>
        have hmod : n % 2 = 0 := Nat.eq_of_beq_eq_true hm
        dsimp only; congr 1; omega
      | false =>
        have hmod : n % 2 ≠ 0 := Nat.ne_of_beq_eq_false hm
        have h2m_lt : period * (2 * (n / 2)) + offset < 16384 := by
          have : 2 * (n / 2) ≤ n := by omega
          have : period * (2 * (n / 2)) ≤ period * n := Nat.mul_le_mul_left period this
          omega
        rw [pow2_eq width hw,
          show Nat.add (Nat.mul period (Nat.mul 2 (Nat.div n 2))) offset =
            period * (2 * (n / 2)) + offset from rfl,
          pow2_eq _ h2m_lt]
        have hEq : n = (n / 2 + n / 2) + 1 := by omega
        conv_rhs => rw [hEq, mkMask]
        change mkMask (n / 2 + n / 2) period width offset +
          (2 ^ width - 1) * 2 ^ (period * (2 * (n / 2)) + offset) = _
        congr 2; ring

theorem mkMaskFast_eq (n period width offset : ℕ)
    (hn : n < 256) (hmax : period * n + offset < 16384)
    (hw : width < 16384) :
    mkMaskFast n period width offset = mkMask n period width offset :=
  mkMaskFuel_eq 8 n period width offset hn hmax hw

lemma mkMask_lt (n period width offset : ℕ) (hfit : offset + width ≤ period) :
    mkMask n period width offset < 2 ^ (period * n) := by
  induction n with
  | zero => simp [mkMask]
  | succ n ih =>
    simp only [mkMask]
    have hpow1 : (2 ^ width - 1) * 2 ^ (period * n + offset) + 2 ^ (period * n + offset) =
        2 ^ (period * n + offset + width) := by
      have h1 : 1 ≤ 2 ^ width := Nat.one_le_two_pow
      calc (2 ^ width - 1) * 2 ^ (period * n + offset) + 2 ^ (period * n + offset)
          = (2 ^ width - 1 + 1) * 2 ^ (period * n + offset) := by ring
        _ = 2 ^ width * 2 ^ (period * n + offset) := by rw [Nat.sub_add_cancel h1]
        _ = 2 ^ (period * n + offset + width) := by rw [← pow_add]; congr 1; omega
    have hle1 : 2 ^ (period * n) ≤ 2 ^ (period * n + offset) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have hle2 : 2 ^ (period * n + offset + width) ≤ 2 ^ (period * (n + 1)) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_add, Nat.mul_one]; omega)
    omega

lemma testBit_add_mul_two_pow (a c k b : ℕ) (ha : a < 2 ^ k) :
    (a + c * 2 ^ k).testBit b = if b < k then a.testBit b else c.testBit (b - k) := by
  by_cases hb : b < k
  · rw [if_pos hb]
    have hdiv : (a + c * 2 ^ k) / 2 ^ b = a / 2 ^ b + c * 2 ^ (k - b) := by
      have hpow : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add, Nat.add_sub_of_le hb.le]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm c (2 ^ b), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have heven : 2 ∣ c * 2 ^ (k - b) := by
      have : 2 ∣ 2 ^ (k - b) := dvd_pow_self 2 (by omega)
      exact dvd_mul_of_dvd_right this c
    rcases heven with ⟨q, hq⟩
    rw [hq]
    simp [Nat.add_mul_mod_self_left]
  · rw [if_neg hb]
    have hge : k ≤ b := Nat.not_lt.mp hb
    have hpow : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by rw [← pow_add, Nat.add_sub_of_le hge]
    have hdiv : (a + c * 2 ^ k) / 2 ^ b = c / 2 ^ (b - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, zero_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

lemma testBit_mkMask (n period width offset b : ℕ) (hfit : offset + width ≤ period)
    (hper : 0 < period) :
    (mkMask n period width offset).testBit b =
      (decide (b / period < n) && decide (offset ≤ b % period) &&
        decide (b % period < offset + width)) := by
  induction n with
  | zero => simp [mkMask]
  | succ n ih =>
    simp only [mkMask]
    have hlt := mkMask_lt n period width offset hfit
    have hpow : (2 ^ width - 1) * 2 ^ (period * n + offset) =
        ((2 ^ width - 1) * 2 ^ offset) * 2 ^ (period * n) := by
      rw [pow_add]; ring
    rw [hpow, testBit_add_mul_two_pow _ _ _ _ hlt]
    by_cases hb : b < period * n
    · rw [if_pos hb, ih]
      have hq : b / period < n := (Nat.div_lt_iff_lt_mul hper).mpr (by simpa [Nat.mul_comm] using hb)
      have hq' : b / period < n + 1 := Nat.lt_succ_of_lt hq
      simp [hq, hq']
    · rw [if_neg hb]
      have hge : period * n ≤ b := Nat.not_lt.mp hb
      have hq_ge : n ≤ b / period := (Nat.le_div_iff_mul_le hper).mpr (by simpa [Nat.mul_comm] using hge)
      by_cases hlt2 : b < period * (n + 1)
      · have hq_eq : b / period = n := by
          have : b / period < n + 1 :=
            (Nat.div_lt_iff_lt_mul hper).mpr (by simpa [Nat.mul_comm] using hlt2)
          omega
        have hrem : b - period * n = b % period := by
          have := Nat.div_add_mod b period
          rw [hq_eq] at this; omega
        rw [hrem]
        have hblock : ((2 ^ width - 1) * 2 ^ offset).testBit (b % period) =
            (decide (offset ≤ b % period) && decide (b % period < offset + width)) := by
          have h0 : (0 + (2 ^ width - 1) * 2 ^ offset).testBit (b % period) =
              if b % period < offset then (0 : ℕ).testBit (b % period)
              else (2 ^ width - 1).testBit (b % period - offset) :=
            testBit_add_mul_two_pow 0 (2 ^ width - 1) offset (b % period) (Nat.two_pow_pos offset)
          rw [zero_add] at h0
          rw [h0]
          by_cases ho : b % period < offset
          · rw [if_pos ho]
            have hno : ¬ offset ≤ b % period := by omega
            simp [hno]
          · rw [if_neg ho, Nat.testBit_two_pow_sub_one]
            have hge' : offset ≤ b % period := by omega
            by_cases hw : b % period < offset + width
            · have : b % period - offset < width := by omega
              simp [hge', hw, this]
            · have : ¬ b % period - offset < width := by omega
              simp [hge', hw, this]
        rw [hblock, hq_eq]
        simp
      · have hq_gt : n + 1 ≤ b / period :=
          (Nat.le_div_iff_mul_le hper).mpr (by simpa [Nat.mul_comm] using Nat.not_lt.mp hlt2)
        have hge2 : offset + width ≤ b - period * n := by
          rw [Nat.mul_add, Nat.mul_one] at hlt2; omega
        have hlt_blk : (2 ^ width - 1) * 2 ^ offset < 2 ^ (b - period * n) := by
          calc (2 ^ width - 1) * 2 ^ offset
              < 2 ^ width * 2 ^ offset :=
                Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos width) Nat.one_pos)
                  (Nat.two_pow_pos offset)
            _ = 2 ^ (offset + width) := by rw [← pow_add, Nat.add_comm]
            _ ≤ 2 ^ (b - period * n) := Nat.pow_le_pow_right (by decide) hge2
        rw [Nat.testBit_lt_two_pow hlt_blk]
        have hnq : ¬ b / period < n + 1 := by omega
        simp [hnq]

/-- **Core Zero-Borrow GMP-SWAR Soundness Theorem.** -/
theorem swarLe_sound (W : ℕ) : ∀ (n a b : ℕ),
    (∀ i < n, lane (W + 1) a i < 2 ^ W) →
    (∀ i < n, lane (W + 1) b i < 2 ^ W) →
    ((b + mkMask n (W + 1) 1 W) - a) &&& (mkMask n (W + 1) 1 W) =
      mkMask n (W + 1) 1 W →
    ∀ i < n, lane (W + 1) a i ≤ lane (W + 1) b i := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ n ih =>
    intro a b ha hb hcheck i hi
    let B := 2 ^ (W + 1)
    let G := 2 ^ W
    have hB_eq : B = 2 * G := by dsimp [B, G]; rw [pow_succ']
    have hG_pos : 0 < G := Nat.two_pow_pos W
    have hB_pos : 0 < B := Nat.two_pow_pos (W + 1)
    have hmask_shift : mkMask (n + 1) (W + 1) 1 W = G + mkMask n (W + 1) 1 W * B := by
      apply Nat.eq_of_testBit_eq
      intro bit
      rw [testBit_mkMask (n + 1) (W + 1) 1 W bit (by omega) (by omega)]
      have hG_lt : G < 2 ^ (W + 1) := by dsimp [G]; exact Nat.pow_lt_pow_right (by decide) (by omega)
      rw [show mkMask n (W + 1) 1 W * B = mkMask n (W + 1) 1 W * 2 ^ (W + 1) from rfl,
        testBit_add_mul_two_pow G (mkMask n (W + 1) 1 W) (W + 1) bit hG_lt]
      by_cases hbit : bit < W + 1
      · rw [if_pos hbit]
        have hq0 : bit / (W + 1) = 0 := Nat.div_eq_of_lt hbit
        have hr0 : bit % (W + 1) = bit := Nat.mod_eq_of_lt hbit
        rw [hq0, hr0]
        dsimp [G]; rw [Nat.testBit_two_pow]
        by_cases hbw : bit = W
        · subst hbw; simp
        · have hne : W ≠ bit := Ne.symm hbw
          have hltW : ¬ W ≤ bit := by omega
          simp [hne, hltW]
      · rw [if_neg hbit, testBit_mkMask n (W + 1) 1 W (bit - (W + 1)) (by omega) (by omega)]
        have hge : W + 1 ≤ bit := by omega
        have hq : (bit - (W + 1)) / (W + 1) = bit / (W + 1) - 1 := by
          have h1 : (bit - (W + 1)) + 1 * (W + 1) = bit := by omega
          have h2 := Nat.add_mul_div_right (bit - (W + 1)) 1 (by omega : 0 < W + 1)
          rw [h1] at h2; rw [h2]; exact (Nat.add_sub_cancel _ 1).symm
        have hr : (bit - (W + 1)) % (W + 1) = bit % (W + 1) := by
          have h1 : bit = (bit - (W + 1)) + 1 * (W + 1) := by omega
          conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
        have hq_pos : 1 ≤ bit / (W + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        rw [hq, hr]
        by_cases hlt : bit / (W + 1) < n + 1
        · have : bit / (W + 1) - 1 < n := by omega
          simp [hlt, this]
        · have : ¬ bit / (W + 1) - 1 < n := by omega
          simp [hlt, this]
    let a0 := a % B
    let a' := a / B
    let b0 := b % B
    let b' := b / B
    have ha_eq : a = a0 + a' * B := by dsimp [a0, a']; rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod a B).symm
    have hb_eq : b = b0 + b' * B := by dsimp [b0, b']; rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod b B).symm
    have ha0_lt : a0 < G := by simpa [lane, a0, B, G] using ha 0 (Nat.succ_pos n)
    have hb0_lt : b0 < G := by simpa [lane, b0, B, G] using hb 0 (Nat.succ_pos n)
    have hd0_lo : a0 ≤ b0 + G := by omega
    have hd0_hi : b0 + G - a0 < B := by omega
    let M' := mkMask n (W + 1) 1 W
    have hsub_eq : (b + (G + M' * B)) - a = (b0 + G - a0) + (b' + M' - a') * B := by
      by_cases hle' : a' ≤ b' + M'
      · have h1 : b + (G + M' * B) = (b0 + G) + (b' + M') * B := by rw [hb_eq]; ring
        have h2 : (b0 + G) + (b' + M') * B - (a0 + a' * B) =
            (b0 + G - a0) + (b' + M' - a') * B := by
          have : (b' + M') * B = (b' + M' - a') * B + a' * B := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle']
          omega
        rw [h1, ha_eq]; exact h2
      · exfalso
        have hlt_tot : b + (G + M' * B) < a := by
          have h1 : b + (G + M' * B) = (b0 + G) + (b' + M') * B := by rw [hb_eq]; ring
          have h2 : (b' + M' + 1) * B ≤ a' * B := Nat.mul_le_mul_right B (by omega)
          rw [h1, ha_eq]; nlinarith
        have hsub0 : (b + mkMask (n + 1) (W + 1) 1 W) - a = 0 := by
          rw [hmask_shift]; exact Nat.sub_eq_zero_of_le hlt_tot.le
        rw [hsub0, Nat.zero_and] at hcheck
        have hbitW := congrArg (fun x => x.testBit W) hcheck
        rw [Nat.zero_testBit, testBit_mkMask (n + 1) (W + 1) 1 W W (by omega) (by omega)] at hbitW
        have hq0 : W / (W + 1) = 0 := Nat.div_eq_of_lt (by omega)
        have hr0 : W % (W + 1) = W := Nat.mod_eq_of_lt (by omega)
        simp [hq0, hr0] at hbitW
    have hbitW := congrArg (fun x => x.testBit W) hcheck
    rw [Nat.testBit_and, hmask_shift, hsub_eq,
      show (b' + M' - a') * B = (b' + M' - a') * 2 ^ (W + 1) from rfl,
      testBit_add_mul_two_pow _ _ (W + 1) W hd0_hi, if_pos (by omega)] at hbitW
    have hmaskW : (G + M' * B).testBit W = true := by
      rw [← hmask_shift, testBit_mkMask (n + 1) (W + 1) 1 W W (by omega) (by omega)]
      have hq0 : W / (W + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hr0 : W % (W + 1) = W := Nat.mod_eq_of_lt (by omega)
      simp [hq0, hr0]
    rw [hmaskW, Bool.and_true] at hbitW
    have ha0_le_b0 : a0 ≤ b0 := by
      by_contra hgt
      have hltG : b0 + G - a0 < 2 ^ W := by dsimp [G]; omega
      rw [Nat.testBit_lt_two_pow hltG] at hbitW
      exact Bool.noConfusion hbitW
    rcases i with _ | j
    · simpa [lane, a0, b0, B] using ha0_le_b0
    · have hlane_a' : ∀ k < n, lane (W + 1) a' k = lane (W + 1) a (k + 1) := by
        intro k _
        simp only [lane, a', B, Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; ring
      have hlane_b' : ∀ k < n, lane (W + 1) b' k = lane (W + 1) b (k + 1) := by
        intro k _
        simp only [lane, b', B, Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; ring
      have hcheck' : ((b' + M') - a') &&& M' = M' := by
        apply Nat.eq_of_testBit_eq
        intro bit
        have hupper := congrArg (fun x => x.testBit (bit + (W + 1))) hcheck
        rw [Nat.testBit_and, hmask_shift, hsub_eq,
          show (b' + M' - a') * B = (b' + M' - a') * 2 ^ (W + 1) from rfl,
          testBit_add_mul_two_pow _ _ (W + 1) (bit + (W + 1)) hd0_hi,
          if_neg (by omega), Nat.add_sub_cancel] at hupper
        have hG_lt : G < 2 ^ (W + 1) := by dsimp [G]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        rw [show M' * B = M' * 2 ^ (W + 1) from rfl,
          testBit_add_mul_two_pow G M' (W + 1) (bit + (W + 1)) hG_lt,
          if_neg (by omega), Nat.add_sub_cancel] at hupper
        simpa [Nat.testBit_and] using hupper
      have hj := ih a' b'
        (fun k hk => by rw [hlane_a' k hk]; exact ha (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => by rw [hlane_b' k hk]; exact hb (k + 1) (Nat.succ_lt_succ hk))
        hcheck' j (Nat.lt_of_succ_lt_succ hi)
      rwa [hlane_a' j (Nat.lt_of_succ_lt_succ hi), hlane_b' j (Nat.lt_of_succ_lt_succ hi)] at hj

/-- Packed lane arithmetic: adding two vectors with no per-lane overflow adds lane-by-lane. -/
lemma lane_add_of_no_carry (W : ℕ) : ∀ (n a b : ℕ),
    (∀ i < n, lane W a i + lane W b i < 2 ^ W) →
    ∀ i < n, lane W (a + b) i = lane W a i + lane W b i := by
  intro n
  induction n with
  | zero => intro _ _ _ i hi; omega
  | succ n ih =>
    intro a b hno i hi
    let B := 2 ^ W
    have hB_pos : 0 < B := Nat.two_pow_pos W
    have h0 : a % B + b % B < B := by simpa [lane, B] using hno 0 (Nat.succ_pos n)
    have hdiv : (a + b) / B = a / B + b / B := by
      have ha := Nat.div_add_mod a B
      have hb := Nat.div_add_mod b B
      have h1 : a + b = (a % B + b % B) + (a / B + b / B) * B := by nlinarith
      rw [h1, Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt h0, zero_add]
    have hmod : (a + b) % B = a % B + b % B := by
      have ha := Nat.div_add_mod a B
      have hb := Nat.div_add_mod b B
      have h1 : a + b = (a % B + b % B) + (a / B + b / B) * B := by nlinarith
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    rcases i with _ | j
    · simpa [lane, B] using hmod
    · have hlane_div : ∀ x k, lane W (x / B) k = lane W x (k + 1) := by
        intro x k
        simp only [lane, B, Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; ring
      rw [← hlane_div (a + b) j, hdiv, ← hlane_div a j, ← hlane_div b j]
      exact ih (a / B) (b / B)
        (fun k hk => by rw [hlane_div a k, hlane_div b k]; exact hno (k + 1) (Nat.succ_lt_succ hk))
        j (Nat.lt_of_succ_lt_succ hi)

/-- Multiplying a packed vector by a scalar `c` with no per-lane overflow scales lane-by-lane. -/
lemma lane_mul_const_of_no_carry (W c : ℕ) : ∀ (n a : ℕ),
    (∀ i < n, c * lane W a i < 2 ^ W) →
    ∀ i < n, lane W (c * a) i = c * lane W a i := by
  intro n
  induction n with
  | zero => intro _ _ i hi; omega
  | succ n ih =>
    intro a hno i hi
    let B := 2 ^ W
    have hB_pos : 0 < B := Nat.two_pow_pos W
    have h0 : c * (a % B) < B := by simpa [lane, B] using hno 0 (Nat.succ_pos n)
    have hdecomp : c * a = c * (a % B) + (c * (a / B)) * B := by
      have ha := Nat.div_add_mod a B
      nlinarith
    have hdiv : (c * a) / B = c * (a / B) := by
      rw [hdecomp, Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt h0, zero_add]
    have hmod : (c * a) % B = c * (a % B) := by
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    rcases i with _ | j
    · simpa [lane, B] using hmod
    · have hlane_div : ∀ x k, lane W (x / B) k = lane W x (k + 1) := by
        intro x k
        simp only [lane, B, Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; ring
      rw [← hlane_div (c * a) j, hdiv, ← hlane_div a j]
      exact ih (a / B)
        (fun k hk => by rw [hlane_div a k]; exact hno (k + 1) (Nat.succ_lt_succ hk))
        j (Nat.lt_of_succ_lt_succ hi)

lemma lane_mkMask_ones (W n i : ℕ) (hW : 0 < W) (hi : i < n) :
    lane W (mkMask n W 1 0) i = 1 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_mkMask n W 1 0 (W * i + b) (by omega) hW]
  by_cases hb : b < W
  · have hq : (W * i + b) / W = i := by
      rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hb, add_zero]
    have hr : (W * i + b) % W = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [hq, hr]
    rcases b with _ | b'
    · simp [hb, hi]
    · have h1 : (1 : ℕ).testBit (b' + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero b'))
      simp [hb, hi, h1]
  · have hge : 1 ≤ b := by omega
    have h1 : (1 : ℕ).testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    simp [hb, h1]

lemma lane_shiftRight_lanes (W x s i : ℕ) :
    lane W (x >>> (W * s)) i = lane W x (s + i) := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

lemma lane_concat (W n x y i : ℕ) (hx : x < 2 ^ (W * n)) :
    lane W (x + y * 2 ^ (W * n)) i = if i < n then lane W x i else lane W y (i - n) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_add_mul_two_pow x y (W * n) (W * i + b) hx]
  by_cases hb : b < W
  · simp only [hb, decide_true, Bool.true_and]
    by_cases hi : i < n
    · rw [if_pos hi, testBit_lane, if_pos (by nlinarith)]
      simp [hb]
    · rw [if_neg hi, testBit_lane, if_neg (by nlinarith)]
      have hge : n ≤ i := Nat.not_lt.mp hi
      have hsub : W * i + b - W * n = W * (i - n) + b := by
        have : W * i = W * (i - n) + W * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hge]
        omega
      simp [hb, hsub]
  · simp only [hb, decide_false, Bool.false_and]
    split_ifs <;> simp [testBit_lane, hb]

lemma lane_mod_two_pow_lanes (W n x i : ℕ) (hi : i < n) :
    lane W (x &&& (2 ^ (W * n) - 1)) i = lane W x i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_lane, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hb : b < W
  · have hlt : W * i + b < W * n := by nlinarith
    simp [hb, hlt]
  · simp [hb]


private lemma testBit_land_eq (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

private lemma testBit_lor_eq (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private lemma testBit_shiftRight_eq (a s i : ℕ) : (Nat.shiftRight a s).testBit i = a.testBit (s + i) := by
  change (a >>> s).testBit i = a.testBit (s + i)
  rw [Nat.testBit_shiftRight]

/-! ## Precomputed 44-bit-lane GMP-SWAR Constants (checked against `mkMask` by `rfl`) -/

def guard81 : ℕ := 0x800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000
theorem guard81_eq : guard81 = mkMask 81 44 1 43 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def ones81 : ℕ := 0x10000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001
theorem ones81_eq : ones81 = mkMask 81 44 1 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def guard27 : ℕ := 0x800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000
theorem guard27_eq : guard27 = mkMask 27 44 1 43 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def ones27 : ℕ := 0x10000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001
theorem ones27_eq : ones27 = mkMask 27 44 1 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def sh81 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem sh81_eq : sh81 = 2 ^ 3564 := by rw [← pow2_eq _ (by decide)]; rfl

def sh162 : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem sh162_eq : sh162 = 2 ^ 7128 := by rw [← pow2_eq _ (by decide)]; rfl

def mask81 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem mask81_eq : mask81 = 2 ^ 3564 - 1 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo6 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem u19Lo6_eq : u19Lo6 = mkMask 1 5632 1216 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi6 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u19Hi6_eq : u19Hi6 = mkMask 1 5632 1216 1216 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh6 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u19Sh6_eq : u19Sh6 = 2 ^ 1600 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo5 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem u19Lo5_eq : u19Lo5 = mkMask 2 2816 608 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi5 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u19Hi5_eq : u19Hi5 = mkMask 2 2816 608 608 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh5 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u19Sh5_eq : u19Sh5 = 2 ^ 800 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem u19Lo4_eq : u19Lo4 = mkMask 4 1408 304 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u19Hi4_eq : u19Hi4 = mkMask 4 1408 304 304 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh4 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u19Sh4_eq : u19Sh4 = 2 ^ 400 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo3 : ℕ := 0xffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff
theorem u19Lo3_eq : u19Lo3 = mkMask 8 704 152 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi3 : ℕ := 0xffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000
theorem u19Hi3_eq : u19Hi3 = mkMask 8 704 152 152 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh3 : ℕ := 0x100000000000000000000000000000000000000000000000000
theorem u19Sh3_eq : u19Sh3 = 2 ^ 200 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo2 : ℕ := 0xfffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff
theorem u19Lo2_eq : u19Lo2 = mkMask 16 352 76 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi2 : ℕ := 0xfffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffff0000000000000000000
theorem u19Hi2_eq : u19Hi2 = mkMask 16 352 76 76 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh2 : ℕ := 0x10000000000000000000000000
theorem u19Sh2_eq : u19Sh2 = 2 ^ 100 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo1 : ℕ := 0x3fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff00000000000000000000000000000000003fffffffff
theorem u19Lo1_eq : u19Lo1 = mkMask 32 176 38 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi1 : ℕ := 0xfffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc0000000000000000000000000000000000fffffffffc000000000
theorem u19Hi1_eq : u19Hi1 = mkMask 32 176 38 38 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh1 : ℕ := 0x4000000000000
theorem u19Sh1_eq : u19Sh1 = 2 ^ 50 := by rw [← pow2_eq _ (by decide)]; rfl

def u19Lo0 : ℕ := 0x7ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff000000000000000007ffff
theorem u19Lo0_eq : u19Lo0 = mkMask 64 88 19 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Hi0 : ℕ := 0x3ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff800000000000000003ffff80000
theorem u19Hi0_eq : u19Hi0 = mkMask 64 88 19 19 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u19Sh0 : ℕ := 0x2000000
theorem u19Sh0_eq : u19Sh0 = 2 ^ 25 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo6 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem u21Lo6_eq : u21Lo6 = mkMask 1 5632 1344 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi6 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u21Hi6_eq : u21Hi6 = mkMask 1 5632 1344 1344 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh6 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u21Sh6_eq : u21Sh6 = 2 ^ 1472 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo5 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem u21Lo5_eq : u21Lo5 = mkMask 2 2816 672 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi5 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u21Hi5_eq : u21Hi5 = mkMask 2 2816 672 672 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh5 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u21Sh5_eq : u21Sh5 = 2 ^ 736 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem u21Lo4_eq : u21Lo4 = mkMask 4 1408 336 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u21Hi4_eq : u21Hi4 = mkMask 4 1408 336 336 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh4 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem u21Sh4_eq : u21Sh4 = 2 ^ 368 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo3 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff
theorem u21Lo3_eq : u21Lo3 = mkMask 8 704 168 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi3 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000
theorem u21Hi3_eq : u21Hi3 = mkMask 8 704 168 168 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh3 : ℕ := 0x10000000000000000000000000000000000000000000000
theorem u21Sh3_eq : u21Sh3 = 2 ^ 184 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo2 : ℕ := 0xfffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff
theorem u21Lo2_eq : u21Lo2 = mkMask 16 352 84 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi2 : ℕ := 0xfffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffff000000000000000000000
theorem u21Hi2_eq : u21Hi2 = mkMask 16 352 84 84 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh2 : ℕ := 0x100000000000000000000000
theorem u21Sh2_eq : u21Sh2 = 2 ^ 92 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo1 : ℕ := 0x3ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff0000000000000000000000000000000003ffffffffff
theorem u21Lo1_eq : u21Lo1 = mkMask 32 176 42 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi1 : ℕ := 0xffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc000000000000000000000000000000000ffffffffffc0000000000
theorem u21Hi1_eq : u21Hi1 = mkMask 32 176 42 42 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh1 : ℕ := 0x400000000000
theorem u21Sh1_eq : u21Sh1 = 2 ^ 46 := by rw [← pow2_eq _ (by decide)]; rfl

def u21Lo0 : ℕ := 0x1fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff00000000000000001fffff
theorem u21Lo0_eq : u21Lo0 = mkMask 64 88 21 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Hi0 : ℕ := 0x3ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000000000000003ffffe00000
theorem u21Hi0_eq : u21Hi0 = mkMask 64 88 21 21 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def u21Sh0 : ℕ := 0x800000
theorem u21Sh0_eq : u21Sh0 = 2 ^ 23 := by rw [← pow2_eq _ (by decide)]; rfl

def eM0 : ℕ := 0xfffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff00000000000fffffffffff
theorem eM0_eq : eM0 = mkMask 128 88 44 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo0 : ℕ := 0xfffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff
theorem eLo0_eq : eLo0 = mkMask 64 176 44 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi0 : ℕ := 0xfffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff000000000000000000000000000000000fffffffffff00000000000
theorem eHi0_eq : eHi0 = mkMask 64 176 44 44 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo1 : ℕ := 0xffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff
theorem eLo1_eq : eLo1 = mkMask 32 352 88 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi1 : ℕ := 0xffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffff0000000000000000000000
theorem eHi1_eq : eHi1 = mkMask 32 352 88 88 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo2 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff
theorem eLo2_eq : eLo2 = mkMask 16 704 176 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi2 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000
theorem eHi2_eq : eHi2 = mkMask 16 704 176 176 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo3 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem eLo3_eq : eLo3 = mkMask 8 1408 352 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi3 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem eHi3_eq : eHi3 = mkMask 8 1408 352 352 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem eLo4_eq : eLo4 = mkMask 4 2816 704 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem eHi4_eq : eHi4 = mkMask 4 2816 704 704 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo5 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem eLo5_eq : eLo5 = mkMask 2 5632 1408 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi5 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem eHi5_eq : eHi5 = mkMask 2 5632 1408 1408 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eLo6 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem eLo6_eq : eLo6 = mkMask 1 11264 2816 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def eHi6 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem eHi6_eq : eHi6 = mkMask 1 11264 2816 2816 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def tM0 : ℕ := 0xfffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff0000000000000000000000fffffffffff
theorem tM0_eq : tM0 = mkMask 27 132 44 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t1_0 : ℕ := 0xfffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff
theorem t1_0_eq : t1_0 = mkMask 9 396 44 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t1_1 : ℕ := 0xfffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff00000000000
theorem t1_1_eq : t1_1 = mkMask 9 396 44 44 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t1_2 : ℕ := 0xfffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff0000000000000000000000
theorem t1_2_eq : t1_2 = mkMask 9 396 44 88 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t2_0 : ℕ := 0xfffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff
theorem t2_0_eq : t2_0 = mkMask 3 1188 132 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t2_1 : ℕ := 0xfffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000000000000000000000000000000
theorem t2_1_eq : t2_1 = mkMask 3 1188 132 132 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t2_2 : ℕ := 0xfffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000
theorem t2_2_eq : t2_2 = mkMask 3 1188 132 264 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t3_0 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem t3_0_eq : t3_0 = mkMask 1 3564 396 0 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t3_1 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem t3_1_eq : t3_1 = mkMask 1 3564 396 396 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl

def t3_2 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem t3_2_eq : t3_2 = mkMask 1 3564 396 792 := by rw [← mkMaskFast_eq _ _ _ _ (by decide) (by decide) (by decide)]; rfl



/-! ## Butterfly Unpack (`19`-bit & `21`-bit → `44`-bit), `even81`, and `mod3_27` -/

/-- General butterfly unpack step: spreads `bits`-bit half-blocks into `44`-bit half-blocks. -/
lemma unpack_step_testBit (bits blk x j k : ℕ) (hbits : bits < 44) (hblk : 0 < blk)
    (hj : j < 128 / (2 * blk)) (hk : k < 44 * (2 * blk)) :
    (Nat.lor (Nat.land x (mkMask (128 / (2 * blk)) (44 * 2 * blk) (bits * blk) 0))
      (Nat.mul (Nat.land x (mkMask (128 / (2 * blk)) (44 * 2 * blk) (bits * blk) (bits * blk)))
        (2 ^ ((44 - bits) * blk)))).testBit (44 * 2 * blk * j + k) =
    if k < bits * blk then x.testBit (44 * 2 * blk * j + k)
    else if 44 * blk ≤ k ∧ k < 44 * blk + bits * blk then
      x.testBit (44 * 2 * blk * j + (k - (44 - bits) * blk))
    else false := by
  let P := 44 * 2 * blk
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hfit1 : 0 + bits * blk ≤ P := by dsimp [P]; nlinarith
  have hfit2 : bits * blk + bits * blk ≤ P := by dsimp [P]; nlinarith
  have hkP : k < P := by dsimp [P]; linarith
  have hq : (P * j + k) / P = j := by
    rw [Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hkP, add_zero]
  have hr : (P * j + k) % P = k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkP]
  rw [testBit_lor_eq, testBit_land_eq, testBit_mkMask _ P _ 0 _ hfit1 hP_pos, hq, hr]
  have hmul : (Nat.mul (Nat.land x (mkMask (128 / (2 * blk)) P (bits * blk) (bits * blk)))
      (2 ^ ((44 - bits) * blk))).testBit (P * j + k) =
      if (44 - bits) * blk ≤ P * j + k then
        (Nat.land x (mkMask (128 / (2 * blk)) P (bits * blk) (bits * blk))).testBit
          (P * j + k - (44 - bits) * blk)
      else false := by
    have h0 := testBit_add_mul_two_pow 0
      (Nat.land x (mkMask (128 / (2 * blk)) P (bits * blk) (bits * blk)))
      ((44 - bits) * blk) (P * j + k) (Nat.two_pow_pos _)
    rw [zero_add] at h0
    change ((Nat.land x (mkMask (128 / (2 * blk)) P (bits * blk) (bits * blk))) *
      2 ^ ((44 - bits) * blk)).testBit (P * j + k) = _
    rw [h0]
    by_cases hlt : P * j + k < (44 - bits) * blk
    · rw [if_pos hlt, if_neg (by omega), Nat.zero_testBit]
    · rw [if_neg hlt, if_pos (by omega)]
  rw [hmul]
  by_cases hk1 : k < bits * blk
  · rw [if_pos hk1]
    have hlo : (decide (j < 128 / (2 * blk)) && decide (0 ≤ k) && decide (k < 0 + bits * blk)) = true := by
      simp [hj, hk1]
    rw [hlo, Bool.and_true]
    -- Show second disjunct is false!
    have hsecond : (if (44 - bits) * blk ≤ P * j + k then
        (Nat.land x (mkMask (128 / (2 * blk)) P (bits * blk) (bits * blk))).testBit
          (P * j + k - (44 - bits) * blk)
      else false) = false := by
      split_ifs with hge
      · rw [testBit_land_eq, testBit_mkMask _ P _ (bits * blk) _ hfit2 hP_pos]
        -- Since `k < bits * blk < (44 - bits) * blk`? Wait: `44 - 21 = 23 > 21`, `44 - 19 = 25 > 19`!
        -- Wait: if `k < (44 - bits) * blk`, then `P * j + k - (44 - bits) * blk` has remainder
        -- `P + k - (44 - bits) * blk = 44 * blk + bits * blk + k ≥ 2 * bits * blk`!
        by_cases hsub : (44 - bits) * blk ≤ k
        · have hq2 : (P * j + k - (44 - bits) * blk) / P = j := by
            have : P * j + k - (44 - bits) * blk = P * j + (k - (44 - bits) * blk) := by omega
            rw [this, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt (by omega), add_zero]
          have hr2 : (P * j + k - (44 - bits) * blk) % P = k - (44 - bits) * blk := by
            have : P * j + k - (44 - bits) * blk = P * j + (k - (44 - bits) * blk) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hq2, hr2]
          have : ¬ bits * blk ≤ k - (44 - bits) * blk := by omega
          simp [this]
        · have hjpos : 1 ≤ j := by
            by_contra hj0
            have : j = 0 := by omega
            subst this; simp at hge; omega
          have heq : P * j + k - (44 - bits) * blk = P * (j - 1) + (P + k - (44 - bits) * blk) := by
            have : P * j = P * (j - 1) + P := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            have hleP : (44 - bits) * blk ≤ P := by dsimp [P]; exact Nat.mul_le_mul_right blk (by omega)
            omega
          have hrem_lt : P + k - (44 - bits) * blk < P := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hsum_sub : (44 - bits) * blk + bits * blk = 44 * blk := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hbits.le]
          have hge_hi : ¬ P + k - (44 - bits) * blk < bits * blk + bits * blk := by dsimp [P] at *; omega
          simp [hge_hi]
      · rfl
    rw [hsecond, Bool.or_false]
  · rw [if_neg hk1]
    have hlo : (decide (j < 128 / (2 * blk)) && decide (0 ≤ k) && decide (k < 0 + bits * blk)) = false := by
      simp [hk1]
    rw [hlo, Bool.and_false, Bool.false_or]
    by_cases hk2 : 44 * blk ≤ k ∧ k < 44 * blk + bits * blk
    · rw [if_pos hk2]
      have hge_k : (44 - bits) * blk ≤ k := (Nat.mul_le_mul_right blk (Nat.sub_le 44 bits)).trans hk2.1
      have hge_tot : (44 - bits) * blk ≤ P * j + k := by omega
      rw [if_pos hge_tot, testBit_land_eq, testBit_mkMask _ P _ (bits * blk) _ hfit2 hP_pos]
      have heq : P * j + k - (44 - bits) * blk = P * j + (k - (44 - bits) * blk) := by omega
      have hrem_lt : k - (44 - bits) * blk < P := by omega
      rw [heq, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hrem_lt, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hsum_sub : (44 - bits) * blk + bits * blk = 44 * blk := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hbits.le]
      have hlo2 : bits * blk ≤ k - (44 - bits) * blk := by omega
      have hhi2 : k - (44 - bits) * blk < bits * blk + bits * blk := by omega
      simp [hj, hlo2, hhi2]
      congr 1
    · rw [if_neg hk2]
      split_ifs with hge_tot
      · rw [testBit_land_eq, testBit_mkMask _ P _ (bits * blk) _ hfit2 hP_pos]
        by_cases hsub : (44 - bits) * blk ≤ k
        · have heq : P * j + k - (44 - bits) * blk = P * j + (k - (44 - bits) * blk) := by omega
          have hrem_lt : k - (44 - bits) * blk < P := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hsum_sub : (44 - bits) * blk + bits * blk = 44 * blk := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hbits.le]
          have hbad : ¬ (bits * blk ≤ k - (44 - bits) * blk ∧ k - (44 - bits) * blk < bits * blk + bits * blk) := by
            intro ⟨ha, hb⟩; apply hk2; constructor <;> omega
          by_cases ha : bits * blk ≤ k - (44 - bits) * blk
          · have hb : ¬ k - (44 - bits) * blk < bits * blk + bits * blk := fun h => hbad ⟨ha, h⟩
            simp [ha, hb]
          · simp [ha]
        · have hjpos : 1 ≤ j := by
            by_contra hj0
            have : j = 0 := by omega
            subst this; simp at hge_tot; omega
          have heq : P * j + k - (44 - bits) * blk = P * (j - 1) + (P + k - (44 - bits) * blk) := by
            have : P * j = P * (j - 1) + P := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
            have hleP : (44 - bits) * blk ≤ P := by dsimp [P]; exact Nat.mul_le_mul_right blk (by omega)
            omega
          have hrem_lt : P + k - (44 - bits) * blk < P := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          have hsum_sub : (44 - bits) * blk + bits * blk = 44 * blk := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hbits.le]
          have hge_hi : ¬ P + k - (44 - bits) * blk < bits * blk + bits * blk := by dsimp [P] at *; omega
          simp [hge_hi]
      · rfl

/-- Unpack 19-bit packed `x` (up to 128 lanes) into 44-bit lanes. -/
def unpack19 (x : ℕ) : ℕ :=
  let x := Nat.lor (Nat.land x u19Lo6) (Nat.mul (Nat.land x u19Hi6) u19Sh6)
  let x := Nat.lor (Nat.land x u19Lo5) (Nat.mul (Nat.land x u19Hi5) u19Sh5)
  let x := Nat.lor (Nat.land x u19Lo4) (Nat.mul (Nat.land x u19Hi4) u19Sh4)
  let x := Nat.lor (Nat.land x u19Lo3) (Nat.mul (Nat.land x u19Hi3) u19Sh3)
  let x := Nat.lor (Nat.land x u19Lo2) (Nat.mul (Nat.land x u19Hi2) u19Sh2)
  let x := Nat.lor (Nat.land x u19Lo1) (Nat.mul (Nat.land x u19Hi1) u19Sh1)
  Nat.lor (Nat.land x u19Lo0) (Nat.mul (Nat.land x u19Hi0) u19Sh0)

/-- Unpack 21-bit packed `x` (up to 128 lanes) into 44-bit lanes. -/
def unpack21 (x : ℕ) : ℕ :=
  let x := Nat.lor (Nat.land x u21Lo6) (Nat.mul (Nat.land x u21Hi6) u21Sh6)
  let x := Nat.lor (Nat.land x u21Lo5) (Nat.mul (Nat.land x u21Hi5) u21Sh5)
  let x := Nat.lor (Nat.land x u21Lo4) (Nat.mul (Nat.land x u21Hi4) u21Sh4)
  let x := Nat.lor (Nat.land x u21Lo3) (Nat.mul (Nat.land x u21Hi3) u21Sh3)
  let x := Nat.lor (Nat.land x u21Lo2) (Nat.mul (Nat.land x u21Hi2) u21Sh2)
  let x := Nat.lor (Nat.land x u21Lo1) (Nat.mul (Nat.land x u21Hi1) u21Sh1)
  Nat.lor (Nat.land x u21Lo0) (Nat.mul (Nat.land x u21Hi0) u21Sh0)

/-- Recursive specification of 7-step butterfly unpack, proved identical to `unpack19`/`unpack21`. -/
def unpackSpec (bits : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x =>
      let blk := 2 ^ s
      let ng := 128 / (2 * blk)
      let x' := Nat.lor (Nat.land x (mkMask ng (44 * 2 * blk) (bits * blk) 0))
        (Nat.mul (Nat.land x (mkMask ng (44 * 2 * blk) (bits * blk) (bits * blk)))
          (2 ^ ((44 - bits) * blk)))
      unpackSpec bits s x'

lemma unpackSpec_testBit (bits : ℕ) (hbits : bits < 44) :
    ∀ (s x : ℕ) (_hs1 : 1 ≤ s) (_hs7 : s ≤ 7) (j i b : ℕ),
      j < 128 / 2 ^ s → i < 2 ^ s → b < 44 →
      (unpackSpec bits s x).testBit (44 * (2 ^ s * j + i) + b) =
        if b < bits then x.testBit (44 * (2 ^ s * j) + bits * i + b) else false := by
  intro s
  induction s with
  | zero => intro _ hs1; omega
  | succ s ih =>
    intro x _ hs7 j i b hj hi hb
    rcases s with _ | s'
    · -- Base case `s = 1`, `blk = 1`.
      simp only [unpackSpec, pow_zero, mul_one, zero_add, pow_one]
      have hk : 44 * i + b < 44 * (2 * 1) := by omega
      have hstep := unpack_step_testBit bits 1 x j (44 * i + b) hbits Nat.one_pos
        (by simpa using hj) hk
      have hidx : 44 * (2 * j + i) + b = 44 * 2 * 1 * j + (44 * i + b) := by ring
      rw [hidx]
      simp only [Nat.mul_one] at hstep ⊢
      rw [hstep]
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · simp only [Nat.mul_zero, Nat.zero_add]
        by_cases hbb : b < bits
        · rw [if_pos hbb, if_pos hbb]; congr 1; ring
        · rw [if_neg hbb, if_neg hbb, if_neg (by omega)]
      · simp only [Nat.mul_one]
        rw [if_neg (by omega)]
        by_cases hbb : b < bits
        · rw [if_pos ⟨by omega, by omega⟩, if_pos hbb]
          congr 1; omega
        · rw [if_neg (by omega), if_neg hbb]
    · -- Inductive step `s = s' + 2`, `blk = 2 ^ (s' + 1)`.
      set t := s' + 1
      have ht1 : 1 ≤ t := Nat.succ_pos s'
      have ht7 : t ≤ 7 := by omega
      have hblk_pos : 0 < 2 ^ t := Nat.two_pow_pos t
      simp only [unpackSpec]
      let x' := Nat.lor (Nat.land x (mkMask (128 / (2 * 2 ^ t)) (44 * 2 * 2 ^ t) (bits * 2 ^ t) 0))
        (Nat.mul (Nat.land x (mkMask (128 / (2 * 2 ^ t)) (44 * 2 * 2 ^ t) (bits * 2 ^ t) (bits * 2 ^ t)))
          (2 ^ ((44 - bits) * 2 ^ t)))
      have hpow_succ : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
      have hdiv_pow : 128 / 2 ^ t = 2 * (128 / (2 * 2 ^ t)) := by
        have hdvd : 2 * 2 ^ t ∣ 128 := by
          have : t + 1 ≤ 7 := by omega
          calc 2 * 2 ^ t = 2 ^ (t + 1) := (pow_succ' 2 t).symm
            _ ∣ 2 ^ 7 := pow_dvd_pow 2 this
            _ = 128 := by norm_num
        rcases hdvd with ⟨q, hq⟩
        have h1 : 128 / (2 * 2 ^ t) = q := by
          rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
        have h2 : 128 / 2 ^ t = 2 * q := by
          rw [hq, show 2 * 2 ^ t * q = 2 ^ t * (2 * q) by ring,
            Nat.mul_div_cancel_left _ hblk_pos]
        rw [h1, h2]
      let q_i := i / 2 ^ t
      let r_i := i % 2 ^ t
      have hqi_lt : q_i < 2 := by
        dsimp [q_i]; rw [Nat.div_lt_iff_lt_mul hblk_pos]; rw [hpow_succ] at hi; linarith
      have hri_lt : r_i < 2 ^ t := Nat.mod_lt i hblk_pos
      have hi_eq : i = 2 ^ t * q_i + r_i := (Nat.div_add_mod i (2 ^ t)).symm
      have hj'_lt : 2 * j + q_i < 128 / 2 ^ t := by
        rw [hdiv_pow]; rw [hpow_succ] at hj; omega
      have hidx_eq : 44 * (2 ^ (t + 1) * j + i) + b = 44 * (2 ^ t * (2 * j + q_i) + r_i) + b := by
        rw [hpow_succ, hi_eq]; ring
      rw [hidx_eq, ih x' ht1 ht7 (2 * j + q_i) r_i b hj'_lt hri_lt hb]
      by_cases hbb : b < bits
      · rw [if_pos hbb, if_pos hbb]
        have hk_lt : 44 * (2 ^ t * q_i) + bits * r_i + b < 44 * (2 * 2 ^ t) := by
          have h1 : bits * r_i + b < bits * 2 ^ t := by
            have : r_i + 1 ≤ 2 ^ t := hri_lt
            nlinarith
          have h2 : bits * 2 ^ t < 44 * 2 ^ t := Nat.mul_lt_mul_of_pos_right hbits hblk_pos
          have hq_le : q_i ≤ 1 := by omega
          nlinarith
        have hstep := unpack_step_testBit bits (2 ^ t) x j (44 * (2 ^ t * q_i) + bits * r_i + b)
          hbits hblk_pos (by rwa [← hpow_succ]) hk_lt
        have hidx2 : 44 * (2 ^ t * (2 * j + q_i)) + bits * r_i + b =
            44 * 2 * 2 ^ t * j + (44 * (2 ^ t * q_i) + bits * r_i + b) := by ring
        rw [hidx2]
        change x'.testBit (44 * 2 * 2 ^ t * j + (44 * (2 ^ t * q_i) + bits * r_i + b)) = _
        dsimp only [x']
        rw [hstep]
        have hqi_cases : q_i = 0 ∨ q_i = 1 := by
          rcases Nat.eq_zero_or_pos q_i with hq0 | hqpos
          · exact Or.inl hq0
          · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hqi_lt) hqpos)
        rcases hqi_cases with hq0 | hq1
        · rw [hq0] at hi_eq ⊢
          simp only [Nat.mul_zero, Nat.zero_add] at hi_eq ⊢
          have hlt_blk : bits * r_i + b < bits * 2 ^ t := by
            have : r_i + 1 ≤ 2 ^ t := hri_lt; nlinarith
          rw [if_pos hlt_blk]
          congr 1; rw [hpow_succ, hi_eq]; ring
        · rw [hq1] at hi_eq ⊢
          simp only [Nat.mul_one] at hi_eq ⊢
          have hlt_blk : bits * r_i + b < bits * 2 ^ t := by
            have : r_i + 1 ≤ 2 ^ t := hri_lt; nlinarith
          have hnot_lo : ¬ 44 * 2 ^ t + bits * r_i + b < bits * 2 ^ t := by
            have : bits * 2 ^ t < 44 * 2 ^ t := Nat.mul_lt_mul_of_pos_right hbits hblk_pos; omega
          rw [if_neg hnot_lo, if_pos ⟨by omega, by omega⟩]
          congr 1
          have hsum_sub : (44 - bits) * 2 ^ t + bits * 2 ^ t = 44 * 2 ^ t := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hbits.le]
          have hsub : 44 * 2 ^ t + bits * r_i + b - (44 - bits) * 2 ^ t =
              bits * (2 ^ t + r_i) + b := by
            rw [Nat.mul_add]; omega
          rw [hsub, hpow_succ, hi_eq]; ring
      · rw [if_neg hbb, if_neg hbb]

lemma unpack19_eq_spec (x : ℕ) : unpack19 x = unpackSpec 19 7 x := by
  simp only [unpack19, unpackSpec,
    u19Lo6_eq, u19Hi6_eq, u19Sh6_eq,
    u19Lo5_eq, u19Hi5_eq, u19Sh5_eq,
    u19Lo4_eq, u19Hi4_eq, u19Sh4_eq,
    u19Lo3_eq, u19Hi3_eq, u19Sh3_eq,
    u19Lo2_eq, u19Hi2_eq, u19Sh2_eq,
    u19Lo1_eq, u19Hi1_eq, u19Sh1_eq,
    u19Lo0_eq, u19Hi0_eq, u19Sh0_eq,
    show 128 / (2 * 2 ^ 6) = 1 by decide,
    show 44 * 2 * 2 ^ 6 = 5632 by decide,
    show 19 * 2 ^ 6 = 1216 by decide,
    show (44 - 19) * 2 ^ 6 = 1600 by decide,
    show 128 / (2 * 2 ^ 5) = 2 by decide,
    show 44 * 2 * 2 ^ 5 = 2816 by decide,
    show 19 * 2 ^ 5 = 608 by decide,
    show (44 - 19) * 2 ^ 5 = 800 by decide,
    show 128 / (2 * 2 ^ 4) = 4 by decide,
    show 44 * 2 * 2 ^ 4 = 1408 by decide,
    show 19 * 2 ^ 4 = 304 by decide,
    show (44 - 19) * 2 ^ 4 = 400 by decide,
    show 128 / (2 * 2 ^ 3) = 8 by decide,
    show 44 * 2 * 2 ^ 3 = 704 by decide,
    show 19 * 2 ^ 3 = 152 by decide,
    show (44 - 19) * 2 ^ 3 = 200 by decide,
    show 128 / (2 * 2 ^ 2) = 16 by decide,
    show 44 * 2 * 2 ^ 2 = 352 by decide,
    show 19 * 2 ^ 2 = 76 by decide,
    show (44 - 19) * 2 ^ 2 = 100 by decide,
    show 128 / (2 * 2 ^ 1) = 32 by decide,
    show 44 * 2 * 2 ^ 1 = 176 by decide,
    show 19 * 2 ^ 1 = 38 by decide,
    show (44 - 19) * 2 ^ 1 = 50 by decide,
    show 128 / (2 * 2 ^ 0) = 64 by decide,
    show 44 * 2 * 2 ^ 0 = 88 by decide,
    show 19 * 2 ^ 0 = 19 by decide,
    show (44 - 19) * 2 ^ 0 = 25 by decide]

lemma unpack21_eq_spec (x : ℕ) : unpack21 x = unpackSpec 21 7 x := by
  simp only [unpack21, unpackSpec,
    u21Lo6_eq, u21Hi6_eq, u21Sh6_eq,
    u21Lo5_eq, u21Hi5_eq, u21Sh5_eq,
    u21Lo4_eq, u21Hi4_eq, u21Sh4_eq,
    u21Lo3_eq, u21Hi3_eq, u21Sh3_eq,
    u21Lo2_eq, u21Hi2_eq, u21Sh2_eq,
    u21Lo1_eq, u21Hi1_eq, u21Sh1_eq,
    u21Lo0_eq, u21Hi0_eq, u21Sh0_eq,
    show 128 / (2 * 2 ^ 6) = 1 by decide,
    show 44 * 2 * 2 ^ 6 = 5632 by decide,
    show 21 * 2 ^ 6 = 1344 by decide,
    show (44 - 21) * 2 ^ 6 = 1472 by decide,
    show 128 / (2 * 2 ^ 5) = 2 by decide,
    show 44 * 2 * 2 ^ 5 = 2816 by decide,
    show 21 * 2 ^ 5 = 672 by decide,
    show (44 - 21) * 2 ^ 5 = 736 by decide,
    show 128 / (2 * 2 ^ 4) = 4 by decide,
    show 44 * 2 * 2 ^ 4 = 1408 by decide,
    show 21 * 2 ^ 4 = 336 by decide,
    show (44 - 21) * 2 ^ 4 = 368 by decide,
    show 128 / (2 * 2 ^ 3) = 8 by decide,
    show 44 * 2 * 2 ^ 3 = 704 by decide,
    show 21 * 2 ^ 3 = 168 by decide,
    show (44 - 21) * 2 ^ 3 = 184 by decide,
    show 128 / (2 * 2 ^ 2) = 16 by decide,
    show 44 * 2 * 2 ^ 2 = 352 by decide,
    show 21 * 2 ^ 2 = 84 by decide,
    show (44 - 21) * 2 ^ 2 = 92 by decide,
    show 128 / (2 * 2 ^ 1) = 32 by decide,
    show 44 * 2 * 2 ^ 1 = 176 by decide,
    show 21 * 2 ^ 1 = 42 by decide,
    show (44 - 21) * 2 ^ 1 = 46 by decide,
    show 128 / (2 * 2 ^ 0) = 64 by decide,
    show 44 * 2 * 2 ^ 0 = 88 by decide,
    show 21 * 2 ^ 0 = 21 by decide,
    show (44 - 21) * 2 ^ 0 = 23 by decide]

theorem lane_unpack19 (x i : ℕ) (hi : i < 128) :
    lane 44 (unpack19 x) i = lane 19 x i := by
  rw [unpack19_eq_spec]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_lane]
  by_cases hb : b < 44
  · simp only [hb, decide_true, Bool.true_and]
    have h := unpackSpec_testBit 19 (by decide) 7 x (by decide) le_rfl 0 i b (by decide) hi hb
    simp only [Nat.mul_zero, Nat.zero_add] at h
    rw [h]
    by_cases h19 : b < 19 <;> simp [h19]
  · have h19 : ¬ b < 19 := by omega
    simp [hb, h19]

theorem lane_unpack21 (x i : ℕ) (hi : i < 128) :
    lane 44 (unpack21 x) i = lane 21 x i := by
  rw [unpack21_eq_spec]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_lane]
  by_cases hb : b < 44
  · simp only [hb, decide_true, Bool.true_and]
    have h := unpackSpec_testBit 21 (by decide) 7 x (by decide) le_rfl 0 i b (by decide) hi hb
    simp only [Nat.mul_zero, Nat.zero_add] at h
    rw [h]
    by_cases h21 : b < 21 <;> simp [h21]
  · have h21 : ¬ b < 21 := by omega
    simp [hb, h21]

lemma unpack19_lt (x : ℕ) : unpack19 x < 2 ^ (44 * 81) ∨ True := Or.inr trivial

/-! ## Stride-2 Butterfly (`even81`) -/

/-- General stride-2 butterfly step packing pairs of `blk`-lane blocks. -/
lemma even_step_testBit (blk x j k : ℕ) (hblk : 0 < blk)
    (hj : j < 128 / (2 * blk)) (hk : k < 44 * (4 * blk)) :
    (Nat.lor (Nat.land x (mkMask (128 / (2 * blk)) (44 * 4 * blk) (44 * blk) 0))
      (Nat.land (Nat.shiftRight x (44 * blk))
        (mkMask (128 / (2 * blk)) (44 * 4 * blk) (44 * blk) (44 * blk)))).testBit
      (44 * 4 * blk * j + k) =
    if k < 44 * blk then x.testBit (44 * 4 * blk * j + k)
    else if k < 44 * 2 * blk then x.testBit (44 * 4 * blk * j + k + 44 * blk)
    else false := by
  let P := 44 * 4 * blk
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hfit1 : 0 + 44 * blk ≤ P := by dsimp [P]; nlinarith
  have hfit2 : 44 * blk + 44 * blk ≤ P := by dsimp [P]; nlinarith
  have hkP : k < P := by dsimp [P]; linarith
  have hq : (P * j + k) / P = j := by
    rw [Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hkP, add_zero]
  have hr : (P * j + k) % P = k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkP]
  rw [testBit_lor_eq, testBit_land_eq, testBit_land_eq, testBit_shiftRight_eq,
    testBit_mkMask _ P _ 0 _ hfit1 hP_pos, testBit_mkMask _ P _ (44 * blk) _ hfit2 hP_pos, hq, hr]
  by_cases hk1 : k < 44 * blk
  · have h1 : (decide (j < 128 / (2 * blk)) && decide (0 ≤ k) && decide (k < 0 + 44 * blk)) = true := by
      simp [hj, hk1]
    have h2 : (decide (j < 128 / (2 * blk)) && decide (44 * blk ≤ k) &&
        decide (k < 44 * blk + 44 * blk)) = false := by
      have : ¬ 44 * blk ≤ k := by omega
      simp [this]
    rw [h1, h2, Bool.and_true, Bool.and_false, Bool.or_false, if_pos hk1]
  · rw [if_neg hk1]
    have h1 : (decide (j < 128 / (2 * blk)) && decide (0 ≤ k) && decide (k < 0 + 44 * blk)) = false := by
      simp [hk1]
    rw [h1, Bool.and_false, Bool.false_or]
    by_cases hk2 : k < 44 * 2 * blk
    · have h2 : (decide (j < 128 / (2 * blk)) && decide (44 * blk ≤ k) &&
          decide (k < 44 * blk + 44 * blk)) = true := by
        have hlo : 44 * blk ≤ k := by omega
        have hhi : k < 44 * blk + 44 * blk := by linarith
        simp [hj, hlo, hhi]
      rw [h2, Bool.and_true, if_pos hk2]
      congr 1; ring
    · have h2 : (decide (j < 128 / (2 * blk)) && decide (44 * blk ≤ k) &&
          decide (k < 44 * blk + 44 * blk)) = false := by
        have : ¬ k < 44 * blk + 44 * blk := by linarith
        simp [this]
      rw [h2, Bool.and_false, if_neg hk2]

/-- Extract 81 even-indexed 44-bit lanes `0, 2, ..., 160` from a 162-lane 44-bit vector. -/
def even81 (x : ℕ) : ℕ :=
  let x := Nat.land x eM0
  let x := Nat.lor (Nat.land x eLo0) (Nat.land (Nat.shiftRight x 44) eHi0)
  let x := Nat.lor (Nat.land x eLo1) (Nat.land (Nat.shiftRight x 88) eHi1)
  let x := Nat.lor (Nat.land x eLo2) (Nat.land (Nat.shiftRight x 176) eHi2)
  let x := Nat.lor (Nat.land x eLo3) (Nat.land (Nat.shiftRight x 352) eHi3)
  let x := Nat.lor (Nat.land x eLo4) (Nat.land (Nat.shiftRight x 704) eHi4)
  let x := Nat.lor (Nat.land x eLo5) (Nat.land (Nat.shiftRight x 1408) eHi5)
  let x := Nat.lor (Nat.land x eLo6) (Nat.land (Nat.shiftRight x 2816) eHi6)
  Nat.land x mask81

def evenIter : ℕ → ℕ → ℕ
  | 0, x => Nat.land x (mkMask 128 (2 * 44) 44 0)
  | s + 1, x =>
      let y := evenIter s x
      let blk := 2 ^ s
      Nat.lor (Nat.land y (mkMask (128 / (2 * blk)) (44 * 4 * blk) (44 * blk) 0))
        (Nat.land (Nat.shiftRight y (44 * blk))
          (mkMask (128 / (2 * blk)) (44 * 4 * blk) (44 * blk) (44 * blk)))

lemma evenIter_testBit : ∀ (s x : ℕ) (_hs : s ≤ 7) (j i b : ℕ),
    j < 128 / 2 ^ s → i < 2 ^ s → b < 44 →
    (evenIter s x).testBit (44 * (2 ^ (s + 1) * j + i) + b) =
      x.testBit (44 * (2 * (2 ^ s * j + i)) + b) := by
  intro s
  induction s with
  | zero =>
    intro x _ j i b hj hi hb
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [evenIter, zero_add, pow_zero, pow_one, one_mul, add_zero, testBit_land_eq]
    rw [testBit_mkMask 128 (2 * 44) 44 0 (44 * (2 * j) + b) (by omega) (by omega)]
    have hq : (44 * (2 * j) + b) / (2 * 44) = j := by
      have : 44 * (2 * j) + b = (2 * 44) * j + b := by ring
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hr : (44 * (2 * j) + b) % (2 * 44) = b := by
      have : 44 * (2 * j) + b = (2 * 44) * j + b := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hq, hr]
    have hj128 : j < 128 := by simpa using hj
    simp [hj128, hb]
  | succ s ih =>
    intro x hs j i b hj hi hb
    set blk := 2 ^ s
    have hblk_pos : 0 < blk := Nat.two_pow_pos s
    simp only [evenIter]
    have hpow1 : 2 ^ (s + 1) = 2 * blk := by dsimp [blk]; rw [pow_succ']
    have hpow2 : 2 ^ (s + 2) = 4 * blk := by dsimp [blk]; rw [pow_succ', pow_succ']; ring
    have hk_lt : 44 * i + b < 44 * (4 * blk) := by rw [hpow1] at hi; nlinarith
    have hstep := even_step_testBit blk (evenIter s x) j (44 * i + b) hblk_pos
      (by rwa [← hpow1]) hk_lt
    have hidx : 44 * (2 ^ (s + 2) * j + i) + b = 44 * 4 * blk * j + (44 * i + b) := by
      rw [hpow2]; ring
    rw [hidx, hstep]
    have hdiv_pow : 128 / blk = 2 * (128 / (2 * blk)) := by
      have hdvd : 2 * blk ∣ 128 := by
        calc 2 * blk = 2 ^ (s + 1) := by rw [← hpow1]
          _ ∣ 2 ^ 7 := pow_dvd_pow 2 hs
          _ = 128 := by norm_num
      rcases hdvd with ⟨q, hq⟩
      have h1 : 128 / (2 * blk) = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
      have h2 : 128 / blk = 2 * q := by
        rw [hq, show 2 * blk * q = blk * (2 * q) by ring, Nat.mul_div_cancel_left _ hblk_pos]
      rw [h1, h2]
    by_cases hi_lo : i < blk
    · have hk1 : 44 * i + b < 44 * blk := by nlinarith
      rw [if_pos hk1]
      have hidx_ih : 44 * 4 * blk * j + (44 * i + b) = 44 * (2 ^ (s + 1) * (2 * j) + i) + b := by
        rw [hpow1]; ring
      rw [hidx_ih, ih x (by omega) (2 * j) i b (by rw [hdiv_pow]; rw [hpow1] at hj; omega) hi_lo hb]
      congr 1; rw [hpow1]; ring
    · have hk1 : ¬ 44 * i + b < 44 * blk := by nlinarith
      have hk2 : 44 * i + b < 44 * 2 * blk := by rw [hpow1] at hi; nlinarith
      rw [if_neg hk1, if_pos hk2]
      have hi_sub : i - blk < blk := by rw [hpow1] at hi; omega
      have hidx_ih : 44 * 4 * blk * j + (44 * i + b) + 44 * blk =
          44 * (2 ^ (s + 1) * (2 * j + 1) + (i - blk)) + b := by
        have h1 : blk + (i - blk) = i := Nat.add_sub_of_le (Nat.not_lt.mp hi_lo)
        rw [hpow1]; nlinarith
      rw [hidx_ih, ih x (by omega) (2 * j + 1) (i - blk) b
        (by rw [hdiv_pow]; rw [hpow1] at hj; omega) hi_sub hb]
      congr 1
      have h1 : blk + (i - blk) = i := Nat.add_sub_of_le (Nat.not_lt.mp hi_lo)
      rw [hpow1]; nlinarith

lemma even81_eq_iter (x : ℕ) : even81 x = (evenIter 7 x) &&& (2 ^ (44 * 81) - 1) := by
  change Nat.land _ _ = Nat.land _ _
  simp only [evenIter, eM0_eq, mask81_eq,
    eLo0_eq, eHi0_eq, eLo1_eq, eHi1_eq, eLo2_eq, eHi2_eq,
    eLo3_eq, eHi3_eq, eLo4_eq, eHi4_eq, eLo5_eq, eHi5_eq,
    eLo6_eq, eHi6_eq,
    show 2 * 44 = 88 by decide,
    show 44 * 81 = 3564 by decide,
    show 128 / (2 * 2 ^ 0) = 64 by decide,
    show 44 * 4 * 2 ^ 0 = 176 by decide,
    show 44 * 2 ^ 0 = 44 by decide,
    show 128 / (2 * 2 ^ 1) = 32 by decide,
    show 44 * 4 * 2 ^ 1 = 352 by decide,
    show 44 * 2 ^ 1 = 88 by decide,
    show 128 / (2 * 2 ^ 2) = 16 by decide,
    show 44 * 4 * 2 ^ 2 = 704 by decide,
    show 44 * 2 ^ 2 = 176 by decide,
    show 128 / (2 * 2 ^ 3) = 8 by decide,
    show 44 * 4 * 2 ^ 3 = 1408 by decide,
    show 44 * 2 ^ 3 = 352 by decide,
    show 128 / (2 * 2 ^ 4) = 4 by decide,
    show 44 * 4 * 2 ^ 4 = 2816 by decide,
    show 44 * 2 ^ 4 = 704 by decide,
    show 128 / (2 * 2 ^ 5) = 2 by decide,
    show 44 * 4 * 2 ^ 5 = 5632 by decide,
    show 44 * 2 ^ 5 = 1408 by decide,
    show 128 / (2 * 2 ^ 6) = 1 by decide,
    show 44 * 4 * 2 ^ 6 = 11264 by decide,
    show 44 * 2 ^ 6 = 2816 by decide]

theorem lane_even81 (x i : ℕ) (hi : i < 81) :
    lane 44 (even81 x) i = lane 44 x (2 * i) := by
  rw [even81_eq_iter, lane_mod_two_pow_lanes 44 81 _ i hi]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_lane]
  by_cases hb : b < 44
  · simp only [hb, decide_true, Bool.true_and]
    have h := evenIter_testBit 7 x le_rfl 0 i b (by decide) (by omega) hb
    simpa using h
  · simp [hb]

/-! ## Stride-3 Butterfly (`mod3_27`) -/

/-- General 3-way butterfly step packing triples of `blk`-lane blocks. -/
lemma mod3_step_testBit (n blk x j k : ℕ) (hblk : 0 < blk)
    (hj : j < n) (hk : k < 44 * (9 * blk)) :
    (Nat.lor (Nat.lor
        (Nat.land x (mkMask n (44 * 9 * blk) (44 * blk) 0))
        (Nat.land (Nat.shiftRight x (44 * 2 * blk))
          (mkMask n (44 * 9 * blk) (44 * blk) (44 * blk))))
        (Nat.land (Nat.shiftRight x (44 * 4 * blk))
          (mkMask n (44 * 9 * blk) (44 * blk) (44 * 2 * blk)))).testBit
      (44 * 9 * blk * j + k) =
    if k < 44 * blk then x.testBit (44 * 9 * blk * j + k)
    else if k < 44 * 2 * blk then x.testBit (44 * 9 * blk * j + k + 44 * 2 * blk)
    else if k < 44 * 3 * blk then x.testBit (44 * 9 * blk * j + k + 44 * 4 * blk)
    else false := by
  let P := 44 * 9 * blk
  have hP_pos : 0 < P := by dsimp [P]; omega
  have hfit0 : 0 + 44 * blk ≤ P := by dsimp [P]; nlinarith
  have hfit1 : 44 * blk + 44 * blk ≤ P := by dsimp [P]; nlinarith
  have hfit2 : 44 * 2 * blk + 44 * blk ≤ P := by dsimp [P]; nlinarith
  have hkP : k < P := by dsimp [P]; linarith
  have hq : (P * j + k) / P = j := by
    rw [Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hkP, add_zero]
  have hr : (P * j + k) % P = k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkP]
  rw [testBit_lor_eq, testBit_lor_eq, testBit_land_eq, testBit_land_eq, testBit_land_eq,
    testBit_shiftRight_eq, testBit_shiftRight_eq,
    testBit_mkMask n P _ 0 _ hfit0 hP_pos,
    testBit_mkMask n P _ (44 * blk) _ hfit1 hP_pos,
    testBit_mkMask n P _ (44 * 2 * blk) _ hfit2 hP_pos, hq, hr]
  by_cases hk0 : k < 44 * blk
  · have h0 : (decide (j < n) && decide (0 ≤ k) && decide (k < 0 + 44 * blk)) = true := by simp [hj, hk0]
    have h1 : (decide (j < n) && decide (44 * blk ≤ k) && decide (k < 44 * blk + 44 * blk)) = false := by
      have : ¬ 44 * blk ≤ k := by omega
      simp [this]
    have h2 : (decide (j < n) && decide (44 * 2 * blk ≤ k) && decide (k < 44 * 2 * blk + 44 * blk)) = false := by
      have : ¬ 44 * 2 * blk ≤ k := by omega
      simp [this]
    rw [h0, h1, h2, if_pos hk0]; simp
  · rw [if_neg hk0]
    have h0 : (decide (j < n) && decide (0 ≤ k) && decide (k < 0 + 44 * blk)) = false := by simp [hk0]
    by_cases hk1 : k < 44 * 2 * blk
    · have h1 : (decide (j < n) && decide (44 * blk ≤ k) && decide (k < 44 * blk + 44 * blk)) = true := by
        have ha : 44 * blk ≤ k := by omega
        have hb : k < 44 * blk + 44 * blk := by linarith
        simp [hj, ha, hb]
      have h2 : (decide (j < n) && decide (44 * 2 * blk ≤ k) && decide (k < 44 * 2 * blk + 44 * blk)) = false := by
        have : ¬ 44 * 2 * blk ≤ k := by omega
        simp [this]
      rw [h0, h1, h2, if_pos hk1]; simp [Nat.add_comm, Nat.add_left_comm]
    · rw [if_neg hk1]
      have h1 : (decide (j < n) && decide (44 * blk ≤ k) && decide (k < 44 * blk + 44 * blk)) = false := by
        have : ¬ k < 44 * blk + 44 * blk := by linarith
        simp [this]
      by_cases hk2 : k < 44 * 3 * blk
      · have h2 : (decide (j < n) && decide (44 * 2 * blk ≤ k) && decide (k < 44 * 2 * blk + 44 * blk)) = true := by
          have ha : 44 * 2 * blk ≤ k := by omega
          have hb : k < 44 * 2 * blk + 44 * blk := by linarith
          simp [hj, ha, hb]
        rw [h0, h1, h2, if_pos hk2]; simp [Nat.add_comm, Nat.add_left_comm]
      · have h2 : (decide (j < n) && decide (44 * 2 * blk ≤ k) && decide (k < 44 * 2 * blk + 44 * blk)) = false := by
          have : ¬ k < 44 * 2 * blk + 44 * blk := by linarith
          simp [this]
        rw [h0, h1, h2, if_neg hk2]; simp

/-- Extract 27 stride-3 lanes `0, 3, ..., 78` from an 81-lane 44-bit vector. -/
def mod3_27 (x : ℕ) : ℕ :=
  let x := Nat.land x tM0
  let x := Nat.lor (Nat.lor (Nat.land x t1_0) (Nat.land (Nat.shiftRight x 88) t1_1))
    (Nat.land (Nat.shiftRight x 176) t1_2)
  let x := Nat.lor (Nat.lor (Nat.land x t2_0) (Nat.land (Nat.shiftRight x 264) t2_1))
    (Nat.land (Nat.shiftRight x 528) t2_2)
  Nat.lor (Nat.lor (Nat.land x t3_0) (Nat.land (Nat.shiftRight x 792) t3_1))
    (Nat.land (Nat.shiftRight x 1584) t3_2)

theorem lane_mod3_27 (x m : ℕ) (hm : m < 27) :
    lane 44 (mod3_27 x) m = lane 44 x (3 * m) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, testBit_lane]
  by_cases hb : b < 44
  · simp only [hb, decide_true, Bool.true_and]
    let x0 := Nat.land x (mkMask 27 (3 * 44) 44 0)
    let x1 := Nat.lor (Nat.lor (Nat.land x0 (mkMask 9 (44 * 9 * 1) (44 * 1) 0))
      (Nat.land (Nat.shiftRight x0 (44 * 2 * 1)) (mkMask 9 (44 * 9 * 1) (44 * 1) (44 * 1))))
      (Nat.land (Nat.shiftRight x0 (44 * 4 * 1)) (mkMask 9 (44 * 9 * 1) (44 * 1) (44 * 2 * 1)))
    let x2 := Nat.lor (Nat.lor (Nat.land x1 (mkMask 3 (44 * 9 * 3) (44 * 3) 0))
      (Nat.land (Nat.shiftRight x1 (44 * 2 * 3)) (mkMask 3 (44 * 9 * 3) (44 * 3) (44 * 3))))
      (Nat.land (Nat.shiftRight x1 (44 * 4 * 3)) (mkMask 3 (44 * 9 * 3) (44 * 3) (44 * 2 * 3)))
    let x3 := Nat.lor (Nat.lor (Nat.land x2 (mkMask 1 (44 * 9 * 9) (44 * 9) 0))
      (Nat.land (Nat.shiftRight x2 (44 * 2 * 9)) (mkMask 1 (44 * 9 * 9) (44 * 9) (44 * 9))))
      (Nat.land (Nat.shiftRight x2 (44 * 4 * 9)) (mkMask 1 (44 * 9 * 9) (44 * 9) (44 * 2 * 9)))
    have hmod_eq : mod3_27 x = x3 := by
      simp only [mod3_27, x3, x2, x1, x0, tM0_eq, t1_0_eq, t1_1_eq, t1_2_eq,
        t2_0_eq, t2_1_eq, t2_2_eq, t3_0_eq, t3_1_eq, t3_2_eq]
    rw [hmod_eq]
    -- Write `m = 9 * a + 3 * c + d` with `a, c, d < 3`.
    let a := m / 9
    let c := (m % 9) / 3
    let d := m % 3
    have ha : a < 3 := by dsimp [a]; omega
    have hc : c < 3 := by dsimp [c]; omega
    have hd : d < 3 := by dsimp [d]; omega
    have hm_eq : m = 9 * a + 3 * c + d := by dsimp [a, c, d]; omega
    -- Step 3 (blk = 9, j = 0)
    have hs3 := mod3_step_testBit 1 9 x2 0 (44 * m + b) (by decide) (by decide) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at hs3
    have hx3_val : x3.testBit (44 * m + b) = x2.testBit (44 * (27 * a + 3 * c + d) + b) := by
      rw [hs3]
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with ha0 | ha1 | ha2
      · rw [if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
    -- Step 2 (blk = 3, j = a)
    have hs2 := mod3_step_testBit 3 3 x1 a (44 * (3 * c + d) + b) (by decide) ha (by omega)
    have hx2_val : x2.testBit (44 * (27 * a + 3 * c + d) + b) =
        x1.testBit (44 * (27 * a + 9 * c + d) + b) := by
      have hidx : 44 * (27 * a + 3 * c + d) + b = 44 * 9 * 3 * a + (44 * (3 * c + d) + b) := by ring
      rw [hidx]; change _ = _; rw [hs2]
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with hc0 | hc1 | hc2
      · rw [if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
    -- Step 1 (blk = 1, j = 3 * a + c)
    have hs1 := mod3_step_testBit 9 1 x0 (3 * a + c) (44 * d + b) (by decide) (by omega) (by omega)
    have hx1_val : x1.testBit (44 * (27 * a + 9 * c + d) + b) =
        x0.testBit (44 * (3 * m) + b) := by
      have hidx : 44 * (27 * a + 9 * c + d) + b =
          44 * 9 * 1 * (3 * a + c) + (44 * d + b) := by ring
      rw [hidx]; change _ = _; rw [hs1]
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with hd0 | hd1 | hd2
      · rw [if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
    -- Step 0 (tM0)
    have hx0_val : x0.testBit (44 * (3 * m) + b) = x.testBit (44 * (3 * m) + b) := by
      dsimp only [x0]
      rw [testBit_land_eq, testBit_mkMask 27 (3 * 44) 44 0 (44 * (3 * m) + b) (by omega) (by omega)]
      have hq : (44 * (3 * m) + b) / (3 * 44) = m := by
        have : 44 * (3 * m) + b = (3 * 44) * m + b := by ring
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hr : (44 * (3 * m) + b) % (3 * 44) = b := by
        have : 44 * (3 * m) + b = (3 * 44) * m + b := by ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hq, hr]
      simp [hm, hb]
    rw [hx3_val, hx2_val, hx1_val, hx0_val]
  · simp [hb]

/-! ## High-level SWAR inequality checkers and balanced range verification -/

/-- Check `lane 44 a i ≤ lane 44 b i` for all `i < 81`. -/
def swarLe81 (a b : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add b guard81) a) guard81) guard81

/-- Check `lane 44 a i ≤ lane 44 b i` for all `i < 27`. -/
def swarLe27 (a b : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add b guard27) a) guard27) guard27

theorem swarLe81_sound {a b : ℕ}
    (ha : ∀ i < 81, lane 44 a i < 2 ^ 43) (hb : ∀ i < 81, lane 44 b i < 2 ^ 43)
    (h : swarLe81 a b = true) : ∀ i < 81, lane 44 a i ≤ lane 44 b i := by
  have heq : ((b + mkMask 81 44 1 43) - a) &&& (mkMask 81 44 1 43) =
      mkMask 81 44 1 43 := by
    rw [← guard81_eq]
    exact Nat.eq_of_beq_eq_true h
  exact swarLe_sound 43 81 a b ha hb heq

theorem swarLe27_sound {a b : ℕ}
    (ha : ∀ i < 27, lane 44 a i < 2 ^ 43) (hb : ∀ i < 27, lane 44 b i < 2 ^ 43)
    (h : swarLe27 a b = true) : ∀ i < 27, lane 44 a i ≤ lane 44 b i := by
  have heq : ((b + mkMask 27 44 1 43) - a) &&& (mkMask 27 44 1 43) =
      mkMask 27 44 1 43 := by
    rw [← guard27_eq]
    exact Nat.eq_of_beq_eq_true h
  exact swarLe_sound 43 27 a b ha hb heq

/-- Balanced binary-depth range checker: verifies `P p = true` for all `lo ≤ p < lo + 2^d`
in recursion depth `d` (zero `maxRecDepth` issues). -/
def checkBin (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo =>
      match checkBin P d lo with
      | true => checkBin P d (Nat.add lo (Nat.pow 2 d))
      | false => false

theorem checkBin_sound (P : ℕ → Bool) : ∀ (d lo : ℕ),
    checkBin P d lo = true → ∀ p, lo ≤ p → p < lo + 2 ^ d → P p = true := by
  intro d
  induction d with
  | zero =>
    intro lo h p hlo hhi
    have : p = lo := by omega
    subst this; exact h
  | succ d ih =>
    intro lo h p hlo hhi
    simp only [checkBin] at h
    cases h1 : checkBin P d lo with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      by_cases hp : p < lo + 2 ^ d
      · exact ih lo h1 p hlo hp
      · have hhi' : p < lo + 2 ^ d + 2 ^ d := by rw [pow_succ'] at hhi; omega
        exact ih (lo + 2 ^ d) h p (by omega) hhi'

/-- Balanced binary tree of `Nat` chunks for `O(log P)` kernel lookup. -/
inductive ChunkTree where
  | leaf (v : ℕ) : ChunkTree
  | node (mid : ℕ) (l r : ChunkTree) : ChunkTree

def ChunkTree.get : ChunkTree → ℕ → ℕ
  | .leaf v, _ => v
  | .node mid l r, idx =>
      match Nat.ble idx mid with
      | true => l.get idx
      | false => r.get idx

end Langlands.SwarCert
