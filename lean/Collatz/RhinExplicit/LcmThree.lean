/-
Sylvester-multinomial lemmas copied (with `private` removed, namespace changed)
from `Collatz/PositiveDensityArchive/Erdos1135/NumberTheory/Rhin/LcmGrowth.lean`,
itself ported from ProofAtlas positive-original snapshot 84c8dc7727b8
(Apache-2.0; see Collatz/PositiveDensityArchive/LICENSE).  The archive file is
not edited; its declarations are private, so they are restated here.
-/
import Collatz.PositiveDensityArchive.Erdos1135.NumberTheory.Rhin.RangeLCM
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum

/-!
# `lcm(1, ..., n) ≤ 3^n` for every `n`, kernel-checked

The ported Rhin construction (`exists_rangeLCM_le_const_mul_three_pow`) proves
`rangeLCM n ≤ K * 3^n` with the existential prefactor
`K = 1 + ∑_{i < 993300} rangeLCM i`.  This module removes the prefactor:

* `sylvester_contraction_slack`: for `n ≥ 1806`, with `q = n / 1806`, the
  Sylvester multinomial satisfies `M(n) * 3^r(n) * 3^t ≤ 3^n` whenever
  `t + 17 ≤ 23 q`.  Writing `n = 1806 q + s`, every floor part is exact
  (`n / 2 = 903 q + s / 2`, ...), the weight factors as `block^q * W(s)`, and the
  only numerical input is the residual table
  `602^s * 3^r(s) ≤ 3^17 * W(s)` for `s < 1806` (`decide +kernel`).
* `rangeLCM_le_three_pow_of_lt`: a kernel table `rangeLCM i ≤ 3^i` for
  `i ≤ 1806`, computed with `Nat.lcm` along `rangeLCM (i+1) = lcm (rangeLCM i) (i+1)`.
* `rangeLCM_le_three_pow`: strong induction joining the two.

This is Hanson's 1972 bound `lcm(1..n) < 3^n` (Canad. Math. Bull. 15, Thm 1)
in the Sylvester-multinomial form the port already formalises; the table
replaces the port's coarse `602^1805 ≤ 3^(6*1805)` step that forced the
threshold `993300`.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin
open scoped BigOperators Nat

def sylvesterPart2 (n : ℕ) : ℕ := n / 2
def sylvesterPart3 (n : ℕ) : ℕ := n / 3
def sylvesterPart7 (n : ℕ) : ℕ := n / 7
def sylvesterPart43 (n : ℕ) : ℕ := n / 43

def sylvesterRemainder (n : ℕ) : ℕ :=
  n - (sylvesterPart2 n + sylvesterPart3 n +
    sylvesterPart7 n + sylvesterPart43 n)

/-- The five-part multinomial coefficient, written as four successive
binomial choices. -/
def sylvesterMultinomial (n : ℕ) : ℕ :=
  let a := sylvesterPart2 n
  let b := sylvesterPart3 n
  let c := sylvesterPart7 n
  let d := sylvesterPart43 n
  n.choose a * (n - a).choose b * (n - a - b).choose c *
    (n - a - b - c).choose d

theorem sylvester_parts_sum_le (n : ℕ) :
    sylvesterPart2 n + sylvesterPart3 n +
        sylvesterPart7 n + sylvesterPart43 n ≤ n := by
  have h2 := Nat.div_mul_le_self n 2
  have h3 := Nat.div_mul_le_self n 3
  have h7 := Nat.div_mul_le_self n 7
  have h43 := Nat.div_mul_le_self n 43
  unfold sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  omega

/-- The reciprocal sum `1/2 + 1/3 + 1/7 + 1/43 = 1805/1806`
is strictly below one. -/
theorem sylvester_parts_sum_lt {n : ℕ} (hn : 0 < n) :
    sylvesterPart2 n + sylvesterPart3 n +
        sylvesterPart7 n + sylvesterPart43 n < n := by
  have h2 := Nat.div_mul_le_self n 2
  have h3 := Nat.div_mul_le_self n 3
  have h7 := Nat.div_mul_le_self n 7
  have h43 := Nat.div_mul_le_self n 43
  unfold sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  omega

theorem choose_weighted_term_le_add_pow
    (n k x y : ℕ) (hk : k ≤ n) :
    n.choose k * x ^ k * y ^ (n - k) ≤ (x + y) ^ n := by
  have hkMem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hTerm :
      x ^ k * y ^ (n - k) * n.choose k ≤
        ∑ m ∈ Finset.range (n + 1), x ^ m * y ^ (n - m) * n.choose m := by
    exact Finset.single_le_sum
      (f := fun m ↦ x ^ m * y ^ (n - m) * n.choose m)
      (fun _ _ ↦ Nat.zero_le _) hkMem
  calc
    n.choose k * x ^ k * y ^ (n - k) =
        x ^ k * y ^ (n - k) * n.choose k := by ac_rfl
    _ ≤ ∑ m ∈ Finset.range (n + 1),
        x ^ m * y ^ (n - m) * n.choose m := hTerm
    _ = (x + y) ^ n := (add_pow x y n).symm

/-- Exact weighted multinomial estimate associated to
`(903,602,258,42,1) / 1806`. -/
theorem sylvesterMultinomial_weighted_le (n : ℕ) :
    sylvesterMultinomial n *
        903 ^ sylvesterPart2 n *
        602 ^ sylvesterPart3 n *
        258 ^ sylvesterPart7 n *
        42 ^ sylvesterPart43 n ≤
      1806 ^ n := by
  let a := sylvesterPart2 n
  let b := sylvesterPart3 n
  let c := sylvesterPart7 n
  let d := sylvesterPart43 n
  have hsum : a + b + c + d ≤ n := by
    simpa only [a, b, c, d] using sylvester_parts_sum_le n
  have ha : a ≤ n := by omega
  have hb : b ≤ n - a := by omega
  have hc : c ≤ n - a - b := by omega
  have hd : d ≤ n - a - b - c := by omega
  have h1 := choose_weighted_term_le_add_pow n a 903 903 ha
  have h2 := choose_weighted_term_le_add_pow (n - a) b 602 301 hb
  have h3 := choose_weighted_term_le_add_pow (n - a - b) c 258 43 hc
  have h4 := choose_weighted_term_le_add_pow (n - a - b - c) d 42 1 hd
  norm_num only at h1 h2 h3 h4
  have h12 :
      n.choose a * (n - a).choose b *
          903 ^ a * 602 ^ b * 301 ^ (n - a - b) ≤
        1806 ^ n := by
    calc
      n.choose a * (n - a).choose b *
            903 ^ a * 602 ^ b * 301 ^ (n - a - b) =
          (n.choose a * 903 ^ a) *
            ((n - a).choose b * 602 ^ b * 301 ^ (n - a - b)) := by ac_rfl
      _ ≤ (n.choose a * 903 ^ a) * 903 ^ (n - a) :=
        Nat.mul_le_mul_left _ h2
      _ = n.choose a * 903 ^ a * 903 ^ (n - a) := by ac_rfl
      _ ≤ 1806 ^ n := h1
  have h123 :
      n.choose a * (n - a).choose b * (n - a - b).choose c *
          903 ^ a * 602 ^ b * 258 ^ c * 43 ^ (n - a - b - c) ≤
        1806 ^ n := by
    calc
      n.choose a * (n - a).choose b * (n - a - b).choose c *
            903 ^ a * 602 ^ b * 258 ^ c * 43 ^ (n - a - b - c) =
          (n.choose a * (n - a).choose b * 903 ^ a * 602 ^ b) *
            ((n - a - b).choose c * 258 ^ c * 43 ^ (n - a - b - c)) := by
              ac_rfl
      _ ≤ (n.choose a * (n - a).choose b * 903 ^ a * 602 ^ b) *
          301 ^ (n - a - b) := Nat.mul_le_mul_left _ h3
      _ = n.choose a * (n - a).choose b *
          903 ^ a * 602 ^ b * 301 ^ (n - a - b) := by ac_rfl
      _ ≤ 1806 ^ n := h12
  have h1234 :
      n.choose a * (n - a).choose b * (n - a - b).choose c *
          (n - a - b - c).choose d *
          903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d ≤
        1806 ^ n := by
    calc
      n.choose a * (n - a).choose b * (n - a - b).choose c *
            (n - a - b - c).choose d *
            903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d =
          (n.choose a * (n - a).choose b * (n - a - b).choose c *
            903 ^ a * 602 ^ b * 258 ^ c) *
            ((n - a - b - c).choose d * 42 ^ d * 1 ^
              (n - a - b - c - d)) := by
                simp only [one_pow, mul_one]
                ac_rfl
      _ ≤ (n.choose a * (n - a).choose b * (n - a - b).choose c *
            903 ^ a * 602 ^ b * 258 ^ c) *
          43 ^ (n - a - b - c) := Nat.mul_le_mul_left _ h4
      _ = n.choose a * (n - a).choose b * (n - a - b).choose c *
          903 ^ a * 602 ^ b * 258 ^ c * 43 ^ (n - a - b - c) := by ac_rfl
      _ ≤ 1806 ^ n := h123
  simpa only [sylvesterMultinomial, a, b, c, d, sylvesterPart2,
    sylvesterPart3, sylvesterPart7, sylvesterPart43, mul_assoc] using h1234

/-- The five Sylvester parts, including the remainder, form an exact
partition of `n`. -/
theorem sylvester_parts_add_remainder (n : ℕ) :
    sylvesterPart2 n + sylvesterPart3 n + sylvesterPart7 n +
        sylvesterPart43 n + sylvesterRemainder n = n := by
  have h := sylvester_parts_sum_le n
  unfold sylvesterRemainder
  omega

theorem sylvesterMultinomial_pos (n : ℕ) :
    0 < sylvesterMultinomial n := by
  let a := sylvesterPart2 n
  let b := sylvesterPart3 n
  let c := sylvesterPart7 n
  let d := sylvesterPart43 n
  have hsum : a + b + c + d ≤ n := by
    simpa only [a, b, c, d] using sylvester_parts_sum_le n
  have ha : a ≤ n := by omega
  have hb : b ≤ n - a := by omega
  have hc : c ≤ n - a - b := by omega
  have hd : d ≤ n - a - b - c := by omega
  simp only [sylvesterMultinomial]
  exact mul_pos (mul_pos (mul_pos (Nat.choose_pos ha) (Nat.choose_pos hb))
    (Nat.choose_pos hc)) (Nat.choose_pos hd)

/-- Factorial identity for the successive-binomial presentation of the
five-part multinomial coefficient. -/
theorem sylvesterMultinomial_mul_factorials (n : ℕ) :
    sylvesterMultinomial n *
          (sylvesterPart2 n) ! * (sylvesterPart3 n) ! *
          (sylvesterPart7 n) ! * (sylvesterPart43 n) ! *
          (sylvesterRemainder n) ! =
      n ! := by
  let a := sylvesterPart2 n
  let b := sylvesterPart3 n
  let c := sylvesterPart7 n
  let d := sylvesterPart43 n
  let r := sylvesterRemainder n
  have hsum : a + b + c + d ≤ n := by
    simpa only [a, b, c, d] using sylvester_parts_sum_le n
  have ha : a ≤ n := by omega
  have hb : b ≤ n - a := by omega
  have hc : c ≤ n - a - b := by omega
  have hd : d ≤ n - a - b - c := by omega
  have hr : r = n - a - b - c - d := by
    have hpartition := sylvester_parts_add_remainder n
    dsimp only [a, b, c, d, r] at hpartition ⊢
    omega
  have h1 := Nat.choose_mul_factorial_mul_factorial ha
  have h2 := Nat.choose_mul_factorial_mul_factorial hb
  have h3 := Nat.choose_mul_factorial_mul_factorial hc
  have h4 := Nat.choose_mul_factorial_mul_factorial hd
  dsimp only [sylvesterMultinomial, a, b, c, d, r]
  rw [show sylvesterRemainder n = n - a - b - c - d by
    simpa only [r] using hr]
  calc
    (n.choose a * (n - a).choose b * (n - a - b).choose c *
          (n - a - b - c).choose d) * a ! * b ! * c ! * d ! *
          (n - a - b - c - d)! =
        (n.choose a * a !) *
          ((n - a).choose b * b ! *
            ((n - a - b).choose c * c ! *
              ((n - a - b - c).choose d * d ! *
                (n - a - b - c - d)!))) := by ac_rfl
    _ = (n.choose a * a !) *
          ((n - a).choose b * b ! *
            ((n - a - b).choose c * c ! * (n - a - b - c)!)) := by rw [h4]
    _ = (n.choose a * a !) *
          ((n - a).choose b * b ! * (n - a - b)!) := by rw [h3]
    _ = n.choose a * a ! * (n - a)! := by rw [h2]
    _ = n ! := h1

/-- Prime-adic form of the multinomial factorial identity. -/
theorem factorization_sylvesterMultinomial_add_parts (n p : ℕ) :
    (sylvesterMultinomial n).factorization p +
          ((sylvesterPart2 n)!).factorization p +
          ((sylvesterPart3 n)!).factorization p +
          ((sylvesterPart7 n)!).factorization p +
          ((sylvesterPart43 n)!).factorization p +
          ((sylvesterRemainder n)!).factorization p =
      (n !).factorization p := by
  have h := congrArg (fun x : ℕ ↦ x.factorization p)
    (sylvesterMultinomial_mul_factorials n)
  have hM : sylvesterMultinomial n ≠ 0 := (sylvesterMultinomial_pos n).ne'
  have h2 : (sylvesterPart2 n)! ≠ 0 := Nat.factorial_ne_zero _
  have h3 : (sylvesterPart3 n)! ≠ 0 := Nat.factorial_ne_zero _
  have h7 : (sylvesterPart7 n)! ≠ 0 := Nat.factorial_ne_zero _
  have h43 : (sylvesterPart43 n)! ≠ 0 := Nat.factorial_ne_zero _
  have hR : (sylvesterRemainder n)! ≠ 0 := Nat.factorial_ne_zero _
  have hM2 := mul_ne_zero hM h2
  have hM23 := mul_ne_zero hM2 h3
  have hM237 := mul_ne_zero hM23 h7
  have hM23743 := mul_ne_zero hM237 h43
  rw [Nat.factorization_mul hM23743 hR,
    Nat.factorization_mul hM237 h43,
    Nat.factorization_mul hM23 h7,
    Nat.factorization_mul hM2 h3,
    Nat.factorization_mul hM h2] at h
  simpa only [Finsupp.coe_add, Pi.add_apply, add_assoc] using h

/-- At every divisor scale `t ≤ n` above the fifth remainder part, the
Sylvester floor gap contributes at least one. -/
theorem sylvester_floor_gap_pos (n t : ℕ) (ht : 0 < t)
    (htn : t ≤ n) (hRemainder : sylvesterRemainder n < t) :
    sylvesterPart2 n / t + sylvesterPart3 n / t +
          sylvesterPart7 n / t + sylvesterPart43 n / t +
          sylvesterRemainder n / t <
      n / t := by
  have hx : 0 < n / t := Nat.div_pos htn ht
  have hStrict := sylvester_parts_sum_lt hx
  have hRemainderZero : sylvesterRemainder n / t = 0 :=
    Nat.div_eq_of_lt hRemainder
  simp only [sylvesterPart2, sylvesterPart3, sylvesterPart7,
    sylvesterPart43, Nat.div_div_eq_div_mul] at hStrict ⊢
  rw [hRemainderZero]
  simp only [add_zero]
  convert hStrict using 1 ; simp only [mul_comm]

/-- Division is subadditive across the exact five-part partition. -/
theorem sylvester_floor_parts_le (n t : ℕ) :
    sylvesterPart2 n / t + sylvesterPart3 n / t +
          sylvesterPart7 n / t + sylvesterPart43 n / t +
          sylvesterRemainder n / t ≤
      n / t := by
  have h23 := @Nat.div_add_div_le_add_div (sylvesterPart2 n) (sylvesterPart3 n) t
  have h237 := @Nat.div_add_div_le_add_div
    (sylvesterPart2 n + sylvesterPart3 n) (sylvesterPart7 n) t
  have h23743 := @Nat.div_add_div_le_add_div
    (sylvesterPart2 n + sylvesterPart3 n + sylvesterPart7 n)
    (sylvesterPart43 n) t
  have hAll := @Nat.div_add_div_le_add_div
    (sylvesterPart2 n + sylvesterPart3 n + sylvesterPart7 n +
      sylvesterPart43 n) (sylvesterRemainder n) t
  rw [sylvester_parts_add_remainder] at hAll
  omega

/-- The Sylvester multinomial supplies every prime-adic exponent above the
remainder's logarithmic range. -/
theorem exponent_le_factorization_sylvesterMultinomial_add_log
    {n p e : ℕ} (hp : p.Prime) (hpow : p ^ e ≤ n) :
    e ≤ (sylvesterMultinomial n).factorization p +
      Nat.log p (sylvesterRemainder n) := by
  classical
  let B := Nat.log p n + 1
  let S := Finset.Ico 1 B
  let T := Finset.Icc (Nat.log p (sylvesterRemainder n) + 1) e
  have heLog : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpow
  have hTS : T ⊆ S := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    apply Finset.mem_Ico.mpr
    dsimp only [T, S, B] at hi' ⊢
    omega
  have hPoint : ∀ i ∈ S,
      (sylvesterPart2 n / p ^ i + sylvesterPart3 n / p ^ i +
          sylvesterPart7 n / p ^ i + sylvesterPart43 n / p ^ i +
          sylvesterRemainder n / p ^ i) +
          (if i ∈ T then 1 else 0) ≤
        n / p ^ i := by
    intro i hiS
    by_cases hiT : i ∈ T
    · have hiBounds := Finset.mem_Icc.mp hiT
      have hiLe : i ≤ e := hiBounds.2
      have hpiLe : p ^ i ≤ n :=
        (Nat.pow_le_pow_right hp.pos hiLe).trans hpow
      have hRemainderPow : sylvesterRemainder n < p ^ i := by
        have hBase := Nat.lt_pow_succ_log_self hp.one_lt (sylvesterRemainder n)
        have hPowerMono :
            p ^ (Nat.log p (sylvesterRemainder n) + 1) ≤ p ^ i :=
          Nat.pow_le_pow_right hp.pos hiBounds.1
        exact hBase.trans_le hPowerMono
      have hStrict := sylvester_floor_gap_pos n (p ^ i)
        (Nat.pow_pos hp.pos) hpiLe hRemainderPow
      simp only [hiT, if_true]
      omega
    · have hWeak := sylvester_floor_parts_le n (p ^ i)
      simpa only [hiT, if_false, add_zero] using hWeak
  have hSum := Finset.sum_le_sum hPoint
  have hFilter : {i ∈ S | i ∈ T} = T := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun hi ↦ hi.2
    · exact fun hi ↦ ⟨hTS hi, hi⟩
  have hSumExpanded :
      (∑ i ∈ S, sylvesterPart2 n / p ^ i) +
          (∑ i ∈ S, sylvesterPart3 n / p ^ i) +
          (∑ i ∈ S, sylvesterPart7 n / p ^ i) +
          (∑ i ∈ S, sylvesterPart43 n / p ^ i) +
          (∑ i ∈ S, sylvesterRemainder n / p ^ i) + T.card ≤
        ∑ i ∈ S, n / p ^ i := by
    simpa only [Finset.sum_add_distrib, Finset.sum_boole, hFilter,
      Nat.cast_id, add_assoc] using hSum
  have hFactorization := factorization_sylvesterMultinomial_add_parts n p
  have hPart2Log : Nat.log p (sylvesterPart2 n) < B := by
    have hle : sylvesterPart2 n ≤ n := by
      have h := sylvester_parts_sum_le n
      omega
    have hlog : Nat.log p (sylvesterPart2 n) ≤ Nat.log p n :=
      Nat.log_mono_right (b := p) hle
    dsimp only [B]
    omega
  have hPart3Log : Nat.log p (sylvesterPart3 n) < B := by
    have hle : sylvesterPart3 n ≤ n := by
      have h := sylvester_parts_sum_le n
      omega
    have hlog : Nat.log p (sylvesterPart3 n) ≤ Nat.log p n :=
      Nat.log_mono_right (b := p) hle
    dsimp only [B]
    omega
  have hPart7Log : Nat.log p (sylvesterPart7 n) < B := by
    have hle : sylvesterPart7 n ≤ n := by
      have h := sylvester_parts_sum_le n
      omega
    have hlog : Nat.log p (sylvesterPart7 n) ≤ Nat.log p n :=
      Nat.log_mono_right (b := p) hle
    dsimp only [B]
    omega
  have hPart43Log : Nat.log p (sylvesterPart43 n) < B := by
    have hle : sylvesterPart43 n ≤ n := by
      have h := sylvester_parts_sum_le n
      omega
    have hlog : Nat.log p (sylvesterPart43 n) ≤ Nat.log p n :=
      Nat.log_mono_right (b := p) hle
    dsimp only [B]
    omega
  have hRemainderLe : sylvesterRemainder n ≤ n := by
    have h := sylvester_parts_add_remainder n
    omega
  have hRemainderLog : Nat.log p (sylvesterRemainder n) < B := by
    have hlog : Nat.log p (sylvesterRemainder n) ≤ Nat.log p n :=
      Nat.log_mono_right (b := p) hRemainderLe
    dsimp only [B]
    omega
  have hnLog : Nat.log p n < B := by
    dsimp only [B]
    omega
  rw [Nat.factorization_factorial hp hPart2Log,
    Nat.factorization_factorial hp hPart3Log,
    Nat.factorization_factorial hp hPart7Log,
    Nat.factorization_factorial hp hPart43Log,
    Nat.factorization_factorial hp hRemainderLog,
    Nat.factorization_factorial hp hnLog] at hFactorization
  change _ ≤ _
  have hCard : T.card = e - Nat.log p (sylvesterRemainder n) := by
    dsimp only [T]
    rw [Nat.card_Icc]
    omega
  rw [hCard] at hSumExpanded
  dsimp only [S, B] at hSumExpanded hFactorization
  omega

theorem pow_log_dvd_rangeLCM (p r : ℕ) (hp : p.Prime) :
    p ^ Nat.log p r ∣ rangeLCM r := by
  by_cases hr : r = 0
  · subst r
    simp [rangeLCM]
  · apply Finset.dvd_lcm
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.one_le_pow _ _ hp.pos, Nat.pow_log_le_self p hr⟩

/-- Every prime power at most `n` divides the product of the Sylvester
multinomial and the smaller range LCM. -/
theorem prime_power_dvd_sylvesterMultinomial_mul_rangeLCM
    {n p e : ℕ} (hp : p.Prime) (hpow : p ^ e ≤ n) :
    p ^ e ∣ sylvesterMultinomial n * rangeLCM (sylvesterRemainder n) := by
  have hM : sylvesterMultinomial n ≠ 0 := (sylvesterMultinomial_pos n).ne'
  have hL : rangeLCM (sylvesterRemainder n) ≠ 0 := rangeLCM_ne_zero _
  have hLog :
      Nat.log p (sylvesterRemainder n) ≤
        (rangeLCM (sylvesterRemainder n)).factorization p :=
    (hp.pow_dvd_iff_le_factorization hL).mp
      (pow_log_dvd_rangeLCM p (sylvesterRemainder n) hp)
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hM hL),
    Nat.factorization_mul hM hL, Finsupp.coe_add, Pi.add_apply]
  exact (exponent_le_factorization_sylvesterMultinomial_add_log hp hpow).trans
    (Nat.add_le_add_left hLog _)

/-- Table-free Sylvester divisibility recurrence for the full range LCM. -/
theorem rangeLCM_dvd_sylvesterMultinomial_mul_rangeLCM (n : ℕ) :
    rangeLCM n ∣
      sylvesterMultinomial n * rangeLCM (sylvesterRemainder n) := by
  apply Finset.lcm_dvd
  intro k hk
  have hkBounds := Finset.mem_Icc.mp hk
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpk
  have hpke : p ^ e ≤ k := Nat.le_of_dvd (by omega) hpk
  exact prime_power_dvd_sylvesterMultinomial_mul_rangeLCM hp
    (hpke.trans hkBounds.2)

theorem rangeLCM_le_sylvesterMultinomial_mul_rangeLCM (n : ℕ) :
    rangeLCM n ≤
      sylvesterMultinomial n * rangeLCM (sylvesterRemainder n) :=
  Nat.le_of_dvd
    (mul_pos (sylvesterMultinomial_pos n) (rangeLCM_pos _))
    (rangeLCM_dvd_sylvesterMultinomial_mul_rangeLCM n)

/-- Exact contraction behind the four-floor Sylvester multinomial after
cancelling common prime factors. -/
theorem sylvester_multinomial_block_contraction_reduced :
    2 ^ 904 * 7 ^ 259 * 43 ^ 43 < 3 ^ 1179 := by
  have hTwoBlock : (2 : ℕ) ^ 19 < 3 ^ 12 := by norm_num
  have hTwoTail : (2 : ℕ) ^ 11 < 3 ^ 7 := by norm_num
  have hSevenBlock : (7 : ℕ) ^ 22 < 3 ^ 39 := by norm_num
  have hSevenTail : (7 : ℕ) ^ 17 < 3 ^ 31 := by norm_num
  have hFortyThreeBlock : (43 : ℕ) ^ 7 < 3 ^ 24 := by norm_num
  have hFortyThreeTail : (43 : ℕ) < 3 ^ 4 := by norm_num
  have hTwo : (2 : ℕ) ^ 904 < 3 ^ 571 := by
    calc
      (2 : ℕ) ^ 904 = (2 ^ 19) ^ 47 * 2 ^ 11 := by
        rw [show 904 = 19 * 47 + 11 by norm_num, pow_add, pow_mul]
      _ < (3 ^ 12) ^ 47 * 3 ^ 7 := by gcongr
      _ = 3 ^ 571 := by
        rw [← pow_mul, ← pow_add]
  have hSeven : (7 : ℕ) ^ 259 < 3 ^ 460 := by
    calc
      (7 : ℕ) ^ 259 = (7 ^ 22) ^ 11 * 7 ^ 17 := by
        rw [show 259 = 22 * 11 + 17 by norm_num, pow_add, pow_mul]
      _ < (3 ^ 39) ^ 11 * 3 ^ 31 := by gcongr
      _ = 3 ^ 460 := by
        rw [← pow_mul, ← pow_add]
  have hFortyThree : (43 : ℕ) ^ 43 < 3 ^ 148 := by
    calc
      (43 : ℕ) ^ 43 = (43 ^ 7) ^ 6 * 43 := by
        rw [show 43 = 7 * 6 + 1 by norm_num, pow_add, pow_mul, pow_one]
      _ < (3 ^ 24) ^ 6 * 3 ^ 4 := by gcongr
      _ = 3 ^ 148 := by
        rw [← pow_mul, ← pow_add]
  have hTwoSeven :
      (2 : ℕ) ^ 904 * 7 ^ 259 < 3 ^ 571 * 3 ^ 460 :=
    Nat.mul_lt_mul_of_lt_of_lt hTwo hSeven
  have hAll :
      (2 : ℕ) ^ 904 * 7 ^ 259 * 43 ^ 43 <
        3 ^ 571 * 3 ^ 460 * 3 ^ 148 :=
    Nat.mul_lt_mul_of_lt_of_lt hTwoSeven hFortyThree
  calc
    2 ^ 904 * 7 ^ 259 * 43 ^ 43 < 3 ^ 571 * 3 ^ 460 * 3 ^ 148 := hAll
    _ = 3 ^ 1179 := by rw [← pow_add, ← pow_add]

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 2048 in
/-- The uncancelled weighted form consumed by the multinomial estimate. -/
theorem sylvester_multinomial_block_contraction :
    3 ^ 24 * 602 ^ 1806 <
      903 ^ 903 * 602 ^ 602 * 258 ^ 258 * 42 ^ 42 := by
  let common : ℕ := 2 ^ 902 * 3 * 7 ^ 1547 * 43 ^ 1763
  have hCommon : 0 < common := by
    dsimp only [common]
    positivity
  have hReducedReserve :
      3 ^ 23 * (2 ^ 904 * 7 ^ 259 * 43 ^ 43) < 3 ^ 1202 := by
    calc
      3 ^ 23 * (2 ^ 904 * 7 ^ 259 * 43 ^ 43) < 3 ^ 23 * 3 ^ 1179 :=
        Nat.mul_lt_mul_of_pos_left
          sylvester_multinomial_block_contraction_reduced (by positivity)
      _ = 3 ^ 1202 := by rw [← pow_add]
  have hScaled := Nat.mul_lt_mul_of_pos_left hReducedReserve hCommon
  have hTwoNum : (2 : ℕ) ^ 1806 = 2 ^ 902 * 2 ^ 904 := by
    rw [← pow_add]
  have hSevenNum : (7 : ℕ) ^ 1806 = 7 ^ 1547 * 7 ^ 259 := by
    rw [← pow_add]
  have hFortyThreeNum : (43 : ℕ) ^ 1806 = 43 ^ 1763 * 43 ^ 43 := by
    rw [← pow_add]
  have hThreeNum : (3 : ℕ) ^ 24 = 3 * 3 ^ 23 := by
    rw [← pow_succ']
  have hLeft :
      3 ^ 24 * 602 ^ 1806 =
        common * (3 ^ 23 * (2 ^ 904 * 7 ^ 259 * 43 ^ 43)) := by
    rw [show (602 : ℕ) = (2 * 7) * 43 by norm_num, mul_pow, mul_pow,
      hTwoNum, hSevenNum, hFortyThreeNum, hThreeNum]
    dsimp only [common]
    ac_rfl
  have hTwoDen : (2 : ℕ) ^ 902 = 2 ^ 602 * 2 ^ 258 * 2 ^ 42 := by
    rw [← pow_add, ← pow_add]
  have hThreeDen : (3 : ℕ) * 3 ^ 1202 = 3 ^ 903 * 3 ^ 258 * 3 ^ 42 := by
    rw [← pow_add, ← pow_add, ← pow_succ']
  have hSevenDen : (7 : ℕ) ^ 1547 = 7 ^ 903 * 7 ^ 602 * 7 ^ 42 := by
    rw [← pow_add, ← pow_add]
  have hFortyThreeDen : (43 : ℕ) ^ 1763 =
      43 ^ 903 * 43 ^ 602 * 43 ^ 258 := by
    rw [← pow_add, ← pow_add]
  have hRight :
      common * 3 ^ 1202 =
        903 ^ 903 * 602 ^ 602 * 258 ^ 258 * 42 ^ 42 := by
    rw [show (903 : ℕ) = (3 * 7) * 43 by norm_num,
      show (602 : ℕ) = (2 * 7) * 43 by norm_num,
      show (258 : ℕ) = (2 * 3) * 43 by norm_num,
      show (42 : ℕ) = (2 * 3) * 7 by norm_num]
    simp only [mul_pow]
    dsimp only [common]
    rw [hTwoDen, hSevenDen, hFortyThreeDen]
    calc
      (2 ^ 602 * 2 ^ 258 * 2 ^ 42) * 3 *
          (7 ^ 903 * 7 ^ 602 * 7 ^ 42) *
          (43 ^ 903 * 43 ^ 602 * 43 ^ 258) * 3 ^ 1202 =
        (3 * 3 ^ 1202) *
          (2 ^ 602 * 2 ^ 258 * 2 ^ 42) *
          (7 ^ 903 * 7 ^ 602 * 7 ^ 42) *
          (43 ^ 903 * 43 ^ 602 * 43 ^ 258) := by ac_rfl
      _ = (3 ^ 903 * 3 ^ 258 * 3 ^ 42) *
          (2 ^ 602 * 2 ^ 258 * 2 ^ 42) *
          (7 ^ 903 * 7 ^ 602 * 7 ^ 42) *
          (43 ^ 903 * 43 ^ 602 * 43 ^ 258) := by rw [hThreeDen]
      _ = ((3 ^ 903 * 7 ^ 903) * 43 ^ 903) *
          ((2 ^ 602 * 7 ^ 602) * 43 ^ 602) *
          ((2 ^ 258 * 3 ^ 258) * 43 ^ 258) *
          ((2 ^ 42 * 3 ^ 42) * 7 ^ 42) := by ac_rfl
  calc
    3 ^ 24 * 602 ^ 1806 =
        common * (3 ^ 23 * (2 ^ 904 * 7 ^ 259 * 43 ^ 43)) := hLeft
    _ < common * 3 ^ 1202 := hScaled
    _ = 903 ^ 903 * 602 ^ 602 * 258 ^ 258 * 42 ^ 42 := hRight

/-- The weight in the five-part multinomial estimate. -/
def sylvesterWeight (n : ℕ) : ℕ :=
  903 ^ sylvesterPart2 n *
    602 ^ sylvesterPart3 n *
    258 ^ sylvesterPart7 n *
    42 ^ sylvesterPart43 n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The residual table: for every `s < 1806`,
`602^s * 3^r(s) ≤ 3^17 * W(s)`.  The largest exponent needed is `17`, at
`s = 41`.  Kernel evaluation on literals of at most about 17,000 bits. -/
theorem sylvester_residual_table :
    ∀ s : Fin 1806,
      602 ^ (s : ℕ) * 3 ^ sylvesterRemainder (s : ℕ) ≤
        3 ^ 17 * sylvesterWeight (s : ℕ) := by
  decide +kernel

/-- For `n = 1806 q + s` every Sylvester floor is exact. -/
theorem sylvester_parts_decompose (n : ℕ) :
    sylvesterPart2 n = 903 * (n / 1806) + sylvesterPart2 (n % 1806) ∧
      sylvesterPart3 n = 602 * (n / 1806) + sylvesterPart3 (n % 1806) ∧
      sylvesterPart7 n = 258 * (n / 1806) + sylvesterPart7 (n % 1806) ∧
      sylvesterPart43 n = 42 * (n / 1806) + sylvesterPart43 (n % 1806) := by
  unfold sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem sylvesterRemainder_decompose (n : ℕ) :
    sylvesterRemainder n = n / 1806 + sylvesterRemainder (n % 1806) := by
  obtain ⟨h2, h3, h7, h43⟩ := sylvester_parts_decompose n
  have hle := sylvester_parts_sum_le (n % 1806)
  have hmod := Nat.mod_add_div n 1806
  unfold sylvesterRemainder
  rw [h2, h3, h7, h43]
  omega

set_option exponentiation.threshold 2048 in
theorem sylvesterWeight_decompose (n : ℕ) :
    sylvesterWeight n =
      (903 ^ 903 * 602 ^ 602 * 258 ^ 258 * 42 ^ 42) ^ (n / 1806) *
        sylvesterWeight (n % 1806) := by
  obtain ⟨h2, h3, h7, h43⟩ := sylvester_parts_decompose n
  unfold sylvesterWeight
  rw [h2, h3, h7, h43]
  simp only [pow_add, pow_mul, mul_pow]
  ring

/-- Contraction with an explicit reserve: for `n ≥ 1806` and `t + 17 ≤ 23 q`
(`q = n / 1806`), `M(n) * 3^r(n) * 3^t ≤ 3^n`. -/
theorem sylvester_contraction_slack {n t : ℕ}
    (ht : t + 17 ≤ 23 * (n / 1806)) :
    sylvesterMultinomial n * 3 ^ sylvesterRemainder n * 3 ^ t ≤ 3 ^ n := by
  set q := n / 1806 with hq
  set s := n % 1806 with hs
  have hsLt : s < 1806 := Nat.mod_lt n (by norm_num)
  have hn : n = 1806 * q + s := by
    have := Nat.mod_add_div n 1806
    omega
  let block : ℕ := 903 ^ 903 * 602 ^ 602 * 258 ^ 258 * 42 ^ 42
  have hBlock : 3 ^ 24 * 602 ^ 1806 ≤ block :=
    Nat.le_of_lt sylvester_multinomial_block_contraction
  have hTable :
      602 ^ s * 3 ^ sylvesterRemainder s ≤ 3 ^ 17 * sylvesterWeight s :=
    sylvester_residual_table ⟨s, hsLt⟩
  have hR : sylvesterRemainder n = q + sylvesterRemainder s :=
    sylvesterRemainder_decompose n
  have hW : sylvesterWeight n = block ^ q * sylvesterWeight s :=
    sylvesterWeight_decompose n
  have hExp : q + 17 + t ≤ 24 * q := by omega
  have hScale :
      602 ^ n * (3 ^ sylvesterRemainder n * 3 ^ t) ≤ sylvesterWeight n := by
    calc
      602 ^ n * (3 ^ sylvesterRemainder n * 3 ^ t) =
          602 ^ (1806 * q) * (602 ^ s * 3 ^ sylvesterRemainder s) *
            3 ^ (q + t) := by
        rw [hR, hn]
        ring
      _ ≤ 602 ^ (1806 * q) * (3 ^ 17 * sylvesterWeight s) *
            3 ^ (q + t) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTable)
      _ = 602 ^ (1806 * q) * 3 ^ (q + 17 + t) * sylvesterWeight s := by
        ring
      _ ≤ 602 ^ (1806 * q) * 3 ^ (24 * q) * sylvesterWeight s :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hExp))
      _ = (3 ^ 24 * 602 ^ 1806) ^ q * sylvesterWeight s := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (602 ^ (1806 * q))]
      _ ≤ block ^ q * sylvesterWeight s :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBlock q)
      _ = sylvesterWeight n := hW.symm
  have hWeighted := sylvesterMultinomial_weighted_le n
  have hCombined :
      (sylvesterMultinomial n * 3 ^ sylvesterRemainder n * 3 ^ t) * 602 ^ n ≤
        3 ^ n * 602 ^ n := by
    calc
      (sylvesterMultinomial n * 3 ^ sylvesterRemainder n * 3 ^ t) * 602 ^ n =
          sylvesterMultinomial n *
            (602 ^ n * (3 ^ sylvesterRemainder n * 3 ^ t)) := by ring
      _ ≤ sylvesterMultinomial n * sylvesterWeight n :=
        Nat.mul_le_mul_left _ hScale
      _ ≤ 1806 ^ n := by
        simpa only [sylvesterWeight, mul_assoc] using hWeighted
      _ = 3 ^ n * 602 ^ n := by
        rw [show (1806 : ℕ) = 3 * 602 by norm_num, mul_pow]
  exact Nat.le_of_mul_le_mul_right hCombined (by positivity)

theorem sylvesterRemainder_lt_self' {n : ℕ} (hn : 2 ≤ n) :
    sylvesterRemainder n < n := by
  have hpartition := sylvester_parts_add_remainder n
  have hPart2 : 0 < sylvesterPart2 n := by
    unfold sylvesterPart2
    omega
  omega

/-! ### The base table `rangeLCM i ≤ 3^i` for `i ≤ 1806` -/

theorem rangeLCM_zero : rangeLCM 0 = 1 := by
  apply Nat.dvd_one.mp
  apply Finset.lcm_dvd
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  exfalso
  omega

theorem rangeLCM_succ (n : ℕ) :
    rangeLCM (n + 1) = Nat.lcm (rangeLCM n) (n + 1) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro k hk
    show k ∣ _
    have hk' := Finset.mem_Icc.mp hk
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact (denominator_dvd_rangeLCM (N := n) hk'.1 (by omega)).trans
        (Nat.dvd_lcm_left _ _)
    · have hkEq : k = n + 1 := by omega
      subst hkEq
      exact Nat.dvd_lcm_right _ _
  · apply Nat.lcm_dvd
    · apply Finset.lcm_dvd
      intro k hk
      show k ∣ _
      have hk' := Finset.mem_Icc.mp hk
      exact denominator_dvd_rangeLCM hk'.1 (by omega)
    · exact denominator_dvd_rangeLCM (by omega) le_rfl

/-- Running check: `acc` is the current `lcm(1..i)`; each step forms
`lcm(1..i+1)` and compares it with `3^(i+1)`.  Structural in the fuel. -/
def lcmThreeCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, i, acc =>
      decide (Nat.lcm acc (i + 1) ≤ 3 ^ (i + 1)) &&
        lcmThreeCheck fuel (i + 1) (Nat.lcm acc (i + 1))

theorem lcmThreeCheck_sound :
    ∀ fuel i, lcmThreeCheck fuel i (rangeLCM i) = true →
      ∀ j, i < j → j ≤ i + fuel → rangeLCM j ≤ 3 ^ j := by
  intro fuel
  induction fuel with
  | zero =>
      intro i _ j hij hji
      omega
  | succ fuel ih =>
      intro i h j hij hji
      simp only [lcmThreeCheck, ← rangeLCM_succ, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases Nat.lt_or_ge (i + 1) j with hlt | hge
      · exact ih (i + 1) h.2 j hlt (by omega)
      · have hjEq : j = i + 1 := by omega
        subst hjEq
        exact h.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Kernel evaluation of `lcm(1..i) ≤ 3^i` for every `i ≤ 1806`. -/
theorem lcmThreeCheck_1806 : lcmThreeCheck 1806 0 1 = true := by
  decide +kernel

theorem rangeLCM_le_three_pow_of_le {i : ℕ} (hi : i ≤ 1806) :
    rangeLCM i ≤ 3 ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [rangeLCM_zero]
    norm_num
  · have hCheck : lcmThreeCheck 1806 0 (rangeLCM 0) = true := by
      rw [rangeLCM_zero]
      exact lcmThreeCheck_1806
    exact lcmThreeCheck_sound 1806 0 hCheck i hpos (by omega)

/-! ### The global bound -/

/-- **Hanson's bound in kernel form**: `lcm(1, ..., n) ≤ 3^n` for every `n`. -/
theorem rangeLCM_le_three_pow (n : ℕ) : rangeLCM n ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n ≤ 1806
      · exact rangeLCM_le_three_pow_of_le hn
      · have hDesc : sylvesterRemainder n < n :=
          sylvesterRemainder_lt_self' (by omega)
        have hIH := ih _ hDesc
        have hContr :=
          sylvester_contraction_slack (n := n) (t := 0) (by omega)
        calc
          rangeLCM n ≤
              sylvesterMultinomial n * rangeLCM (sylvesterRemainder n) :=
            rangeLCM_le_sylvesterMultinomial_mul_rangeLCM n
          _ ≤ sylvesterMultinomial n * 3 ^ sylvesterRemainder n :=
            Nat.mul_le_mul_left _ hIH
          _ ≤ 3 ^ n := by simpa only [pow_zero, mul_one] using hContr

/-- The shape consumed by `literalRhinGroupedCertificate`: prefactor `K = 1`. -/
theorem rangeLCM_le_one_mul_three_pow (n : ℕ) : rangeLCM n ≤ 1 * 3 ^ n := by
  rw [one_mul]
  exact rangeLCM_le_three_pow n

/-- Above `1806`, `lcm(1..n)` sits a factor `3^(23 q - 17)` below `3^n`,
`q = n / 1806`.  Used for sharper explicit constants. -/
theorem rangeLCM_mul_three_pow_le {n t : ℕ} (hn : 1806 ≤ n)
    (ht : t + 17 ≤ 23 * (n / 1806)) :
    rangeLCM n * 3 ^ t ≤ 3 ^ n := by
  have hDesc : sylvesterRemainder n < n :=
    sylvesterRemainder_lt_self' (by omega)
  have hIH := rangeLCM_le_three_pow (sylvesterRemainder n)
  have hContr := sylvester_contraction_slack (n := n) (t := t) ht
  calc
    rangeLCM n * 3 ^ t ≤
        (sylvesterMultinomial n * rangeLCM (sylvesterRemainder n)) * 3 ^ t :=
      Nat.mul_le_mul_right _ (rangeLCM_le_sylvesterMultinomial_mul_rangeLCM n)
    _ ≤ (sylvesterMultinomial n * 3 ^ sylvesterRemainder n) * 3 ^ t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hIH)
    _ ≤ 3 ^ n := hContr

end RhinExplicit
end Collatz
