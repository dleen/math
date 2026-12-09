import Langlands.OpenCircuitDescent

/-!
# Pure-Integer Farey Power Gap, Verified Dyadic Certifier, Partial-Drop `FIRST` Descent (`r ≤ 5`), and Unconditional 5-Circuit Cycle Exclusion

This module upgrades `Langlands.OpenCircuitDescent` along four axes, all with **zero `sorry`**,
**zero `native_decide`**, **zero `Real.log` in certificates**, and **zero Barina import**:

1. **Pure-`ℕ` Farey Power Gap (`farey_power_gap`, `farey_normalized_gap`):**
   Given a unimodular Farey bracket `p_L / q_L < log₂ 3 < p_U / q_U` (`p_U * q_L = p_L * q_U + 1`,
   `2^p_L < 3^q_L`, `3^q_U < 2^p_U`) with `B < q_L + q_U`, every contracting integer pair
   `3^R < 2^K` with `1 ≤ R ≤ B` satisfies `3^R * 2^p_U ≤ 2^K * 3^q_U` and
   `(2^p_U - 3^q_U) * 2^K ≤ 2^p_U * (2^K - 3^R)`.
2. **Verified 256-Bit Outward-Rounded Dyadic Power-of-3 Certifier (`dyadicPow3Lo`, `dyadicPow3Hi`):**
   Structurally recursive pure-`ℕ` binary repeated squaring with exact invariants
   `lo.1 * 2^lo.2 ≤ 3^q * 2^256` and `3^q * 2^256 ≤ hi.1 * 2^hi.2` (valid for all `q < 2^fuel`),
   certifying `2^p_L < 3^q_L`, `3^q_U < 2^p_U`, and normalized gaps `1 - 3^q_U / 2^p_U` in
   milliseconds of kernel `decide` even for `q ~ 10^{20}`.
3. **Refined Open-Chain & Partial-Drop `FIRST` Arch Inequalities (`open_circuit_refined_partial_arch`,
   `open_circuit_partial_drop_arch`, `open_circuit_partial_drop_rhin_upper`):**
   Extends `open_circuit_arch` verbatim to ANY partial final coast `e ≤ circuitDrop n r`
   (covering the literal `FIRST` crossing state `2^e * circuitNext^[r] n`), and preserves
   the full per-bottom product `2^(S_r - e) * ∏ n_j < 3^K_r * ∏ (n_j + 1)` needed by the
   sorted-height envelope in `Langlands.ConditionalRunEnvelope`.
4. **Unconditional Partial-Drop `FIRST` Strict Descent for ALL `r ∈ {1, 2, 3, 4, 5}`
   (`open_circuit_first_descent_le_five`) & Unconditional 5-Circuit Cycle Exclusion
   (`no_le_five_circuit_cycle_syracuse`, `no_le_five_circuit_cycle_collatz`):**
   Using the pure-`ℕ` general-`r` tower (`2^(625 * K) ≤ (n + 1)^9881`), a 5-line dyadic Rhin
   cutoff (`K < 2^14 = 16384`), just **three** Farey pairs (`(50508/31867, 24727/15601)`,
   `(84/53, 401/253)`, `(84/53, 233/147)`) with **zero** lookup tables, and a 344-start
   partial-drop `FIRST` kernel census (`3 ≤ n ≤ 689`, odd).
-/

namespace Langlands
namespace FareyOpenDescent

open Langlands.SyracuseClockExcess
open Langlands.TwoTorusCircuit
open Langlands.SimonsTwoCircuit
open Langlands.OpenCircuitDescent

/-! ## Section 1: Pure-`ℕ` Farey Power Gap -/

/-- **Pure-`ℕ` Farey Power Gap:**
If `p_L / q_L < log₂ 3 < p_U / q_U` is a unimodular Farey bracket (`p_U * q_L = p_L * q_U + 1`,
`2^p_L < 3^q_L`, `3^q_U < 2^p_U`) with `B < q_L + q_U`, then every contracting pair
`3^R < 2^K` with `1 ≤ R ≤ B` satisfies `3^R * 2^p_U ≤ 2^K * 3^q_U`. -/
theorem farey_power_gap {pL qL pU qU B R K : ℕ}
    (hdet : pU * qL = pL * qU + 1)
    (hL : 2 ^ pL < 3 ^ qL)
    (hU : 3 ^ qU < 2 ^ pU)
    (hR1 : 1 ≤ R)
    (hRB : R ≤ B)
    (hsum : B < qL + qU)
    (hcon : 3 ^ R < 2 ^ K) :
    3 ^ R * 2 ^ pU ≤ 2 ^ K * 3 ^ qU := by
  have hqL_pos : 0 < qL := by
    by_contra h0
    have hq0 : qL = 0 := by omega
    subst hq0
    have : 1 ≤ 2 ^ pL := Nat.one_le_pow _ _ (by norm_num)
    simp only [pow_zero] at hL
    omega
  have hu_gt : R * pL < K * qL := by
    have h1 : 2 ^ (R * pL) < 3 ^ (R * qL) := by
      rw [mul_comm R pL, mul_comm R qL, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hL (by omega)
    have h2 : 3 ^ (R * qL) < 2 ^ (K * qL) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hcon (by omega)
    have h3 : 2 ^ (R * pL) < 2 ^ (K * qL) := lt_trans h1 h2
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
  have hv_le : R * pU ≤ K * qU := by
    by_contra hgt
    push Not at hgt
    have h1 : R * pU * qL = R * (pL * qU + 1) := by rw [mul_assoc, hdet]
    have hu1 : R * pL + 1 ≤ K * qL := hu_gt
    have hv1 : K * qU + 1 ≤ R * pU := hgt
    have h_R_ge : qL + qU ≤ R := by
      have hA : (K * qU + 1) * qL ≤ R * pU * qL := Nat.mul_le_mul_right qL hv1
      have hB : (R * pL + 1) * qU ≤ K * qL * qU := Nat.mul_le_mul_right qU hu1
      nlinarith
    omega
  let t : ℕ := K * qL - (R * pL + 1)
  let d : ℕ := K * qU - R * pU
  have ht_eq : K * qL = R * pL + (t + 1) := by omega
  have hd_eq : K * qU = R * pU + d := by omega
  have hK_id : K + d * pL = (t + 1) * pU := by
    have hmul : K * (pU * qL) = K * (pL * qU + 1) := by rw [hdet]
    nlinarith
  have hR_id : R + d * qL = (t + 1) * qU := by
    have hmul : R * (pU * qL) = R * (pL * qU + 1) := by rw [hdet]
    nlinarith
  have hpowU : 3 ^ (t * qU) ≤ 2 ^ (t * pU) := by
    rw [mul_comm t qU, mul_comm t pU, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hU.le t
  have hpowL : 2 ^ (d * pL) ≤ 3 ^ (d * qL) := by
    rw [mul_comm d pL, mul_comm d qL, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hL.le d
  have hscale :
      3 ^ (R + d * qL) * (2 ^ pU * 2 ^ (d * pL)) ≤
      2 ^ (K + d * pL) * (3 ^ qU * 3 ^ (d * qL)) := by
    rw [hR_id, hK_id]
    have hRsplit : (t + 1) * qU = qU + t * qU := by ring
    have hKsplit : (t + 1) * pU = pU + t * pU := by ring
    rw [hRsplit, hKsplit, pow_add, pow_add]
    calc
      (3 ^ qU * 3 ^ (t * qU)) * (2 ^ pU * 2 ^ (d * pL))
          = (3 ^ qU * 2 ^ pU) * (3 ^ (t * qU) * 2 ^ (d * pL)) := by ring
      _ ≤ (3 ^ qU * 2 ^ pU) * (2 ^ (t * pU) * 3 ^ (d * qL)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hpowU hpowL)
      _ = (2 ^ pU * 2 ^ (t * pU)) * (3 ^ qU * 3 ^ (d * qL)) := by ring
  have hcancel :
      (3 ^ R * 2 ^ pU) * (3 ^ (d * qL) * 2 ^ (d * pL)) ≤
      (2 ^ K * 3 ^ qU) * (3 ^ (d * qL) * 2 ^ (d * pL)) := by
    calc
      (3 ^ R * 2 ^ pU) * (3 ^ (d * qL) * 2 ^ (d * pL))
          = 3 ^ (R + d * qL) * (2 ^ pU * 2 ^ (d * pL)) := by rw [pow_add]; ring
      _ ≤ 2 ^ (K + d * pL) * (3 ^ qU * 3 ^ (d * qL)) := hscale
      _ = (2 ^ K * 3 ^ qU) * (3 ^ (d * qL) * 2 ^ (d * pL)) := by rw [pow_add]; ring
  have hpos : 0 < 3 ^ (d * qL) * 2 ^ (d * pL) := by positivity
  exact Nat.le_of_mul_le_mul_right hcancel hpos

/-- Normalized-gap form of `farey_power_gap`: `(2^p_U - 3^q_U) * 2^K ≤ 2^p_U * (2^K - 3^R)`. -/
theorem farey_normalized_gap {pL qL pU qU B R K : ℕ}
    (hdet : pU * qL = pL * qU + 1)
    (hL : 2 ^ pL < 3 ^ qL)
    (hU : 3 ^ qU < 2 ^ pU)
    (hR1 : 1 ≤ R)
    (hRB : R ≤ B)
    (hsum : B < qL + qU)
    (hcon : 3 ^ R < 2 ^ K) :
    (2 ^ pU - 3 ^ qU) * 2 ^ K ≤ 2 ^ pU * (2 ^ K - 3 ^ R) := by
  have hgap := farey_power_gap hdet hL hU hR1 hRB hsum hcon
  zify [hU.le, hcon.le]
  have hgapZ : (3 ^ R : ℤ) * (2 ^ pU : ℤ) ≤ (2 ^ K : ℤ) * (3 ^ qU : ℤ) := by exact_mod_cast hgap
  linarith

/-! ## Section 2: Structurally Recursive 256-Bit Outward-Rounded Dyadic Power-of-3 Certifier -/

/-- Mantissa precision (`256` fractional bits) for outward-rounded dyadic bounds on `3^q`. -/
def dyadicShift : ℕ := 256

/-- Unit mantissa `2^256`. -/
def dyadicOne : ℕ := 2 ^ dyadicShift

/-- Exact dyadic pair representing `3 = (3 * 2^255) * 2^1 / 2^256`. -/
def dyadicBase3 : ℕ × ℕ := (3 * 2 ^ (dyadicShift - 1), 1)

/-- Normalize a lower dyadic pair `(m, e)` representing `m * 2^e ≤ A * 2^256`. -/
def dyadicNormLo : ℕ × ℕ → ℕ × ℕ
  | (m, e) => if 2 * dyadicOne ≤ m then (m / 2, e + 1) else (m, e)

/-- Normalize an upper dyadic pair `(m, e)` representing `A * 2^256 ≤ m * 2^e`. -/
def dyadicNormHi : ℕ × ℕ → ℕ × ℕ
  | (m, e) => if 2 * dyadicOne ≤ m then ((m + 1) / 2, e + 1) else (m, e)

/-- Downward-rounded multiplication of two lower dyadic bounds. -/
def dyadicMulLo : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | (am, ae), (bm, be) => dyadicNormLo ((am * bm) / dyadicOne, ae + be)

/-- Upward-rounded multiplication of two upper dyadic bounds. -/
def dyadicMulHi : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | (am, ae), (bm, be) => dyadicNormHi ((am * bm + dyadicOne - 1) / dyadicOne, ae + be)

/-- Single-evaluation downward-rounded squaring (prevents call-by-name blowup in kernel `decide`). -/
def dyadicSqLo : ℕ × ℕ → ℕ × ℕ
  | (m, e) => dyadicNormLo ((m * m) / dyadicOne, e + e)

/-- Single-evaluation upward-rounded squaring (prevents call-by-name blowup in kernel `decide`). -/
def dyadicSqHi : ℕ × ℕ → ℕ × ℕ
  | (m, e) => dyadicNormHi ((m * m + dyadicOne - 1) / dyadicOne, e + e)

/-- Structurally recursive binary repeated-squaring lower bound for `3^q` (`q < 2^fuel`). -/
def dyadicPow3Lo : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (dyadicOne, 0)
  | fuel + 1, q =>
      if q == 0 then (dyadicOne, 0)
      else if q % 2 == 0 then dyadicSqLo (dyadicPow3Lo fuel (q / 2))
      else dyadicMulLo (dyadicSqLo (dyadicPow3Lo fuel (q / 2))) dyadicBase3

/-- Structurally recursive binary repeated-squaring upper bound for `3^q` (`q < 2^fuel`). -/
def dyadicPow3Hi : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (dyadicOne, 0)
  | fuel + 1, q =>
      if q == 0 then (dyadicOne, 0)
      else if q % 2 == 0 then dyadicSqHi (dyadicPow3Hi fuel (q / 2))
      else dyadicMulHi (dyadicSqHi (dyadicPow3Hi fuel (q / 2))) dyadicBase3

private theorem dyadicNormLo_le (p : ℕ × ℕ) :
    (dyadicNormLo p).1 * 2 ^ (dyadicNormLo p).2 ≤ p.1 * 2 ^ p.2 := by
  rcases p with ⟨m, e⟩
  dsimp only [dyadicNormLo]
  split_ifs
  · rw [pow_succ']
    calc (m / 2) * (2 * 2 ^ e) = (2 * (m / 2)) * 2 ^ e := by ring
      _ ≤ m * 2 ^ e := Nat.mul_le_mul_right _ (Nat.mul_div_le m 2)
  · exact le_rfl

private theorem dyadicNormHi_ge (p : ℕ × ℕ) :
    p.1 * 2 ^ p.2 ≤ (dyadicNormHi p).1 * 2 ^ (dyadicNormHi p).2 := by
  rcases p with ⟨m, e⟩
  dsimp only [dyadicNormHi]
  split_ifs
  · rw [pow_succ']
    have h2 : m ≤ 2 * ((m + 1) / 2) := by omega
    calc m * 2 ^ e ≤ (2 * ((m + 1) / 2)) * 2 ^ e := Nat.mul_le_mul_right _ h2
      _ = ((m + 1) / 2) * (2 * 2 ^ e) := by ring
  · exact le_rfl

private theorem dyadicSqLo_eq (a : ℕ × ℕ) : dyadicSqLo a = dyadicMulLo a a := by
  rcases a with ⟨m, e⟩; rfl

private theorem dyadicSqHi_eq (a : ℕ × ℕ) : dyadicSqHi a = dyadicMulHi a a := by
  rcases a with ⟨m, e⟩; rfl

private theorem dyadicMulLo_spec {a b : ℕ × ℕ} {A B : ℕ}
    (ha : a.1 * 2 ^ a.2 ≤ A * dyadicOne) (hb : b.1 * 2 ^ b.2 ≤ B * dyadicOne) :
    (dyadicMulLo a b).1 * 2 ^ (dyadicMulLo a b).2 ≤ (A * B) * dyadicOne := by
  rcases a with ⟨am, ae⟩; rcases b with ⟨bm, be⟩
  unfold dyadicMulLo
  refine (dyadicNormLo_le _).trans ?_
  have h1pos : 0 < dyadicOne := by unfold dyadicOne dyadicShift; positivity
  have hmul :
      ((am * bm) / dyadicOne * 2 ^ (ae + be)) * dyadicOne ≤
      ((A * B) * dyadicOne) * dyadicOne := by
    calc
      ((am * bm) / dyadicOne * 2 ^ (ae + be)) * dyadicOne
          = ((am * bm) / dyadicOne * dyadicOne) * 2 ^ (ae + be) := by ring
      _ ≤ (am * bm) * 2 ^ (ae + be) :=
            Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (am * 2 ^ ae) * (bm * 2 ^ be) := by rw [pow_add]; ring
      _ ≤ (A * dyadicOne) * (B * dyadicOne) := Nat.mul_le_mul ha hb
      _ = ((A * B) * dyadicOne) * dyadicOne := by ring
  exact Nat.le_of_mul_le_mul_right hmul h1pos

private theorem dyadicMulHi_spec {a b : ℕ × ℕ} {A B : ℕ}
    (ha : A * dyadicOne ≤ a.1 * 2 ^ a.2) (hb : B * dyadicOne ≤ b.1 * 2 ^ b.2) :
    (A * B) * dyadicOne ≤ (dyadicMulHi a b).1 * 2 ^ (dyadicMulHi a b).2 := by
  rcases a with ⟨am, ae⟩; rcases b with ⟨bm, be⟩
  unfold dyadicMulHi
  refine le_trans ?_ (dyadicNormHi_ge _)
  have h1pos : 0 < dyadicOne := by unfold dyadicOne dyadicShift; positivity
  have hceil : am * bm ≤ ((am * bm + dyadicOne - 1) / dyadicOne) * dyadicOne := by
    have hdiv := Nat.div_add_mod (am * bm + dyadicOne - 1) dyadicOne
    have hmod := Nat.mod_lt (am * bm + dyadicOne - 1) h1pos
    rw [mul_comm] at hdiv
    omega
  have hmul :
      ((A * B) * dyadicOne) * dyadicOne ≤
      (((am * bm + dyadicOne - 1) / dyadicOne) * 2 ^ (ae + be)) * dyadicOne := by
    calc
      ((A * B) * dyadicOne) * dyadicOne
          = (A * dyadicOne) * (B * dyadicOne) := by ring
      _ ≤ (am * 2 ^ ae) * (bm * 2 ^ be) := Nat.mul_le_mul ha hb
      _ = (am * bm) * 2 ^ (ae + be) := by rw [pow_add]; ring
      _ ≤ (((am * bm + dyadicOne - 1) / dyadicOne) * dyadicOne) * 2 ^ (ae + be) :=
            Nat.mul_le_mul_right _ hceil
      _ = (((am * bm + dyadicOne - 1) / dyadicOne) * 2 ^ (ae + be)) * dyadicOne := by ring
  exact Nat.le_of_mul_le_mul_right hmul h1pos

private theorem dyadicBase3_spec :
    dyadicBase3.1 * 2 ^ dyadicBase3.2 = 3 * dyadicOne := by
  unfold dyadicBase3 dyadicOne dyadicShift
  norm_num

/-- Soundness of the structurally recursive lower dyadic power-of-3 bound (`q < 2^fuel`). -/
theorem dyadicPow3Lo_spec {fuel q : ℕ} (hq : q < 2 ^ fuel) :
    (dyadicPow3Lo fuel q).1 * 2 ^ (dyadicPow3Lo fuel q).2 ≤ 3 ^ q * dyadicOne := by
  induction fuel generalizing q with
  | zero =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; simp [dyadicPow3Lo]
  | succ fuel ih =>
    unfold dyadicPow3Lo
    split_ifs with h0 heven
    · have hq0 : q = 0 := by simpa using h0
      subst hq0; simp
    · have hhalf_lt : q / 2 < 2 ^ fuel := by rw [pow_succ'] at hq; omega
      have hhalf := ih hhalf_lt
      have hsq : (dyadicSqLo (dyadicPow3Lo fuel (q / 2))).1 * 2 ^ (dyadicSqLo (dyadicPow3Lo fuel (q / 2))).2 ≤ (3 ^ (q / 2) * 3 ^ (q / 2)) * dyadicOne := by rw [dyadicSqLo_eq]; exact dyadicMulLo_spec hhalf hhalf
      have hqmod : q % 2 = 0 := by simpa using heven
      have hqeq : 3 ^ (q / 2) * 3 ^ (q / 2) = 3 ^ q := by
        rw [← pow_add, show q / 2 + q / 2 = q by omega]
      rwa [hqeq] at hsq
    · have hhalf_lt : q / 2 < 2 ^ fuel := by rw [pow_succ'] at hq; omega
      have hhalf := ih hhalf_lt
      have hsq : (dyadicSqLo (dyadicPow3Lo fuel (q / 2))).1 * 2 ^ (dyadicSqLo (dyadicPow3Lo fuel (q / 2))).2 ≤ (3 ^ (q / 2) * 3 ^ (q / 2)) * dyadicOne := by rw [dyadicSqLo_eq]; exact dyadicMulLo_spec hhalf hhalf
      have h3 := dyadicMulLo_spec hsq (le_of_eq dyadicBase3_spec)
      have hqmod : q % 2 ≠ 0 := by simpa using heven
      have hqeq : 3 ^ (q / 2) * 3 ^ (q / 2) * 3 = 3 ^ q := by
        rw [← pow_add, ← pow_succ, show q / 2 + q / 2 + 1 = q by omega]
      rwa [hqeq] at h3

/-- Soundness of the structurally recursive upper dyadic power-of-3 bound (`q < 2^fuel`). -/
theorem dyadicPow3Hi_spec {fuel q : ℕ} (hq : q < 2 ^ fuel) :
    3 ^ q * dyadicOne ≤ (dyadicPow3Hi fuel q).1 * 2 ^ (dyadicPow3Hi fuel q).2 := by
  induction fuel generalizing q with
  | zero =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; simp [dyadicPow3Hi]
  | succ fuel ih =>
    unfold dyadicPow3Hi
    split_ifs with h0 heven
    · have hq0 : q = 0 := by simpa using h0
      subst hq0; simp
    · have hhalf_lt : q / 2 < 2 ^ fuel := by rw [pow_succ'] at hq; omega
      have hhalf := ih hhalf_lt
      have hsq : (3 ^ (q / 2) * 3 ^ (q / 2)) * dyadicOne ≤ (dyadicSqHi (dyadicPow3Hi fuel (q / 2))).1 * 2 ^ (dyadicSqHi (dyadicPow3Hi fuel (q / 2))).2 := by rw [dyadicSqHi_eq]; exact dyadicMulHi_spec hhalf hhalf
      have hqmod : q % 2 = 0 := by simpa using heven
      have hqeq : 3 ^ (q / 2) * 3 ^ (q / 2) = 3 ^ q := by
        rw [← pow_add, show q / 2 + q / 2 = q by omega]
      rwa [hqeq] at hsq
    · have hhalf_lt : q / 2 < 2 ^ fuel := by rw [pow_succ'] at hq; omega
      have hhalf := ih hhalf_lt
      have hsq : (3 ^ (q / 2) * 3 ^ (q / 2)) * dyadicOne ≤ (dyadicSqHi (dyadicPow3Hi fuel (q / 2))).1 * 2 ^ (dyadicSqHi (dyadicPow3Hi fuel (q / 2))).2 := by rw [dyadicSqHi_eq]; exact dyadicMulHi_spec hhalf hhalf
      have h3 := dyadicMulHi_spec hsq (le_of_eq dyadicBase3_spec.symm)
      have hqmod : q % 2 ≠ 0 := by simpa using heven
      have hqeq : 3 ^ (q / 2) * 3 ^ (q / 2) * 3 = 3 ^ q := by
        rw [← pow_add, ← pow_succ, show q / 2 + q / 2 + 1 = q by omega]
      rwa [hqeq] at h3

/-- Certify `2^p < 3^q` directly from `dyadicPow3Lo fuel q`. -/
theorem pow2_lt_pow3_of_dyadic {fuel p q : ℕ} (hq : q < 2 ^ fuel)
    (hcheck : p ≤ (dyadicPow3Lo fuel q).2 ∧ dyadicOne < (dyadicPow3Lo fuel q).1) :
    2 ^ p < 3 ^ q := by
  have hspec := dyadicPow3Lo_spec hq
  have hlt : 2 ^ p * dyadicOne < 3 ^ q * dyadicOne := by
    calc 2 ^ p * dyadicOne
        = dyadicOne * 2 ^ p := by ring
      _ < (dyadicPow3Lo fuel q).1 * 2 ^ p := Nat.mul_lt_mul_of_pos_right hcheck.2 (by positivity)
      _ ≤ (dyadicPow3Lo fuel q).1 * 2 ^ (dyadicPow3Lo fuel q).2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcheck.1)
      _ ≤ 3 ^ q * dyadicOne := hspec
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Certify `3^q < 2^p` and an explicit normalized-gap lower bound
`(2 * dyadicOne - hi.1) * 2^p ≤ (2 * dyadicOne) * (2^p - 3^q)` from `dyadicPow3Hi fuel q`. -/
theorem pow3_lt_pow2_and_gap_of_dyadic {fuel p q : ℕ} (hq : q < 2 ^ fuel)
    (hcheck : (dyadicPow3Hi fuel q).2 + 1 = p ∧ (dyadicPow3Hi fuel q).1 < 2 * dyadicOne) :
    3 ^ q < 2 ^ p ∧
    (2 * dyadicOne - (dyadicPow3Hi fuel q).1) * 2 ^ p ≤ (2 * dyadicOne) * (2 ^ p - 3 ^ q) := by
  have hspec := dyadicPow3Hi_spec hq
  have h2p : 2 ^ p = 2 * 2 ^ (dyadicPow3Hi fuel q).2 := by
    rw [← hcheck.1, pow_succ']
  have h3le : 3 ^ q * (2 * dyadicOne) ≤ (dyadicPow3Hi fuel q).1 * 2 ^ p := by
    calc 3 ^ q * (2 * dyadicOne)
        = 2 * (3 ^ q * dyadicOne) := by ring
      _ ≤ 2 * ((dyadicPow3Hi fuel q).1 * 2 ^ (dyadicPow3Hi fuel q).2) := Nat.mul_le_mul_left 2 hspec
      _ = (dyadicPow3Hi fuel q).1 * (2 * 2 ^ (dyadicPow3Hi fuel q).2) := by ring
      _ = (dyadicPow3Hi fuel q).1 * 2 ^ p := by rw [← h2p]
  have h3lt : 3 ^ q < 2 ^ p := by
    have hlt : 3 ^ q * (2 * dyadicOne) < 2 ^ p * (2 * dyadicOne) := by
      calc 3 ^ q * (2 * dyadicOne)
          ≤ (dyadicPow3Hi fuel q).1 * 2 ^ p := h3le
        _ < (2 * dyadicOne) * 2 ^ p := Nat.mul_lt_mul_of_pos_right hcheck.2 (by positivity)
        _ = 2 ^ p * (2 * dyadicOne) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  refine ⟨h3lt, ?_⟩
  zify [hcheck.2.le, h3lt.le]
  have h3leZ : (3 ^ q : ℤ) * (2 * dyadicOne : ℤ) ≤ ((dyadicPow3Hi fuel q).1 : ℤ) * (2 ^ p : ℤ) := by
    exact_mod_cast h3le
  linarith

/-! ## Section 3: Refined Open-Chain & Partial-Drop `FIRST` Arch Inequalities -/

/-- **Refined Partial-Drop Open-Chain Arch Inequality:**
For ANY odd `n ≥ 1`, `r ≥ 1`, and ANY partial final drop `e ≤ circuitDrop n r` with
`n ≤ 2^e * circuitNext^[r] n`, the per-bottom product satisfies
`2^(S_r - e) * ∏_{j < r} n_j < 3^(K_r) * ∏_{j < r} (n_j + 1)`. -/
theorem open_circuit_refined_partial_arch {n r e : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (he : e ≤ circuitDrop n r)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n) :
    2 ^ (circuitClock n r - e) * (∏ j ∈ Finset.range r, circuitNext^[j] n) <
      3 ^ circuitRise n r * (∏ j ∈ Finset.range r, (circuitNext^[j] n + 1)) := by
  have hprod_id := open_circuit_product_identity hn r
  have h_num_lt :
      ∏ j ∈ Finset.range r,
        (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) <
      ∏ j ∈ Finset.range r,
        (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n)) := by
    have hpos : ∀ j ∈ Finset.range r,
        0 < circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1 := by
      intro j _
      have hj_odd := odd_circuitNext_iter hn j
      have ha1 := (circuitParam_spec hj_odd).2.1
      have h31 : 3 ≤ 3 ^ circuitRiseStep (circuitNext^[j] n) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (circuitRiseStep_pos hj_odd))
      have hprod3 : 3 ≤ circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) := by
        nlinarith
      omega
    have hlt : ∀ j ∈ Finset.range r,
        circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1 <
        circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) := by
      intro j _
      have hj_odd := odd_circuitNext_iter hn j
      have hprod1 : 1 ≤ circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) :=
        Nat.mul_pos (circuitParam_spec hj_odd).2.1 (Nat.one_le_pow _ _ (by norm_num))
      omega
    have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range r) _ h0,
        ← Finset.mul_prod_erase (Finset.range r) _ h0]
    have hle_rest :
        ∏ j ∈ (Finset.range r).erase 0,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) ≤
        ∏ j ∈ (Finset.range r).erase 0,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n)) :=
      Finset.prod_le_prod' fun j hj => (hlt j (Finset.mem_of_mem_erase hj)).le
    have hpos_rest :
        0 < ∏ j ∈ (Finset.range r).erase 0,
          (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1) :=
      Finset.prod_pos fun j hj => hpos j (Finset.mem_of_mem_erase hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_rest)
      (Nat.mul_lt_mul_of_pos_right (hlt 0 h0) (lt_of_lt_of_le hpos_rest hle_rest))
  have h_prod_3 :
      ∏ j ∈ Finset.range r,
        (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n)) =
      (∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) * 3 ^ circuitRise n r := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have h_prod_2 :
      2 ^ circuitRise n r * (∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n)) =
      ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1) := by
    have : ∏ j ∈ Finset.range r,
        (circuitParam (circuitNext^[j] n) * 2 ^ circuitRiseStep (circuitNext^[j] n)) =
        ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1) := by
      apply Finset.prod_congr rfl
      intro j _
      exact (circuitParam_spec (odd_circuitNext_iter hn j)).2.2.symm
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at this
    rw [mul_comm]; exact this
  have hS_sub : circuitClock n r - e = circuitRise n r + (circuitDrop n r - e) := by
    unfold circuitClock; omega
  have hL_split : circuitDrop n r = (circuitDrop n r - e) + e := (Nat.sub_add_cancel he).symm
  have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
  have hscaled :
      n * (2 ^ (circuitClock n r - e) * ∏ j ∈ Finset.range r, circuitNext^[j] n) <
      n * (3 ^ circuitRise n r * ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1)) := by
    calc
      n * (2 ^ (circuitClock n r - e) * ∏ j ∈ Finset.range r, circuitNext^[j] n)
          = 2 ^ circuitRise n r *
              (2 ^ (circuitDrop n r - e) * n * ∏ j ∈ Finset.range r, circuitNext^[j] n) := by
                rw [hS_sub, pow_add]; ring
      _ ≤ 2 ^ circuitRise n r *
              (2 ^ (circuitDrop n r - e) * (2 ^ e * circuitNext^[r] n) *
                ∏ j ∈ Finset.range r, circuitNext^[j] n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hend))
      _ = 2 ^ circuitRise n r *
              (2 ^ circuitDrop n r * circuitNext^[r] n *
                ∏ j ∈ Finset.range r, circuitNext^[j] n) := by
            have : 2 ^ (circuitDrop n r - e) * (2 ^ e * circuitNext^[r] n) =
                2 ^ circuitDrop n r * circuitNext^[r] n := by
              rw [← mul_assoc, ← pow_add, ← hL_split]
            rw [this]
      _ = 2 ^ circuitRise n r *
              (n * ∏ j ∈ Finset.range r,
                (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n) - 1)) := by
            rw [hprod_id]
      _ < 2 ^ circuitRise n r *
              (n * ∏ j ∈ Finset.range r,
                (circuitParam (circuitNext^[j] n) * 3 ^ circuitRiseStep (circuitNext^[j] n))) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left h_num_lt hn_pos) (by positivity)
      _ = n * (3 ^ circuitRise n r *
              (2 ^ circuitRise n r * ∏ j ∈ Finset.range r, circuitParam (circuitNext^[j] n))) := by
            rw [h_prod_3]; ring
      _ = n * (3 ^ circuitRise n r * ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1)) := by
            rw [h_prod_2]
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- **Partial-Drop Open-Circuit Archimedean Inequality:**
If all intermediate bottoms `n_1, ..., n_{r-1}` and the partial-drop state `2^e * n_r`
stay at or above `n`, then `2^(S_r - e) * n^r < 3^(K_r) * (n + 1)^r`. -/
theorem open_circuit_partial_drop_arch {n r e : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n) :
    2 ^ (circuitClock n r - e) * n ^ r < 3 ^ circuitRise n r * (n + 1) ^ r := by
  have href := open_circuit_refined_partial_arch hn hr he hend
  have hge_all : ∀ j ∈ Finset.range r, n ≤ circuitNext^[j] n := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · exact hmid j (Finset.mem_Icc.mpr ⟨hjpos, by omega⟩)
  have hprod_cmp :
      (∏ j ∈ Finset.range r, (circuitNext^[j] n + 1)) * n ^ r ≤
      (∏ j ∈ Finset.range r, circuitNext^[j] n) * (n + 1) ^ r := by
    have hpow1 : n ^ r = ∏ _j ∈ Finset.range r, n := by simp
    have hpow2 : (n + 1) ^ r = ∏ _j ∈ Finset.range r, (n + 1) := by simp
    rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro j hj
    have hnj := hge_all j hj
    nlinarith
  have hmul :
      (2 ^ (circuitClock n r - e) * n ^ r) * (∏ j ∈ Finset.range r, circuitNext^[j] n) <
      (3 ^ circuitRise n r * (n + 1) ^ r) * (∏ j ∈ Finset.range r, circuitNext^[j] n) := by
    calc
      (2 ^ (circuitClock n r - e) * n ^ r) * (∏ j ∈ Finset.range r, circuitNext^[j] n)
          = (2 ^ (circuitClock n r - e) * ∏ j ∈ Finset.range r, circuitNext^[j] n) * n ^ r := by ring
      _ < (3 ^ circuitRise n r * ∏ j ∈ Finset.range r, (circuitNext^[j] n + 1)) * n ^ r :=
            Nat.mul_lt_mul_of_pos_right href (by
              have : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
              positivity)
      _ = 3 ^ circuitRise n r * ((∏ j ∈ Finset.range r, (circuitNext^[j] n + 1)) * n ^ r) := by ring
      _ ≤ 3 ^ circuitRise n r * ((∏ j ∈ Finset.range r, circuitNext^[j] n) * (n + 1) ^ r) :=
            Nat.mul_le_mul_left _ hprod_cmp
      _ = (3 ^ circuitRise n r * (n + 1) ^ r) * (∏ j ∈ Finset.range r, circuitNext^[j] n) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Partial-Drop Ceiling Inequality:**
When contracting (`3^(K_r) < 2^(S_r - e)`), non-descent through the partial drop forces
`(2^(S_r - e) - 3^(K_r)) * (n + 1) < r * 2^(S_r - e)`. -/
theorem open_circuit_partial_drop_ceiling {n r e : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1) <
      r * 2 ^ (circuitClock n r - e) := by
  have harch := open_circuit_partial_drop_arch hn hr he hmid hend
  have hbern : (n + 1) ^ r ≤ n ^ r + r * (n + 1) ^ (r - 1) := by
    have hdiff : (n + 1) ^ r - n ^ r ≤ r * (n + 1) ^ (r - 1) := by
      clear harch hc hmid hend he hn
      induction r with
      | zero => simp
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hsub : (n + 1) ^ (k + 1) - n ^ (k + 1) =
              ((n + 1) ^ k - n ^ k) * (n + 1) + n ^ k := by
            have hle : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
            zify [hle, Nat.pow_le_pow_left (Nat.le_succ n) (k + 1)]
            ring
          rw [hsub]
          have h1 : ((n + 1) ^ k - n ^ k) * (n + 1) ≤ k * (n + 1) ^ (k - 1) * (n + 1) :=
            Nat.mul_le_mul_right _ (ih hk)
          have hpow : (n + 1) ^ (k - 1) * (n + 1) = (n + 1) ^ k := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [mul_assoc, hpow] at h1
          have h2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
          simp only [Nat.add_sub_cancel]
          calc ((n + 1) ^ k - n ^ k) * (n + 1) + n ^ k
              ≤ k * (n + 1) ^ k + (n + 1) ^ k := Nat.add_le_add h1 h2
            _ = (k + 1) * (n + 1) ^ k := by ring
    have hle : n ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ n) r
    omega
  have h1 : 2 ^ (circuitClock n r - e) * (n + 1) ^ r <
      3 ^ circuitRise n r * (n + 1) ^ r +
        2 ^ (circuitClock n r - e) * (r * (n + 1) ^ (r - 1)) := by
    calc 2 ^ (circuitClock n r - e) * (n + 1) ^ r
        ≤ 2 ^ (circuitClock n r - e) * (n ^ r + r * (n + 1) ^ (r - 1)) :=
          Nat.mul_le_mul_left _ hbern
      _ = 2 ^ (circuitClock n r - e) * n ^ r +
            2 ^ (circuitClock n r - e) * (r * (n + 1) ^ (r - 1)) := by ring
      _ < 3 ^ circuitRise n r * (n + 1) ^ r +
            2 ^ (circuitClock n r - e) * (r * (n + 1) ^ (r - 1)) :=
          Nat.add_lt_add_right harch _
  have h2 : (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1) ^ r <
      r * 2 ^ (circuitClock n r - e) * (n + 1) ^ (r - 1) := by
    have hsub :
        (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1) ^ r +
          3 ^ circuitRise n r * (n + 1) ^ r =
        2 ^ (circuitClock n r - e) * (n + 1) ^ r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hc.le]
    nlinarith
  have hpow_split : (n + 1) ^ r = (n + 1) * (n + 1) ^ (r - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr]
  rw [hpow_split, ← mul_assoc] at h2
  exact Nat.lt_of_mul_lt_mul_right h2

/-- **Partial-Drop Rhin Source Upper Bound:**
Under contraction `3^(K_r) < 2^(S_r - e)` and partial-drop non-descent,
`n + 1 < r * 2^824 * K_r^10` (from in-tree `Collatz.RhinExplicit`). -/
theorem open_circuit_partial_drop_rhin_upper {n r e : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    n + 1 < r * 2 ^ 824 * (circuitRise n r) ^ 10 := by
  have hceil := open_circuit_partial_drop_ceiling hn hr he hmid hend hc
  have hKpos : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr)
  have hrhin := Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive 1 le_rfl
    (circuitRise n r) (circuitClock n r - e) hKpos hc
  have hmul :
      (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1) <
        (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) *
          (r * 2 ^ 824 * (circuitRise n r) ^ 10) := by
    calc
      (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1)
          < r * 2 ^ (circuitClock n r - e) := hceil
      _ ≤ r * (2 ^ 824 * (circuitRise n r) ^ 10 *
            (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r)) :=
          Nat.mul_le_mul_left r hrhin
      _ = (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) *
            (r * 2 ^ 824 * (circuitRise n r) ^ 10) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (r * 2 ^ 824 * (circuitRise n r) ^ 10)]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Combine `open_circuit_partial_drop_ceiling` + `farey_normalized_gap` to bound `n + 1 < r * C`. -/
theorem open_circuit_farey_source_bound {n r e pL qL pU qU B C : ℕ}
    (hn : Odd n) (hr : 1 ≤ r) (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e))
    (hRB : circuitRise n r ≤ B)
    (hdet : pU * qL = pL * qU + 1)
    (hsum : B < qL + qU)
    (hL : 2 ^ pL < 3 ^ qL)
    (hU : 3 ^ qU < 2 ^ pU)
    (hC : 2 ^ pU ≤ C * (2 ^ pU - 3 ^ qU)) :
    n + 1 < r * C := by
  have hceil := open_circuit_partial_drop_ceiling hn hr he hmid hend hc
  have hK1 : 1 ≤ circuitRise n r :=
    le_trans (circuitRiseStep_pos hn) (circuitRiseStep_le_circuitRise hr)
  have hfarey := farey_normalized_gap hdet hL hU hK1 hRB hsum hc
  have h1 : (2 ^ pU - 3 ^ qU) * 2 ^ (circuitClock n r - e) * (n + 1) <
      2 ^ pU * (r * 2 ^ (circuitClock n r - e)) := by
    calc (2 ^ pU - 3 ^ qU) * 2 ^ (circuitClock n r - e) * (n + 1)
        ≤ 2 ^ pU * (2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1) :=
          Nat.mul_le_mul_right _ hfarey
      _ = 2 ^ pU * ((2 ^ (circuitClock n r - e) - 3 ^ circuitRise n r) * (n + 1)) := by ring
      _ < 2 ^ pU * (r * 2 ^ (circuitClock n r - e)) :=
          Nat.mul_lt_mul_of_pos_left hceil (by positivity)
  have h2 : (2 ^ pU - 3 ^ qU) * (n + 1) < r * 2 ^ pU := by
    have h1' : (2 ^ pU - 3 ^ qU) * (n + 1) * 2 ^ (circuitClock n r - e) <
        (r * 2 ^ pU) * 2 ^ (circuitClock n r - e) := by linarith
    exact Nat.lt_of_mul_lt_mul_right h1'
  have h3 : (2 ^ pU - 3 ^ qU) * (n + 1) < (2 ^ pU - 3 ^ qU) * (r * C) := by
    calc (2 ^ pU - 3 ^ qU) * (n + 1)
        < r * 2 ^ pU := h2
      _ ≤ r * (C * (2 ^ pU - 3 ^ qU)) := Nat.mul_le_mul_left r hC
      _ = (2 ^ pU - 3 ^ qU) * (r * C) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

/-- Same Farey source bound using the 256-bit dyadic certifier for `(pL, qL, pU, qU)`. -/
theorem open_circuit_farey_source_bound_dyadic {fuel n r e pL qL pU qU B C : ℕ}
    (hn : Odd n) (hr : 1 ≤ r) (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e))
    (hRB : circuitRise n r ≤ B)
    (hdet : pU * qL = pL * qU + 1)
    (hsum : B < qL + qU)
    (hqL : qL < 2 ^ fuel)
    (hqU : qU < 2 ^ fuel)
    (hLchk : pL ≤ (dyadicPow3Lo fuel qL).2 ∧ dyadicOne < (dyadicPow3Lo fuel qL).1)
    (hUchk : (dyadicPow3Hi fuel qU).2 + 1 = pU ∧ (dyadicPow3Hi fuel qU).1 < 2 * dyadicOne)
    (hC : 2 * dyadicOne ≤ C * (2 * dyadicOne - (dyadicPow3Hi fuel qU).1)) :
    n + 1 < r * C := by
  have hL := pow2_lt_pow3_of_dyadic hqL hLchk
  obtain ⟨hU, hgap⟩ := pow3_lt_pow2_and_gap_of_dyadic hqU hUchk
  have hCpow : 2 ^ pU ≤ C * (2 ^ pU - 3 ^ qU) := by
    have hmul : (2 * dyadicOne) * 2 ^ pU ≤ (2 * dyadicOne) * (C * (2 ^ pU - 3 ^ qU)) := by
      calc (2 * dyadicOne) * 2 ^ pU
          ≤ C * (2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * 2 ^ pU := Nat.mul_le_mul_right _ hC
        _ = C * ((2 * dyadicOne - (dyadicPow3Hi fuel qU).1) * 2 ^ pU) := by ring
        _ ≤ C * ((2 * dyadicOne) * (2 ^ pU - 3 ^ qU)) := Nat.mul_le_mul_left C hgap
        _ = (2 * dyadicOne) * (C * (2 ^ pU - 3 ^ qU)) := by ring
    have hpos : 0 < 2 * dyadicOne := by unfold dyadicOne dyadicShift; positivity
    exact Nat.le_of_mul_le_mul_left hmul hpos
  exact open_circuit_farey_source_bound hn hr he hmid hend hc hRB hdet hsum hL hU hCpow

/-! ## Section 4: General-`r` Pure-Integer Tower Bound -/

/-- One-circuit pure-integer growth: if `q ≤ p` and `3^q ≤ 2^p`, then `(circuitNext m + 1)^q ≤ (m + 1)^p`. -/
theorem circuitNext_pow_le {m p q : ℕ} (hm : Odd m) (hqp : q ≤ p) (h32 : 3 ^ q ≤ 2 ^ p) :
    (circuitNext m + 1) ^ q ≤ (m + 1) ^ p := by
  obtain ⟨_, ha1, hbot⟩ := circuitParam_spec hm
  have hnext := (circuitNext_spec hm).2.2.2
  have hstep : circuitNext m + 1 ≤ circuitParam m * 3 ^ circuitRiseStep m := by
    have h2 : 1 ≤ 2 ^ circuitDropStep m := Nat.one_le_pow _ _ (by norm_num)
    have h3 : circuitNext m + 1 ≤ 2 ^ circuitDropStep m * circuitNext m + 1 := by nlinarith
    have h4 : 1 ≤ circuitParam m * 3 ^ circuitRiseStep m :=
      Nat.mul_pos ha1 (by positivity)
    omega
  have h1 : (circuitNext m + 1) ^ q ≤ (circuitParam m * 3 ^ circuitRiseStep m) ^ q :=
    Nat.pow_le_pow_left hstep q
  rw [mul_pow, ← pow_mul, mul_comm (circuitRiseStep m) q, pow_mul] at h1
  have h2 : circuitParam m ^ q ≤ circuitParam m ^ p := Nat.pow_le_pow_right ha1 hqp
  have h3 : (3 ^ q) ^ circuitRiseStep m ≤ (2 ^ p) ^ circuitRiseStep m :=
    Nat.pow_le_pow_left h32 (circuitRiseStep m)
  have h4 : (circuitNext m + 1) ^ q ≤ circuitParam m ^ p * (2 ^ p) ^ circuitRiseStep m :=
    h1.trans (Nat.mul_le_mul h2 h3)
  rw [← pow_mul, mul_comm p (circuitRiseStep m), pow_mul, ← mul_pow, ← hbot] at h4
  exact h4

/-- Iterated pure-integer circuit growth: `(circuitNext^[j] n + 1)^(q^j) ≤ (n + 1)^(p^j)`. -/
theorem circuitNext_iter_pow_le {n p q : ℕ} (hn : Odd n) (hqp : q ≤ p) (h32 : 3 ^ q ≤ 2 ^ p)
    (j : ℕ) :
    (circuitNext^[j] n + 1) ^ (q ^ j) ≤ (n + 1) ^ (p ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have hstep := circuitNext_pow_le (odd_circuitNext_iter hn j) hqp h32
    calc
      (circuitNext (circuitNext^[j] n) + 1) ^ (q ^ j * q)
          = ((circuitNext (circuitNext^[j] n) + 1) ^ q) ^ (q ^ j) := by rw [mul_comm, pow_mul]
      _ ≤ ((circuitNext^[j] n + 1) ^ p) ^ (q ^ j) := Nat.pow_le_pow_left hstep (q ^ j)
      _ = ((circuitNext^[j] n + 1) ^ (q ^ j)) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((n + 1) ^ (p ^ j)) ^ p := Nat.pow_le_pow_left ih p
      _ = (n + 1) ^ (p ^ j * p) := by rw [← pow_mul]

/-- Geometric tower exponent `E(p, q, r) = ∑_{j < r} p^j * q^(r - 1 - j)`. -/
def towerExp (p q r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, p ^ j * q ^ (r - 1 - j)

/-- **General-`r` Pure-Integer Tower Bound:**
For any odd `n`, `r ≥ 1`, and `q ≤ p` with `3^q ≤ 2^p`:
`2^(q^(r - 1) * circuitRise n r) ≤ (n + 1)^(towerExp p q r)`. -/
theorem open_circuit_general_tower {n r p q : ℕ} (hn : Odd n) (hr : 1 ≤ r)
    (hqp : q ≤ p) (h32 : 3 ^ q ≤ 2 ^ p) :
    2 ^ (q ^ (r - 1) * circuitRise n r) ≤ (n + 1) ^ towerExp p q r := by
  unfold circuitRise towerExp
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : 2 ^ circuitRiseStep (circuitNext^[j] n) ≤ circuitNext^[j] n + 1 := by
    obtain ⟨_, ha, hbot⟩ := circuitParam_spec (odd_circuitNext_iter hn j)
    nlinarith
  have hsplit : q ^ (r - 1) = q ^ j * q ^ (r - 1 - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have h2 : 2 ^ (q ^ (r - 1) * circuitRiseStep (circuitNext^[j] n)) ≤
      (circuitNext^[j] n + 1) ^ (q ^ (r - 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1 _
  have h3 : (circuitNext^[j] n + 1) ^ (q ^ (r - 1)) ≤
      (n + 1) ^ (p ^ j * q ^ (r - 1 - j)) := by
    rw [hsplit, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (circuitNext_iter_pow_le hn hqp h32 j) _
  exact h2.trans h3

/-- Pure-integer tower exponent `towerExp 8 5 5 = 9881`. -/
def fiveTowerExp : ℕ := 9881

/-- Specialization of `open_circuit_general_tower` to `(p, q) = (8, 5)` and `1 ≤ r ≤ 5`:
`2^(625 * K_r) ≤ (n + 1)^9881`. -/
theorem open_fiveCircuit_tower {n r : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
    2 ^ (625 * circuitRise n r) ≤ (n + 1) ^ fiveTowerExp := by
  have h32 : 3 ^ 5 ≤ 2 ^ 8 := by norm_num
  have ht := open_circuit_general_tower hn hr1 (by norm_num : 5 ≤ 8) h32
  have hmul_le : 625 = 5 ^ (r - 1) * 5 ^ (5 - r) := by
    have : (r - 1) + (5 - r) = 4 := by omega
    rw [← pow_add, this]; norm_num
  have hexp_le : towerExp 8 5 r * 5 ^ (5 - r) ≤ 9881 := by
    interval_cases r <;> decide
  have hpow_id : 2 ^ (625 * circuitRise n r) =
      (2 ^ (5 ^ (r - 1) * circuitRise n r)) ^ (5 ^ (5 - r)) := by
    rw [← pow_mul, hmul_le]
    congr 1
    ring
  calc 2 ^ (625 * circuitRise n r)
      = (2 ^ (5 ^ (r - 1) * circuitRise n r)) ^ (5 ^ (5 - r)) := hpow_id
    _ ≤ ((n + 1) ^ towerExp 8 5 r) ^ (5 ^ (5 - r)) := Nat.pow_le_pow_left ht _
    _ = (n + 1) ^ (towerExp 8 5 r * 5 ^ (5 - r)) := by rw [← pow_mul]
    _ ≤ (n + 1) ^ fiveTowerExp := Nat.pow_le_pow_right (Nat.succ_pos n) hexp_le

/-! ## Section 5: Dyadic Rhin Cutoff, 3-Pair Farey Alternation, and 344-Start `FIRST` Census -/

private theorem dyadic_rhin_five_ineq (j : ℕ) (hj : 14 ≤ j) :
    9881 * (827 + 10 * (j + 1)) ≤ 625 * 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    have hpow : 16384 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
      simpa using this
    omega

/-- Dyadic Rhin cutoff for `r ≤ 5`: every non-descending contracting partial-drop prefix
has `circuitRise n r < 16384` (`2^14`). -/
theorem open_fiveCircuit_K_lt_16384 {n r e : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    circuitRise n r < 16384 := by
  by_contra hge
  push Not at hge
  set K := circuitRise n r
  have hKpos : 0 < K := by omega
  let j := Nat.log 2 K
  have hj_le : 2 ^ j ≤ K := Nat.pow_log_le_self 2 hKpos.ne'
  have hj_lt : K < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
  have hj14 : 14 ≤ j := by
    by_contra hlt
    have : j + 1 ≤ 14 := by omega
    have hpow : 2 ^ (j + 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) this
    norm_num at hpow
    omega
  have hrhin := open_circuit_partial_drop_rhin_upper hn hr1 he hmid hend hc
  have hpow_eq : 2 ^ 3 * 2 ^ 824 * (2 ^ (j + 1)) ^ 10 = 2 ^ (827 + 10 * (j + 1)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hn_lt_pow : n + 1 < 2 ^ (827 + 10 * (j + 1)) := by
    calc n + 1 < r * 2 ^ 824 * K ^ 10 := hrhin
      _ ≤ 5 * 2 ^ 824 * K ^ 10 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr5)
      _ ≤ 2 ^ 3 * 2 ^ 824 * (2 ^ (j + 1)) ^ 10 := by
            have hKpow : K ^ 10 ≤ (2 ^ (j + 1)) ^ 10 := Nat.pow_le_pow_left hj_lt.le 10
            have h58 : 5 ≤ 2 ^ 3 := by norm_num
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h58) hKpow
      _ = 2 ^ (827 + 10 * (j + 1)) := hpow_eq
  have htower := open_fiveCircuit_tower hn hr1 hr5
  have hpow_contra : 2 ^ (625 * 2 ^ j) < 2 ^ (9881 * (827 + 10 * (j + 1))) := by
    calc 2 ^ (625 * 2 ^ j)
        ≤ 2 ^ (625 * K) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 625 hj_le)
      _ ≤ (n + 1) ^ fiveTowerExp := htower
      _ < (2 ^ (827 + 10 * (j + 1))) ^ fiveTowerExp := Nat.pow_lt_pow_left hn_lt_pow (by unfold fiveTowerExp; omega)
      _ = 2 ^ (9881 * (827 + 10 * (j + 1))) := by rw [← pow_mul, mul_comm]; rfl
  have hexp_lt := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_contra
  have hdy := dyadic_rhin_five_ineq j hj14
  omega

private theorem farey_r5_tail_L :
    50508 ≤ (dyadicPow3Lo 20 31867).2 ∧ dyadicOne < (dyadicPow3Lo 20 31867).1 := by decide

private theorem farey_r5_tail_U :
    (dyadicPow3Hi 20 15601).2 + 1 = 24727 ∧ (dyadicPow3Hi 20 15601).1 < 2 * dyadicOne := by decide

private theorem farey_r5_tail_C :
    2 * dyadicOne ≤ 54962 * (2 * dyadicOne - (dyadicPow3Hi 20 15601).1) := by decide

private theorem farey_r5_mid_L :
    84 ≤ (dyadicPow3Lo 20 53).2 ∧ dyadicOne < (dyadicPow3Lo 20 53).1 := by decide

private theorem farey_r5_mid_U :
    (dyadicPow3Hi 20 253).2 + 1 = 401 ∧ (dyadicPow3Hi 20 253).1 < 2 * dyadicOne := by decide

private theorem farey_r5_mid_C :
    2 * dyadicOne ≤ 323 * (2 * dyadicOne - (dyadicPow3Hi 20 253).1) := by decide

private theorem farey_r5_head_U :
    (dyadicPow3Hi 20 147).2 + 1 = 233 ∧ (dyadicPow3Hi 20 147).1 < 2 * dyadicOne := by decide

private theorem farey_r5_head_C :
    2 * dyadicOne ≤ 138 * (2 * dyadicOne - (dyadicPow3Hi 20 147).1) := by decide

private theorem tower_kill_step {n K b K0 : ℕ}
    (htower : 2 ^ (625 * K) ≤ (n + 1) ^ fiveTowerExp)
    (hn : n + 1 < 2 ^ b) (hK0 : K0 ≤ K) (hcmp : b * fiveTowerExp ≤ 625 * K0) : False := by
  have h1 : 2 ^ (625 * K0) ≤ 2 ^ (625 * K) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 625 hK0)
  have h2 : (n + 1) ^ fiveTowerExp < (2 ^ b) ^ fiveTowerExp :=
    Nat.pow_lt_pow_left hn (by unfold fiveTowerExp; omega)
  rw [← pow_mul] at h2
  have h3 : 2 ^ (625 * K0) < 2 ^ (b * fiveTowerExp) := lt_of_le_of_lt (h1.trans htower) h2
  have hexp := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
  omega

/-- **3-Pair Farey Reduction for `r ≤ 5`:**
Every non-descending contracting partial-drop prefix with `1 ≤ r ≤ 5` forces `n + 1 < 690` (`n ≤ 689`). -/
theorem open_fiveCircuit_n_lt_690 {n r e : ℕ} (hn : Odd n) (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (he : e ≤ circuitDrop n r)
    (hmid : ∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[j] n)
    (hend : n ≤ 2 ^ e * circuitNext^[r] n)
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    n + 1 < 690 := by
  have hKlt := open_fiveCircuit_K_lt_16384 hn hr1 hr5 he hmid hend hc
  have htower := open_fiveCircuit_tower hn hr1 hr5
  -- Step 1: Rule out K ∈ [306, 16383] via (50508/31867, 24727/15601) -> n+1 < 5*54962 < 2^19
  have hK_le_305 : circuitRise n r ≤ 305 := by
    by_contra hgt
    have hK306 : 306 ≤ circuitRise n r := by omega
    have hnb := open_circuit_farey_source_bound_dyadic (fuel := 20)
      hn hr1 he hmid hend hc (by omega : circuitRise n r ≤ 16383)
      (by norm_num : 24727 * 31867 = 50508 * 15601 + 1)
      (by norm_num : 16383 < 31867 + 15601)
      (by norm_num) (by norm_num)
      farey_r5_tail_L farey_r5_tail_U farey_r5_tail_C
    exact tower_kill_step htower (by omega : n + 1 < 2 ^ 19) hK306 (by unfold fiveTowerExp; omega)
  -- Step 2: Rule out K ∈ [200, 305] via (84/53, 401/253) -> n+1 < 5*323 < 2^11
  have hK_le_199 : circuitRise n r ≤ 199 := by
    by_contra hgt
    have hK200 : 200 ≤ circuitRise n r := by omega
    have hnb := open_circuit_farey_source_bound_dyadic (fuel := 20)
      hn hr1 he hmid hend hc hK_le_305
      (by norm_num : 401 * 53 = 84 * 253 + 1)
      (by norm_num : 305 < 53 + 253)
      (by norm_num) (by norm_num)
      farey_r5_mid_L farey_r5_mid_U farey_r5_mid_C
    exact tower_kill_step htower (by omega : n + 1 < 2 ^ 11) hK200 (by unfold fiveTowerExp; omega)
  -- Step 3: K ∈ [1, 199] via (84/53, 233/147) -> n+1 < r * 138 ≤ 690
  have hnb := open_circuit_farey_source_bound_dyadic (fuel := 20)
    hn hr1 he hmid hend hc hK_le_199
    (by norm_num : 233 * 53 = 84 * 147 + 1)
    (by norm_num : 199 < 53 + 147)
    (by norm_num) (by norm_num)
    farey_r5_mid_L farey_r5_head_U farey_r5_head_C
  omega

/-! ### Verified 344-start partial-drop `FIRST` kernel census (`3 ≤ n ≤ 689`, odd) -/

private def v2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 2 == 0 then v2Fuel fuel (x / 2) + 1 else 0

private theorem v2Fuel_eq_padicValNat {fuel x : ℕ} (hx : 0 < x) (hf : x < 2 ^ fuel) :
    v2Fuel fuel x = padicValNat 2 x := by
  induction fuel generalizing x with
  | zero => simp at hf; omega
  | succ fuel ih =>
    unfold v2Fuel
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_cases h2 : 2 ∣ x
    · have hmod : (x % 2 == 0) = true := by simp [Nat.dvd_iff_mod_eq_zero.mp h2]
      rw [hmod, if_pos rfl]
      obtain ⟨y, rfl⟩ := h2
      have hy_pos : 0 < y := by omega
      have hy_lt : y < 2 ^ fuel := by rw [pow_succ'] at hf; omega
      rw [Nat.mul_div_cancel_left y (by norm_num), ih hy_pos hy_lt]
      rw [Nat.padicValNat_def, Nat.padicValNat_def,
          Nat.multiplicity_mul (by norm_num) hy_pos.ne', Nat.multiplicity_self (by norm_num), add_comm]
    · have hmod : (x % 2 == 0) = false := by
        have : x % 2 ≠ 0 := by intro h; exact h2 (Nat.dvd_of_mod_eq_zero h)
        simp [this]
      rw [hmod, if_neg Bool.false_ne_true]
      rw [Nat.padicValNat_def]; exact (multiplicity_eq_zero_of_not_dvd h2).symm

/-- Check that for a single partial-drop loop over `d ∈ [0, m]`, every contracting
partial drop `3^K < 2^(Sk + d)` has state `top / 2^d < n`. -/
private def checkDropsOk (n top K Sk : ℕ) : ℕ → Bool
  | 0 => if 3 ^ K < 2 ^ Sk then top < n else true
  | d + 1 =>
      (if 3 ^ K < 2 ^ (Sk + (d + 1)) then top / 2 ^ (d + 1) < n else true) &&
      checkDropsOk n top K Sk d

private theorem checkDropsOk_spec {n top K Sk m d : ℕ}
    (hok : checkDropsOk n top K Sk m = true) (hd : d ≤ m)
    (hc : 3 ^ K < 2 ^ (Sk + d)) :
    top / 2 ^ d < n := by
  induction m with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    simp only [checkDropsOk] at hok
    rw [add_zero] at hc
    rw [if_pos hc] at hok
    simpa using hok
  | succ m ih =>
    simp only [checkDropsOk, Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · have h1 := hok.1
      rw [if_pos hc] at h1
      simpa using h1
    · exact ih hok.2 (by omega)

/-- Check `FIRST` partial-drop strict descent through `rem` circuits starting from `(cur, K, S)`. -/
private def checkFirstAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, cur, K, S =>
      if cur + 1 < 32768 then
        let k := v2Fuel 15 (cur + 1)
        let a := (cur + 1) / 2 ^ k
        let top := a * 3 ^ k - 1
        if top < 32768 then
          let ell := v2Fuel 15 top
          let nxt := top / 2 ^ ell
          let K' := K + k
          let Sk := S + k
          let S' := Sk + ell
          checkDropsOk n top K' Sk ell &&
            (if nxt < n then true else checkFirstAux n rem nxt K' S')
        else false
      else false

private def checkFirstChunk (base : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      checkFirstAux (2 * (base + k) + 3) 5 (2 * (base + k) + 3) 0 0 && checkFirstChunk base k

private def checkFirstAll : ℕ → Bool
  | 0 => true
  | b + 1 => checkFirstChunk (20 * b) 20 && checkFirstAll b

private theorem checkFirstAll_17 : checkFirstAll 17 = true := by
  decide

private theorem checkFirstTail_4 : checkFirstChunk 340 4 = true := by
  decide

private theorem checkFirstChunk_of_lt {base n r : ℕ}
    (h : checkFirstChunk base n = true) (hr : r < n) :
    checkFirstAux (2 * (base + r) + 3) 5 (2 * (base + r) + 3) 0 0 = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkFirstChunk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkFirstAll_of_lt {B b : ℕ}
    (h : checkFirstAll B = true) (hb : b < B) :
    checkFirstChunk (20 * b) 20 = true := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [checkFirstAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkFirst_of_lt_344 {m : ℕ} (hm : m < 344) :
    checkFirstAux (2 * m + 3) 5 (2 * m + 3) 0 0 = true := by
  by_cases h340 : m < 340
  · have hchunk := checkFirstAll_of_lt checkFirstAll_17 (by omega : m / 20 < 17)
    have hat := checkFirstChunk_of_lt hchunk (Nat.mod_lt m (by norm_num : 0 < 20))
    have heq : 20 * (m / 20) + m % 20 = m := Nat.div_add_mod m 20
    rw [heq] at hat
    exact hat
  · have htail := checkFirstChunk_of_lt checkFirstTail_4 (by omega : m - 340 < 4)
    have heq : 340 + (m - 340) = m := by omega
    rw [heq] at htail
    exact htail

private theorem checkFirstAux_sound {n rem : ℕ} :
    ∀ {s r e : ℕ},
      Odd (circuitNext^[s] n) →
      1 ≤ r → r ≤ rem →
      e ≤ circuitDropStep (circuitNext^[s + (r - 1)] n) →
      (∀ j ∈ Finset.Icc 1 (r - 1), n ≤ circuitNext^[s + j] n) →
      checkFirstAux n rem (circuitNext^[s] n) (circuitRise n s) (circuitClock n s) = true →
      3 ^ circuitRise n (s + r) < 2 ^ (circuitClock n (s + r) - e) →
      2 ^ e * circuitNext^[s + r] n < n := by
  induction rem with
  | zero => intro s r e _ hr1 hr0; omega
  | succ rem ih =>
    intro s r e hodd hr1 hrle he hmid hok hc
    unfold checkFirstAux at hok
    by_cases hcur : circuitNext^[s] n + 1 < 32768
    · rw [if_pos hcur] at hok
      have hk_eq : v2Fuel 15 (circuitNext^[s] n + 1) = circuitRiseStep (circuitNext^[s] n) :=
        v2Fuel_eq_padicValNat (by omega) (by norm_num; omega)
      have ha_eq : (circuitNext^[s] n + 1) / 2 ^ v2Fuel 15 (circuitNext^[s] n + 1) =
          circuitParam (circuitNext^[s] n) := by rw [hk_eq]; rfl
      set top := circuitParam (circuitNext^[s] n) * 3 ^ circuitRiseStep (circuitNext^[s] n) - 1
      have htop_eq_let :
          (circuitNext^[s] n + 1) / 2 ^ v2Fuel 15 (circuitNext^[s] n + 1) *
            3 ^ v2Fuel 15 (circuitNext^[s] n + 1) - 1 = top := by
        rw [ha_eq, hk_eq]
      dsimp only at hok
      rw [htop_eq_let] at hok
      by_cases htop : top < 32768
      · rw [if_pos htop] at hok
        have htop_pos : 0 < top := by
          have ha1 := (circuitParam_spec hodd).2.1
          have h31 : 3 ≤ 3 ^ circuitRiseStep (circuitNext^[s] n) :=
            le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (circuitRiseStep_pos hodd))
          have hprod : 3 ≤ circuitParam (circuitNext^[s] n) * 3 ^ circuitRiseStep (circuitNext^[s] n) := by
            nlinarith
          dsimp only [top]; omega
        have hell_eq : v2Fuel 15 top = circuitDropStep (circuitNext^[s] n) :=
          v2Fuel_eq_padicValNat htop_pos (by norm_num; omega)
        have hnxt_eq : top / 2 ^ v2Fuel 15 top = circuitNext^[s + 1] n := by
          rw [hell_eq, Function.iterate_succ_apply']; rfl
        have hK_succ : circuitRise n (s + 1) = circuitRise n s + circuitRiseStep (circuitNext^[s] n) := by
          unfold circuitRise; rw [Finset.sum_range_succ]
        have hL_succ : circuitDrop n (s + 1) = circuitDrop n s + circuitDropStep (circuitNext^[s] n) := by
          unfold circuitDrop; rw [Finset.sum_range_succ]
        have hS_succ : circuitClock n (s + 1) =
            circuitClock n s + circuitRiseStep (circuitNext^[s] n) +
              circuitDropStep (circuitNext^[s] n) := by
          unfold circuitClock; rw [hK_succ, hL_succ]; omega
        rw [hk_eq, hell_eq, Bool.and_eq_true] at hok
        rcases Nat.eq_or_lt_of_le hr1 with rfl | hr_gt
        · -- r = 1: use checkDropsOk directly at d = ell - e
          have he1 : e ≤ circuitDropStep (circuitNext^[s] n) := by simpa using he
          set ell := circuitDropStep (circuitNext^[s] n)
          let d := ell - e
          have hd_le : d ≤ ell := Nat.sub_le _ _
          have hclock_eq : circuitClock n (s + 1) - e =
              circuitClock n s + circuitRiseStep (circuitNext^[s] n) + d := by
            rw [hS_succ]; omega
          have htop_div : top / 2 ^ d = 2 ^ e * circuitNext^[s + 1] n := by
            have hmul := (circuitNext_spec hodd).2.2.2
            have hiter : circuitNext^[s + 1] n = circuitNext (circuitNext^[s] n) :=
              Function.iterate_succ_apply' _ _ _
            rw [hiter]
            have hpow : 2 ^ ell = 2 ^ d * 2 ^ e := by
              rw [← pow_add, Nat.sub_add_cancel he1]
            have htop_eq : top = 2 ^ d * (2 ^ e * circuitNext (circuitNext^[s] n)) := by
              dsimp only [top]; rw [hmul, hpow, mul_assoc]
            rw [htop_eq, Nat.mul_div_cancel_left _ (by positivity)]
          rw [hK_succ, hclock_eq] at hc
          have hlt := checkDropsOk_spec hok.1 hd_le hc
          rwa [htop_div] at hlt
        · -- r ≥ 2: since n ≤ circuitNext^[s + 1] n, recurse to s + 1 with r - 1
          have hge1 : n ≤ circuitNext^[s + 1] n :=
            hmid 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          have hnotlt : ¬ (circuitNext^[s + 1] n < n) := by omega
          have hrest := hok.2
          have hnxt_eq' : top / 2 ^ circuitDropStep (circuitNext^[s] n) = circuitNext^[s + 1] n := by
            rw [← hell_eq]; exact hnxt_eq
          rw [hnxt_eq', if_neg hnotlt, ← hK_succ, ← hS_succ] at hrest
          have hmid' : ∀ j ∈ Finset.Icc 1 (r - 1 - 1), n ≤ circuitNext^[s + 1 + j] n := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            have := hmid (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rwa [show s + 1 + j = s + (j + 1) by omega]
          have he' : e ≤ circuitDropStep (circuitNext^[s + 1 + (r - 1 - 1)] n) := by
            simpa [show s + 1 + (r - 1 - 1) = s + (r - 1) by omega] using he
          have hc' : 3 ^ circuitRise n (s + 1 + (r - 1)) <
              2 ^ (circuitClock n (s + 1 + (r - 1)) - e) := by
            simpa [show s + 1 + (r - 1) = s + r by omega] using hc
          have hres := ih (s := s + 1) (r := r - 1) (e := e)
            (by rw [Function.iterate_succ_apply']; exact (circuitNext_spec hodd).2.1)
            (by omega) (by omega) he' hmid' hrest hc'
          simpa [show s + 1 + (r - 1) = s + r by omega] using hres
      · rw [if_neg htop] at hok; cases hok
    · rw [if_neg hcur] at hok; cases hok

/-! ## Section 6: General Cycle-to-Open-Descent Bridge & Unconditional `r ≤ 5` Theorems -/

/-- **General `r`-Circuit Cycle Exclusion from Open-Circuit Strict Descent:**
Any theorem excluding contracting non-descending open `r`-circuit prefixes for odd `m > 1`
immediately forces every positive odd Syracuse cycle with `r` steps of `v₂ ≥ 2` to be `{1}`. -/
theorem no_r_circuit_cycle_of_open_descent {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r)
    (hcnt : syracuseGeTwoCount n K = r)
    (hdesc : ∀ {m : ℕ}, Odd m → 1 < m →
      (∀ t : ℕ, m ≤ syracuseStep^[t] m) →
      3 ^ circuitRise m r < 2 ^ circuitClock m r →
      ∃ j ∈ Finset.Icc 1 r, circuitNext^[j] m < m) :
    n = 1 ∧ K = r := by
  have hK_pos : 0 < K := by
    by_contra h0; have : K = 0 := by omega
    rw [this] at hcnt; simp [syracuseGeTwoCount] at hcnt; omega
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_pos⟩
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (Finset.range K) (fun j => syracuseStep^[j] n) hne
  set m₀ := syracuseStep^[j₀] n with hm₀_def
  have hm₀_odd : Odd m₀ := odd_syracuseStep_iter hn j₀
  have hm₀_per : syracuseStep^[K] m₀ = m₀ := by
    rw [hm₀_def, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have hmod_step : ∀ u : ℕ, syracuseStep^[u] n = syracuseStep^[u % K] n := by
    intro u
    have hdiv := Nat.div_add_mod u K
    have hq : ∀ q rem : ℕ, syracuseStep^[K * q + rem] n = syracuseStep^[rem] n := by
      intro q rem
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_right_comm, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [← hdiv]
    exact hq (u / K) (u % K)
  have hm₀_min : ∀ t : ℕ, m₀ ≤ syracuseStep^[t] m₀ := by
    intro t
    have h1 : syracuseStep^[t] m₀ = syracuseStep^[(t + j₀) % K] n := by
      rw [hm₀_def, ← Function.iterate_add_apply, hmod_step]
    rw [h1]
    exact hmin ((t + j₀) % K) (Finset.mem_range.mpr (Nat.mod_lt _ hK_pos))
  have hm₀_cnt : syracuseGeTwoCount m₀ K = r := by
    unfold syracuseGeTwoCount at hcnt ⊢
    rw [← hcnt]
    refine Finset.card_bij (fun j _ => (j + j₀) % K) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨Nat.mod_lt _ hK_pos, ?_⟩
      have heq : syracuseStep^[j] m₀ = syracuseStep^[(j + j₀) % K] n := by
        rw [hm₀_def, ← Function.iterate_add_apply, hmod_step]
      rw [← heq]; exact hj.2
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      have hmod := Nat.ModEq.add_right_cancel' j₀ hab
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod
      exact hmod
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      set j := (u + K - j₀ % K) % K
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hK_pos, ?_⟩
        have hmodj : (j + j₀) % K = u := by
          have hj₀_lt : j₀ < K := Finset.mem_range.mp hj₀
          dsimp [j]
          rw [Nat.mod_eq_of_lt hj₀_lt, Nat.mod_add_mod]
          have : u + K - j₀ + j₀ = u + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu.1]
        have heq : syracuseStep^[j] m₀ = syracuseStep^[u] n := by
          rw [hm₀_def, ← Function.iterate_add_apply, hmod_step, hmodj]
        rw [heq]; exact hu.2
      · have hj₀_lt : j₀ < K := Finset.mem_range.mp hj₀
        dsimp [j]
        rw [Nat.mod_eq_of_lt hj₀_lt, Nat.mod_add_mod]
        have : u + K - j₀ + j₀ = u + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu.1]
  have hprev_ge2 : 2 ≤ syracuseVal (syracuseStep^[K - 1] m₀) := by
    by_contra hlt
    have hprev_odd := odd_syracuseStep_iter hm₀_odd (K - 1)
    have hv1 : syracuseVal (syracuseStep^[K - 1] m₀) = 1 := by
      have := syracuseVal_pos hprev_odd; omega
    have hstep := two_pow_mul_syracuseStep (syracuseStep^[K - 1] m₀)
    rw [hv1, pow_one] at hstep
    have hret : syracuseStep (syracuseStep^[K - 1] m₀) = m₀ := by
      have h1 : syracuseStep^[K] m₀ = syracuseStep (syracuseStep^[K - 1] m₀) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos]
        exact Function.iterate_succ_apply' syracuseStep (K - 1) m₀
      exact h1.symm.trans hm₀_per
    rw [hret] at hstep
    have hmin_prev := hm₀_min (K - 1)
    have hprev_pos : 1 ≤ syracuseStep^[K - 1] m₀ := by obtain ⟨t, ht⟩ := hprev_odd; omega
    omega
  have hKr_eq_K : circuitRise m₀ r = K := by
    have hcnt_r := (circuitNext_iter_eq_syracuse hm₀_odd r).2.1
    have hKr_pos : 1 ≤ circuitRise m₀ r :=
      le_trans (circuitRiseStep_pos hm₀_odd) (circuitRiseStep_le_circuitRise hr1)
    have hKr_last : 2 ≤ syracuseVal (syracuseStep^[circuitRise m₀ r - 1] m₀) := by
      have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
      have hrise_r : circuitRise m₀ r =
          circuitRise m₀ (r - 1) + circuitRiseStep (circuitNext^[r - 1] m₀) := by
        conv_lhs => rw [hr_eq]
        simp [circuitRise, Finset.sum_range_succ]
      have hnr_odd := odd_circuitNext_iter hm₀_odd (r - 1)
      have hkr_pos := circuitRiseStep_pos hnr_odd
      have hprev := (circuitNext_iter_eq_syracuse hm₀_odd (r - 1)).1
      have hval := (circuitNext_eq_syracuseStep_iter hnr_odd).2.1
      have hstep : syracuseStep^[circuitRise m₀ r - 1] m₀ =
          syracuseStep^[circuitRiseStep (circuitNext^[r - 1] m₀) - 1] (circuitNext^[r - 1] m₀) := by
        have hidx : circuitRise m₀ r - 1 =
            (circuitRiseStep (circuitNext^[r - 1] m₀) - 1) + circuitRise m₀ (r - 1) := by omega
        rw [hidx, Function.iterate_add_apply, hprev]
      rw [hstep, hval]; have := (circuitNext_spec hnr_odd).1; omega
    by_contra hne_K
    rcases lt_or_gt_of_ne hne_K with hlt | hgt
    · have hsub : (Finset.range (circuitRise m₀ r)).filter
            (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) ⊂
          (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) := by
        rw [Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.range_mono hlt.le))]
        exact ⟨K - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprev_ge2⟩,
          by simp; omega⟩
      have hcard := Finset.card_lt_card hsub
      unfold syracuseGeTwoCount at hcnt_r hm₀_cnt
      omega
    · have hsub : (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) ⊂
          (Finset.range (circuitRise m₀ r)).filter
            (fun j => 2 ≤ syracuseVal (syracuseStep^[j] m₀)) := by
        rw [Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.range_mono hgt.le))]
        exact ⟨circuitRise m₀ r - 1,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hKr_last⟩,
          by simp; omega⟩
      have hcard := Finset.card_lt_card hsub
      unfold syracuseGeTwoCount at hcnt_r hm₀_cnt
      omega
  have hnd : ∀ j ∈ Finset.Icc 1 r, m₀ ≤ circuitNext^[j] m₀ := by
    intro j _
    rw [← (circuitNext_iter_eq_syracuse hm₀_odd j).1]
    exact hm₀_min _
  have hret_r : circuitNext^[r] m₀ = m₀ := by
    rw [← (circuitNext_iter_eq_syracuse hm₀_odd r).1, hKr_eq_K, hm₀_per]
  have hcontract : 3 ^ circuitRise m₀ r < 2 ^ circuitClock m₀ r := by
    have hid := open_circuit_product_identity hm₀_odd r
    rw [hret_r] at hid
    have hm₀_pos : 0 < m₀ := by obtain ⟨t, ht⟩ := hm₀_odd; omega
    have hprod_eq :
        2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ =
          ∏ j ∈ Finset.range r,
            (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1) := by
      have hrew : 2 ^ circuitDrop m₀ r * m₀ * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ =
          m₀ * (2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀) := by ring
      rw [hrew] at hid
      exact Nat.eq_of_mul_eq_mul_left hm₀_pos hid
    have hstep_lt : ∀ j ∈ Finset.range r,
        3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀ <
          2 ^ circuitRiseStep (circuitNext^[j] m₀) *
            (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1) := by
      intro j _
      have hj_odd := odd_circuitNext_iter hm₀_odd j
      obtain ⟨_, ha_pos, hbot⟩ := circuitParam_spec hj_odd
      have hk_pos := circuitRiseStep_pos hj_odd
      have h2lt3 : 2 ^ circuitRiseStep (circuitNext^[j] m₀) < 3 ^ circuitRiseStep (circuitNext^[j] m₀) :=
        Nat.pow_lt_pow_left (by norm_num) (by omega)
      have ha3 : 1 ≤ circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) :=
        Nat.mul_pos ha_pos (by positivity)
      have h2lt3Z : (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) <
          (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) := by exact_mod_cast h2lt3
      have hbotZ : (circuitNext^[j] m₀ : ℤ) + 1 =
          (circuitParam (circuitNext^[j] m₀) : ℤ) * (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) := by
        exact_mod_cast hbot
      zify [ha3]
      have hdiff :
          (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) *
              ((circuitParam (circuitNext^[j] m₀) : ℤ) *
                (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) - 1) -
            (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) * (circuitNext^[j] m₀ : ℤ) =
          (3 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) -
            (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) := by
        have : (circuitNext^[j] m₀ : ℤ) =
            (circuitParam (circuitNext^[j] m₀) : ℤ) *
              (2 : ℤ) ^ circuitRiseStep (circuitNext^[j] m₀) - 1 := by linarith
        rw [this]; ring
      linarith
    have hprod_lt :
        ∏ j ∈ Finset.range r, (3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀) <
        ∏ j ∈ Finset.range r, (2 ^ circuitRiseStep (circuitNext^[j] m₀) *
          (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1)) := by
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr1
      rw [← Finset.mul_prod_erase (Finset.range r) _ h0,
          ← Finset.mul_prod_erase (Finset.range r) _ h0]
      have hle_rest :
          ∏ j ∈ (Finset.range r).erase 0,
            (3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀) ≤
          ∏ j ∈ (Finset.range r).erase 0,
            (2 ^ circuitRiseStep (circuitNext^[j] m₀) *
              (circuitParam (circuitNext^[j] m₀) * 3 ^ circuitRiseStep (circuitNext^[j] m₀) - 1)) :=
        Finset.prod_le_prod' fun j hj => (hstep_lt j (Finset.mem_of_mem_erase hj)).le
      have hpos_rest :
          0 < ∏ j ∈ (Finset.range r).erase 0,
            (3 ^ circuitRiseStep (circuitNext^[j] m₀) * circuitNext^[j] m₀) :=
        Finset.prod_pos fun j _ =>
          Nat.mul_pos (by positivity) (by obtain ⟨t, ht⟩ := odd_circuitNext_iter hm₀_odd j; omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_rest)
        (Nat.mul_lt_mul_of_pos_right (hstep_lt 0 h0) (lt_of_lt_of_le hpos_rest hle_rest))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← hprod_eq] at hprod_lt
    have hrew : 2 ^ circuitRise m₀ r * (2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀) =
        2 ^ circuitClock m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ := by
      unfold circuitClock; rw [pow_add, mul_assoc]
    change 3 ^ circuitRise m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀ <
        2 ^ circuitRise m₀ r * (2 ^ circuitDrop m₀ r * ∏ j ∈ Finset.range r, circuitNext^[j] m₀) at hprod_lt
    rw [hrew] at hprod_lt
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  have hm₀_eq_one : m₀ = 1 := by
    by_contra hne1
    have hgt1 : 1 < m₀ := by obtain ⟨t, ht⟩ := hm₀_odd; omega
    obtain ⟨j, hj, hlt⟩ := hdesc hm₀_odd hgt1 hm₀_min hcontract
    have hge := hnd j hj
    omega
  have hsyr1 : ∀ t : ℕ, syracuseStep^[t] 1 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold syracuseStep syracuseVal
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show 3 * 1 + 1 = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
      norm_num
  have hn1 : n = 1 := by
    have hstep_n : syracuseStep^[K - j₀] m₀ = n := by
      have hj₀_lt : j₀ < K := Finset.mem_range.mp hj₀
      rw [hm₀_def, ← Function.iterate_add_apply, show K - j₀ + j₀ = K by omega, hper]
    rw [hm₀_eq_one, hsyr1] at hstep_n
    exact hstep_n.symm
  have hKr : K = r := by
    rw [hn1] at hcnt
    have h1 : syracuseGeTwoCount 1 K = K := by
      unfold syracuseGeTwoCount
      have : (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] 1)) = Finset.range K := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro _
        rw [hsyr1 j]
        have : syracuseVal 1 = 2 := by
          unfold syracuseVal
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          rw [show 3 * 1 + 1 = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
        omega
      rw [this, Finset.card_range]
    omega
  exact ⟨hn1, hKr⟩

/-- **Unconditional Partial-Drop `FIRST` Strict Descent (`r ∈ {1, 2, 3, 4, 5}`):**
For EVERY odd `n > 1`, EVERY `r ∈ {1, 2, 3, 4, 5}`, and EVERY partial final drop
`e ≤ circuitDropStep (circuitNext^[r - 1] n)` whose total clock contracts
(`3^(K_r) < 2^(S_r - e)`), either some intermediate circuit bottom `circuitNext^[j] n < n`
(`1 ≤ j < r`) OR the partial-drop state itself descends (`2^e * circuitNext^[r] n < n`).
Zero Barina import, zero `sorry`, zero `native_decide`. -/
theorem open_circuit_first_descent_le_five {n r e : ℕ} (hn : Odd n) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (he : e ≤ circuitDropStep (circuitNext^[r - 1] n))
    (hc : 3 ^ circuitRise n r < 2 ^ (circuitClock n r - e)) :
    (∃ j ∈ Finset.Icc 1 (r - 1), circuitNext^[j] n < n) ∨
      2 ^ e * circuitNext^[r] n < n := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hmid, hend⟩ := hnot
  have he_tot : e ≤ circuitDrop n r := by
    have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => circuitDropStep (circuitNext^[j] n))
      (fun _ _ => Nat.zero_le _) hmem
    exact he.trans hle
  have hn_lt : n + 1 < 690 := open_fiveCircuit_n_lt_690 hn hr1 hr5 he_tot hmid hend hc
  obtain ⟨k, rfl⟩ := hn
  have hm_lt : k - 1 < 344 := by omega
  have hchk := checkFirst_of_lt_344 hm_lt
  have h2m : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  rw [h2m] at hchk
  have hdesc := checkFirstAux_sound (n := 2 * k + 1) (rem := 5) (s := 0) (r := r) (e := e)
    ⟨k, rfl⟩ hr1 hr5 (by simpa using he) (by simpa using hmid)
    (by simpa [circuitRise, circuitDrop, circuitClock] using hchk)
    (by simpa using hc)
  have : 2 ^ e * circuitNext^[r] (2 * k + 1) < 2 * k + 1 := by simpa using hdesc
  omega

/-- **Unconditional Open-Circuit Strict Descent (`r ∈ {1, 2, 3, 4, 5}`):**
Full-bottom (`e = 0`) specialization of `open_circuit_first_descent_le_five`. -/
theorem open_circuit_strict_descent_le_five {n r : ℕ} (hn : Odd n) (h1 : 1 < n)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hc : 3 ^ circuitRise n r < 2 ^ circuitClock n r) :
    ∃ j ∈ Finset.Icc 1 r, circuitNext^[j] n < n := by
  rcases open_circuit_first_descent_le_five hn h1 hr1 hr5 (Nat.zero_le _) (by simpa using hc) with
    ⟨j, hj, hlt⟩ | hlt
  · rw [Finset.mem_Icc] at hj
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, hlt⟩
  · exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, by simpa using hlt⟩

/-- **Unconditional 5-Circuit Cycle Exclusion on literal `syracuseStep`:**
Every positive odd Syracuse cycle containing `r ∈ {1, 2, 3, 4, 5}` steps with `v₂ ≥ 2`
is the trivial cycle `n = 1` (with `K = r`). Zero Barina import. -/
theorem no_le_five_circuit_cycle_syracuse {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ K = r :=
  no_r_circuit_cycle_of_open_descent hn hper hr1 hcnt
    (fun hm h1 _ hc => open_circuit_strict_descent_le_five hm h1 hr1 hr5 hc)

/-- **Unconditional 5-Circuit Cycle Exclusion on literal `Collatz.step`:**
Every positive odd Syracuse cycle with `r ∈ {1, 2, 3, 4, 5}` steps of valuation `v₂ ≥ 2`
is the literal Collatz cycle `1 → 4 → 2 → 1`. Zero Barina import. -/
theorem no_le_five_circuit_cycle_collatz {n K r : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    (hcnt : syracuseGeTwoCount n K = r) :
    n = 1 ∧ Collatz.step^[3] n = n := by
  obtain ⟨rfl, _⟩ := no_le_five_circuit_cycle_syracuse hn hper hr1 hr5 hcnt
  exact ⟨rfl, by decide⟩

end FareyOpenDescent
end Langlands
