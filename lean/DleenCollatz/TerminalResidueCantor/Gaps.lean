import Mathlib

/-!
# Paper 19, Section 8: directed-gap arithmetic

The decimal gap bound and the displayed 100-step trajectory are independently
checked by the kernel. `ReciprocalCapCertificate` makes the unported finite
automaton and path-charging obligations explicit; the resulting caps are
conditional on that certificate, not assertions that its producers exist.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter
open scoped BigOperators Topology

namespace Collatz.TerminalResidueCantor

def residueIncrement (u : ℝ) : ℝ := Real.log (1 + 1 / (3 * u)) / Real.log 2

/-- Nine positive terms suffice for the required lower bound for `log 2`. -/
theorem log_two_lower : (69314718 / 100000000 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem residue_increment_lt_linear {u : ℝ} (hu : 0 < u) :
    residueIncrement u < 1 / (3 * u * Real.log 2) := by
  have h := Real.log_lt_sub_one_of_pos
    (show 0 < 1 + 1 / (3 * u) by positivity)
    (show 1 + 1 / (3 * u) ≠ 1 by
      have : 0 < 1 / (3 * u) := by positivity
      linarith)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_lt_iff₀ hlog).mpr
  field_simp at h ⊢
  nlinarith

/-- A rational atanh-series upper bound, with its full remainder retained. -/
theorem log_gap_ratio_upper :
    Real.log ((3 : ℝ) ^ 48 * 5244161 / (5 * 2 ^ 96)) / Real.log 2 <
      (785525 / 10000000 : ℝ) := by
  let q : ℝ := 105595803 / 100000000
  let z : ℝ := (q - 1) / (q + 1)
  have hq : ((3 : ℝ) ^ 48 * 5244161 / (5 * 2 ^ 96)) < q := by norm_num [q]
  have hrpos : 0 < ((3 : ℝ) ^ 48 * 5244161 / (5 * 2 ^ 96)) := by positivity
  have hlog := Real.log_lt_log hrpos hq
  have hseries := Real.sum_range_sub_log_div_le (x := z) (by norm_num [z, q]) 3
  have hratio : (1 + z) / (1 - z) = q := by norm_num [z, q]
  rw [hratio, abs_le] at hseries
  have hu : Real.log q < (54448441 / 1000000000 : ℝ) := by
    norm_num [Finset.sum_range_succ, z, q] at hseries
    linarith [hseries.2]
  have hl := log_two_lower
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  linarith

theorem ordinary_increment_gap_bound :
    Real.log (22 / 21 : ℝ) / Real.log 2 < (785525 / 10000000 : ℝ) := by
  have hcmp : Real.log (22 / 21 : ℝ) <
      Real.log ((3 : ℝ) ^ 48 * 5244161 / (5 * 2 ^ 96)) := by
    apply Real.log_lt_log (by norm_num)
    norm_num
  exact (div_lt_div_of_pos_right hcmp (Real.log_pos (by norm_num))).trans
    log_gap_ratio_upper

theorem residue_increment_le_seven {u : ℝ} (hu : 7 ≤ u) :
    residueIncrement u ≤ Real.log (22 / 21 : ℝ) / Real.log 2 := by
  have harg : 1 + 1 / (3 * u) ≤ (22 / 21 : ℝ) := by
    have : 1 / (3 * u) ≤ (1 / 21 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) harg) (Real.log_nonneg (by norm_num))

/-- The ordinary and exceptional endpoint estimates share one strict cap. -/
theorem directed_gap_bound {a b u : ℝ}
    (hgap : (7 ≤ u ∧ b - a < residueIncrement u) ∨
      b - a < Real.log ((3 : ℝ) ^ 48 * 5244161 / (5 * 2 ^ 96)) / Real.log 2) :
    b - a < (785525 / 10000000 : ℝ) := by
  rcases hgap with ⟨hu, h⟩ | h
  · exact (h.trans_le (residue_increment_le_seven hu)).trans ordinary_increment_gap_bound
  · exact h.trans log_gap_ratio_upper

/-- An increasing finite-residue approximation cannot be a gap's right end. -/
theorem gap_right_endpoint_not_path_limit {K : Set ℝ} {a b : ℝ}
    (hab : a < b) (hgap : ∀ x ∈ Ioo a b, x ∉ K)
    (approximation : ℕ → ℝ) (hmem : ∀ n, approximation n ∈ K)
    (hstrict : ∀ n, approximation n < b) (hlimit : Tendsto approximation atTop (𝓝 b)) : False := by
  obtain ⟨n, hn⟩ := (hlimit.eventually (Ioi_mem_nhds hab)).exists
  exact hgap (approximation n) ⟨hn, hstrict n⟩ (hmem n)

/-- A compactification by finite residues and strictly increasing path sums
therefore gives a finite-residue right endpoint for every bounded gap. -/
theorem gap_right_endpoint_finite {Node : Type*} {K : Set ℝ} (R : Node → ℝ)
    {a b : ℝ} (hab : a < b) (hb : b ∈ K)
    (hgap : ∀ x ∈ Ioo a b, x ∉ K)
    (hcompactification : ∀ x ∈ K, x ∈ range R ∨
      ∃ approximation : ℕ → ℝ, (∀ n, approximation n ∈ K) ∧
        (∀ n, approximation n < x) ∧ Tendsto approximation atTop (𝓝 x)) :
    ∃ u, R u = b := by
  rcases hcompactification b hb with h | ⟨approximation, hm, hs, hl⟩
  · exact h
  · exact (gap_right_endpoint_not_path_limit hab hgap approximation hm hs hl).elim

def shortcutStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def shortcutOddCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, k + 1 => (if n % 2 = 0 then 0 else 1) + shortcutOddCount (shortcutStep n) k

/-- Exact trajectory used for the exceptional endpoint `R(5)`. -/
theorem gap_witness_trajectory :
    (shortcutStep^[100]) 5244161 = 1 ∧ shortcutOddCount 5244161 100 = 49 := by
  decide

def unitLiftWeight : ℝ := 1/12 + 1/13 + 1/15 + 1/16 + 1/18 + 1/19 + 1/21 + 1/22

theorem unitLiftWeight_lt_half : unitLiftWeight < 1 / 2 := by norm_num [unitLiftWeight]

def capTable : Fin 8 → ℕ := ![
  85185838904721349, 82208484725503696, 75613909771204051, 69387216743579113,
  66870521957013043, 63408575072089273, 47929691750176041, 45319598062907681]

def priceWidth (i : Fin 8) : ℝ := if i.val = 7 then 1 / 4 else 1 / 2

/-- Residual interface, not an unconditional verification of the automaton.
`boundary` and `tail` include all omitted path and balance terms. -/
structure ReciprocalCapCertificate (reciprocalSum : ℝ) where
  boundary : ℝ
  tail : ℝ
  survival : Fin 8 → ℝ
  boundary_upper : boundary < 1 / 1000000
  tail_upper : tail < 1 / 1000000
  survival_upper : ∀ i, survival i ≤ ((capTable i : ℝ) + 1) / 10 ^ 18
  first_charge : reciprocalSum < boundary + tail + (15 / 8) * survival 0
  priced_charge : reciprocalSum < boundary + tail +
    unitLiftWeight * ∑ i, priceWidth i * survival i

/-- The displayed table enclosures suffice for both advertised rational caps.
The finite automaton and orbit charging must still produce the certificate. -/
theorem reciprocal_caps_of_certificate {reciprocalSum : ℝ}
    (cert : ReciprocalCapCertificate reciprocalSum) :
    reciprocalSum < 4 / 25 ∧ reciprocalSum < 63 / 500 := by
  have hs := cert.survival_upper 0
  norm_num [capTable] at hs
  have hsum : (∑ i, priceWidth i * cert.survival i) ≤
      ∑ i, priceWidth i * (((capTable i : ℝ) + 1) / 10 ^ 18) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left (cert.survival_upper i)
    simp only [priceWidth]
    split_ifs <;> norm_num
  have hW : 0 ≤ unitLiftWeight := by norm_num [unitLiftWeight]
  have hp := cert.priced_charge
  norm_num [Fin.sum_univ_succ, priceWidth, unitLiftWeight] at hp
  have hpriced := mul_le_mul_of_nonneg_left hsum hW
  norm_num [Fin.sum_univ_succ, priceWidth, capTable, unitLiftWeight] at hpriced
  constructor
  · linarith [cert.first_charge, cert.boundary_upper, cert.tail_upper]
  · linarith [hp, cert.boundary_upper, cert.tail_upper]

end Collatz.TerminalResidueCantor
