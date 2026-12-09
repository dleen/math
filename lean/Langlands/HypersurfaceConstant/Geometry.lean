import Langlands.HypersurfaceConstant.Bounds

namespace Langlands.HypersurfaceConstant

open scoped BigOperators

noncomputable section

/-- The loss from dividing the trace by the primitive rank at degree at least three. -/
theorem degree_factor_bound {d : ℝ} (hd : 3 ≤ d) {n : ℕ} (hn : 0 < n) :
    2 * d / (d - 1)^n ≤ 6 / (2 : ℝ)^n := by
  have hd' : (0 : ℝ) < d - 1 := by linarith
  apply (div_le_div_iff₀ (pow_pos hd' _) (by positivity : (0 : ℝ) < 2^n)).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ', pow_succ']
  have h : (2 * d) * 2 * 2^m ≤ (6 * (d - 1)) * (d - 1)^m := by
    apply mul_le_mul
    · linarith
    · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    · positivity
    · positivity
  convert h using 1 <;> ring

theorem geometric_normalized_trace {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    {Q β signedTrace normalizedTrace : ℝ} (hQ : 0 < Q) (hQ3 : Q ≤ 3) (hβ : 0 < β)
    (rankBound : ((d : ℝ) - 1)^n / (2 * (d : ℝ)) ≤ β)
    (pointBound : |signedTrace| ≤ Q^(n-1))
    (normalization : |normalizedTrace| = |signedTrace| / (Real.sqrt Q)^(n-2) / β) :
    |normalizedTrace| ≤ 6 * (Real.sqrt 3 / 2)^n := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdf : (0 : ℝ) < d - 1 := by linarith
  have hs := Real.sqrt_pos.2 hQ
  have hpow : Q^(n-1) / (Real.sqrt Q)^(n-2) = (Real.sqrt Q)^n := by
    apply (div_eq_iff (pow_pos hs _).ne').2
    conv_lhs => rw [← Real.sq_sqrt hQ.le, ← pow_mul]
    rw [← pow_add, show 2 * (n - 1) = n + (n - 2) by omega]
  rw [normalization]
  calc
    _ ≤ Q^(n-1) / (Real.sqrt Q)^(n-2) / β :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right pointBound (pow_nonneg hs.le _)) hβ.le
    _ = (Real.sqrt Q)^n / β := by rw [hpow]
    _ ≤ (Real.sqrt Q)^n / (((d : ℝ) - 1)^n / (2 * (d : ℝ))) :=
      div_le_div_of_nonneg_left (pow_nonneg hs.le _) (by positivity) rankBound
    _ = (Real.sqrt Q)^n * (2 * d / ((d : ℝ) - 1)^n) := by rw [div_div_eq_mul_div, mul_div_assoc]
    _ ≤ (Real.sqrt 3)^n * (6 / (2 : ℝ)^n) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ hs.le (Real.sqrt_le_sqrt hQ3) _
      · exact degree_factor_bound hd' (by omega)
      · positivity
      · positivity
    _ = _ := by rw [div_pow]; ring

/-- The input supplied by smooth reduction and the trace formula. The sign of
the primitive trace has already been incorporated in `signedTrace`. -/
structure SmallPrimePointCount (n d : ℕ) (Q β normalizedTrace : ℝ) where
  points : ℝ
  ambient : ℝ
  signedTrace : ℝ
  pointsNonnegative : 0 ≤ points
  ambientBound : ambient ≤ Q^(n-1)
  traceFormula : signedTrace = points - ambient
  ambientUpper : signedTrace ≤ Q^(n-1)
  normalization : |normalizedTrace| = |signedTrace| / (Real.sqrt Q)^(n-2) / β

theorem finite_field_estimate {n d : ℕ} {Q β x : ℝ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    (hQ : 0 < Q) (hQ3 : Q ≤ 3) (hβ : 0 < β)
    (rankBound : ((d : ℝ) - 1)^n / (2 * (d : ℝ)) ≤ β) (c : SmallPrimePointCount n d Q β x) :
    |x| ≤ 6 * (Real.sqrt 3 / 2)^n :=
  geometric_normalized_trace hn hd hQ hQ3 hβ rankBound
    (point_count_trace_bound c.pointsNonnegative c.ambientBound c.traceFormula c.ambientUpper)
    c.normalization

private theorem prime_indices_positive : ∀ p ∈ primeIndices, 0 < p.1 := by
  decide +kernel

/-- Discharge the small-prime trace hypothesis in the geometric sweeps using
point counts and the primitive-rank lower bound. -/
theorem geometric_formula_of_point_counts {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d)
    (f : StandardFormula n d) (hrank : 0 < primitiveRank n d)
    (rankBound : ((d : ℝ) - 1)^n / (2 * (d : ℝ)) ≤ primitiveRank n d)
    (counts : ∀ p ∈ primeIndices, p.1 ^ (p.2 + 1) < 4 →
      SmallPrimePointCount n d (p.1 ^ (p.2 + 1) : ℕ) (primitiveRank n d) (f.traces p).re)
    (smallCost : ∀ k : Schedule, k.kind = .geometry →
      (∑ p ∈ (activePrimes k.window).filter (fun p => ¬ 4 ≤ p.1 ^ (p.2 + 1)),
        primeCost k.window p) ≤ 6)
    (evenBaseline : n % 2 = 0 → 555 ≤ ratio n d) : GeometricFormula n d f := by
  refine ⟨?_, smallCost, evenBaseline⟩
  intro p hp hsmall
  have hpos : 0 < p.1 ^ (p.2 + 1) := Nat.pow_pos (prime_indices_positive p hp)
  exact finite_field_estimate hn hd (by exact_mod_cast hpos)
    (by exact_mod_cast (show p.1 ^ (p.2 + 1) ≤ 3 by omega)) (by exact_mod_cast hrank)
    rankBound (counts p hp hsmall)

end

end Langlands.HypersurfaceConstant
