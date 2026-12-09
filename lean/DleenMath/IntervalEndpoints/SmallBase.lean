import DleenMath.IntervalEndpoints.Balanced

/-!
# Elementary balanced-carry exclusion below q^2

This is the small-numerator part of `thm:two-return-sturmian`. The general
numerator range still needs the finite-prefix transfer and rotation towers.
-/
namespace DleenMath.IntervalEndpoints
open Filter
open scoped Topology

/-- No unbounded integer lift in q<P<q^2 has a fixed coding of an infinite
balanced binary carry word. Both signs of the initial shadow are covered.
This proof uses only clean-factor divisibility and finite balance. -/
theorem small_base_balanced_carries_excluded (P q : ℤ) (hq : 2 ≤ q) (hP : q < P)
    (hsmall : P < q * q) (hcop : IsCoprime P q)
    (x : ℕ → ℤ) (hx : Unbounded x) (c : ℕ → Bool)
    (hc : ∀ s, BalancedPrefix c s) (phi : Bool → ℤ)
    (hcode : ∀ n, carry P q x n = phi (c n)) : False := by
  classical
  let A := max (phi false).natAbs (phi true).natAbs
  have hletter (b : Bool) : |phi b| ≤ (A : ℤ) := by
    rw [← Int.natCast_natAbs]
    cases b
    · exact_mod_cast Nat.le_max_left (phi false).natAbs (phi true).natAbs
    · exact_mod_cast Nat.le_max_right (phi false).natAbs (phi true).natAbs
  have hA (n : ℕ) : |(carry P q x n : ℝ)| ≤ (A : ℝ) := by
    have h := hletter (c n)
    rw [← hcode n] at h
    exact_mod_cast h
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hpr : (q : ℝ) < P := by exact_mod_cast hP
  have hpp : (0 : ℝ) < P := lt_trans hqr hpr
  obtain ⟨gamma, _, hgamma⟩ := exists_shadow P q x A (by omega)
    (by rwa [abs_of_pos hpp]) hA
  rw [abs_of_pos hpp] at hgamma
  let beta : ℝ := P / q
  let B : ℝ := (A : ℝ) / (P - q)
  have hb1 : 1 < beta := (one_lt_div hqr).mpr hpr
  have hbp : 0 < beta := lt_trans zero_lt_one hb1
  have hB : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hgn : gamma ≠ 0 := shadow_ne_zero hx hgamma
  let gain := |gamma| * ((beta - 1) / beta)
  have hgain : 0 < gain := mul_pos (abs_pos.mpr hgn) (div_pos (by linarith) hbp)
  have hlarge := ((tendsto_pow_atTop_atTop_of_one_lt hb1).const_mul_atTop hgain).eventually_gt_atTop (2 * B)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  let C := 2 * (|gamma| + B) * beta ^ (N + 1)
  have hall (m : ℕ) : (q : ℝ) ^ m ≤ C * beta ^ m := by
    have hbalanced : BalancedPrefix (fun n => c (N + n)) (2 * m + 1) := by
      intro a b k ha hb
      have h := hc (N + (2 * m + 1)) (N + a) (N + b) k (by omega) (by omega)
      simpa only [ones, binaryLetter, Nat.add_assoc] using h
    obtain ⟨i, j, hij, hj, _, hmatch⟩ := balanced_early_repeat
      (fun n => c (N + n)) (2 * m + 1) m hbalanced le_rfl phi
    have hbounds := shadow_difference_bounds (by rw [abs_of_pos hbp]; exact hb1) hB hgamma
      (show N + i < N + j by omega)
    rw [abs_of_pos hbp] at hbounds
    have hlow := hN (N + j) (by omega)
    have hne : x (N + j) - x (N + i) ≠ 0 := by
      intro hz
      have he : |((x (N + j) - x (N + i) : ℤ) : ℝ)| = 0 := by rw [hz]; simp
      have hb0 := hbounds.1
      rw [he] at hb0
      change 2 * B < gain * beta ^ (N + j) at hlow
      change gain * beta ^ (N + j) - 2 * B ≤ 0 at hb0
      linarith [hb0]
    have hd := equal_factor_dvd P q hcop x (N + i) (N + j) m (by
      intro k hk
      rw [hcode, hcode]
      simpa only [Nat.add_assoc] using (hmatch k hk).symm)
    have hle : (q : ℝ) ^ m ≤ |((x (N + j) - x (N + i) : ℤ) : ℝ)| := by
      exact_mod_cast Int.le_abs_of_dvd hne hd
    calc
      _ ≤ _ := hle
      _ ≤ 2 * (|gamma| + B) * beta ^ (N + j) := hbounds.2
      _ ≤ 2 * (|gamma| + B) * beta ^ (N + 1 + m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1.le (by omega)) (by positivity)
      _ = C * beta ^ m := by dsimp [C]; rw [pow_add]; ring
  have hbq : beta < (q : ℝ) := by
    apply (div_lt_iff₀ hqr).mpr
    exact_mod_cast hsmall
  have hratio : 1 < (q : ℝ) / beta := (one_lt_div hbp).mpr hbq
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_gt_atTop C).exists
  have hupper : ((q : ℝ) / beta) ^ m ≤ C := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hbp m)).mpr (hall m)
  exact hm.not_ge hupper

end DleenMath.IntervalEndpoints
