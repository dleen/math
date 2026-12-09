import DleenMath.IntervalEndpoints.Core
import DleenMath.IntervalEndpoints.Moving

/-!
# Finite return-word identities and aperiodicity (Paper 18)

These results supply elementary steps in the endpoint and return-word proofs.
The full finite-prefix transfer lemma and the irrational rotation towers are
not supplied by this file.
-/
namespace DleenMath.IntervalEndpoints
open Filter
open scoped BigOperators Topology

/-- The discounted real value of a finite tile. -/
noncomputable def tileValue (P q : ℤ) (c : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (c j : ℝ) * (q / P : ℝ) ^ j

/-- `eq:two-return-telescope`, with signs rearranged. The endpoint is an
integer and no bound on its ordinary absolute value is assumed. -/
theorem tile_telescope (P q : ℤ) (hP : P ≠ 0) (x c : ℕ → ℤ) (a m : ℕ)
    (hrec : ∀ j < m, q * x (a + j + 1) = P * x (a + j) + c j) :
    (P : ℝ) * x a + tileValue P q c m =
      (P : ℝ) * (q / P : ℝ) ^ m * x (a + m) := by
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  induction m with
  | zero => simp [tileValue]
  | succ m ih =>
    have hi := ih (fun j hj => hrec j (by omega))
    have he : (q : ℝ) * x (a + m + 1) = (P : ℝ) * x (a + m) + c m := by
      exact_mod_cast hrec m (by omega)
    simp only [tileValue, Finset.sum_range_succ] at *
    calc
      _ = (q / P : ℝ) ^ m * ((P : ℝ) * x (a + m) + c m) := by
        have hh := congrArg (fun v : ℝ => v + (c m : ℝ) * (q / P : ℝ) ^ m) hi
        nlinarith
      _ = (q / P : ℝ) ^ m * ((q : ℝ) * x (a + m + 1)) := by rw [he]
      _ = _ := by rw [pow_succ]; simp only [Nat.add_assoc]; field_simp

/-- If carries repeat periodically on a tail, the integer states repeat with
that same period. This proves the aperiodicity step used in `thm:endpoints`.
It also covers negative numerators. -/
theorem periodic_carries_force_periodic_states (P q : ℤ) (hq : 2 ≤ q)
    (hcop : IsCoprime P q) (x : ℕ → ℤ) (N h : ℕ)
    (hper : ∀ n ≥ N, carry P q x (n + h) = carry P q x n) :
    ∀ a ≥ N, x (a + h) = x a := by
  intro a ha
  have hd (m : ℕ) : q ^ m ∣ x (a + h) - x a := by
    apply equal_factor_dvd P q hcop x a (a + h) m
    intro j _
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hper (a + j) (by omega)
  by_contra hn
  have hne : x (a + h) - x a ≠ 0 := sub_ne_zero.mpr hn
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show (1 : ℤ) < q by omega)
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hqr).eventually_gt_atTop
    |((x (a + h) - x a : ℤ) : ℝ)|).exists
  have hh := Int.le_abs_of_dvd hne (hd m)
  have hr : (q : ℝ) ^ m ≤ |((x (a + h) - x a : ℤ) : ℝ)| := by exact_mod_cast hh
  exact hm.not_ge hr

/-- An eventually periodic integer state sequence has a finite-value prefix
cover. This elementary reduction keeps the period independent of the start. -/
theorem periodic_state_prefix_cover (x : ℕ → ℤ) (N h : ℕ) (hh : 0 < h)
    (hper : ∀ a ≥ N, x (a + h) = x a) (n : ℕ) :
    ∃ j < N + h, x n = x j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N + h
    · exact ⟨n, hn, rfl⟩
    · have hsub : n - h < n := by omega
      obtain ⟨j, hj, hval⟩ := ih (n - h) hsub
      refine ⟨j, hj, ?_⟩
      have hp := hper (n - h) (by omega)
      rw [Nat.sub_add_cancel (show h ≤ n by omega)] at hp
      exact hp.trans hval

/-- An unbounded integer lift cannot have an eventually periodic carry word.
This result needs no bound on the carry alphabet. -/
theorem unbounded_not_eventually_periodic_carries (P q : ℤ) (hq : 2 ≤ q)
    (hcop : IsCoprime P q) (x : ℕ → ℤ) (hx : Unbounded x) :
    ¬ ∃ N h : ℕ, 0 < h ∧ ∀ n ≥ N, carry P q x (n + h) = carry P q x n := by
  rintro ⟨N, h, hh, hper⟩
  have hp := periodic_carries_force_periodic_states P q hq hcop x N h hper
  let C : ℝ := ∑ j ∈ Finset.range (N + h), |(x j : ℝ)|
  obtain ⟨n, hn⟩ := hx C
  obtain ⟨j, hj, hval⟩ := periodic_state_prefix_cover x N h hh hp n
  have hb : |(x j : ℝ)| ≤ C :=
    Finset.single_le_sum (f := fun j => |(x j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)
  rw [hval] at hn
  exact hn.not_ge hb

/-- The ordinary absolute-value bound in `eq:two-return-telescope`, for
signed letters as needed by `prop:equaltiles`. -/
theorem tileValue_bound (P q : ℤ) (hq : 0 ≤ q) (hPq : q < P)
    (S : ℝ) (hS : 0 ≤ S) (c : ℕ → ℤ) (m : ℕ)
    (hc : ∀ j < m, |(c j : ℝ)| ≤ S) :
    |tileValue P q c m| ≤ (P : ℝ) * S / (P - q) := by
  have hqr : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hpr : (q : ℝ) < P := by exact_mod_cast hPq
  have hP : (0 : ℝ) < P := lt_of_le_of_lt hqr hpr
  let r : ℝ := q / P
  have hr0 : 0 ≤ r := div_nonneg hqr hP.le
  have hr1 : r < 1 := (div_lt_one hP).mpr hpr
  have hgeom : (∑ j ∈ Finset.range m, r ^ j) ≤ 1 / (1 - r) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr
    have hh := geom_sum_mul_neg r m
    nlinarith [pow_nonneg hr0 m]
  calc
    _ ≤ ∑ j ∈ Finset.range m, |(c j : ℝ) * r ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m, S * r ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 j)]
      exact mul_le_mul_of_nonneg_right (hc j (Finset.mem_range.mp hj)) (pow_nonneg hr0 j)
    _ = S * ∑ j ∈ Finset.range m, r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ S * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hS
    _ = _ := by dsimp [r]; field_simp

end DleenMath.IntervalEndpoints
