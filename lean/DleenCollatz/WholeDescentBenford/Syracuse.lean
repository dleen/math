import DleenCollatz.WholeDescentBenford.Floor

/-! # Paper 23: the common minimum and the actual Syracuse stopping time -/

namespace Collatz.WholeDescentBenford

open Function Finset
open scoped Classical

def oddPart (n : ℕ) : ℕ := n.divMaxPow 2

theorem oddPart_factorization (n : ℕ) :
    2 ^ Terras.twoAdicExponent n * oddPart n = n := by
  rw [Terras.twoAdicExponent, Nat.factorization_def n Nat.prime_two]
  exact Nat.pow_multiplicity_mul_divMaxPow 2 n

theorem oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  have h := oddPart_factorization n
  by_contra hz
  have : oddPart n = 0 := by omega
  rw [this, mul_zero] at h
  omega

theorem oddPart_odd {n : ℕ} (hn : 0 < n) : Odd (oddPart n) := by
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  exact Nat.not_dvd_divMaxPow (by decide) hn.ne'

theorem oddPart_of_odd {n : ℕ} (hn : Odd n) : oddPart n = n := by
  have h : ¬ 2 ∣ n := by simpa only [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hn
  simp [oddPart, Nat.divMaxPow, Nat.maxPowDvdDiv_of_not_dvd h]

@[simp] theorem oddPart_dyadic (n e : ℕ) : oddPart (2 ^ e * n) = oddPart n :=
  Nat.divMaxPow_base_pow_mul (by decide) n e

@[simp] theorem oddPart_two_mul (n : ℕ) : oddPart (2 * n) = oddPart n :=
  Nat.divMaxPow_base_mul (by decide) n

theorem syracuse_eq_oddPart (n : ℕ) : syracuse n = oddPart (3 * n + 1) := by
  have h := oddPart_factorization (3 * n + 1)
  change (3 * n + 1) / 2 ^ Terras.twoAdicExponent (3 * n + 1) = _
  nth_rw 1 [← h]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem oddPart_shortcut_even {n : ℕ} (hn : Even n) :
    oddPart (shortcut n) = oddPart n := by
  have h : 2 * shortcut n = n := Terras.two_mul_accelerated_eq_of_even hn
  exact (oddPart_two_mul (shortcut n)).symm.trans (congrArg oddPart h)

theorem oddPart_shortcut_odd {n : ℕ} (hn : Odd n) :
    oddPart (shortcut n) = syracuse n := by
  have h : 2 * shortcut n = 3 * n + 1 :=
    Terras.two_mul_accelerated_eq_of_not_even (Nat.not_even_iff_odd.mpr hn)
  rw [syracuse_eq_oddPart, ← h, oddPart_two_mul]

/-- Odd-count clock dictionary, valid even at an intermediate even state. -/
theorem syracuse_at_oddCount (n k : ℕ) :
    syracuse^[oddCount n k] (oddPart n) = oddPart (orbit n k) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
      have hc : oddCount n (k + 1) = oddCount n k +
          (if Odd (orbit n k) then 1 else 0) := by simp only [oddCount, sum_range_succ]
      rw [hc, orbit_succ]
      by_cases ho : Odd (orbit n k)
      · simp only [ite_eq_left ho, iterate_succ_apply', ih]
        rw [oddPart_of_odd ho, oddPart_shortcut_odd ho]
      · simp only [ite_eq_right ho, add_zero, ih]
        exact (oddPart_shortcut_even (Nat.not_odd_iff_even.mp ho)).symm

/-- Elementary dyadic path, also used in the companion first-entrance module. -/
theorem orbit_dyadic (e n : ℕ) : orbit (2 ^ e * n) e = n := by
  induction e with
  | zero => simp
  | succ e ih =>
      have he : Even (2 ^ (e + 1) * n) := by rw [pow_succ]; exact ⟨2 ^ e * n, by ring⟩
      change shortcut^[e + 1] (2 ^ (e + 1) * n) = n
      rw [iterate_succ_apply, show shortcut (2 ^ (e + 1) * n) = 2 ^ e * n from ?_]
      · exact ih
      · change Terras.accelerated _ = _
        rw [Terras.accelerated_eq_div_two_of_even he, pow_succ,
          Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem orbit_oddPart (n : ℕ) : orbit n (Terras.twoAdicExponent n) = oddPart n := by
  nth_rw 1 [← oddPart_factorization n]
  exact orbit_dyadic _ _

theorem syracuse_exponent_pos {v : ℕ} (hv : Odd v) :
    0 < Terras.twoAdicExponent (3 * v + 1) := by
  rw [Terras.twoAdicExponent]
  apply Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega)
  rw [← even_iff_two_dvd]
  obtain ⟨a, ha⟩ := hv
  exact ⟨3 * a + 2, by omega⟩

/-- A full valuation block consists of exactly that many shortcut steps. -/
theorem orbit_syracuse {v : ℕ} (hv : Odd v) :
    orbit v (Terras.twoAdicExponent (3 * v + 1)) = syracuse v := by
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (syracuse_exponent_pos hv).ne'
  have hedge := oddPart_factorization (3 * v + 1)
  have hfirst : 2 * shortcut v = 3 * v + 1 :=
    Terras.two_mul_accelerated_eq_of_not_even (Nat.not_even_iff_odd.mpr hv)
  have hstep : shortcut v = 2 ^ e * oddPart (3 * v + 1) := by
    rw [he, pow_succ] at hedge
    nlinarith
  rw [he]
  change shortcut^[e + 1] v = _
  rw [iterate_succ_apply, hstep, ← syracuse_eq_oddPart]
  exact orbit_dyadic e _

theorem syracuse_iterate_pos_odd {v : ℕ} (hv : 0 < v) (ho : Odd v) (k : ℕ) :
    0 < syracuse^[k] v ∧ Odd (syracuse^[k] v) := by
  induction k with
  | zero => exact ⟨hv, ho⟩
  | succ k ih =>
      rw [iterate_succ_apply', syracuse_eq_oddPart]
      exact ⟨oddPart_pos (by omega), oddPart_odd (by omega)⟩

theorem syracuse_iterate_reachable {v : ℕ} (hv : 0 < v) (ho : Odd v) (j : ℕ) :
    ∃ k, orbit v k = syracuse^[j] v := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + Terras.twoAdicExponent (3 * syracuse^[j] v + 1), ?_⟩
      rw [orbit_add, hk, orbit_syracuse (syracuse_iterate_pos_odd hv ho j).2,
        iterate_succ_apply']

theorem minimum_mono_orbit (n k : ℕ) : minimum n ≤ minimum (orbit n k) := by
  have h := minimum_le n (k + stop (orbit n k))
  simpa only [orbit_add, orbit_stop] using h

/-- Removing the initial halving prefix preserves the attained minimum. -/
theorem minimum_oddPart {n : ℕ} (hn : 0 < n) : minimum (oddPart n) = minimum n := by
  apply le_antisymm
  · have hh := syracuse_at_oddCount n (stop n)
    rw [orbit_stop, oddPart_of_odd (minimum_odd hn)] at hh
    obtain ⟨k, hk⟩ := syracuse_iterate_reachable (oddPart_pos hn) (oddPart_odd hn)
      (oddCount n (stop n))
    exact (minimum_le (oddPart n) k).trans_eq (hk.trans hh)
  · simpa only [orbit_oddPart] using minimum_mono_orbit n (Terras.twoAdicExponent n)

private theorem syracuse_minimum_attained (n : ℕ) :
    ∃ j, syracuse^[j] (oddPart n) = minimum n := by
  by_cases hn : 0 < n
  · refine ⟨oddCount n (stop n), ?_⟩
    rw [syracuse_at_oddCount, orbit_stop, oddPart_of_odd (minimum_odd hn)]
  · have hz : n = 0 := by omega
    subst n
    refine ⟨0, ?_⟩
    have h := minimum_le 0 0
    simp only [orbit_zero] at h
    simp [oddPart, show minimum 0 = 0 by omega]

/-- The paper's actual `J_*`, with the odd part used as the Syracuse start. -/
noncomputable def syracuseStop (n : ℕ) : ℕ := Nat.find (syracuse_minimum_attained n)

@[simp] theorem syracuse_stop_hits_minimum (n : ℕ) :
    syracuse^[syracuseStop n] (oddPart n) = minimum n :=
  Nat.find_spec (syracuse_minimum_attained n)

theorem syracuse_before_stop {n j : ℕ} (hj : j < syracuseStop n) :
    syracuse^[j] (oddPart n) ≠ minimum n := Nat.find_min (syracuse_minimum_attained n) hj

/-- Every Syracuse index strictly below the odd-count clock has an actual odd
shortcut start before the cut. This also proves that lookahead is not truncated. -/
theorem exists_odd_start_of_lt_count (n N j : ℕ) (hj : j < oddCount n N) :
    ∃ k < N, oddCount n k = j ∧ Odd (orbit n k) := by
  induction N with
  | zero => simp [oddCount] at hj
  | succ N ih =>
      have hc : oddCount n (N + 1) = oddCount n N +
          (if Odd (orbit n N) then 1 else 0) := by simp only [oddCount, sum_range_succ]
      by_cases hjN : j < oddCount n N
      · obtain ⟨k, hk, hcount, ho⟩ := ih hjN
        exact ⟨k, by omega, hcount, ho⟩
      · have ho : Odd (orbit n N) := by
          by_contra hno
          simp only [ite_eq_right hno, add_zero] at hc
          omega
        refine ⟨N, by omega, ?_, ho⟩
        simp only [ite_eq_left ho] at hc
        omega

/-- The Syracuse denominator is exactly the number of odd starts before the
shortcut cut. No assumption about eventual periodicity or convergence is used. -/
theorem syracuseStop_eq_oddCount {n : ℕ} (hn : 0 < n) :
    syracuseStop n = oddCount n (stop n) := by
  apply le_antisymm
  · apply Nat.find_min' (syracuse_minimum_attained n)
    rw [syracuse_at_oddCount, orbit_stop, oddPart_of_odd (minimum_odd hn)]
  · by_contra hlt
    obtain ⟨k, hk, hcount, ho⟩ := exists_odd_start_of_lt_count n (stop n) (syracuseStop n)
      (lt_of_not_ge hlt)
    have h := syracuse_at_oddCount n k
    rw [hcount, syracuse_stop_hits_minimum, oddPart_of_odd ho] at h
    exact ne_minimum_before_stop hk h.symm

theorem minimum_dyadic {n : ℕ} (hn : 0 < n) (e : ℕ) :
    minimum (2 ^ e * n) = minimum n := by
  rw [← minimum_oddPart (mul_pos (by positivity) hn), oddPart_dyadic, minimum_oddPart hn]

/-- Initial halvings do not alter the Syracuse stopping index. -/
theorem syracuseStop_dyadic {n : ℕ} (hn : 0 < n) (e : ℕ) :
    syracuseStop (2 ^ e * n) = syracuseStop n := by
  apply le_antisymm
  · apply Nat.find_min' (syracuse_minimum_attained (2 ^ e * n))
    rw [oddPart_dyadic, minimum_dyadic hn e]
    exact syracuse_stop_hits_minimum n
  · apply Nat.find_min' (syracuse_minimum_attained n)
    have h := syracuse_stop_hits_minimum (2 ^ e * n)
    simpa only [oddPart_dyadic, minimum_dyadic hn e] using h

/-- Zero-based indexing: `valuationAt n i` is the paper's `a_{i+1}(n)`. -/
def valuationAt (n i : ℕ) : ℕ :=
  Terras.twoAdicExponent (3 * syracuse^[i] (oddPart n) + 1)

theorem valuationAt_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < valuationAt n i :=
  syracuse_exponent_pos (syracuse_iterate_pos_odd (oddPart_pos hn) (oddPart_odd hn) i).2

def valuationBlock (j n i : ℕ) : Fin j → ℕ := fun r => valuationAt n (i + r)

noncomputable def valuationAverage (j : ℕ) (f : (Fin j → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (syracuseStop n), f (valuationBlock j n i)) / syracuseStop n

/-- Hypothesis (4) of the transfer proposition is exact for the valuation clock. -/
theorem valuationAverage_dyadic (j : ℕ) (f : (Fin j → ℕ) → ℝ)
    {n : ℕ} (hn : 0 < n) (e : ℕ) :
    valuationAverage j f (2 ^ e * n) = valuationAverage j f n := by
  have hblock : ∀ i, valuationBlock j (2 ^ e * n) i = valuationBlock j n i := by
    intro i
    funext r
    simp only [valuationBlock, valuationAt, oddPart_dyadic]
  simp only [valuationAverage, syracuseStop_dyadic hn e, hblock]

end Collatz.WholeDescentBenford
