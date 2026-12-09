import DleenCollatz.FibreEquidistribution.Progressions
import DleenCollatz.FibreEquidistribution.Excursions
import DleenCollatz.FibreEquidistribution.DyadicPrefix

/-!
# Paper 24: event transfer and finite basin witness certificates

The finite density criterion below consumes the P01 density on the filled
interval and the P05/P07 residue input. Choosing the asymptotic schedules
needed for a uniform polynomial witness theorem is a further obligation.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Finset Function
open scoped Classical

/-- Unlike visits to a general node, visits to 1 are invariant at 1 as well. -/
theorem visits_one_iff_step (n : ℕ) : Visits 1 n ↔ Visits 1 (shortcutStep n) := by
  constructor
  · rintro ⟨l,hl⟩
    cases l with
    | zero =>
      have hn : n = 1 := hl
      subst n
      exact ⟨1, by norm_num [shortcutStep, even_iff_two_dvd]⟩
    | succ l => exact ⟨l, by simpa only [iterate_succ_apply] using hl⟩
  · rintro ⟨l,hl⟩
    exact ⟨l+1, by simpa only [iterate_succ_apply] using hl⟩

theorem visits_one_iff_iterate (n k : ℕ) : Visits 1 n ↔ Visits 1 (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (visits_one_iff_step n).trans (ih _)

/-- A single coupling controls all events of the preserved coordinates. -/
theorem event_count_difference {α β : Type*} (s : Finset α) (V W : α → β) (E : β → Prop) :
    |(∑ j ∈ s, if E (V j) then (1:ℝ) else 0) -
      (∑ j ∈ s, if E (W j) then (1:ℝ) else 0)| ≤
      ((s.filter fun j => V j ≠ W j).card : ℝ) := by
  classical
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ s, |(if E (V j) then (1:ℝ) else 0) -
      (if E (W j) then (1:ℝ) else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, if V j ≠ W j then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases h : V j = W j
      · simp only [h, ne_eq, not_true_eq_false, ite_false, sub_self, abs_zero, le_refl]
      · by_cases hv : E (V j) <;> by_cases hw : E (W j) <;> simp [h,hv,hw]
    _ = _ := by rw [← sum_filter]; simp

theorem progression_event_difference {B₀ : ℝ} (input : BalancedAbsorptionInput B₀)
    {q Q t d : ℕ} (hq : Odd q) (hQ : 0 < Q) (ht : 0 < t) (hd : d < q)
    (J₀ v : ℕ) (E : (ℕ × ℕ) → Prop) :
    |(∑ j ∈ range Q, if E (coordinates t (q*(J₀+j)+v)) then (1:ℝ) else 0) -
      (∑ j ∈ range Q, if E (coordinates t (q*(J₀+j)+v+d)) then (1:ℝ) else 0)| / Q ≤
      B₀*Real.sqrt ((1+Real.log q)/t) + (2:ℝ)^t/Q := by
  have hc := event_count_difference (range Q)
    (fun j => coordinates t (q*(J₀+j)+v)) (fun j => coordinates t (q*(J₀+j)+v+d)) E
  apply (div_le_div_of_nonneg_right hc (Nat.cast_nonneg Q : (0:ℝ) ≤ _)).trans
  convert progression_failure_bound input hq hQ ht hd J₀ v using 1
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ)/Q)
  ext j
  simp

/-- The uniform filled interval [qQ+v,2qQ+v), written as its q-blocks. -/
def filledVisitMass (q Q v : ℕ) : ℝ :=
  (∑ d ∈ range q, ∑ j ∈ range Q, if Visits 1 (q*(Q+j)+v+d) then (1:ℝ) else 0) / Q / q

/-- Any positive density margin over the coupling error produces a genuine
basin representative on the original progression. -/
theorem exists_basin_of_filled_density {B₀ : ℝ} (input : BalancedAbsorptionInput B₀)
    {q Q t : ℕ} (hq : Odd q) (hQ : 0 < Q) (ht : 0 < t) (v : ℕ)
    (hmargin : B₀*Real.sqrt ((1+Real.log q)/t) + (2:ℝ)^t/Q < filledVisitMass q Q v) :
    ∃ j < Q, Visits 1 (q*(Q+j)+v) := by
  classical
  by_contra hnone
  push Not at hnone
  let err := B₀*Real.sqrt ((1+Real.log q)/t) + (2:ℝ)^t/Q
  have hcolumn : ∀ d ∈ range q,
      (∑ j ∈ range Q, if Visits 1 (q*(Q+j)+v+d) then (1:ℝ) else 0) / Q ≤ err := by
    intro d hd
    have hb := progression_event_difference input hq hQ ht (mem_range.mp hd) Q v
      (fun z => Visits 1 z.1)
    have hs0 : (∑ j ∈ range Q, if Visits 1 (q*(Q+j)+v) then (1:ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact ite_eq_right (hnone j (mem_range.mp hj))
    have hv : ∀ n, Visits 1 (shortcutStep^[t] n) ↔ Visits 1 n := fun n =>
      (visits_one_iff_iterate n t).symm
    dsimp only [coordinates] at hb
    simp only [hv, hs0, zero_sub, abs_neg] at hb
    rw [abs_of_nonneg (sum_nonneg fun j _ => by split_ifs <;> norm_num)] at hb
    exact hb
  have hsum := sum_le_sum hcolumn
  have hqp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hfilled : filledVisitMass q Q v ≤ err := by
    unfold filledVisitMass
    rw [← sum_div] at hsum
    apply (div_le_iff₀ hqp).mpr
    simpa [mul_comm] using hsum
  exact (not_lt_of_ge hfilled) hmargin

/-- The last finite step in the polynomial witness construction. Both the
original modulus and the reduced odd-modulus intercept are explicit. -/
theorem basin_witness_of_prefix_density {B₀ : ℝ} (input : BalancedAbsorptionInput B₀)
    {r d A₀ b Q t : ℕ} (hr : r < 2^d) (hb : b < A₀)
    (hA₀ : Odd A₀) (hQ : 0 < Q) (ht : 0 < t)
    (hmargin :
      B₀*Real.sqrt ((1+Real.log (3^J (FirstReturn.parityWord r d)*A₀))/t) + (2:ℝ)^t/Q <
        filledVisitMass (3^J (FirstReturn.parityWord r d)*A₀) Q
          (3^J (FirstReturn.parityWord r d)*b + shortcutStep^[d] r)) :
    ∃ j < Q,
      Visits 1 ((2^d*A₀)*(Q+j)+(2^d*b+r)) ∧
      (2^d*A₀)*(Q+j)+(2^d*b+r) < 3*(2^d*A₀)*Q := by
  let power := 3^J (FirstReturn.parityWord r d)
  have hpodd : Odd (power*A₀) := (Odd.pow (by decide : Odd (3:ℕ))).mul hA₀
  obtain ⟨j,hj,hvisit⟩ := exists_basin_of_filled_density input hpodd hQ ht _
    (by simpa only [power, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hmargin)
  refine ⟨j,hj,?_,?_⟩
  · apply (visits_one_iff_iterate _ d).mpr
    rw [(progression_prefix_reduction hr hb (Q+j)).2]
    exact hvisit
  · have hres : 2^d*b+r < 2^d*A₀ := by nlinarith [pow_pos (by decide : 0<2) d]
    have hmod : 0 < 2^d*A₀ := mul_pos (by positivity) hA₀.pos
    nlinarith

end
end Collatz.FibreEquidistribution
