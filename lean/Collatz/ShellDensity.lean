import Mathlib

/-! Positive prefix density, doubling closure, and selected physical shells.
Counts use natural numbers strictly below the cutoff; positivity belongs to
the set predicate, as in the upstream predecessor-density interface. -/
namespace Collatz.ShellDensity
open Filter
open scoped Topology
noncomputable section

def countBelow (s : Set ℕ) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter (· ∈ s)).card

def intervalCount (s : Set ℕ) (X Y : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico X Y).filter (· ∈ s)).card

def HasPositiveLowerDensity (s : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
    c * (X : ℝ) ≤ (countBelow s X : ℝ)

def DoublingClosed (s : Set ℕ) : Prop := ∀ n ∈ s, 2 * n ∈ s

theorem countBelow_mono {s t : Set ℕ} (h : s ⊆ t) (X : ℕ) :
    countBelow s X ≤ countBelow t X := by
  classical
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, h hn.2⟩

theorem countBelow_le (s : Set ℕ) (X : ℕ) : countBelow s X ≤ X := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range X)

theorem DoublingClosed.pow_mul {s : Set ℕ} (hs : DoublingClosed s)
    {n : ℕ} (hn : n ∈ s) (k : ℕ) : 2 ^ k * n ∈ s := by
  induction k with
  | zero => simpa using hn
  | succ k ih => simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hs _ ih

/-- A bounded first crossing of the dyadic shell. -/
theorem exists_shell_lift (X K n : ℕ) (hn : n < X)
    (hlarge : X / 2 ^ K < n) :
    ∃ j ≤ K, X ≤ 2 ^ j * n ∧ 2 ^ j * n < 2 * X := by
  have hp : 0 < 2 ^ K := by positivity
  have hK : X ≤ 2 ^ K * n := by
    have := (Nat.div_lt_iff_lt_mul hp).mp hlarge
    nlinarith
  let hex : ∃ j : ℕ, X ≤ 2 ^ j * n := ⟨K, hK⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hK, Nat.find_spec hex, ?_⟩
  generalize hj : Nat.find hex = j
  cases j with
  | zero => simp only [pow_zero, one_mul]; omega
  | succ j =>
      have hprev : 2 ^ j * n < X := by
        have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
        omega
      rw [pow_succ]
      nlinarith

/-- Counting the dyadic lifts retains the exponent label, hence bounds every
collision by the fixed number of allowed exponents. -/
theorem prefix_le_small_add_shell {s : Set ℕ} (hs : DoublingClosed s) (X K : ℕ) :
    countBelow s X ≤ X / 2 ^ K + 1 + (K + 1) * intervalCount s X (2 * X) := by
  classical
  let A := ((Finset.range X).filter (· ∈ s)).filter (fun n => X / 2 ^ K < n)
  let B := ((Finset.range X).filter (· ∈ s)).filter (fun n => ¬ X / 2 ^ K < n)
  let T := (Finset.range (K + 1)) ×ˢ ((Finset.Ico X (2 * X)).filter (· ∈ s))
  have hdata (n : A) : ∃ j ≤ K, X ≤ 2 ^ j * n.val ∧ 2 ^ j * n.val < 2 * X := by
    have hn := Finset.mem_filter.mp n.property
    exact exists_shell_lift X K n.val
      (Finset.mem_range.mp (Finset.mem_filter.mp hn.1).1) hn.2
  let f : A → T := fun n =>
    ⟨(Classical.choose (hdata n), 2 ^ Classical.choose (hdata n) * n.val), by
      obtain ⟨hj, hlo, hhi⟩ := Classical.choose_spec (hdata n)
      have hn := (Finset.mem_filter.mp (Finset.mem_filter.mp n.property).1).2
      simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨by omega, ⟨hlo, hhi⟩, hs.pow_mul hn _⟩⟩
  have hfinj : Function.Injective f := by
    intro n m hnm
    have hpair := congrArg Subtype.val hnm
    have hj := congrArg Prod.fst hpair
    have hn := congrArg Prod.snd hpair
    simp only [f] at hj hn
    rw [hj] at hn
    apply Subtype.ext
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hn
  have hA : A.card ≤ (K + 1) * intervalCount s X (2 * X) := by
    have h := Finset.card_le_card_of_injective hfinj
    simpa [T, intervalCount] using h
  have hB : B.card ≤ X / 2 ^ K + 1 := by
    calc
      B.card ≤ (Finset.range (X / 2 ^ K + 1)).card := by
        apply Finset.card_le_card
        intro n hn
        have h := (Finset.mem_filter.mp hn).2
        simp only [Finset.mem_range]
        omega
      _ = X / 2 ^ K + 1 := Finset.card_range _
  have hsplit : A.card + B.card = countBelow s X := by
    exact Finset.card_filter_add_card_filter_not _
  omega

/-- Positive prefix density becomes a uniform positive dyadic-shell density
for every doubling-closed set. The set may contain zero. -/
theorem positive_shell_density {s : Set ℕ}
    (hdensity : HasPositiveLowerDensity s) (hs : DoublingClosed s) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * (X : ℝ) ≤ (intervalCount s X (2 * X) : ℝ) := by
  obtain ⟨c, hc, X0, hX0⟩ := hdensity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < c / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c)
  refine ⟨c / (2 * (K + 1 : ℕ)), by positivity, max X0 N, ?_⟩
  intro X hX
  have hXreal : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hNreal : (N : ℝ) ≤ X := by exact_mod_cast (le_trans (le_max_right X0 N) hX)
  have hone : (1 : ℝ) ≤ c / 4 * X := by
    have := (div_lt_iff₀ hc).mp (hN.trans_le hNreal)
    nlinarith
  have hdens := hX0 X (le_trans (le_max_left X0 N) hX)
  have hfinite : (countBelow s X : ℝ) ≤
      (X / 2 ^ K : ℕ) + 1 + (K + 1 : ℕ) * (intervalCount s X (2 * X) : ℝ) := by
    exact_mod_cast prefix_le_small_add_shell hs X K
  have hdiv : ((X / 2 ^ K : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    simpa using (Nat.cast_div_le (m := X) (n := 2 ^ K) :
      ((X / 2 ^ K : ℕ) : ℝ) ≤ (X : ℝ) / (2 ^ K : ℕ))
  have hsmall : (X : ℝ) / (2 : ℝ) ^ K ≤ c / 4 * X := by
    have hmul := mul_le_mul_of_nonneg_right hK.le hXreal
    simpa [div_pow, div_eq_mul_inv, mul_comm] using hmul
  have hpositive : (0 : ℝ) < 2 * (K + 1 : ℕ) := by positivity
  have heq : (c * (X : ℝ)) / (2 * (K + 1 : ℕ)) =
      c / (2 * (K + 1 : ℕ)) * X := by ring
  rw [← heq]
  apply (div_le_iff₀ hpositive).2
  nlinarith

/-- A nonempty positive control: the full set has exactly the shell width. -/
theorem univ_shell_count (X : ℕ) : intervalCount Set.univ X (2 * X) = X := by
  classical
  simp [intervalCount, two_mul]

end
end Collatz.ShellDensity
