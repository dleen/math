import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Equal-label collisions paid for by positive clocks

`pairCount S q` counts ordered pairs in `S` with the same label, including the
diagonal. If each joint label–clock fiber has at most `b` elements, then the
pair count is at most `b * (2 * ∑ i ∈ S, k i - S.card)`.

The proof orients an unequal-clock pair toward its larger clock. At an element
with clock `k`, there are at most `b * (k - 1)` lower-clock neighbors and `b`
tied neighbors. It also gives a version with a separate bound for every fiber.

This is the finite counting step in `results/ternary-mark-division.md`, (1).
No arithmetic or orbit hypothesis is used here.
-/

open scoped BigOperators

namespace Langlands.Collision

variable {ι α : Type*} [DecidableEq α]

/-- Ordered equal-label pairs in a finite sample, including the diagonal. -/
def pairCount (S : Finset ι) (q : ι → α) : ℕ :=
  ∑ i ∈ S, (S.filter fun j => q j = q i).card

@[simp] theorem pairCount_empty (q : ι → α) : pairCount ∅ q = 0 := by
  simp [pairCount]

/-- Every sampled element contributes its diagonal pair. -/
theorem card_le_pairCount (S : Finset ι) (q : ι → α) : S.card ≤ pairCount S q := by
  rw [Finset.card_eq_sum_ones, pairCount]
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩

/-- Grouping by any finite label support gives the sum of squared multiplicities. -/
theorem pairCount_eq_sum_sq (S : Finset ι) (q : ι → α) (T : Finset α)
    (hT : ∀ i ∈ S, q i ∈ T) :
    pairCount S q = ∑ a ∈ T, (S.filter fun i => q i = a).card ^ 2 := by
  calc
    pairCount S q = ∑ a ∈ T, ∑ _i ∈ S.filter (fun i => q i = a),
        (S.filter fun i => q i = a).card :=
      (Finset.sum_fiberwise_of_maps_to' hT
        (fun a => (S.filter fun i => q i = a).card)).symm
    _ = ∑ a ∈ T, (S.filter fun i => q i = a).card ^ 2 := by
      simp [pow_two]

/-- The definition is the cardinality of the literal ordered-pair relation. -/
theorem pairCount_eq_card (S : Finset ι) (q : ι → α) :
    pairCount S q = ((S ×ˢ S).filter fun p => q p.1 = q p.2).card := by
  simp only [pairCount, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [eq_comm]

/-- A symmetric pair count is twice its strict lower-clock part plus its ties. -/
theorem pairCount_eq_clock_split (S : Finset ι) (q : ι → α) (k : ι → ℕ) :
    pairCount S q = ∑ i ∈ S,
      (2 * (S.filter fun j => q j = q i ∧ k j < k i).card +
        (S.filter fun j => q j = q i ∧ k j = k i).card) := by
  have hsplit (i : ι) :
      (S.filter fun j => q j = q i).card =
        (S.filter fun j => q j = q i ∧ k j < k i).card +
        (S.filter fun j => q j = q i ∧ k j = k i).card +
        (S.filter fun j => q j = q i ∧ k i < k j).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hq : q j = q i
    · simp only [hq, true_and, if_true]
      split_ifs <;> omega
    · simp [hq]
  have hswap :
      (∑ i ∈ S, (S.filter fun j => q j = q i ∧ k i < k j).card) =
        ∑ i ∈ S, (S.filter fun j => q j = q i ∧ k j < k i).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [eq_comm]
  unfold pairCount
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap]
  omega

/-- Bound lower-clock neighbors by the sum of their separate fiber bounds. -/
theorem lower_clock_card_le (S : Finset ι) (q : ι → α) (k : ι → ℕ)
    (w : α → ℕ → ℕ) (hk : ∀ i ∈ S, 0 < k i)
    (hfiber : ∀ a t, (S.filter fun i => q i = a ∧ k i = t).card ≤ w a t)
    (i : ι) :
    (S.filter fun j => q j = q i ∧ k j < k i).card ≤
      ∑ t ∈ Finset.Ico 1 (k i), w (q i) t := by
  let T := S.filter fun j => q j = q i ∧ k j < k i
  have hmaps : (T : Set ι).MapsTo k (Finset.Ico 1 (k i)) := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_Ico.mpr ⟨hk j hj'.1, hj'.2.2⟩
  change T.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_le_sum
  intro t _
  apply le_trans (Finset.card_le_card ?_) (hfiber (q i) t)
  intro j hj
  rcases Finset.mem_filter.mp hj with ⟨hjT, hjk⟩
  rcases Finset.mem_filter.mp hjT with ⟨hjS, hjq, _⟩
  exact Finset.mem_filter.mpr ⟨hjS, hjq, hjk⟩

/-- Variable-width coarea bound: each occurrence pays for lower clocks and ties. -/
theorem pairCount_le_clockWeights (S : Finset ι) (q : ι → α) (k : ι → ℕ)
    (w : α → ℕ → ℕ) (hk : ∀ i ∈ S, 0 < k i)
    (hfiber : ∀ a t, (S.filter fun i => q i = a ∧ k i = t).card ≤ w a t) :
    pairCount S q ≤ ∑ i ∈ S,
      (2 * (∑ t ∈ Finset.Ico 1 (k i), w (q i) t) + w (q i) (k i)) := by
  rw [pairCount_eq_clock_split]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 2 (lower_clock_card_le S q k w hk hfiber i))
    (hfiber (q i) (k i))

/-- A uniform joint label–clock fiber bound gives a linear clock-budget bound. -/
theorem pairCount_le_clock (S : Finset ι) (q : ι → α) (k : ι → ℕ)
    (b : ℕ) (hk : ∀ i ∈ S, 0 < k i)
    (hfiber : ∀ a t, (S.filter fun i => q i = a ∧ k i = t).card ≤ b) :
    pairCount S q ≤ b * (2 * (∑ i ∈ S, k i) - S.card) := by
  calc
    pairCount S q ≤ ∑ i ∈ S, (2 * ((k i - 1) * b) + b) := by
      simpa using pairCount_le_clockWeights S q k (fun _ _ => b) hk hfiber
    _ = ∑ i ∈ S, b * (2 * k i - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : 2 * (k i - 1) + 1 = 2 * k i - 1 := by
        have := hk i hi
        omega
      calc
        2 * ((k i - 1) * b) + b = b * (2 * (k i - 1) + 1) := by ring
        _ = b * (2 * k i - 1) := by rw [he]
    _ = b * (2 * (∑ i ∈ S, k i) - S.card) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_tsub_distrib]
      · simp [← Finset.mul_sum]
      · intro i hi
        have := hk i hi
        omega

end Langlands.Collision
