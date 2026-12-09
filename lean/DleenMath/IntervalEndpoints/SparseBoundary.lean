import DleenMath.IntervalEndpoints.CollisionFourier

/-!
# Genuine sparse boundary laws and their collision moments

Padding by K zeros at both ends embeds every free (b-2K)-word into every
attainable boundary law. This discharges the filling-count hypotheses of the
actual probability and Fourier moment bounds.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- Forced-zero state after reading a word. Admissibility is checked separately. -/
def sparseEnd (K : ℕ) : ℕ → List Bool → ℕ
  | r, [] => r
  | r, false :: w => sparseEnd K (r - 1) w
  | _, true :: w => sparseEnd K K w

theorem sparseEnd_le (K r : ℕ) (hr : r ≤ K) (w : List Bool) : sparseEnd K r w ≤ K := by
  induction w generalizing r with
  | nil => exact hr
  | cons b w ih => cases b <;> apply ih <;> omega

theorem sparseEnd_append (K r : ℕ) (u v : List Bool) :
    sparseEnd K r (u ++ v) = sparseEnd K (sparseEnd K r u) v := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih => cases b <;> simpa only [List.cons_append, sparseEnd] using ih _

theorem sparseAllowed_append (K r : ℕ) (u v : List Bool) :
    SparseAllowed K r (u ++ v) ↔ SparseAllowed K r u ∧ SparseAllowed K (sparseEnd K r u) v := by
  induction u generalizing r with
  | nil => simp [SparseAllowed, sparseEnd]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, SparseAllowed, sparseEnd, ih]
    tauto

theorem sparseEnd_zeros (K r n : ℕ) : sparseEnd K r (List.replicate n false) = r - n := by
  induction n generalizing r with
  | zero => simp [sparseEnd]
  | succ n ih => simp only [List.replicate_succ, sparseEnd, ih]; omega

theorem sparseAllowed_zeros (K r n : ℕ) : SparseAllowed K r (List.replicate n false) := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih => simpa only [List.replicate_succ, SparseAllowed] using ih (r - 1)

/-- Removing initial forced zeros can only enlarge the accepted language. -/
theorem sparseAllowed_mono (K r r' : ℕ) (hrr : r ≤ r') (w : List Bool)
    (hw : SparseAllowed K r' w) : SparseAllowed K r w := by
  induction w generalizing r r' with
  | nil => trivial
  | cons b w ih =>
    cases b with
    | false => exact ih (r - 1) (r' - 1) (by omega) hw
    | true => exact ⟨by have := hw.1; omega, hw.2⟩

/-- Free sparse words padded by the two shielding zero blocks. -/
def sparsePadding (K : ℕ) (w : List Bool) : List Bool :=
  List.replicate K false ++ w ++ List.replicate K false

theorem sparsePadding_injective (K : ℕ) : Function.Injective (sparsePadding K) := by
  intro u v h
  simp only [sparsePadding, List.append_assoc] at h
  exact List.append_cancel_right (List.append_cancel_left h)

theorem sparsePadding_length (K : ℕ) (w : List Bool) : (sparsePadding K w).length = w.length + 2 * K := by
  simp [sparsePadding]
  omega

theorem sparsePadding_admissible (K r : ℕ) (hr : r ≤ K) (w : List Bool)
    (hw : SparseAllowed K 0 w) : SparseAllowed K r (sparsePadding K w) := by
  have hz : r - K = 0 := Nat.sub_eq_zero_of_le hr
  simp only [sparsePadding, sparseAllowed_append, sparseEnd_append, sparseEnd_zeros, hz]
  exact ⟨⟨sparseAllowed_zeros K r K, hw⟩, sparseAllowed_zeros K _ K⟩

theorem sparsePadding_end (K r : ℕ) (hr : r ≤ K) (w : List Bool) :
    sparseEnd K r (sparsePadding K w) = 0 := by
  simp only [sparsePadding, sparseEnd_append, sparseEnd_zeros]
  exact Nat.sub_eq_zero_of_le (sparseEnd_le K (r - K) (by omega) w)

/-- Sparse words compatible with fixed sparse words to their left and right.
Only the nearest K exterior bits affect this family, but no truncation is
required in the definition or the bound. -/
def sparseBoundaryWords (K b : ℕ) (left right : List Bool) : Finset (List Bool) :=
  (sparseWords K 0 b).filter fun w => SparseAllowed K 0 (left ++ w ++ right)

theorem sparsePadding_boundary (K b : ℕ) (hb : 2 * K ≤ b) (left right w : List Bool)
    (hl : SparseAllowed K 0 left) (hr : SparseAllowed K 0 right)
    (hw : w ∈ sparseWords K 0 (b - 2 * K)) :
    sparsePadding K w ∈ sparseBoundaryWords K b left right := by
  obtain ⟨hlen, hword⟩ := (mem_sparseWords K 0 _ w).mp hw
  apply Finset.mem_filter.mpr
  constructor
  · apply (mem_sparseWords K 0 b _).mpr
    refine ⟨?_, sparsePadding_admissible K 0 (by omega) w hword⟩
    rw [sparsePadding_length, hlen]
    omega
  · rw [sparseAllowed_append, sparseAllowed_append]
    have hstate := sparseEnd_le K 0 (by omega) left
    refine ⟨⟨hl, sparsePadding_admissible K _ hstate w hword⟩, ?_⟩
    rw [sparseEnd_append, sparsePadding_end K _ hstate]
    exact hr

/-- The boundary-family filling lower bound used throughout the explicit
5/2 counting proof. This is an actual injection of sparse words. -/
theorem sparseBoundaryWords_card_lower (K b : ℕ) (hb : 2 * K ≤ b) (left right : List Bool)
    (hl : SparseAllowed K 0 left) (hr : SparseAllowed K 0 right) :
    sparseWordCount K (b - 2 * K) ≤ (sparseBoundaryWords K b left right).card := by
  apply Finset.card_le_card_of_injOn (sparsePadding K)
  · intro w hw
    exact sparsePadding_boundary K b hb left right w hl hr hw
  · intro u hu v hv he
    exact sparsePadding_injective K he

/-- Every nonempty boundary law has individually admissible exteriors. -/
theorem sparseBoundaryWords_exteriors (K b : ℕ) (left right : List Bool)
    (hne : (sparseBoundaryWords K b left right).Nonempty) :
    SparseAllowed K 0 left ∧ SparseAllowed K 0 right := by
  obtain ⟨w, hw⟩ := hne
  have h := (Finset.mem_filter.mp hw).2
  rw [sparseAllowed_append, sparseAllowed_append] at h
  exact ⟨h.1.1, sparseAllowed_mono K 0 _ (Nat.zero_le _) right h.2⟩

/-- Filling count for every attainable boundary law, without any additional
exterior admissibility hypotheses. -/
theorem sparseBoundaryWords_card_lower_attainable (K b : ℕ) (hb : 2 * K ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords K b left right).Nonempty) :
    sparseWordCount K (b - 2 * K) ≤ (sparseBoundaryWords K b left right).card := by
  obtain ⟨hl, hr⟩ := sparseBoundaryWords_exteriors K b left right hne
  exact sparseBoundaryWords_card_lower K b hb left right hl hr

open CollisionModel

/-- The complete sixteenth continuous-moment bound for a K=1 boundary law,
with the filling-count hypothesis now proved. -/
theorem sparse_boundary_circle_moment_one (b : ℕ) (hb : 2 ≤ b) (left right : List Bool)
    (hl : SparseAllowed 1 0 left) (hr : SparseAllowed 1 0 right)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    circleMoment (sparseBoundaryWords 1 b left right) ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  apply circle_moment_bound_one b hb _ (Finset.filter_subset _ _) lam hl1 hl2
  have hcard := sparseBoundaryWords_card_lower 1 b (by omega) left right hl hr
  exact (sparseWordCount_bounds 1 lam hl1 (by simpa using hroot) (b - 2)).1.trans (by exact_mod_cast hcard)

/-- The continuous-moment bound for a K=2 boundary law. -/
theorem sparse_boundary_circle_moment_two (b : ℕ) (hb : 4 ≤ b) (left right : List Bool)
    (hl : SparseAllowed 2 0 left) (hr : SparseAllowed 2 0 right)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    circleMoment (sparseBoundaryWords 2 b left right) ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  apply circle_moment_bound_two b hb _ (Finset.filter_subset _ _) lam hl1 hl2
  have hcard := sparseBoundaryWords_card_lower 2 b (by omega) left right hl hr
  exact (sparseWordCount_bounds 2 lam hl1 hroot (b - 4)).1.trans (by exact_mod_cast hcard)

/-- The complete sixteenth discrete-moment bound for a K=1 boundary law. -/
theorem sparse_boundary_residue_moment_one (b : ℕ) (hb : 2 ≤ b) (left right : List Bool)
    (hl : SparseAllowed 1 0 left) (hr : SparseAllowed 1 0 right)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    residueMoment (sparseBoundaryWords 1 b left right) b ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  apply residue_moment_bound_one b hb _ (Finset.filter_subset _ _) lam hl1 hl2
  have hcard := sparseBoundaryWords_card_lower 1 b (by omega) left right hl hr
  exact (sparseWordCount_bounds 1 lam hl1 (by simpa using hroot) (b - 2)).1.trans (by exact_mod_cast hcard)

/-- The discrete-moment bound for a K=2 boundary law. -/
theorem sparse_boundary_residue_moment_two (b : ℕ) (hb : 4 ≤ b) (left right : List Bool)
    (hl : SparseAllowed 2 0 left) (hr : SparseAllowed 2 0 right)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    residueMoment (sparseBoundaryWords 2 b left right) b ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  apply residue_moment_bound_two b hb _ (Finset.filter_subset _ _) lam hl1 hl2
  have hcard := sparseBoundaryWords_card_lower 2 b (by omega) left right hl hr
  exact (sparseWordCount_bounds 2 lam hl1 hroot (b - 4)).1.trans (by exact_mod_cast hcard)

/-- Actual congruence collision probability for every attainable K=1
boundary law, with no unproved filling-count premise. -/
theorem sparse_boundary_probability_one (b : ℕ) (hb : 2 ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords 1 b left right).Nonempty)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    probability (sparseBoundaryWords 1 b left right) b ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  apply probability_bound_one b hb _ (Finset.filter_subset _ _) lam hl1 hl2
  have hc := sparseBoundaryWords_card_lower_attainable 1 b (by omega) left right hne
  exact (sparseWordCount_bounds 1 lam hl1 (by simpa using hroot) (b - 2)).1.trans (by exact_mod_cast hc)

/-- Actual congruence collision probability for every attainable K=2 law. -/
theorem sparse_boundary_probability_two (b : ℕ) (hb : 4 ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords 2 b left right).Nonempty)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    probability (sparseBoundaryWords 2 b left right) b ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  apply probability_bound_two b hb _ (Finset.filter_subset _ _) lam hl1 hl2
  have hc := sparseBoundaryWords_card_lower_attainable 2 b (by omega) left right hne
  exact (sparseWordCount_bounds 2 lam hl1 hroot (b - 4)).1.trans (by exact_mod_cast hc)

/-- Literal [0,1] sixteenth-moment estimate for every attainable K=1 law. -/
theorem sparse_boundary_interval_moment_one (b : ℕ) (hb : 2 ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords 1 b left right).Nonempty)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    (∫ y in (0 : ℝ)..1, ‖phasePolynomial (sparseBoundaryWords 1 b left right) y‖ ^ 16) ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  rw [interval_moment_eq_exactProbability]
  exact (exactProbability_le _ b).trans (sparse_boundary_probability_one b hb left right hne lam hl1 hl2 hroot)

/-- Literal [0,1] sixteenth-moment estimate for every attainable K=2 law. -/
theorem sparse_boundary_interval_moment_two (b : ℕ) (hb : 4 ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords 2 b left right).Nonempty)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    (∫ y in (0 : ℝ)..1, ‖phasePolynomial (sparseBoundaryWords 2 b left right) y‖ ^ 16) ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  rw [interval_moment_eq_exactProbability]
  exact (exactProbability_le _ b).trans (sparse_boundary_probability_two b hb left right hne lam hl1 hl2 hroot)

/-- Literal base-five grid estimate for every attainable K=1 law. -/
theorem sparse_boundary_grid_moment_one (b : ℕ) (hb : 2 ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords 1 b left right).Nonempty)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    gridMoment (sparseBoundaryWords 1 b left right) b ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  rw [gridMoment_eq_probability]
  exact sparse_boundary_probability_one b hb left right hne lam hl1 hl2 hroot

/-- Literal base-five grid estimate for every attainable K=2 law. -/
theorem sparse_boundary_grid_moment_two (b : ℕ) (hb : 4 ≤ b) (left right : List Bool)
    (hne : (sparseBoundaryWords 2 b left right).Nonempty)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    gridMoment (sparseBoundaryWords 2 b left right) b ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  rw [gridMoment_eq_probability]
  exact sparse_boundary_probability_two b hb left right hne lam hl1 hl2 hroot

end DleenMath.IntervalEndpoints
