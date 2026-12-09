/-
The deterministic shift-law proof below is adapted from OpenAI's public math
library, commit fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb,
lean/OAI/Probability/DirectionalWalk/RegenerativeTapes.lean,
released under the upstream Apache License 2.0.
The stopped-event summation and its interfaces are local additions.
-/
import Collatz.N04FreshTape

/-!
# Fresh IID tape after disjoint prefix-measurable cuts

The cut family need not cover all tapes. Its missing mass is retained in
`cut_mass_with_nonreturn`, and the future-event formula includes the cut mass.
The natural-valued stopping-index corollary allows an arbitrary stopped-past
event, provided its intersection with each stopping fiber is a prefix event.
No independence of successive departure states or excursions is assumed.
-/

namespace Collatz.N04StoppedFreshTape

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators

abbrev tapeLaw {α : Type*} [MeasurableSpace α] (ν : Measure α) : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => ν)

def tapePrefix {α : Type*} (n : ℕ) (Z : ℕ → α) : Fin n → α := fun i => Z i

def shift {α : Type*} (n : ℕ) (Z : ℕ → α) : ℕ → α := fun j => Z (n + j)

def prefixEvent {α : Type*} (n : ℕ) (C : Set (Fin n → α)) : Set (ℕ → α) :=
  tapePrefix n ⁻¹' C

lemma measurable_prefix {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (tapePrefix (α := α) n) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i : ℕ))

lemma measurable_shift {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (shift (α := α) n) :=
  measurable_pi_iff.mpr (fun j => measurable_pi_apply (n + j))

lemma measurableSet_prefixEvent {α : Type*} [MeasurableSpace α]
    (n : ℕ) (C : Set (Fin n → α)) (hC : MeasurableSet C) :
    MeasurableSet (prefixEvent n C) :=
  hC.preimage (measurable_prefix n)

lemma iid_shift_law {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) :
    (tapeLaw ν).map (shift n) = tapeLaw ν := by
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_left_cancel h)

/-- A general measurable prefix event factors with the entire future tape. -/
lemma prefix_event_factorization {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (C : Set (Fin n → α)) (hC : MeasurableSet C)
    (E : Set (ℕ → α)) (hE : MeasurableSet E) :
    tapeLaw ν (prefixEvent n C ∩ shift n ⁻¹' E) =
      tapeLaw ν (prefixEvent n C) * tapeLaw ν E := by
  have h := (N04FreshTape.iid_prefix_suffix_independent ν n).measure_inter_preimage_eq_mul C E hC hE
  change tapeLaw ν (prefixEvent n C ∩ shift n ⁻¹' E) =
    tapeLaw ν (prefixEvent n C) * tapeLaw ν (shift n ⁻¹' E) at h
  rw [← Measure.map_apply (measurable_shift n) hE, iid_shift_law] at h
  exact h

/-- Countably many disjoint cuts retain their total mass in the future law. -/
theorem stopped_cylinder_factorization {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (C : (n : ℕ) → Set (Fin n → α)) (hC : ∀ n, MeasurableSet (C n))
    (hdisj : Pairwise (Disjoint on fun n => prefixEvent n (C n)))
    (E : Set (ℕ → α)) (hE : MeasurableSet E) :
    tapeLaw ν (⋃ n, prefixEvent n (C n) ∩ shift n ⁻¹' E) =
      tapeLaw ν (⋃ n, prefixEvent n (C n)) * tapeLaw ν E := by
  have hD : ∀ n, MeasurableSet (prefixEvent n (C n)) :=
    fun n => measurableSet_prefixEvent n (C n) (hC n)
  have hDE : ∀ n, MeasurableSet (prefixEvent n (C n) ∩ shift n ⁻¹' E) :=
    fun n => (hD n).inter (hE.preimage (measurable_shift n))
  have hdE : Pairwise (Disjoint on fun n => prefixEvent n (C n) ∩ shift n ⁻¹' E) := by
    intro n m hnm
    exact (hdisj hnm).mono Set.inter_subset_left Set.inter_subset_left
  calc
    tapeLaw ν (⋃ n, prefixEvent n (C n) ∩ shift n ⁻¹' E) =
        ∑' n, tapeLaw ν (prefixEvent n (C n) ∩ shift n ⁻¹' E) :=
      measure_iUnion hdE hDE
    _ = ∑' n, tapeLaw ν (prefixEvent n (C n)) * tapeLaw ν E :=
      tsum_congr (fun n => prefix_event_factorization ν n (C n) (hC n) E hE)
    _ = (∑' n, tapeLaw ν (prefixEvent n (C n))) * tapeLaw ν E :=
      ENNReal.tsum_mul_right
    _ = tapeLaw ν (⋃ n, prefixEvent n (C n)) * tapeLaw ν E := by
      rw [measure_iUnion hdisj hD]

/-- The complement of all cut events is the exact nonreturn event. -/
theorem cut_mass_with_nonreturn {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (C : (n : ℕ) → Set (Fin n → α)) (hC : ∀ n, MeasurableSet (C n))
    (hdisj : Pairwise (Disjoint on fun n => prefixEvent n (C n))) :
    (∑' n, tapeLaw ν (prefixEvent n (C n))) +
      tapeLaw ν (⋃ n, prefixEvent n (C n))ᶜ = 1 := by
  have hD : ∀ n, MeasurableSet (prefixEvent n (C n)) :=
    fun n => measurableSet_prefixEvent n (C n) (hC n)
  rw [← measure_iUnion hdisj hD]
  exact prob_add_prob_compl (MeasurableSet.iUnion hD)

/-- Full future mass is recovered only when the nonreturn event is null. -/
theorem stopped_cylinder_factorization_of_nonreturn_null
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (C : (n : ℕ) → Set (Fin n → α)) (hC : ∀ n, MeasurableSet (C n))
    (hdisj : Pairwise (Disjoint on fun n => prefixEvent n (C n)))
    (hreturn : tapeLaw ν (⋃ n, prefixEvent n (C n))ᶜ = 0)
    (E : Set (ℕ → α)) (hE : MeasurableSet E) :
    tapeLaw ν (⋃ n, prefixEvent n (C n) ∩ shift n ⁻¹' E) = tapeLaw ν E := by
  have hD : ∀ n, MeasurableSet (prefixEvent n (C n)) :=
    fun n => measurableSet_prefixEvent n (C n) (hC n)
  have hmass := cut_mass_with_nonreturn ν C hC hdisj
  rw [← measure_iUnion hdisj hD, hreturn, add_zero] at hmass
  rw [stopped_cylinder_factorization ν C hC hdisj E hE, hmass, one_mul]

/-- A natural-valued stopping index gives factorization against every event
whose intersection with each stopping fiber is measurable before that cut.
The cut uses coordinates strictly below `n`; coordinate `n` is fresh. -/
theorem stopped_past_factorization {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (τ : (ℕ → α) → ℕ)
    (B : Set (ℕ → α)) (C : (n : ℕ) → Set (Fin n → α))
    (hC : ∀ n, MeasurableSet (C n))
    (hcut : ∀ n, prefixEvent n (C n) = {Z | τ Z = n ∧ Z ∈ B})
    (E : Set (ℕ → α)) (hE : MeasurableSet E) :
    tapeLaw ν {Z | Z ∈ B ∧ shift (τ Z) Z ∈ E} = tapeLaw ν B * tapeLaw ν E := by
  have hdisj : Pairwise (Disjoint on fun n => prefixEvent n (C n)) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro Z hn hm
    change Z ∈ prefixEvent n (C n) at hn
    change Z ∈ prefixEvent m (C m) at hm
    rw [hcut n] at hn
    rw [hcut m] at hm
    exact hnm (hn.1.symm.trans hm.1)
  have hU : (⋃ n, prefixEvent n (C n)) = B := by
    ext Z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      rw [hcut n] at hn
      exact hn.2
    · intro hB
      refine ⟨τ Z, ?_⟩
      rw [hcut (τ Z)]
      exact ⟨rfl, hB⟩
  have hV : (⋃ n, prefixEvent n (C n) ∩ shift n ⁻¹' E) =
      {Z | Z ∈ B ∧ shift (τ Z) Z ∈ E} := by
    ext Z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, hE⟩
      rw [hcut n] at hn
      exact ⟨hn.2, by simpa only [hn.1] using hE⟩
    · rintro ⟨hB, hE⟩
      refine ⟨τ Z, ?_, hE⟩
      rw [hcut (τ Z)]
      exact ⟨rfl, hB⟩
  have h := stopped_cylinder_factorization ν C hC hdisj E hE
  rw [hU, hV] at h
  exact h

end
end Collatz.N04StoppedFreshTape
