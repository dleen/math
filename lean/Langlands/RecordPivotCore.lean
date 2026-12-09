import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Earliest owner pivots for the four-state crossing window

The columns are first formed in the free space on odd-time owner indices. A
supplied row-by-owner evaluation then specializes them to arithmetic columns.
The proof reads the row for the least start with a nonzero coefficient. It
needs vanishing only at strictly later starts in the family under test.
-/

namespace Langlands.RecordPivotCore

noncomputable section

abbrev F3 := ZMod 3

private theorem linearIndependent_of_laterRows {I Site K M : Type*} [LinearOrder I]
    [Field K] [AddCommGroup M] [Module K M]
    (v : I → M) (row : Site → M →ₗ[K] K)
    (h : ∀ i, ∃ p, row p (v i) ≠ 0 ∧ ∀ j, i < j → row p (v j) = 0) :
    LinearIndependent K v := by
  classical
  apply linearIndependent_iff.mpr
  intro c hc
  by_contra hne
  have hs : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun he => hne (Finsupp.support_eq_empty.mp he)
  let i := c.support.min' hs
  have hi : i ∈ c.support := Finset.min'_mem _ _
  obtain ⟨p, hpi, hp⟩ := h i
  change (∑ j ∈ c.support, c j • v j) = 0 at hc
  have hz : (∑ j ∈ c.support, c j * row p (v j)) = 0 := by
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg (row p) hc
  have hsum : (∑ j ∈ c.support, c j * row p (v j)) = c i * row p (v i) := by
    apply Finset.sum_eq_single_of_mem i hi
    intro j hj hji
    have hle : i ≤ j := Finset.min'_le _ _ hj
    have hlt : i < j := lt_of_le_of_ne hle (Ne.symm hji)
    rw [hp j hlt, mul_zero]
  rw [hsum] at hz
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) hpi hz

/-- The earliest owner is `n`; the denominator offsets are `0,1` and the
numerator offsets are `3,4`. -/
def formalCut (n : ℕ) : ℕ →₀ F3 :=
  Finsupp.single (n + 3) 1 + Finsupp.single (n + 4) 1 -
    Finsupp.single n 1 - Finsupp.single (n + 1) 1

@[simp] theorem formalCut_at_start (n : ℕ) : formalCut n n = -1 := by
  simp only [formalCut, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show n ≠ n + 3 by omega),
    Finsupp.single_eq_of_ne (show n ≠ n + 4 by omega),
    Finsupp.single_eq_of_ne (show n ≠ n + 1 by omega), zero_add, zero_sub, sub_zero]

theorem formalCut_apply_of_lt {r n : ℕ} (h : r < n) : formalCut n r = 0 := by
  simp only [formalCut, Finsupp.sub_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (show r ≠ n + 3 by omega),
    Finsupp.single_eq_of_ne (show r ≠ n + 4 by omega),
    Finsupp.single_eq_of_ne (show r ≠ n by omega),
    Finsupp.single_eq_of_ne (show r ≠ n + 1 by omega), zero_add, sub_zero]

/-- The formal columns are independent even if their owner windows overlap. -/
theorem formalCut_linearIndependent : LinearIndependent F3 formalCut := by
  refine linearIndependent_of_laterRows formalCut (fun n : ℕ => Finsupp.lapply n) ?_
  intro n
  refine ⟨n, ?_, ?_⟩
  · change formalCut n n ≠ 0
    simp
  · intro m hm
    exact formalCut_apply_of_lt hm

/-- Form the formal divisor of a coefficient vector on any finite set of cuts. -/
def formalCutMap (s : Finset ℕ) : (s →₀ F3) →ₗ[F3] (ℕ →₀ F3) :=
  Finsupp.linearCombination F3 (fun n : s => formalCut n.val)

theorem formalCutMap_injective (s : Finset ℕ) : Function.Injective (formalCutMap s) :=
  formalCut_linearIndependent.comp (fun n : s => n.val) Subtype.val_injective

/-- A supplied owner evaluation, extended linearly to the free divisor space. -/
def specialization {Site : Type*} (ev : Site → ℕ → F3) :
    (ℕ →₀ F3) →ₗ[F3] (Site → F3) :=
  Finsupp.linearCombination F3 (fun n p => ev p n)

/-- The literal signed window of row evaluations, for instance valuations modulo three. -/
def arithmeticCut {Site : Type*} (ev : Site → ℕ → F3) (n : ℕ) (p : Site) : F3 :=
  ev p (n + 3) + ev p (n + 4) - ev p n - ev p (n + 1)

@[simp] theorem specialization_formalCut {Site : Type*} (ev : Site → ℕ → F3) (n : ℕ) :
    specialization ev (formalCut n) = arithmeticCut ev n := by
  funext p
  simp only [specialization, formalCut, map_sub, map_add, Finsupp.linearCombination_single,
    one_smul, Pi.sub_apply, Pi.add_apply, arithmeticCut]

/-- The relation map on the specialized arithmetic columns. -/
def arithmeticCutMap {Site : Type*} (s : Finset ℕ) (ev : Site → ℕ → F3) :
    (s →₀ F3) →ₗ[F3] (Site → F3) :=
  Finsupp.linearCombination F3 (fun n : s => arithmeticCut ev n.val)

theorem arithmeticCutMap_factor {Site : Type*} (s : Finset ℕ) (ev : Site → ℕ → F3) :
    arithmeticCutMap s ev = (specialization ev).comp (formalCutMap s) := by
  have hcol : (specialization ev ∘ fun n : s => formalCut n.val) =
      (fun n : s => arithmeticCut ev n.val) :=
    funext fun n => specialization_formalCut ev n.val
  rw [arithmeticCutMap, formalCutMap, ← hcol, Finsupp.linearCombination_linear_comp]

/-- Arithmetic relations are exactly the formal combinations killed by specialization. -/
theorem arithmeticCutMap_ker {Site : Type*} (s : Finset ℕ) (ev : Site → ℕ → F3) :
    LinearMap.ker (arithmeticCutMap s ev) =
      (LinearMap.ker (specialization ev)).comap (formalCutMap s) := by
  rw [arithmeticCutMap_factor, LinearMap.ker_comp]

/-- One row is nonzero at `n` and zero on the supplied strictly later columns. -/
def LaterPivot {Site : Type*} (entries : Site → ℕ → F3) (s : Finset ℕ) (n : ℕ) : Prop :=
  ∃ p, entries p n ≠ 0 ∧ ∀ m ∈ s, n < m → entries p m = 0

theorem LaterPivot.mono {Site : Type*} {entries : Site → ℕ → F3}
    {s t : Finset ℕ} {n : ℕ} (h : LaterPivot entries s n) (ht : t ⊆ s) :
    LaterPivot entries t n := by
  obtain ⟨p, hpn, hp⟩ := h
  exact ⟨p, hpn, fun m hm hnm => hp m (ht hm) hnm⟩

/-- Earlier columns may be nonzero at the chosen row. -/
theorem arithmeticCut_linearIndependent_of_laterPivots {Site : Type*}
    (s : Finset ℕ) (ev : Site → ℕ → F3)
    (h : ∀ n ∈ s, LaterPivot (fun p m => arithmeticCut ev m p) s n) :
    LinearIndependent F3 (fun n : s => arithmeticCut ev n.val) := by
  refine linearIndependent_of_laterRows _ (fun p : Site => LinearMap.proj p) ?_
  intro n
  obtain ⟨p, hpn, hp⟩ := h n.val n.property
  exact ⟨p, hpn, fun m hm => hp m.val m.property hm⟩

/-- Any subfamily with later pivots contributes its whole cardinality to the
rank. A row need only avoid the later columns of this subfamily. -/
theorem arithmeticCut_card_le_rank {Site : Type*} (s good : Finset ℕ) (ev : Site → ℕ → F3)
    (hgood : good ⊆ s)
    (hpivots : ∀ n ∈ good, LaterPivot (fun p m => arithmeticCut ev m p) good n) :
    good.card ≤ Module.finrank F3 (LinearMap.range (arithmeticCutMap s ev)) := by
  have hli := arithmeticCut_linearIndependent_of_laterPivots good ev hpivots
  have hspan : Submodule.span F3 (Set.range (fun n : good => arithmeticCut ev n.val)) ≤
      LinearMap.range (arithmeticCutMap s ev) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    let j : s := ⟨n.val, hgood n.property⟩
    refine ⟨Finsupp.single j 1, ?_⟩
    simp only [arithmeticCutMap, Finsupp.linearCombination_single, one_smul, j]
  have hdim := Submodule.finrank_mono hspan
  rwa [finrank_span_eq_card hli, Fintype.card_coe] at hdim

/-- The rank defect is at most the number of discarded cuts. -/
theorem arithmeticCut_rankDefect_le {Site : Type*} (s good : Finset ℕ) (ev : Site → ℕ → F3)
    (hgood : good ⊆ s)
    (hpivots : ∀ n ∈ good, LaterPivot (fun p m => arithmeticCut ev m p) good n) :
    Module.finrank F3 (LinearMap.ker (arithmeticCutMap s ev)) ≤ s.card - good.card := by
  have hrank := arithmeticCut_card_le_rank s good ev hgood hpivots
  have hdim := (arithmeticCutMap s ev).finrank_range_add_finrank_ker
  rw [Module.finrank_finsupp_self, Fintype.card_coe] at hdim
  omega

end

end Langlands.RecordPivotCore
