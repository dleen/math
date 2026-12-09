import Collatz.ShortcutPairStopping
import Collatz.ShortcutPairWords
import Collatz.ShortcutPairReturn
import Collatz.ShortcutPairReturnMoment

/-!
# Uniform finite discounted absorption bound

This is the bounded-subsolution version of the accepted compact-word argument.
The compact offset set, padded word length, and final coefficient are fixed
independently of the subsolution and discount parameter.
-/

namespace Collatz.ShortcutPair.Absorption

noncomputable section
open scoped BigOperators

/-- Boundary half moment. -/
def boundaryMoment (D : ℤ) : ℝ := Real.sqrt |(D : ℝ)|

/-- The fixed compact set; irreducibility prevents accidental enumeration during simplification. -/
@[irreducible] def compactOffsets : Finset ℤ :=
  Finset.Icc (-((206406 : ℤ) ^ 2)) ((206406 : ℤ) ^ 2)

lemma boundaryMoment_nonneg (D : ℤ) : 0 ≤ boundaryMoment D := Real.sqrt_nonneg _

@[simp] lemma boundaryMoment_zero : boundaryMoment 0 = 0 := by simp [boundaryMoment]

lemma boundaryMoment_ge_one {D : ℤ} (hD : D ≠ 0) : 1 ≤ boundaryMoment D := by
  apply Real.le_sqrt_of_sq_le
  have hcases : D ≤ -1 ∨ 1 ≤ D := by omega
  rcases hcases with hd | hd
  · have hr : (D : ℝ) ≤ -1 := by exact_mod_cast hd
    have ha := neg_le_abs (D : ℝ)
    norm_num
    linarith
  · have hr : (1 : ℝ) ≤ D := by exact_mod_cast hd
    have ha := le_abs_self (D : ℝ)
    norm_num
    linarith

lemma mem_compactOffsets_iff (D : ℤ) : D ∈ compactOffsets ↔ boundaryMoment D ≤ 206406 := by
  rw [compactOffsets, Finset.mem_Icc]
  unfold boundaryMoment
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 206406), abs_le]
  norm_num
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

lemma zero_mem_compactOffsets : (0 : ℤ) ∈ compactOffsets := by
  rw [mem_compactOffsets_iff]
  norm_num

lemma compactOffsets_nonempty : compactOffsets.Nonempty := ⟨0, zero_mem_compactOffsets⟩

/-- The explicit bounded subsolution hypotheses. -/
structure IsSubsolution (cost : ℝ) (u : State → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ u p
  le_one : ∀ p, u p ≤ 1
  at_absorbed : u absorbed = 0
  step : ∀ p, u p ≤ cost + (1 - cost) * Binary.avg advance u p

lemma IsSubsolution.undiscounted {cost : ℝ} {u : State → ℝ}
    (hu : IsSubsolution cost u) (hc : 0 ≤ cost) (p : State) :
    u p ≤ cost + Binary.avg advance u p := by
  have hn := Binary.avg_nonneg advance hu.nonneg p
  have hm := mul_nonneg hc hn
  have hs := hu.step p
  nlinarith

/-- A maximizer on the fixed finite compact set; only this choice depends on `u`. -/
def compactMaximizer (u : State → ℝ) : ℤ :=
  Classical.choose (compactOffsets.exists_max_image (fun D => u ⟨0, D⟩) compactOffsets_nonempty)

def compactMaximum (u : State → ℝ) : ℝ := u ⟨0, compactMaximizer u⟩

lemma compactMaximizer_mem (u : State → ℝ) : compactMaximizer u ∈ compactOffsets :=
  (Classical.choose_spec
    (compactOffsets.exists_max_image (fun D => u ⟨0, D⟩) compactOffsets_nonempty)).1

lemma le_compactMaximum (u : State → ℝ) {D : ℤ} (hD : D ∈ compactOffsets) :
    u ⟨0, D⟩ ≤ compactMaximum u :=
  (Classical.choose_spec
    (compactOffsets.exists_max_image (fun D => u ⟨0, D⟩) compactOffsets_nonempty)).2 D hD

lemma compactMaximum_nonneg {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) :
    0 ≤ compactMaximum u := hu.nonneg _

lemma compactMaximum_le_one {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) :
    compactMaximum u ≤ 1 := hu.le_one _

def boundaryQuotient (u : State → ℝ) (D : ℤ) : ℝ :=
  max 0 (u ⟨0, D⟩ - compactMaximum u) / boundaryMoment D

def boundarySlope (u : State → ℝ) : ℝ := sSup (Set.range (boundaryQuotient u))

lemma boundaryQuotient_nonneg (u : State → ℝ) (D : ℤ) : 0 ≤ boundaryQuotient u D :=
  div_nonneg (le_max_left _ _) (boundaryMoment_nonneg D)

@[simp] lemma boundaryQuotient_zero (u : State → ℝ) : boundaryQuotient u 0 = 0 := by
  simp [boundaryQuotient]

lemma boundaryQuotient_le_one {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) (D : ℤ) :
    boundaryQuotient u D ≤ 1 := by
  by_cases hD : D = 0
  · simp [hD]
  have hv := boundaryMoment_ge_one hD
  apply (div_le_one (by linarith : 0 < boundaryMoment D)).mpr
  apply max_le
  · linarith
  · have hm := compactMaximum_nonneg hu
    have hb := hu.le_one ⟨0, D⟩
    linarith

lemma quotient_bddAbove {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) :
    BddAbove (Set.range (boundaryQuotient u)) := by
  refine ⟨1, ?_⟩
  rintro x ⟨D, rfl⟩
  exact boundaryQuotient_le_one hu D

lemma boundarySlope_nonneg {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) :
    0 ≤ boundarySlope u := by
  have h := le_csSup (quotient_bddAbove hu) (Set.mem_range_self (f := boundaryQuotient u) 0)
  simpa [boundarySlope] using h

lemma boundarySlope_le_one {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) :
    boundarySlope u ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨D, rfl⟩
  exact boundaryQuotient_le_one hu D

lemma boundary_bound {cost : ℝ} {u : State → ℝ} (hu : IsSubsolution cost u) (D : ℤ) :
    u ⟨0, D⟩ ≤ compactMaximum u + boundarySlope u * boundaryMoment D := by
  by_cases hD : D = 0
  · subst D
    have hz : u ⟨0, 0⟩ = 0 := hu.at_absorbed
    simpa [hz] using compactMaximum_nonneg hu
  have hv := boundaryMoment_ge_one hD
  have hq := le_csSup (quotient_bddAbove hu) (Set.mem_range_self (f := boundaryQuotient u) D)
  change boundaryQuotient u D ≤ boundarySlope u at hq
  have hm := (div_le_iff₀ (by linarith : 0 < boundaryMoment D)).mp hq
  have hx := le_max_right (0 : ℝ) (u ⟨0, D⟩ - compactMaximum u)
  linarith

/-- The proved return barrier and return moment lift the boundary estimate globally. -/
lemma global_boundary_comparison {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u) (p : State) :
    u p ≤ Return.returnBarrier cost p + compactMaximum u +
      boundarySlope u * ReturnMoment.returnMoment p := by
  have hM := compactMaximum_nonneg hu
  have hK := boundarySlope_nonneg hu
  apply Binary.discounted_comparison advance (fun t : State => t.level = 0)
    (by linarith : 0 ≤ 1 - cost) (by linarith : 1 - cost < 1) hu.le_one
  · intro t
    exact add_nonneg (add_nonneg (Return.returnBarrier_nonneg (le_of_lt hc0) t) hM)
      (mul_nonneg hK (ReturnMoment.returnMoment_nonneg t))
  · intro t ht
    rcases t with ⟨s, D⟩
    change s = 0 at ht
    subst s
    simpa [Return.returnBarrier_zero (p := ⟨0, D⟩) rfl,
      ReturnMoment.returnMoment_zero_level, boundaryMoment] using boundary_bound hu D
  · intro t _
    exact hu.step t
  · intro t ht
    have htpos : 0 < t.level := by omega
    have hr := Return.returnBarrier_supersolution hc0 hc1 htpos
    have hg := ReturnMoment.returnMoment_superharmonic htpos
    have hGn := ReturnMoment.returnMoment_nonneg t
    have hkg := mul_le_mul_of_nonneg_left hg hK
    have hβkg := mul_le_mul_of_nonneg_left hkg (by linarith : 0 ≤ 1 - cost)
    have hremain := mul_nonneg (le_of_lt hc0)
      (add_nonneg hM (mul_nonneg hK hGn))
    simp only [Binary.avg]
    nlinarith

lemma even_boundary_step {cost : ℝ} {u : State → ℝ}
    (hc : 0 ≤ cost) (hu : IsSubsolution cost u) (D : ℤ) (hD : D % 2 = 0) :
    u ⟨0, D⟩ - compactMaximum u ≤
      cost + boundarySlope u * ((99 / 100 : ℝ) * boundaryMoment D + 1) := by
  have hs := hu.undiscounted hc ⟨0, D⟩
  have hf := boundary_bound hu (D / 2)
  have ht := boundary_bound hu ((3 * D + 1 - (3 : ℤ) ^ 0) / 2)
  have hm := Moments.normalizedMoment_mean (⟨0, D⟩ : State)
  simp only [advance_even_false 0 D hD, advance_even_true 0 D hD,
    Moments.normalizedMoment_zero_level] at hm
  have hmk := mul_le_mul_of_nonneg_left hm (boundarySlope_nonneg hu)
  simp only [Binary.avg, advance_even_false 0 D hD, advance_even_true 0 D hD] at hs
  unfold boundaryMoment at hf ht ⊢
  nlinarith

lemma odd_boundary_step {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u)
    (D : ℤ) (hD : D % 2 ≠ 0) :
    u ⟨0, D⟩ - compactMaximum u ≤ cost + 21 * Real.sqrt cost +
      boundarySlope u * ((2 / 3 : ℝ) * boundaryMoment D + 34401) := by
  have hs := hu.undiscounted (le_of_lt hc0) ⟨0, D⟩
  have hf := global_boundary_comparison hc0 hc1 hu (advance ⟨0, D⟩ false)
  have ht := global_boundary_comparison hc0 hc1 hu (advance ⟨0, D⟩ true)
  have hrf := Return.returnBarrier_le hc0 hc1 (advance ⟨0, D⟩ false)
  have hrt := Return.returnBarrier_le hc0 hc1 (advance ⟨0, D⟩ true)
  have hlf : (advance ⟨0, D⟩ false).level = 1 := by simp [advance, hD]
  have hlt : (advance ⟨0, D⟩ true).level = 1 := by simp [advance, hD]
  rw [hlf] at hrf
  rw [hlt] at hrt
  norm_num only [Nat.cast_one, mul_one] at hrf hrt
  have hm := ReturnMoment.returnMoment_mean_odd_boundary D hD
  have hmk := mul_le_mul_of_nonneg_left hm (boundarySlope_nonneg hu)
  unfold Binary.avg at hs
  unfold boundaryMoment
  nlinarith

lemma cost_le_sqrt {cost : ℝ} (hc0 : 0 < cost) (hc1 : cost ≤ 1) : cost ≤ Real.sqrt cost := by
  have hs := Real.sqrt_nonneg cost
  have hs1 := Real.sqrt_le_one.mpr hc1
  have hsq := Real.sq_sqrt (le_of_lt hc0)
  nlinarith

lemma boundaryQuotient_contraction {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u) (D : ℤ) :
    boundaryQuotient u D ≤ 22 * Real.sqrt cost + (199 / 200 : ℝ) * boundarySlope u := by
  have hq := Real.sqrt_nonneg cost
  have hK := boundarySlope_nonneg hu
  have hB : 0 ≤ 22 * Real.sqrt cost + (199 / 200 : ℝ) * boundarySlope u := by positivity
  by_cases hD : D ∈ compactOffsets
  · have hm := le_compactMaximum u hD
    simpa [boundaryQuotient, max_eq_left (sub_nonpos.mpr hm)] using hB
  · have hV : 206406 < boundaryMoment D := by
      have := mt (mem_compactOffsets_iff D).mpr hD
      linarith
    have hV1 : 1 ≤ boundaryMoment D := by linarith
    have hcq := cost_le_sqrt hc0 hc1
    have hqV := mul_le_mul_of_nonneg_left hV1 hq
    apply (div_le_iff₀ (by linarith : 0 < boundaryMoment D)).mpr
    apply max_le
    · exact mul_nonneg hB (boundaryMoment_nonneg D)
    · by_cases he : D % 2 = 0
      · have hs := even_boundary_step (le_of_lt hc0) hu D he
        have hcontract : (99 / 100 : ℝ) * boundaryMoment D + 1 ≤
            (199 / 200 : ℝ) * boundaryMoment D := by linarith
        have hm := mul_le_mul_of_nonneg_left hcontract hK
        nlinarith
      · have hs := odd_boundary_step hc0 hc1 hu D he
        have hcontract : (2 / 3 : ℝ) * boundaryMoment D + 34401 ≤
            (199 / 200 : ℝ) * boundaryMoment D := by linarith
        have hm := mul_le_mul_of_nonneg_left hcontract hK
        nlinarith

/-- The unbounded boundary slope is uniformly of square-root size. -/
theorem boundarySlope_le {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u) :
    boundarySlope u ≤ 4400 * Real.sqrt cost := by
  have hs : boundarySlope u ≤ 22 * Real.sqrt cost + (199 / 200 : ℝ) * boundarySlope u := by
    apply csSup_le (Set.range_nonempty _)
    rintro x ⟨D, rfl⟩
    exact boundaryQuotient_contraction hc0 hc1 hu D
  linarith

/-- Fixed growth function, independent of the subsolution and discount cost. -/
def growth (p : State) : ℝ := 21 * (p.level : ℝ) + 4400 * ReturnMoment.returnMoment p

lemma growth_nonneg (p : State) : 0 ≤ growth p := by
  have := ReturnMoment.returnMoment_nonneg p
  unfold growth
  positivity

@[simp] lemma growth_absorbed : growth absorbed = 0 := by simp [growth, absorbed]

lemma global_growth_bound {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u) (p : State) :
    u p ≤ compactMaximum u + Real.sqrt cost * growth p := by
  have hglobal := global_boundary_comparison hc0 hc1 hu p
  have hr := Return.returnBarrier_le hc0 hc1 p
  have hk := mul_le_mul_of_nonneg_right (boundarySlope_le hc0 hc1 hu)
    (ReturnMoment.returnMoment_nonneg p)
  unfold growth
  nlinarith

/-- One proved absorbing word for each boundary offset. -/
def chosenWord (D : ℤ) : List Bool := Classical.choose (exists_absorbing_word D)

lemma chosenWord_absorbs (D : ℤ) : run ⟨0, D⟩ (chosenWord D) = absorbed :=
  Classical.choose_spec (exists_absorbing_word D)

private lemma finite_length_bound (A : Finset ℤ) (f : ℤ → ℕ) :
    ∃ L : ℕ, ∀ D ∈ A, f D ≤ L := by
  refine ⟨A.sup f, ?_⟩
  intro D hD
  exact Finset.le_sup (f := f) hD

private lemma exists_compactLength :
    ∃ L : ℕ, ∀ D ∈ compactOffsets, (chosenWord D).length ≤ L :=
  finite_length_bound compactOffsets (fun D => (chosenWord D).length)

/-- Fixed before either the discount cost or subsolution is introduced.
The opaque existence proof prevents the kernel from enumerating the compact set. -/
def compactLength : ℕ := Classical.choose exists_compactLength

lemma chosenWord_length_le {D : ℤ} (hD : D ∈ compactOffsets) :
    (chosenWord D).length ≤ compactLength :=
  Classical.choose_spec exists_compactLength D hD

def paddedWord (D : ℤ) : List Bool :=
  chosenWord D ++ List.replicate (compactLength - (chosenWord D).length) false

lemma paddedWord_length {D : ℤ} (hD : D ∈ compactOffsets) :
    (paddedWord D).length = compactLength := by
  have hw := chosenWord_length_le hD
  simp only [paddedWord, List.length_append, List.length_replicate]
  omega

lemma path_eq_run (p : State) (w : List Bool) : Binary.path advance p w = run p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => exact ih (advance p b)

lemma paddedWord_absorbs (D : ℤ) : Binary.path advance ⟨0, D⟩ (paddedWord D) = absorbed := by
  rw [path_eq_run, paddedWord, run_append, chosenWord_absorbs, run_absorbed]

private lemma finite_nonneg_bound (A : Finset ℤ) (f : ℤ → ℝ)
    (hf : ∀ D, 0 ≤ f D) : ∃ E : ℝ, 0 ≤ E ∧ ∀ D ∈ A, f D ≤ E := by
  refine ⟨∑ D ∈ A, f D, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun D _ => hf D)
  · intro D hD
    exact Finset.single_le_sum (f := f) (fun E _ => hf E) hD

private lemma exists_compactExpectation : ∃ E : ℝ, 0 ≤ E ∧ ∀ D ∈ compactOffsets,
    Binary.expect advance compactLength growth ⟨0, D⟩ ≤ E :=
  finite_nonneg_bound compactOffsets
    (fun D => Binary.expect advance compactLength growth ⟨0, D⟩)
    (fun D => Binary.expect_nonneg advance growth_nonneg compactLength ⟨0, D⟩)

/-- A fixed finite bound dominates all compact starting expectations. -/
def compactExpectation : ℝ := Classical.choose exists_compactExpectation

lemma compactExpectation_nonneg : 0 ≤ compactExpectation :=
  (Classical.choose_spec exists_compactExpectation).1

lemma expect_le_compactExpectation {D : ℤ} (hD : D ∈ compactOffsets) :
    Binary.expect advance compactLength growth ⟨0, D⟩ ≤ compactExpectation :=
  (Classical.choose_spec exists_compactExpectation).2 D hD

def compactCoefficient : ℝ :=
  (2 : ℝ) ^ compactLength * ((compactLength : ℝ) + compactExpectation)

lemma compactCoefficient_nonneg : 0 ≤ compactCoefficient := by
  have he := compactExpectation_nonneg
  unfold compactCoefficient
  positivity

/-- The single compact absorbing word in the finite average controls the compact maximum. -/
lemma compactMaximum_le {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u) :
    compactMaximum u ≤ Real.sqrt cost * compactCoefficient := by
  have hq := Real.sqrt_nonneg cost
  have hpow : 0 ≤ (2 : ℝ) ^ compactLength := by positivity
  have hmem := compactMaximizer_mem u
  have hg : ∀ p, 0 ≤ compactMaximum u + Real.sqrt cost * growth p - u p := by
    intro p
    have := global_growth_bound hc0 hc1 hu p
    linarith
  have hpath := Binary.path_le_expect advance hg (paddedWord (compactMaximizer u))
    (⟨0, compactMaximizer u⟩ : State)
  rw [paddedWord_absorbs, paddedWord_length hmem, growth_absorbed, hu.at_absorbed] at hpath
  simp only [mul_zero, add_zero, sub_zero, Binary.expect_sub,
    Binary.expect_add, Binary.expect_const, Binary.expect_smul] at hpath
  have hi := Binary.subsolution_iterate advance (hu.undiscounted (le_of_lt hc0))
    compactLength (⟨0, compactMaximizer u⟩ : State)
  change compactMaximum u ≤ (compactLength : ℝ) * cost +
    Binary.expect advance compactLength u ⟨0, compactMaximizer u⟩ at hi
  have him := mul_le_mul_of_nonneg_left hi hpow
  have hem := mul_le_mul_of_nonneg_left (expect_le_compactExpectation hmem) (mul_nonneg hpow hq)
  have hpre : compactMaximum u ≤ (2 : ℝ) ^ compactLength *
      ((compactLength : ℝ) * cost + Real.sqrt cost * compactExpectation) := by
    nlinarith only [hpath, him, hem]
  have hcost := mul_le_mul_of_nonneg_left (cost_le_sqrt hc0 hc1)
    (by positivity : (0 : ℝ) ≤ compactLength)
  have hcostm := mul_le_mul_of_nonneg_left hcost hpow
  unfold compactCoefficient
  nlinarith only [hpre, hcostm]

/-- An absolute coefficient: every ingredient is fixed independently of cost and subsolution. -/
def uniformCoefficient : ℝ := compactCoefficient + 21 + 4400 * (34400 + 1) + 1

lemma uniformCoefficient_pos : 0 < uniformCoefficient := by
  have h := compactCoefficient_nonneg
  unfold uniformCoefficient
  linarith

lemma compact_growth_le (p : State) :
    compactCoefficient + growth p ≤
      uniformCoefficient * (1 + (p.level : ℝ) + Moments.normalizedMoment p) := by
  have hB := compactCoefficient_nonneg
  have hN := Moments.normalizedMoment_nonneg p
  have hG := ReturnMoment.returnMoment_le_normalized p
  have hc21 : (21 : ℝ) ≤ uniformCoefficient := by unfold uniformCoefficient; linarith
  have hc4400 : (4400 : ℝ) ≤ uniformCoefficient := by unfold uniformCoefficient; linarith
  have hcbase : compactCoefficient + 4400 * 34400 ≤ uniformCoefficient := by
    unfold uniformCoefficient
    linarith
  have hlevel := mul_le_mul_of_nonneg_right hc21 (by positivity : (0 : ℝ) ≤ p.level)
  have hnorm := mul_le_mul_of_nonneg_right hc4400 hN
  unfold growth
  nlinarith only [hG, hcbase, hlevel, hnorm]

theorem subsolution_le {cost : ℝ} {u : State → ℝ}
    (hc0 : 0 < cost) (hc1 : cost ≤ 1) (hu : IsSubsolution cost u) (p : State) :
    u p ≤ uniformCoefficient *
      (1 + (p.level : ℝ) + Moments.normalizedMoment p) * Real.sqrt cost := by
  have hglobal := global_growth_bound hc0 hc1 hu p
  have hcompact := compactMaximum_le hc0 hc1 hu
  have hgrowth := mul_le_mul_of_nonneg_left (compact_growth_le p) (Real.sqrt_nonneg cost)
  nlinarith only [hglobal, hcompact, hgrowth]

/-- One absolute coefficient works for every bounded discounted subsolution. -/
theorem uniform_subsolution_bound : ∃ C : ℝ, 0 < C ∧
    ∀ cost : ℝ, 0 < cost → cost ≤ 1 → ∀ u : State → ℝ,
      (∀ p, 0 ≤ u p) → (∀ p, u p ≤ 1) → u absorbed = 0 →
      (∀ p, u p ≤ cost + (1 - cost) * Binary.avg advance u p) →
      ∀ p, u p ≤ C * (1 + (p.level : ℝ) + Moments.normalizedMoment p) * Real.sqrt cost := by
  refine ⟨uniformCoefficient, uniformCoefficient_pos, ?_⟩
  intro cost hc0 hc1 u hu0 hu1 hua hus p
  exact subsolution_le hc0 hc1 ⟨hu0, hu1, hua, hus⟩ p

lemma discountCost_isSubsolution {cost : ℝ} (hc0 : 0 < cost) (hc1 : cost ≤ 1) (n : ℕ) :
    IsSubsolution cost
      (Binary.discountCost advance (fun p => p = absorbed) (1 - cost) (fun _ => cost) n) := by
  have hβ0 : 0 ≤ 1 - cost := by linarith
  have hβ1 : 1 - cost ≤ 1 := by linarith
  have he : (1 : ℝ) - (1 - cost) = cost := by ring
  have hb : ∀ p, 0 ≤ Binary.discountCost advance (fun p => p = absorbed)
      (1 - cost) (fun _ => cost) n p ∧
      Binary.discountCost advance (fun p => p = absorbed) (1 - cost) (fun _ => cost) n p ≤ 1 := by
    intro p
    simpa only [he] using Binary.discountCost_nonneg_le_one advance
      (fun p => p = absorbed) hβ0 hβ1 n p
  have hz : Binary.discountCost advance (fun p => p = absorbed) (1 - cost)
      (fun _ => cost) n absorbed = 0 :=
    Binary.discountCost_stop advance (fun p => p = absorbed) (1 - cost) (fun _ => cost) n rfl
  refine ⟨fun p => (hb p).1, fun p => (hb p).2, hz, ?_⟩
  intro p
  by_cases hp : p = absorbed
  · subst p
    simpa only [Binary.avg, advance_absorbed, hz, zero_add, zero_div, mul_zero, add_zero]
      using le_of_lt hc0
  · simpa only [he] using Binary.discountCost_subsolution advance (fun p => p = absorbed)
      hβ0 hβ1 n p hp

/-- The same absolute bound holds for every finite discount-cost horizon. -/
theorem uniform_discountCost_bound : ∃ C : ℝ, 0 < C ∧
    ∀ cost : ℝ, 0 < cost → cost ≤ 1 → ∀ n : ℕ, ∀ p : State,
      Binary.discountCost advance (fun p => p = absorbed) (1 - cost) (fun _ => cost) n p ≤
        C * (1 + (p.level : ℝ) + Moments.normalizedMoment p) * Real.sqrt cost := by
  refine ⟨uniformCoefficient, uniformCoefficient_pos, ?_⟩
  intro cost hc0 hc1 n p
  exact subsolution_le hc0 hc1 (discountCost_isSubsolution hc0 hc1 n) p

#print axioms boundarySlope_le
#print axioms compactMaximum_le
#print axioms subsolution_le
#print axioms uniform_subsolution_bound
#print axioms uniform_discountCost_bound

end
end Collatz.ShortcutPair.Absorption
