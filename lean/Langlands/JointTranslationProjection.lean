import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Langlands.JointTranslation

variable {σ K L ι : Type*} [Field K] [Field L]

/-- A permitted monomial region, including rectangular degree bounds. -/
def SupportedIn (S : Set (σ →₀ ℕ)) (P : MvPolynomial σ K) : Prop :=
  ∀ e ∈ P.support, e ∈ S

/-- Coefficientwise transport needs only preservation of zero. -/
noncomputable def coefficientMap (f : K → K) (hf : f 0 = 0)
    (P : MvPolynomial σ K) : MvPolynomial σ K :=
  .ofCoeff <| (AddMonoidAlgebra.coeff P).mapRange f hf

@[simp]
theorem coeff_coefficientMap (f : K → K) (hf : f 0 = 0)
    (P : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (coefficientMap f hf P).coeff e = f (P.coeff e) := rfl

theorem support_coefficientMap_subset (f : K → K) (hf : f 0 = 0)
    (P : MvPolynomial σ K) : (coefficientMap f hf P).support ⊆ P.support := by
  intro e he
  simp only [MvPolynomial.mem_support_iff, coeff_coefficientMap] at he ⊢
  intro hz
  exact he (hz ▸ hf)

theorem SupportedIn.coefficientMap {S : Set (σ →₀ ℕ)} {P : MvPolynomial σ K}
    (hP : SupportedIn S P) (f : K → K) (hf : f 0 = 0) :
    SupportedIn S (coefficientMap f hf P) :=
  fun e he => hP e (support_coefficientMap_subset f hf P he)

/-- Scalar coordinates separated by a finite independent family in the ambient field.
The coordinate functions need not be supplied as additive homomorphisms. -/
structure CoefficientSplitting (α : K →+* L) (F : Subfield L) (ι : Type*) [Fintype ι] where
  distinguished : ι
  coord : ι → K → K
  coord_zero : ∀ i, coord i 0 = 0
  coord_one_off : ∀ i, i ≠ distinguished → coord i 1 = 0
  weight : ι → L
  weight_distinguished : weight distinguished = 1
  decomposition : ∀ a : K, α a = ∑ i, weight i * α (coord i a)
  coord_mem : ∀ i a, α (coord i a) ∈ F
  independent : ∀ c : ι → L, (∀ i, c i ∈ F) →
    (∑ i, weight i * c i) = 0 → ∀ i, c i = 0

namespace CoefficientSplitting

variable [Fintype ι] {α : K →+* L} {F : Subfield L}
    (C : CoefficientSplitting α F ι)

noncomputable def project (i : ι) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  coefficientMap (C.coord i) (C.coord_zero i) P

@[simp]
theorem coeff_project (i : ι) (P : MvPolynomial σ K) (e : σ →₀ ℕ) :
    (C.project i P).coeff e = C.coord i (P.coeff e) := rfl

theorem eval_project (i : ι) (w : σ → L) (P : MvPolynomial σ K) :
    MvPolynomial.eval₂ α w (C.project i P) =
      ∑ e ∈ P.support, α (C.coord i (P.coeff e)) *
        ∏ j ∈ e.support, w j ^ e j := by
  classical
  rw [MvPolynomial.eval₂_eq]
  simp only [coeff_project]
  apply Finset.sum_subset (support_coefficientMap_subset _ _ P)
  intro e _ he
  have hz := MvPolynomial.notMem_support_iff.mp he
  change C.coord i (P.coeff e) = 0 at hz
  rw [hz, map_zero, zero_mul]

theorem eval_decomposition (w : σ → L) (P : MvPolynomial σ K) :
    MvPolynomial.eval₂ α w P = ∑ i, C.weight i * MvPolynomial.eval₂ α w (C.project i P) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  calc
    _ = ∑ e ∈ P.support, (∑ i, C.weight i * α (C.coord i (P.coeff e))) *
        ∏ j ∈ e.support, w j ^ e j := by
      apply Finset.sum_congr rfl
      intro e _
      rw [C.decomposition]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [C.eval_project, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem eval_project_mem (w : σ → L) (hw : ∀ j, w j ∈ F)
    (i : ι) (P : MvPolynomial σ K) :
    MvPolynomial.eval₂ α w (C.project i P) ∈ F := by
  apply MvPolynomial.eval₂_mem _ hw
  intro e _
  rw [C.coeff_project]
  exact C.coord_mem i _

/-- Every scalar-coordinate projection of a relation is again a relation. -/
theorem eval_project_eq_zero (w : σ → L) (hw : ∀ j, w j ∈ F)
    (P : MvPolynomial σ K) (hP : MvPolynomial.eval₂ α w P = 0) (i : ι) :
    MvPolynomial.eval₂ α w (C.project i P) = 0 := by
  apply C.independent (fun i => MvPolynomial.eval₂ α w (C.project i P))
    (fun i => C.eval_project_mem w hw i P) _ i
  rw [← C.eval_decomposition, hP]

/-- Vanishing of all nondistinguished scalar projections recovers the polynomial
from its distinguished projection, hence confines every coefficient to `F`. -/
theorem coeff_mem_of_off_projections_zero (P : MvPolynomial σ K)
    (hoff : ∀ i, i ≠ C.distinguished → C.project i P = 0) (e : σ →₀ ℕ) :
    α (P.coeff e) ∈ F := by
  classical
  have he : α (P.coeff e) = α (C.coord C.distinguished (P.coeff e)) := by
    rw [C.decomposition]
    rw [Finset.sum_eq_single C.distinguished]
    · rw [C.weight_distinguished, one_mul]
    · intro i _ hi
      have hz := congrArg (fun Q : MvPolynomial σ K => Q.coeff e) (hoff i hi)
      simp only [C.coeff_project, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hz
      rw [hz, map_zero, mul_zero]
    · simp
  rw [he]
  exact C.coord_mem _ _

end CoefficientSplitting

/-- A normalized relation that has the least leading monomial within a specified
monomial region. The relation is in the actual evaluation kernel. -/
structure MinimalRelation (α : K →+* L) (w : σ → L) (S : Set (σ →₀ ℕ))
    (m : MonomialOrder σ) (P : MvPolynomial σ K) : Prop where
  supported : SupportedIn S P
  nonzero : P ≠ 0
  relation : MvPolynomial.eval₂ α w P = 0
  monic : m.Monic P
  minimal : ∀ Q : MvPolynomial σ K, SupportedIn S Q →
    MvPolynomial.eval₂ α w Q = 0 → m.toSyn (m.degree Q) < m.toSyn (m.degree P) → Q = 0

/-- Any nonzero relation in a permitted support region has a monic relation
with minimal leading monomial in that same region. -/
theorem exists_minimalRelation (α : K →+* L) (w : σ → L)
    (S : Set (σ →₀ ℕ)) (m : MonomialOrder σ)
    (hex : ∃ P : MvPolynomial σ K, SupportedIn S P ∧ P ≠ 0 ∧
      MvPolynomial.eval₂ α w P = 0) :
    ∃ P : MvPolynomial σ K, MinimalRelation α w S m P := by
  classical
  let T : Set m.syn := {d | ∃ P : MvPolynomial σ K, SupportedIn S P ∧ P ≠ 0 ∧
    MvPolynomial.eval₂ α w P = 0 ∧ m.toSyn (m.degree P) = d}
  have hT : T.Nonempty := by
    obtain ⟨P, hs, hn, hz⟩ := hex
    exact ⟨m.toSyn (m.degree P), P, hs, hn, hz, rfl⟩
  obtain ⟨v, ⟨P, hs, hn, hz, hv⟩, hmin⟩ := wellFounded_lt.has_min T hT
  have hc : m.leadingCoeff P ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hn
  let Q : MvPolynomial σ K := (m.leadingCoeff P)⁻¹ • P
  have hQdeg : m.degree Q = m.degree P := by
    exact m.degree_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hc))
  refine ⟨Q, ?_⟩
  constructor
  · exact fun e he => hs e (MvPolynomial.support_smul he)
  · exact smul_ne_zero (inv_ne_zero hc) hn
  · simp only [Q, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, hz, mul_zero]
  · change Q.coeff (m.degree Q) = 1
    rw [hQdeg]
    simp only [Q, MvPolynomial.coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hc
  · intro A hAs hAz hlt
    by_contra hAn
    have hmem : m.toSyn (m.degree A) ∈ T := ⟨A, hAs, hAn, hAz, rfl⟩
    apply hmin _ hmem
    simpa only [hQdeg, hv] using hlt

theorem MinimalRelation.degree_ne_zero {α : K →+* L} {w : σ → L}
    {S : Set (σ →₀ ℕ)} {m : MonomialOrder σ} {P : MvPolynomial σ K}
    (hP : MinimalRelation α w S m P) : m.degree P ≠ 0 := by
  intro hz
  have he := m.eq_C_of_degree_eq_zero hz
  have hroot := hP.relation
  rw [he, MvPolynomial.eval₂_C] at hroot
  have hc : m.leadingCoeff P = 0 := α.injective (by simpa only [map_zero] using hroot)
  apply hP.nonzero
  rw [he, hc, map_zero]

/-- Normalized minimality forces all nondistinguished projections to vanish. -/
theorem MinimalRelation.off_projection_eq_zero [Fintype ι]
    {α : K →+* L} {F : Subfield L} {w : σ → L}
    {S : Set (σ →₀ ℕ)} {m : MonomialOrder σ} {P : MvPolynomial σ K}
    (hP : MinimalRelation α w S m P) (C : CoefficientSplitting α F ι)
    (hw : ∀ j, w j ∈ F) (i : ι) (hi : i ≠ C.distinguished) : C.project i P = 0 := by
  apply hP.minimal
  · exact hP.supported.coefficientMap _ _
  · exact C.eval_project_eq_zero w hw P hP.relation i
  · apply (m.degree_lt_iff _).2
    · intro e he
      have hsub := support_coefficientMap_subset (C.coord i) (C.coord_zero i) P he
      have hle := m.le_degree hsub
      apply lt_of_le_of_ne hle
      intro heq
      have heq' : e = m.degree P := m.toSyn.injective heq
      have hne := MvPolynomial.mem_support_iff.mp he
      rw [C.coeff_project, heq', hP.monic.coeff_degree, C.coord_one_off i hi] at hne
      exact hne rfl
    · rw [map_zero]
      apply (m.toSyn_lt_iff_ne_zero (a := m.toSyn (m.degree P))).2
      exact (m.toSyn_eq_zero_iff _).not.mpr hP.degree_ne_zero

/-- A monic minimal relation evaluated in the distinguished subfield has all
its coefficients in that subfield. -/
theorem MinimalRelation.coeff_mem [Fintype ι]
    {α : K →+* L} {F : Subfield L} {w : σ → L}
    {S : Set (σ →₀ ℕ)} {m : MonomialOrder σ} {P : MvPolynomial σ K}
    (hP : MinimalRelation α w S m P) (C : CoefficientSplitting α F ι)
    (hw : ∀ j, w j ∈ F) (e : σ →₀ ℕ) : α (P.coeff e) ∈ F :=
  C.coeff_mem_of_off_projections_zero P (fun i hi => hP.off_projection_eq_zero C hw i hi) e

/-- A lower supported polynomial whose value is a base scalar must itself
be that scalar polynomial. -/
theorem MinimalRelation.eq_C_of_eval_eq {α : K →+* L} {w : σ → L}
    {S : Set (σ →₀ ℕ)} {m : MonomialOrder σ} {P : MvPolynomial σ K}
    (hP : MinimalRelation α w S m P) (hSzero : 0 ∈ S)
    (Q : MvPolynomial σ K) (hQ : SupportedIn S Q)
    (hdeg : m.toSyn (m.degree Q) < m.toSyn (m.degree P))
    (c : K) (heval : MvPolynomial.eval₂ α w Q = α c) : Q = MvPolynomial.C c := by
  classical
  have hz : Q - MvPolynomial.C c = 0 := by
    apply hP.minimal
    · intro e he
      by_cases he0 : e = 0
      · simpa only [he0] using hSzero
      · apply hQ e
        rw [MvPolynomial.mem_support_iff] at he ⊢
        simpa only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_of_ne_zero he0, sub_zero]
          using he
    · rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, heval, sub_self]
    · apply lt_of_le_of_lt m.degree_sub_le ?_
      simpa only [m.degree_C, map_zero, max_eq_left (m.zero_le _)] using hdeg
  exact sub_eq_zero.mp hz

end Langlands.JointTranslation
