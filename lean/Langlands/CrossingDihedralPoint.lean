import Mathlib

/-!
# The rational standard plane forced by an actual trace-zero vector

The calibration and explicit quotient equations in
`results/first-crossing-three-curves.md` are checked in
`CrossingThreeReceivers`. The rational-linear argument here takes a nonzero
vector in the supplied representation and its
trace relation as hypotheses. It checks the two standard directions and
the reflection action; it does not construct a Mordell--Weil tensor space,
prove the geometric trace identity, or prove a point is nontorsion.

The central-value consequence is conditional on an explicit external
nonvanishing-excludes-occurrence theorem. In the intended application the
curve must satisfy the non-CM and arithmetic hypotheses of the separate
Studnia interface, and the central value must use its stated normalization.
Neither those hypotheses nor that analytic theorem are proved here.
-/

namespace Langlands.CrossingDihedralPoint

section RationalRepresentation

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A rational nonzero trace-zero vector cannot be a rational eigenvector
of its order-three direction. The relation itself suffices here. -/
theorem orbit_not_scalar (σ : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) (a : ℚ) : a • q ≠ σ q := by
  intro h
  have h₂ : σ (σ q) = (a * a) • q := by
    rw [← h, map_smul, ← h, smul_smul]
  have hpoly : (1 + a + a * a) • q = 0 := by
    rw [add_smul, add_smul, one_smul, h, ← h₂]
    exact htrace
  have ha : 1 + a + a * a ≠ 0 := by
    nlinarith [sq_nonneg (a + 1 / 2)]
  exact hq ((smul_eq_zero.mp hpoly).resolve_left ha)

/-- The actual vector and its cyclic translate supply two independent
directions over Q, without assuming those directions as input. -/
theorem trace_zero_independent (σ : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) :
    LinearIndependent ℚ ![q, σ q] := by
  rw [LinearIndependent.pair_symm_iff]
  exact linearIndependent_fin2.mpr ⟨hq, orbit_not_scalar σ q hq htrace⟩

/-- The generated rational plane really has dimension two. -/
theorem trace_zero_plane_finrank (σ : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range ![q, σ q])) = 2 := by
  simpa using finrank_span_eq_card (trace_zero_independent σ q hq htrace)

/-- The trace relation determines the rotation's second column. -/
theorem rotation_second_column (σ : V →ₗ[ℚ] V) (q : V)
    (htrace : q + σ q + σ (σ q) = 0) : σ (σ q) = -q - σ q := by
  have h := eq_neg_of_add_eq_zero_right htrace
  simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using h

/-- For a conjugation-fixed vector, the dihedral conjugation relation
gives the standard reflection's second column. The group laws are named
inputs; this does not assert that an arbitrary vector is a Galois point. -/
theorem reflection_second_column (σ c : V →ₗ[ℚ] V) (q : V)
    (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q)
    (hdihedral : ∀ v, c (σ v) = σ (σ (c v))) : c (σ q) = -q - σ q := by
  rw [hdihedral, hc]
  exact rotation_second_column σ q htrace

/-- The actual orbit's coordinate map, from the usual rational plane. -/
def orbitMap (σ : V →ₗ[ℚ] V) (q : V) : (ℚ × ℚ) →ₗ[ℚ] V where
  toFun v := v.1 • q + v.2 • σ q
  map_add' _ _ := by dsimp; module
  map_smul' _ _ := by dsimp; module

/-- Coordinates on the generated standard plane are unique. -/
theorem orbitMap_injective (σ : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) : Function.Injective (orbitMap σ q) := by
  intro v w h
  exact Prod.ext
    ((trace_zero_independent σ q hq htrace).eq_of_pair h).1
    ((trace_zero_independent σ q hq htrace).eq_of_pair h).2

/-- Rotation is the standard matrix with columns (0,1),(-1,-1). -/
theorem orbitMap_rotation (σ : V →ₗ[ℚ] V) (q : V)
    (htrace : q + σ q + σ (σ q) = 0) (a b : ℚ) :
    σ (orbitMap σ q (a, b)) = orbitMap σ q (-b, a - b) := by
  simp only [orbitMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    rotation_second_column σ q htrace]
  module

/-- Conjugation is the standard reflection with columns (1,0),(-1,-1). -/
theorem orbitMap_reflection (σ c : V →ₗ[ℚ] V) (q : V)
    (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q)
    (hdihedral : ∀ v, c (σ v) = σ (σ (c v))) (a b : ℚ) :
    c (orbitMap σ q (a, b)) = orbitMap σ q (a - b, -b) := by
  simp only [orbitMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    hc, reflection_second_column σ c q htrace hc hdihedral]
  module

/-- The real fixed direction is not a cyclic invariant direction. In the
Mordell--Weil application this is the vector missing from rational points. -/
theorem fixed_reflection_not_rotation (σ c : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q) :
    c q = q ∧ σ q ≠ q := by
  refine ⟨hc, ?_⟩
  simpa only [one_smul, ne_eq, eq_comm] using orbit_not_scalar σ q hq htrace 1

/-- The common fixed subspace is strictly smaller than the reflection's
fixed subspace. Identifying these with rational and real-cubic points is
the separate arithmetic descent input. -/
theorem fixed_subspace_strict (σ c : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q) :
    LinearMap.ker (σ - LinearMap.id) ⊓ LinearMap.ker (c - LinearMap.id) <
      LinearMap.ker (c - LinearMap.id) := by
  apply lt_of_le_of_ne inf_le_right
  intro heq
  have hmem : q ∈ LinearMap.ker (c - LinearMap.id) := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hc, sub_self]
  rw [← heq] at hmem
  have hσ : σ q = q := by
    have hzero := hmem.1
    change σ q - q = 0 at hzero
    exact sub_eq_zero.mp hzero
  exact (fixed_reflection_not_rotation σ c q hq htrace hc).2 hσ

/-- In a finite-dimensional fixed space, the strict inclusion gives the
rank inequality needed after arithmetic descent has identified the spaces. -/
theorem fixed_subspace_finrank_lt (σ c : V →ₗ[ℚ] V)
    [FiniteDimensional ℚ (LinearMap.ker (c - LinearMap.id))]
    (q : V) (hq : q ≠ 0) (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q) :
    Module.finrank ℚ
        ↥(LinearMap.ker (σ - LinearMap.id) ⊓ LinearMap.ker (c - LinearMap.id)) <
      Module.finrank ℚ (LinearMap.ker (c - LinearMap.id)) :=
  Submodule.finrank_lt_finrank_of_lt (fixed_subspace_strict σ c q hq htrace hc)

/-- Inside the standard plane, the reflection fixes exactly the original
q-line. This is an actual fixed-space computation, not a dimension premise. -/
theorem orbitMap_reflection_fixed_iff (σ c : V →ₗ[ℚ] V) (q : V) (hq : q ≠ 0)
    (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q)
    (hdihedral : ∀ v, c (σ v) = σ (σ (c v))) (a b : ℚ) :
    c (orbitMap σ q (a, b)) = orbitMap σ q (a, b) ↔ b = 0 := by
  rw [orbitMap_reflection σ c q htrace hc hdihedral]
  constructor
  · intro h
    have hpair := orbitMap_injective σ q hq htrace h
    have hb := congrArg Prod.snd hpair
    dsimp at hb
    linarith
  · rintro rfl
    simp

/-- An independently usable occurrence interface: an injective map of the
standard rational plane intertwining both explicit generating actions.
This asserts an actual subrepresentation in V; it does not adjoin one. -/
def StandardPlaneOccurrence (σ c : V →ₗ[ℚ] V) : Prop :=
  ∃ ι : (ℚ × ℚ) →ₗ[ℚ] V, Function.Injective ι ∧
    (∀ a b, σ (ι (a, b)) = ι (-b, a - b)) ∧
    (∀ a b, c (ι (a, b)) = ι (a - b, -b))

/-- A supplied nonzero, real, trace-zero vector constructs the occurrence;
linear independence and equivariance are conclusions, not premises. -/
theorem standardPlaneOccurrence_of_trace_zero (σ c : V →ₗ[ℚ] V) (q : V)
    (hq : q ≠ 0) (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q)
    (hdihedral : ∀ v, c (σ v) = σ (σ (c v))) : StandardPlaneOccurrence σ c :=
  ⟨orbitMap σ q, orbitMap_injective σ q hq htrace,
    orbitMap_rotation σ q htrace, orbitMap_reflection σ c q htrace hc hdihedral⟩

/-- The exact external analytic input used here: nonvanishing forbids an
actual standard-plane occurrence. The intended non-CM elliptic/Galois
application and its analytic normalization must be established separately
when supplying this proposition; no new analytic axiom is declared. -/
def NonvanishingExcludesStandardPlane (σ c : V →ₗ[ℚ] V) (centralValue : ℂ) : Prop :=
  centralValue ≠ 0 → ¬ StandardPlaneOccurrence σ c

/-- An occurrence contradicts the external nonvanishing conclusion. -/
theorem centralValue_zero_of_occurrence (σ c : V →ₗ[ℚ] V) (centralValue : ℂ)
    (hExternal : NonvanishingExcludesStandardPlane σ c centralValue)
    (hOccurrence : StandardPlaneOccurrence σ c) : centralValue = 0 := by
  by_contra h
  exact hExternal h hOccurrence

/-- The actual point's trace relation supplies the algebraic side of the
central-zero implication. All analytic content remains in hExternal. -/
theorem centralValue_zero_of_trace_zero (σ c : V →ₗ[ℚ] V) (centralValue : ℂ)
    (hExternal : NonvanishingExcludesStandardPlane σ c centralValue)
    (q : V) (hq : q ≠ 0) (htrace : q + σ q + σ (σ q) = 0) (hc : c q = q)
    (hdihedral : ∀ v, c (σ v) = σ (σ (c v))) : centralValue = 0 :=
  centralValue_zero_of_occurrence σ c centralValue hExternal
    (standardPlaneOccurrence_of_trace_zero σ c q hq htrace hc hdihedral)

end RationalRepresentation

end Langlands.CrossingDihedralPoint
