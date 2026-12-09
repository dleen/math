import Mathlib

/-!
The central eigenspace argument in Theorem `thm:native-boundary`.
The arithmetic production of this datum (rational branch cycles, the owner-open
model, purity, specialization, trimming, and gluing) remains an explicit input.
Neither disjointness nor the existence of a suitable complement is an input.
-/

namespace DleenMath.WeightedDivisionFlags

section NativeBoundary

variable {Z : Type*} [AddCommGroup Z] [Module (ZMod 3) Z]

/-- The conclusion required from branch-cycle descent and specialization. -/
structure BoundaryInvolutionInput (Z : Type*) [AddCommGroup Z] [Module (ZMod 3) Z] where
  conjugation : Z →ₗ[ZMod 3] Z
  involutive : Function.Involutive conjugation
  inertia : Submodule (ZMod 3) Z
  scalarCentre : Submodule (ZMod 3) Z
  inertia_negative : ∀ z ∈ inertia, conjugation z = -z
  centre_fixed : ∀ z ∈ scalarCentre, conjugation z = z

/-- Opposite branch-cycle weights cannot meet in characteristic three. -/
theorem opposite_weights_disjoint (c : Z →ₗ[ZMod 3] Z) (J μ : Submodule (ZMod 3) Z)
    (hJ : ∀ z ∈ J, c z = -z) (hμ : ∀ z ∈ μ, c z = z) : Disjoint J μ := by
  apply Submodule.disjoint_def.mpr
  intro z hzJ hzμ
  have he : z = -z := (hμ z hzμ).symm.trans (hJ z hzJ)
  have htwo : (2 : ZMod 3) • z = 0 := by
    rw [show (2 : ZMod 3) = 1 + 1 by decide, add_smul, one_smul]
    exact eq_neg_iff_add_eq_zero.mp he
  have h := congrArg (fun x : Z => (2 : ZMod 3) • x) htwo
  simpa only [smul_smul, show (2 : ZMod 3) * 2 = 1 by decide, one_smul, smul_zero] using h

theorem native_boundary_inertia_disjoint (h : BoundaryInvolutionInput Z) :
    Disjoint h.inertia h.scalarCentre :=
  opposite_weights_disjoint h.conjugation h.inertia h.scalarCentre
    h.inertia_negative h.centre_fixed

/-- The central complement can simultaneously contain ALL specified inertia. -/
theorem native_boundary_central_complement (h : BoundaryInvolutionInput Z) :
    ∃ C : Submodule (ZMod 3) Z, h.inertia ≤ C ∧ IsCompl h.scalarCentre C := by
  obtain ⟨C, hle, hc⟩ := (native_boundary_inertia_disjoint h).exists_isCompl
  exact ⟨C, hle, hc.symm⟩

end NativeBoundary

end DleenMath.WeightedDivisionFlags
