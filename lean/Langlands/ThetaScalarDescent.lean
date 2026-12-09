import Langlands.ThetaCongruenceKernel
import Langlands.SLTwoCharacters
import Mathlib.LinearAlgebra.Determinant

/-! A scalar action in the principal kernel must be the identity. The two
determinant characters of the integral modular group, on even and odd
functions, have coprime (indeed consecutive) dimensions. -/
noncomputable section
namespace Langlands.ThetaScalarDescent
open ThetaCongruenceKernel
open scoped MatrixGroups

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]

def restrictEquiv (ρ : Γ →* (V ≃ₗ[ℂ] V)) (S : Submodule ℂ V)
    (stable : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (g : Γ) : S ≃ₗ[ℂ] S where
  toFun x := ⟨ρ g x,stable g x x.2⟩
  invFun x := ⟨ρ g⁻¹ x,stable g⁻¹ x x.2⟩
  left_inv x := by apply Subtype.ext; change (ρ g⁻¹ * ρ g) x = x; rw [←map_mul,inv_mul_cancel,map_one]; rfl
  right_inv x := by apply Subtype.ext; change (ρ g * ρ g⁻¹) x = x; rw [←map_mul,mul_inv_cancel,map_one]; rfl
  map_add' x y := Subtype.ext ((ρ g).map_add x y)
  map_smul' c x := Subtype.ext ((ρ g).map_smul c x)

def restrictRep (ρ : Γ →* (V ≃ₗ[ℂ] V)) (S : Submodule ℂ V)
    (stable : ∀ g, ∀ x ∈ S, ρ g x ∈ S) : Γ →* (S ≃ₗ[ℂ] S) where
  toFun := restrictEquiv ρ S stable
  map_one' := by apply LinearEquiv.ext; intro x; apply Subtype.ext; change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by
    apply LinearEquiv.ext; intro x
    apply Subtype.ext
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul]; rfl

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem scalar_trivial_on_gamma12
    (ρ : SL(2,ℤ) →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ)))
    (hodd : Odd (Fintype.card A))
    (evenSt : ∀ g, ∀ f ∈ evenSpace (A:=A), ρ g f ∈ evenSpace)
    (oddSt : ∀ g, ∀ f ∈ oddSpace (A:=A), ρ g f ∈ oddSpace)
    {g : SL(2,ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 12) (c : ℂ)
    (hc : ∀ x, ρ g x = c • x) : c = 1 := by
  classical
  have restrict_det (S : Submodule ℂ (A → ℂ))
      (hS : ∀ g, ∀ f ∈ S, ρ g f ∈ S) :
      LinearMap.det (c • (LinearMap.id : S →ₗ[ℂ] S)) = 1 := by
    let R := restrictRep ρ S hS
    let χ := LinearEquiv.det.comp R
    have hu := SLTwoCharacters.char_gamma12 χ hg
    have hel : (R g : S →ₗ[ℂ] S) = c • LinearMap.id := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      exact hc (x: A → ℂ)
    change LinearEquiv.det (R g) = 1 at hu
    rw [← hel]
    simpa only [LinearEquiv.coe_det, Units.val_one] using congrArg (fun v : ℂˣ => (v:ℂ)) hu
  exact scalar_eq_one_of_even_odd_determinants c (inversion_fixed_of_odd_card hodd)
    (restrict_det _ evenSt) (restrict_det _ oddSt)

end Langlands.ThetaScalarDescent
