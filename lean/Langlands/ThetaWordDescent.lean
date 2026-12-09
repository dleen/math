import Langlands.SLTwoCharacters
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Descent of theta transformations: words acting trivially on the upper
half-plane can only act by scalars on the finite Weil module, by Egorov.
A single nonzero theta vector fixed by those words removes the scalar.
This argument needs neither a presentation of SL₂(ℤ) nor a Gauss-sum sign. -/

noncomputable section
namespace Langlands.ThetaWordDescent
open Matrix ModularGroup
set_option autoImplicit false
open scoped MatrixGroups

def modularWord : FreeGroup Bool →* SL(2,ℤ) :=
  FreeGroup.lift (fun b => if b then T else S)

@[simp] theorem modularWord_false : modularWord (FreeGroup.of false) = S := by simp [modularWord]
@[simp] theorem modularWord_true : modularWord (FreeGroup.of true) = T := by simp [modularWord]

theorem modularWord_surjective : Function.Surjective modularWord := by
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← SpecialLinearGroup.SL2Z_generators]
  apply (Subgroup.closure_le modularWord.range).mpr
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact ⟨FreeGroup.of false, modularWord_false⟩
  · exact ⟨FreeGroup.of true, modularWord_true⟩

variable {G H : Type*} [Group G] [Group H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem word_kernel (π : G →* H) (R : G →* (Matrix ι ι ℂ)ˣ)
    (scalar : ∀ w, π w=1 → ∃ c:ℂ, (R w : Matrix ι ι ℂ) = c • 1)
    (z : ι → ℂ) (hz : ∃ i, z i ≠ 0)
    (analytic : ∀ w, π w=1 → (R w : Matrix ι ι ℂ).mulVec z = z) :
    π.ker ≤ R.ker := by
  intro w hw
  have hw' : π w = 1 := hw
  obtain ⟨c,hc⟩ := scalar w hw'
  obtain ⟨i,hi⟩ := hz
  have he := congrFun (analytic w hw') i
  rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  change c * z i = z i at he
  have hc1 : c=1 := mul_right_cancel₀ hi (he.trans (one_mul _).symm)
  change R w = 1
  apply Units.ext
  simpa only [hc1, one_smul, Units.val_one] using hc

/-- Factor a word action through its integral modular matrix. -/
def descend (π : G →* H) (hπ : Function.Surjective π) (R : G →* (Matrix ι ι ℂ)ˣ)
    (hker : π.ker ≤ R.ker) : H →* (Matrix ι ι ℂ)ˣ :=
  (QuotientGroup.lift π.ker R hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom

theorem descend_apply (π : G →* H) (hπ : Function.Surjective π) (R : G →* (Matrix ι ι ℂ)ˣ)
    (hker : π.ker ≤ R.ker) (w : G) : descend π hπ R hker (π w) = R w := by
  change QuotientGroup.lift π.ker R hker
    ((QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π w)) = R w
  have he : (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm (π w) =
      QuotientGroup.mk w :=
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm_apply_eq.mpr rfl
  rw [he]; rfl

end Langlands.ThetaWordDescent
