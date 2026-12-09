import Langlands.ThetaCongruenceKernel
import Langlands.ThetaScalarDescent
import Langlands.ThetaWordDescent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The normalized finite Fourier and diagonal phase matrices are actual
units. Their Weyl covariance under generators propagates to all words,
without assuming that projective and genuine matrices have the same scalars. -/
noncomputable section
namespace Langlands.ThetaWeilMatrices
open ThetaCongruenceKernel ThetaWordDescent Matrix ModularGroup
open scoped MatrixGroups

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

def inverseKernel (β : A →+ AddChar A ℂ) (c : ℂ) : Matrix A A ℂ :=
  Matrix.of fun i j => (c*(Fintype.card A : ℂ))⁻¹ * β i j

private theorem fourier_times_inverse (β : A →+ AddChar A ℂ)
    (hinj : Function.Injective β) (hsym : ∀ a b, β a b = β b a)
    (c : ℂ) (hc : c≠0) :
    fourierMatrix β c * inverseKernel β c = 1 := by
  ext i j
  have hs (k : A) : β (-i) k * β k j = β (j-i) k := by
    rw [hsym k j, sub_eq_add_neg, map_add]
    simp [AddChar.add_apply,mul_comm]
  calc
    _ = (c*(c*(Fintype.card A:ℂ))⁻¹) * ∑ k : A, β (j-i) k := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [fourierMatrix,inverseKernel,Matrix.of_apply,←hs]; ring
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      by_cases e : i=j
      · subst j
        rw [sub_self, map_zero, if_pos rfl, Matrix.one_apply_eq]
        field_simp [hc]
      · have hn : β (j-i) ≠ 0 := by
          intro h
          have he := hinj (h.trans β.map_zero.symm)
          exact e (sub_eq_zero.mp he).symm
        rw [if_neg hn, mul_zero, Matrix.one_apply_ne e]

def fourierUnit (β : A →+ AddChar A ℂ) (hinj : Function.Injective β)
    (hsym : ∀ a b, β a b = β b a) (c : ℂ) (hc : c≠0) :
    (Matrix A A ℂ)ˣ :=
  ⟨fourierMatrix β c,inverseKernel β c, fourier_times_inverse β hinj hsym c hc,
    mul_eq_one_comm.mp (fourier_times_inverse β hinj hsym c hc)⟩

def phaseUnit (q : A → ℂ) (hne : ∀ x, q x ≠ 0) : (Matrix A A ℂ)ˣ :=
  ⟨phaseMatrix q,phaseMatrix (fun x => (q x)⁻¹),
    by simp [phaseMatrix,Matrix.diagonal_mul_diagonal,hne],
    by simp [phaseMatrix,Matrix.diagonal_mul_diagonal,hne]⟩

section Words
variable (N : ℕ) [Module (ZMod N) A]

omit [Fintype A] [DecidableEq A] in
theorem phaseSpaceAction_mul (g h : SL(2,ZMod N)) (w : A×A) :
    phaseSpaceAction N (g*h) w = phaseSpaceAction N g (phaseSpaceAction N h w) := by
  rcases w with ⟨x,y⟩
  simp only [phaseSpaceAction, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    add_smul, smul_add, smul_smul]
  congr 1 <;> abel

def reduceWord : FreeGroup Bool →* SL(2,ZMod N) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))).comp modularWord

/-- Egorov covariance for arbitrary words follows just from the generators. -/
theorem word_covariance (R : FreeGroup Bool →* (Matrix A A ℂ)ˣ) (W : A×A → Matrix A A ℂ)
    (gens : ∀ (b : Bool) (v : A×A),
      (R (FreeGroup.of b) : Matrix A A ℂ) * W v =
      W (phaseSpaceAction N (reduceWord N (FreeGroup.of b)) v) * R (FreeGroup.of b))
    (w : FreeGroup Bool) (v : A×A) :
    (R w : Matrix A A ℂ) * W v = W (phaseSpaceAction N (reduceWord N w) v) * R w := by
  have general (a : FreeGroup Bool) : ∀ u : A×A,
      (R a : Matrix A A ℂ) * W u = W (phaseSpaceAction N (reduceWord N a) u) * R a := by
    induction a using FreeGroup.induction_on with
    | one => intro u; simp
    | of b => exact gens b
    | mul x y hx hy =>
      intro u
      rw [map_mul,map_mul,Units.val_mul,phaseSpaceAction_mul,mul_assoc,hy,←mul_assoc,hx,mul_assoc]
    | inv_of b _ =>
      intro u
      let a := FreeGroup.of b
      let v := phaseSpaceAction N (reduceWord N a⁻¹) u
      have hv : phaseSpaceAction N (reduceWord N a) v = u := by
        dsimp [v]
        rw [←phaseSpaceAction_mul,←map_mul,mul_inv_cancel,map_one,phaseSpaceAction_one]
      have h := gens b v
      change (R a:Matrix A A ℂ) * W v = W (phaseSpaceAction N (reduceWord N a) v) * R a at h
      rw [hv] at h
      change (R a⁻¹:Matrix A A ℂ) * W u = W v * R a⁻¹
      have t := congrArg (fun z : Matrix A A ℂ =>
        (R a⁻¹:Matrix A A ℂ)*z*(R a⁻¹:Matrix A A ℂ)) h
      simpa [←Units.val_mul,←map_mul,mul_assoc] using t.symm
  exact general w v

end Words
end Langlands.ThetaWeilMatrices
