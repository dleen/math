import Langlands.ThetaWeilMatrices
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
namespace Langlands.WeilCongruence
open Matrix Matrix.SpecialLinearGroup ModularGroup ThetaWeilMatrices ThetaWordDescent
open scoped MatrixGroups
variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

def wordRep (s t : (Matrix A A ℂ)ˣ) : FreeGroup Bool →* (Matrix A A ℂ)ˣ :=
  FreeGroup.lift fun b => if b then t else s

theorem gamma_lower {N M : ℕ} (d : N ∣ M) {g : SL(2,ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma M) : g ∈ CongruenceSubgroup.Gamma N := by
  have h := CongruenceSubgroup.Gamma_mem.mp hg
  let f := ZMod.castHom d (ZMod N)
  exact CongruenceSubgroup.Gamma_mem.mpr
    ⟨by simpa using congrArg f h.1, by simpa using congrArg f h.2.1,
      by simpa using congrArg f h.2.2.1, by simpa using congrArg f h.2.2.2⟩

def reflections (A : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A] :
    Matrix A A ℂ ≃ₐ[ℂ] Matrix A A ℂ := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.neg A)

/-- It suffices for S and T themselves to commute with simultaneous index negation. -/
theorem word_even (R : FreeGroup Bool →* (Matrix A A ℂ)ˣ)
    (gen : ∀ b, reflections A (R (FreeGroup.of b)) = (R (FreeGroup.of b) : Matrix A A ℂ))
    (w : FreeGroup Bool) (i j : A) :
    (R w : Matrix A A ℂ) (-i) (-j) = (R w : Matrix A A ℂ) i j := by
  let F := Units.map (reflections A).toAlgHom.toRingHom.toMonoidHom
  have eq : F.comp R = R := FreeGroup.ext_hom _ _ fun b => Units.ext (gen b)
  exact congrArg (fun U : (Matrix A A ℂ)ˣ => (U:Matrix A A ℂ) i j)
    (DFunLike.congr_fun eq w)

def linearRep {G : Type*} [Group G] (ρ : G →* (Matrix A A ℂ)ˣ) :
    G →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (A → ℂ)).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)

omit [AddCommGroup A] in
theorem linearRep_apply {G : Type*} [Group G] (ρ : G →* (Matrix A A ℂ)ˣ)
    (g : G) (v : A → ℂ) : linearRep ρ g v = (ρ g : Matrix A A ℂ).mulVec v := rfl

omit [DecidableEq A] in
private theorem mulVec_neg (B : Matrix A A ℂ) (hB : ∀ i j, B (-i) (-j)=B i j)
    (v : A → ℂ) (a : A) : B.mulVec v (-a) = B.mulVec (fun j => v (-j)) a := by
  change (∑ j : A, B (-a) j * v j) = ∑ j : A, B a j * v (-j)
  calc _ = ∑ j : A, B (-a) (-j) * v (-j) := Fintype.sum_equiv (Equiv.neg A) _ _ (by intro k; simp)
       _ = _ := by simp_rw [hB]

open ThetaCongruenceKernel in
theorem congruence_of_covariance
    (N : ℕ) [Module (ZMod N) A] (hodd : Odd (Fintype.card A))
    (R : FreeGroup Bool →* (Matrix A A ℂ)ˣ)
    (W : A × A → Matrix A A ℂ) (β : A → AddChar A ℂ) (hβ : Function.Surjective β)
    (trans : ∀ a, W (a,0)=translation a) (modu : ∀ a, W (0,a)=modulation (β a))
    (gens : ∀ (b : Bool) (v : A×A), (R (FreeGroup.of b) : Matrix A A ℂ) * W v =
      W (phaseSpaceAction N (reduceWord N (FreeGroup.of b)) v) * R (FreeGroup.of b))
    (negGen : ∀ b, reflections A (R (FreeGroup.of b)) = (R (FreeGroup.of b) : Matrix A A ℂ))
    (v : A → ℂ) (hv : ∃ i, v i ≠ 0)
    (analytic : ∀ w, modularWord w=1 → (R w : Matrix A A ℂ).mulVec v=v) :
    ∀ w, modularWord w ∈ CongruenceSubgroup.Gamma (12*N) → R w = 1 := by
  have hscalar (w) (hm : modularWord w ∈ CongruenceSubgroup.Gamma N) :
      (R w : Matrix A A ℂ) = (R w : Matrix A A ℂ) 0 0 • (1 : Matrix A A ℂ) := by
    have hred : reduceWord N w=1 := CongruenceSubgroup.Gamma_mem'.mp hm
    have he (u) := word_covariance N R W gens w u
    simp only [hred,phaseSpaceAction_one] at he
    apply scalar_of_commutes_with_heisenberg
    · intro a; simpa only [trans] using he (a,0)
    · intro χ; obtain ⟨a,rfl⟩ := hβ χ; simpa only [modu] using he (0,a)
  have hk := word_kernel modularWord R
    (fun w e => ⟨_, hscalar w (by rw [e]; exact Subgroup.one_mem _)⟩) v hv analytic
  let ρ := descend modularWord modularWord_surjective R hk
  have pred (g) (x y : A) : (ρ g : Matrix A A ℂ) (-x) (-y) = (ρ g : Matrix A A ℂ) x y := by
    obtain ⟨w,rfl⟩ := modularWord_surjective g
    simpa only [ρ,descend_apply] using word_even R negGen w x y
  have es (g) (f) (hf : f ∈ evenSpace (A:=A)) : linearRep ρ g f ∈ evenSpace := by
    rw [mem_evenSpace_iff] at hf ⊢
    intro a; rw [linearRep_apply,mulVec_neg _ (pred g)]
    simp only [hf]
  have os (g) (f) (hf : f ∈ oddSpace (A:=A)) : linearRep ρ g f ∈ oddSpace := by
    rw [mem_oddSpace_iff] at hf ⊢
    intro a; rw [linearRep_apply,mulVec_neg _ (pred g)]
    simp only [hf]; exact congrFun (Matrix.mulVec_neg f (ρ g : Matrix A A ℂ)) a
  intro w hw
  let c := (R w : Matrix A A ℂ) 0 0
  have hs := hscalar w (gamma_lower (dvd_mul_left N 12) hw)
  have hc : ∀ x, linearRep ρ (modularWord w) x = c • x := by
    intro x; rw [linearRep_apply]
    change ((descend modularWord modularWord_surjective R hk (modularWord w)) : Matrix A A ℂ).mulVec x = _
    rw [descend_apply, hs, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 := ThetaScalarDescent.scalar_trivial_on_gamma12 (linearRep ρ) hodd es os
    (gamma_lower (dvd_mul_right 12 N) hw) c hc
  apply Units.ext
  change (R w : Matrix A A ℂ) = 1
  calc _ = c • (1 : Matrix A A ℂ) := hs
       _ = _ := by rw [h1,one_smul]

end Langlands.WeilCongruence
