import Langlands.JointTranslationProjection
import Langlands.JointShift
import Mathlib.Order.UpperLower.Basic

namespace Langlands.JointTranslation

open Langlands.JointShift

variable {σ K L : Type*} [Field K] [Field L]

/-- Translation preserves any componentwise downward-closed monomial region. -/
theorem SupportedIn.shift {S : Set (σ →₀ ℕ)} (hS : IsLowerSet S)
    {P : MvPolynomial σ K} (hP : SupportedIn S P) (h : σ → K) :
    SupportedIn S (JointShift.shift h P) := by
  intro e he
  obtain ⟨d, hd, hed⟩ := shift_support_le h P e he
  exact hS hed (hP d hd)

/-- Invertible translation transports minimal relations and their support bounds. -/
theorem MinimalRelation.shift {α : K →+* L} {w : σ → L}
    {S : Set (σ →₀ ℕ)} {m : MonomialOrder σ} {P : MvPolynomial σ K}
    (hP : MinimalRelation α w S m P) (hS : IsLowerSet S) (h : σ → K) :
    MinimalRelation α (fun i => w i - α (h i)) S m (JointShift.shift h P) := by
  let : Algebra K L := α.toAlgebra
  constructor
  · exact hP.supported.shift hS h
  · intro hz
    have hz' := congrArg (JointShift.shift (-h)) hz
    exact hP.nonzero (by simpa only [shift_neg_shift, map_zero] using hz')
  · change MvPolynomial.aeval (fun i => w i - α (h i)) (JointShift.shift h P) = 0
    rw [eval_shift]
    simpa only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra, sub_add_cancel] using hP.relation
  · change m.leadingCoeff (JointShift.shift h P) = 1
    rw [leadingCoeff_shift]
    exact hP.monic
  · intro Q hQs hQzero hQdeg
    have hrel : MvPolynomial.eval₂ α w (JointShift.shift (-h) Q) = 0 := by
      change MvPolynomial.aeval w (JointShift.shift (-h) Q) = 0
      rw [eval_shift]
      simpa only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra, Pi.neg_apply, map_neg, sub_eq_add_neg]
        using hQzero
    have hdeg : m.toSyn (m.degree (JointShift.shift (-h) Q)) < m.toSyn (m.degree P) := by
      simpa only [degree_shift] using hQdeg
    have hz := hP.minimal (JointShift.shift (-h) Q) (hQs.shift hS (-h)) hrel hdeg
    have hz' := congrArg (JointShift.shift h) hz
    have hinv : JointShift.shift h (JointShift.shift (-h) Q) = Q := by
      simpa only [neg_neg] using shift_neg_shift (-h) Q
    simpa only [hinv, map_zero] using hz'

end Langlands.JointTranslation
