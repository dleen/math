import Langlands.JointTranslationShift
import Langlands.JointHasseShift
import Langlands.JointTaylorSplitting

open scoped LaurentSeries RatFunc

namespace Langlands.JointTranslation

open Langlands.History Langlands.JointHasse Langlands.JointShift

variable {σ K L : Type*} [Field K] [Field L]

/-- Taking a polynomial Hasse derivative preserves coefficient membership in
any subfield after embedding the coefficient field. -/
theorem eval_hasse_mem_subfield (α : K →+* L) (F : Subfield L)
    (w : σ → L) (hw : ∀ j, w j ∈ F) (P : MvPolynomial σ K)
    (hcoeff : ∀ e, α (P.coeff e) ∈ F) (j : σ) (k : ℕ) :
    MvPolynomial.eval₂ α w (hasse j k P) ∈ F := by
  apply MvPolynomial.eval₂_mem _ hw
  intro e _
  rw [coeff_hasse, map_mul, map_natCast]
  exact F.mul_mem (hcoeff _) (natCast_mem F _)

/-- Finite head identities force a normalized minimal relation to have constant
positive variable Hasse derivatives. All scalar decompositions and constant-field
claims here are proved for the literal rational-to-Laurent embedding. -/
theorem minimal_relation_hasse_constant
    (x : σ → Laurent) (S : Set (σ →₀ ℕ)) (m : MonomialOrder σ)
    (P : MvPolynomial σ Base)
    (hP : MinimalRelation (algebraMap Base Laurent) x S m P)
    (hSzero : 0 ∈ S) (hSdown : IsLowerSet S)
    (head : ℕ → σ → Base) (tail : ℕ → σ → Laurent)
    (hhead : ∀ s j, x j = algebraMap Base Laurent (head s j) +
      (tail s j) ^ (2 ^ s)) :
    ∀ j : σ, ∀ k : ℕ, 0 < k → ∃ c : F₂,
      hasse j k P = MvPolynomial.C (algebraMap F₂ Base c) := by
  intro j k hk
  by_cases hzero : hasse j k P = 0
  · exact ⟨0, by simpa only [map_zero] using hzero⟩
  have hdeg := degree_hasse_lt m j k P hk hzero
  have hsupp : SupportedIn S (hasse j k P) := by
    intro e he
    exact hSdown le_self_add (hP.supported _ (source_mem_support j k P e he))
  have hmem (s : ℕ) : MvPolynomial.eval₂ (algebraMap Base Laurent) x (hasse j k P) ∈
      laurentFrobeniusSubfield s := by
    let u : σ → Laurent := fun i => x i - algebraMap Base Laurent (head s i)
    have hu : ∀ i, u i ∈ laurentFrobeniusSubfield s := by
      intro i
      apply (mem_laurentFrobeniusSubfield s (u i)).mpr
      refine ⟨tail s i, ?_⟩
      dsimp only [u]
      rw [hhead s i]
      ring
    have hQ : MinimalRelation (algebraMap Base Laurent) u S m (JointShift.shift (head s) P) :=
      hP.shift hSdown (head s)
    have hcoeff : ∀ e, algebraMap Base Laurent
        ((JointShift.shift (head s) P).coeff e) ∈ laurentFrobeniusSubfield s :=
      fun e => hQ.coeff_mem (frobeniusCoefficientSplitting s) hu e
    have hder := eval_hasse_mem_subfield (algebraMap Base Laurent)
      (laurentFrobeniusSubfield s) u hu (JointShift.shift (head s) P) hcoeff j k
    have heval : MvPolynomial.eval₂ (algebraMap Base Laurent) u
        (hasse j k (JointShift.shift (head s) P)) =
        MvPolynomial.eval₂ (algebraMap Base Laurent) x (hasse j k P) := by
      rw [hasse_shift]
      change MvPolynomial.aeval u (JointShift.shift (head s) (hasse j k P)) =
        MvPolynomial.aeval x (hasse j k P)
      rw [eval_shift]
      have hpoint : (fun i => u i + algebraMap Base Laurent (head s i)) = x := by
        funext i
        exact sub_add_cancel _ _
      rw [hpoint]
    rwa [heval] at hder
  obtain ⟨c, hc⟩ := mem_all_laurentFrobeniusSubfields
    (MvPolynomial.eval₂ (algebraMap Base Laurent) x (hasse j k P)) hmem
  have hscalar : algebraMap Base Laurent (algebraMap F₂ Base c) =
      algebraMap F₂ Laurent c := by
    have hm : (algebraMap Base Laurent).comp (algebraMap F₂ Base) =
        algebraMap F₂ Laurent := Subsingleton.elim _ _
    exact congrArg (fun f : F₂ →+* Laurent => f c) hm
  exact ⟨c, hP.eq_C_of_eval_eq hSzero (hasse j k P) hsupp hdeg _ (hc.trans hscalar.symm)⟩

/-- Every nonzero relation in a downward-closed support region yields a
normalized relation in that same region with constant positive Hasse derivatives. -/
theorem exists_normalized_relation_hasse_constant
    (x : σ → Laurent) (S : Set (σ →₀ ℕ)) (m : MonomialOrder σ)
    (hSzero : 0 ∈ S) (hSdown : IsLowerSet S)
    (hex : ∃ P : MvPolynomial σ Base, SupportedIn S P ∧ P ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap Base Laurent) x P = 0)
    (head : ℕ → σ → Base) (tail : ℕ → σ → Laurent)
    (hhead : ∀ s j, x j = algebraMap Base Laurent (head s j) +
      (tail s j) ^ (2 ^ s)) :
    ∃ P : MvPolynomial σ Base, MinimalRelation (algebraMap Base Laurent) x S m P ∧
      ∀ j : σ, ∀ k : ℕ, 0 < k → ∃ c : F₂,
        hasse j k P = MvPolynomial.C (algebraMap F₂ Base c) := by
  obtain ⟨P, hP⟩ := exists_minimalRelation (algebraMap Base Laurent) x S m hex
  exact ⟨P, hP, minimal_relation_hasse_constant x S m P hP hSzero hSdown head tail hhead⟩

end Langlands.JointTranslation
