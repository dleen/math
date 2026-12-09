import Langlands.JointPresentation
import Langlands.JointModelSymmetry
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Automorphisms of the presented history algebra

Invariant prime-field bits act by independently flipping the orbit components.
Every base-algebra endomorphism is one of these flips and is its own inverse.
These are algebraic statements; no continuity assumption is imposed.

The universal edge relations construct the flips. Conversely, composing an
endomorphism with the actual Laurent evaluation gives a Laurent-valued edge
model. Model symmetry determines its invariant bits, and injectivity of that
evaluation identifies the original endomorphism with the constructed flip.
Composition then becomes addition of bits. Thus the only load-bearing
classification inputs are model symmetry and the faithful actual presentation;
no convergence or periodicity premise is used to classify the maps.
-/

open scoped Polynomial LaurentSeries RatFunc

namespace Langlands.JointAutomorphisms
open Langlands.History Langlands.JointOrbitAlgebra Langlands.JointModelSymmetry

abbrev HistoryEnd := GraphAlgebra →ₐ[Base] GraphAlgebra
abbrev HistoryAut := GraphAlgebra ≃ₐ[Base] GraphAlgebra

/-- Base-algebra maps out of the presented algebra are determined by the
named positive-state generators. -/
theorem hom_ext {R : Type*} [CommRing R] [Algebra Base R]
    (f g : GraphAlgebra →ₐ[Base] R)
    (h : ∀ n, f (quotientModel.lookup n) = g (quotientModel.lookup n)) : f = g := by
  have he : f.comp (Ideal.Quotient.mkₐ Base edgeIdeal) =
      g.comp (Ideal.Quotient.mkₐ Base edgeIdeal) := by
    ext n
    exact h n
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun k : GraphPolynomial →ₐ[Base] R => k P) he

noncomputable def bitScalar (c : F₂) : GraphAlgebra :=
  algebraMap Base GraphAlgebra (algebraMap F₂ Base c)

@[simp] theorem bitScalar_zero : bitScalar 0 = 0 := by simp [bitScalar]
@[simp] theorem bitScalar_one : bitScalar 1 = 1 := by simp [bitScalar]
@[simp] theorem bitScalar_add (a b : F₂) : bitScalar (a + b) = bitScalar a + bitScalar b := by
  simp [bitScalar]

theorem bitScalar_injective : Function.Injective bitScalar :=
  (algebraMap Base GraphAlgebra).injective.comp (algebraMap F₂ Base).injective

@[simp] theorem bitScalar_sq (c : F₂) : bitScalar c ^ 2 = bitScalar c := by
  rw [bitScalar, ← map_pow, ← map_pow]
  congr 2
  exact ZMod.pow_card c

@[simp] theorem hom_bitScalar (f : HistoryEnd) (c : F₂) : f (bitScalar c) = bitScalar c :=
  f.commutes _

/-- Shift the universal edge model by an invariant function of prime-field bits. -/
noncomputable def shiftedUniversal (b : EdgeBits) : EdgeModel GraphAlgebra where
  lookup n := quotientModel.lookup n + bitScalar (b n)
  step n := by
    rw [quotientModel.step, CharTwo.add_sq, bitScalar_sq, edgeBits_next]
    ac_rfl

/-- The algebra endomorphism flipping precisely the components marked by `b`. -/
noncomputable def flipEnd (b : EdgeBits) : HistoryEnd := (shiftedUniversal b).quotientMap

@[simp] theorem flipEnd_lookup (b : EdgeBits) (n : Positive) :
    flipEnd b (quotientModel.lookup n) = quotientModel.lookup n + bitScalar (b n) := by
  change (shiftedUniversal b).evaluation (MvPolynomial.X n) = _
  exact MvPolynomial.aeval_X _ _

@[simp] theorem flipEnd_zero : flipEnd 0 = AlgHom.id Base GraphAlgebra := by
  apply hom_ext
  intro n
  rw [flipEnd_lookup]
  simp only [edgeBits_zero_apply, bitScalar_zero, add_zero, AlgHom.id_apply]

/-- Composition is pointwise addition of the invariant bits. -/
theorem flipEnd_comp (a b : EdgeBits) :
    (flipEnd a).comp (flipEnd b) = flipEnd (a + b) := by
  apply hom_ext
  intro n
  simp only [AlgHom.comp_apply, flipEnd_lookup, map_add, hom_bitScalar]
  change quotientModel.lookup n + bitScalar (a n) + bitScalar (b n) =
    quotientModel.lookup n + bitScalar (a n + b n)
  rw [bitScalar_add, add_assoc]

theorem bits_add_self (b : EdgeBits) : b + b = 0 := by
  apply Subtype.ext
  funext n
  exact CharTwo.add_self_eq_zero (b n)

theorem flipEnd_self_comp (b : EdgeBits) :
    (flipEnd b).comp (flipEnd b) = AlgHom.id Base GraphAlgebra := by
  rw [flipEnd_comp, bits_add_self, flipEnd_zero]

theorem flipEnd_involutive (b : EdgeBits) : Function.Involutive (flipEnd b) := by
  intro x
  exact congrArg (fun f : HistoryEnd => f x) (flipEnd_self_comp b)

/-- Every component flip is an explicit algebra automorphism, with the same
flip as its inverse. -/
noncomputable def flipAut (b : EdgeBits) : HistoryAut :=
  AlgEquiv.ofAlgHom (flipEnd b) (flipEnd b) (flipEnd_self_comp b) (flipEnd_self_comp b)

@[simp] theorem flipAut_toAlgHom (b : EdgeBits) : (flipAut b).toAlgHom = flipEnd b := rfl
@[simp] theorem flipAut_lookup (b : EdgeBits) (n : Positive) :
    flipAut b (quotientModel.lookup n) = quotientModel.lookup n + bitScalar (b n) :=
  flipEnd_lookup b n

theorem flipEnd_injective : Function.Injective flipEnd := by
  intro a b h
  apply Subtype.ext
  funext n
  apply bitScalar_injective
  have he := congrArg (fun f : HistoryEnd => f (quotientModel.lookup n)) h
  simpa only [flipEnd_lookup, add_right_inj] using he

theorem flipAut_injective : Function.Injective flipAut := by
  intro a b h
  exact flipEnd_injective (congrArg AlgEquiv.toAlgHom h)

/-- Evaluate an arbitrary algebra endomorphism in the actual Laurent model. -/
noncomputable def evaluatedModel (f : HistoryEnd) : EdgeModel Laurent where
  lookup n := quotientEvaluation (f (quotientModel.lookup n))
  step n := by
    rw [quotientModel.step, map_add, map_pow, f.commutes,
      map_add, map_pow, quotientEvaluation.commutes]

theorem quotientEvaluation_lookup (n : Positive) :
    quotientEvaluation (quotientModel.lookup n) = actualModel.lookup n := by
  change actualEvaluation (MvPolynomial.X n) = actualModel.lookup n
  exact actualEvaluation_X n

theorem quotientEvaluation_bitScalar (c : F₂) :
    quotientEvaluation (bitScalar c) = algebraMap F₂ Laurent c := by
  rw [bitScalar, quotientEvaluation.commutes]
  exact congrArg (fun f : F₂ →+* Laurent => f c)
    (Subsingleton.elim ((algebraMap Base Laurent).comp (algebraMap F₂ Base))
      (algebraMap F₂ Laurent))

/-- The uniquely determined invariant bits of an arbitrary endomorphism. -/
noncomputable def endBits (f : HistoryEnd) : EdgeBits := modelEquivBits (evaluatedModel f)

/-- Every base-algebra endomorphism is a componentwise flip. -/
theorem end_eq_flip (f : HistoryEnd) : f = flipEnd (endBits f) := by
  apply hom_ext
  intro n
  apply JointPresentation.quotientEvaluation_injective
  rw [flipEnd_lookup, map_add, quotientEvaluation_lookup, quotientEvaluation_bitScalar]
  exact model_lookup_eq (evaluatedModel f) n

@[simp] theorem endBits_flip (b : EdgeBits) : endBits (flipEnd b) = b :=
  (flipEnd_injective (end_eq_flip (flipEnd b))).symm

/-- Canonical classification of all algebra endomorphisms by invariant bits. -/
noncomputable def bitsEquivEnd : EdgeBits ≃ HistoryEnd where
  toFun := flipEnd
  invFun := endBits
  left_inv := endBits_flip
  right_inv f := (end_eq_flip f).symm

/-- Every algebra endomorphism is involutive, without a continuity hypothesis. -/
theorem end_involutive (f : HistoryEnd) : Function.Involutive f := by
  rw [end_eq_flip f]
  exact flipEnd_involutive _

/-- The automorphism attached to an arbitrary endomorphism has that same map. -/
noncomputable def endToAut (f : HistoryEnd) : HistoryAut := flipAut (endBits f)

@[simp] theorem endToAut_toAlgHom (f : HistoryEnd) : (endToAut f).toAlgHom = f :=
  (end_eq_flip f).symm

/-- The same bits classify automorphisms; surjectivity is automatic. -/
noncomputable def bitsEquivAut : EdgeBits ≃ HistoryAut where
  toFun := flipAut
  invFun f := endBits f.toAlgHom
  left_inv := endBits_flip
  right_inv f := by
    apply AlgEquiv.coe_toAlgHom_injective
    exact (end_eq_flip f.toAlgHom).symm

/-- Composition of automorphisms is addition of component bits. -/
theorem flipAut_mul (a b : EdgeBits) : flipAut a * flipAut b = flipAut (a + b) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact flipEnd_comp a b

/-- The automorphism group is the group of invariant binary functions, with
pointwise addition viewed multiplicatively. -/
noncomputable def bitsMulEquivAut : Multiplicative EdgeBits ≃* HistoryAut where
  toFun b := flipAut b.toAdd
  invFun f := Multiplicative.ofAdd (endBits f.toAlgHom)
  left_inv b := endBits_flip b.toAdd
  right_inv f := bitsEquivAut.apply_symm_apply f
  map_mul' a b := (flipAut_mul a.toAdd b.toAdd).symm

@[simp] theorem flipAut_zero : flipAut 0 = (AlgEquiv.refl : HistoryAut) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact flipEnd_zero

/-- The nonidentity flip affecting every positive shortcut component. -/
noncomputable def globalFlip : HistoryAut := flipAut (constantBits 1)

theorem globalFlip_ne_identity : globalFlip ≠ (AlgEquiv.refl : HistoryAut) := by
  intro h
  have hb : constantBits 1 = (0 : EdgeBits) := flipAut_injective (h.trans flipAut_zero.symm)
  have he := congrArg (fun b : EdgeBits => b ⟨1, by decide⟩) hb
  exact one_ne_zero he

private def unitSource : Positive := ⟨1, by decide⟩

theorem componentIndicator_ne_zero (n : Positive) : componentIndicator n ≠ (0 : EdgeBits) := by
  intro h
  have he := congrArg (fun b : EdgeBits => b n) h
  exact one_ne_zero (by simpa only [componentIndicator_self, edgeBits_zero_apply] using he)

private theorem indicator_unit_zero (n : Positive) (hn : ¬ ReachesOne n.val) :
    componentIndicator n unitSource = 0 := by
  apply componentIndicator_of_not_meet
  exact fun h => hn (HistoryDetector.reachesOne_of_meetsUnit h)

theorem componentIndicator_ne_global (n : Positive) (hn : ¬ ReachesOne n.val) :
    componentIndicator n ≠ constantBits 1 := by
  intro h
  have he := congrArg (fun b : EdgeBits => b unitSource) h
  rw [indicator_unit_zero n hn, constantBits_apply] at he
  exact zero_ne_one he

/-- The all-positive convergence claim is equivalent to having only the
identity and global flip as algebra automorphisms. They are distinct by
`globalFlip_ne_identity`, so this means exactly two automorphisms. -/
theorem all_reach_one_iff_only_identity_global :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      ∀ f : HistoryAut, f = (AlgEquiv.refl : HistoryAut) ∨ f = globalFlip := by
  classical
  constructor
  · intro hall f
    let b := endBits f.toAlgHom
    have hf : f = flipAut b := by
      apply AlgEquiv.coe_toAlgHom_injective
      exact end_eq_flip f.toAlgHom
    have hb : b = constantBits (b unitSource) := by
      apply edgeBits_ext
      intro n
      obtain ⟨t, ht⟩ := hall n.val n.property
      exact edgeBits_of_meet b n unitSource ⟨t, 0, ht⟩
    have hbit (c : F₂) : c = 0 ∨ c = 1 := by
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hbit (b unitSource) with hzero | hone
    · left
      have hb0 : b = 0 := by rw [hb, hzero]; rfl
      rw [hf, hb0, flipAut_zero]
    · right
      have hb1 : b = constantBits 1 := by rw [hb, hone]
      exact hf.trans (congrArg flipAut hb1)
  · intro hall n hn
    by_contra hnot
    let a : Positive := ⟨n, hn⟩
    rcases hall (flipAut (componentIndicator a)) with hzero | hone
    · apply componentIndicator_ne_zero a
      exact flipAut_injective (hzero.trans flipAut_zero.symm)
    · apply componentIndicator_ne_global a hnot
      exact flipAut_injective hone

/-- Exact cardinal form of the two-automorphism criterion. No finiteness of the
automorphism group is assumed in either direction. -/
theorem all_reach_one_iff_card_aut_eq_two :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Nat.card HistoryAut = 2 := by
  rw [all_reach_one_iff_only_identity_global,
    Nat.card_eq_two_iff' (AlgEquiv.refl : HistoryAut)]
  constructor
  · intro hall
    refine ⟨globalFlip, globalFlip_ne_identity, ?_⟩
    intro f hf
    rcases hall f with hz | hg
    · exact False.elim (hf hz)
    · exact hg
  · rintro ⟨g, _, huniq⟩ f
    by_cases hf : f = (AlgEquiv.refl : HistoryAut)
    · exact Or.inl hf
    · have hg : globalFlip = g := huniq globalFlip globalFlip_ne_identity
      exact Or.inr ((huniq f hf).trans hg.symm)

/-- Two independently chosen bits: one global and one on the selected component. -/
noncomputable def twoComponentBits (n : Positive) (a b : F₂) : EdgeBits :=
  ⟨fun m => a + b * componentIndicator n m, by
    intro m
    change a + b * componentIndicator n (next m) = a + b * componentIndicator n m
    rw [edgeBits_next]⟩

@[simp] theorem twoComponentBits_apply (n m : Positive) (a b : F₂) :
    twoComponentBits n a b m = a + b * componentIndicator n m := rfl

/-- An exceptional component and the unit component support four distinct flips. -/
theorem twoComponentBits_injective (n : Positive) (hn : ¬ ReachesOne n.val) :
    Function.Injective (fun v : F₂ × F₂ => twoComponentBits n v.1 v.2) := by
  intro a b he
  have ha := congrArg (fun c : EdgeBits => c unitSource) he
  simp only [twoComponentBits_apply, indicator_unit_zero n hn, mul_zero, add_zero] at ha
  have hab := congrArg (fun c : EdgeBits => c n) he
  simp only [twoComponentBits_apply, componentIndicator_self, mul_one] at hab
  apply Prod.ext ha
  apply add_left_cancel
  rwa [ha] at hab

/-- A concrete family containing identity, global flip, the selected component
indicator flip, and its complement. -/
noncomputable def twoComponentAut (n : Positive) (v : F₂ × F₂) : HistoryAut :=
  flipAut (twoComponentBits n v.1 v.2)

theorem twoComponentAut_injective (n : Positive) (hn : ¬ ReachesOne n.val) :
    Function.Injective (twoComponentAut n) :=
  flipAut_injective.comp (twoComponentBits_injective n hn)

@[simp] theorem twoComponentAut_zero (n : Positive) :
    twoComponentAut n (0, 0) = (AlgEquiv.refl : HistoryAut) := by
  have h : twoComponentBits n 0 0 = 0 := by apply edgeBits_ext; intro m; simp
  exact (congrArg flipAut h).trans flipAut_zero

@[simp] theorem twoComponentAut_global (n : Positive) :
    twoComponentAut n (1, 0) = globalFlip := by
  apply congrArg flipAut
  apply edgeBits_ext
  intro m
  simp

@[simp] theorem twoComponentAut_indicator (n : Positive) :
    twoComponentAut n (0, 1) = flipAut (componentIndicator n) := by
  apply congrArg flipAut
  apply edgeBits_ext
  intro m
  simp

@[simp] theorem twoComponentAut_complement (n : Positive) :
    twoComponentAut n (1, 1) = globalFlip * flipAut (componentIndicator n) := by
  rw [globalFlip, flipAut_mul]
  apply congrArg flipAut
  apply edgeBits_ext
  intro m
  simp

end Langlands.JointAutomorphisms
