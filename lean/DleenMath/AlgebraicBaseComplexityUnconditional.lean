import DleenMath.AlgebraicBaseComplexityExtra
import DiophantineApproximation.SubspaceTheorem
import DiophantineApproximation.ComplexityTranscendence

/-!
# Unconditional subspace and complexity theorems

The two subspace products use the same number-field height and the same local weights:
ordinary archimedean modulus to the power `v.mult`, and residue-norm absolute value
with exponent one at finite places. Thus no field-degree rescaling is required.
-/

namespace DleenMath.AlgebraicBaseComplexity

open Filter Height
open scoped Topology

private def placeAbsoluteValue {K : Type*} [Field K] [NumberField K] :
    ArithmeticPlace K → AbsoluteValue K ℝ
  | Sum.inl v => v.1
  | Sum.inr v => v.1

private theorem infinitePlace_ne_finitePlace {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (v : NumberField.FinitePlace K) : w.1 ≠ v.1 := by
  intro h
  have h2 := NumberField.FinitePlace.add_le v 1 1
  change v.1 (1 + 1) ≤ max (v.1 1) (v.1 1) at h2
  have h3 : w.1 (1 + 1) = 2 := by
    simpa only [NumberField.InfinitePlace.coe_apply, one_add_one_eq_two, Nat.cast_ofNat]
      using w.map_natCast 2
  rw [← h, h3, map_one, max_self] at h2
  norm_num at h2

private theorem placeAbsoluteValue_injective {K : Type*} [Field K] [NumberField K] :
    Function.Injective (placeAbsoluteValue (K := K)) := by
  rintro (w | v) (w' | v') h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (infinitePlace_ne_finitePlace w v' h).elim
  · exact (infinitePlace_ne_finitePlace w' v h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- Exact equality of Paper 01's weighted product and the vendored approximation product.
The hypothesis only identifies the forms at the finitely many selected places. -/
theorem schmidtProduct_eq_approxProd {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (S : Finset (ArithmeticPlace K))
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (L : AbsoluteValue K ℝ → Fin n → ((Fin n → K) →ₗ[K] K))
    (hInf : ∀ v ∈ S.toLeft, L v.1 = forms (Sum.inl v))
    (hFin : ∀ v ∈ S.toRight, L v.1 = forms (Sum.inr v)) (x : Fin n → K) :
    schmidtProduct S forms x =
      NumberField.approxProd S.toLeft S.toRight (fun v => v) L x := by
  classical
  unfold schmidtProduct NumberField.approxProd
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp only [hInf v hv, arithmeticPlaceValue, arithmeticLocalSup, arithmeticPlaceWeight,
      Algebra.algebraMap_self, RingHom.id_apply, NumberField.InfinitePlace.coe_apply]
  · apply Finset.prod_congr rfl
    intro v hv
    simp only [hFin v hv, arithmeticPlaceValue, arithmeticLocalSup, arithmeticPlaceWeight,
      Algebra.algebraMap_self, RingHom.id_apply, NumberField.FinitePlace.coe_apply, pow_one]

/-- Schmidt's subspace theorem over a number field, without an additional theorem hypothesis. -/
theorem rawSchmidtSubspaceTheorem (K : Type*) [Field K] [NumberField K] :
    RawSchmidtSubspaceTheorem K := by
  classical
  constructor
  intro n hn S _ forms hforms ε hε
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let L : AbsoluteValue K ℝ → Fin n → ((Fin n → K) →ₗ[K] K) :=
    fun v => forms (Function.invFun placeAbsoluteValue v)
  have hL (v : ArithmeticPlace K) : L (placeAbsoluteValue v) = forms v := by
    exact congrArg forms (Function.leftInverse_invFun placeAbsoluteValue_injective v)
  have hInf (v : NumberField.InfinitePlace K) (_hv : v ∈ S.toLeft) :
      L v.1 = forms (Sum.inl v) := hL (Sum.inl v)
  have hFin (v : NumberField.FinitePlace K) (_hv : v ∈ S.toRight) :
      L v.1 = forms (Sum.inr v) := hL (Sum.inr v)
  obtain ⟨T, hT, hcover⟩ := NumberField.exists_finset_submodule_of_approxProd_le
    S.toLeft S.toRight L
    (fun v hv => by rw [hInf v hv]; exact hforms _ (Finset.mem_toLeft.mp hv))
    (fun v hv => by rw [hFin v hv]; exact hforms _ (Finset.mem_toRight.mp hv)) hε
  refine ⟨T, hT, fun x hx hs => hcover x hx ?_⟩
  simpa only [← schmidtProduct_eq_approxProd S forms L hInf hFin x, Fintype.card_fin]
    using hs.le

/-- The unconditional form of `rawSchmidt_frequently_linear_relation`. -/
theorem rawSchmidt_frequently_linear_relation_unconditional {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (ArithmeticPlace K)) (hS : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (hforms : ∀ v ∈ S, LinearIndependent K (forms v)) {ε : ℝ} (hε : 0 < ε)
    (z : ℕ → Fin n → K) (hz : ∀ᶠ i in atTop, z i ≠ 0)
    (hsmall : ∀ᶠ i in atTop, schmidtProduct S forms (z i) < mulHeight (z i) ^ (-(n : ℝ) - ε)) :
    ∃ ℓ : (Fin n → K) →ₗ[K] K, ℓ ≠ 0 ∧ ∃ᶠ i in atTop, ℓ (z i) = 0 :=
  rawSchmidt_frequently_linear_relation (rawSchmidtSubspaceTheorem K)
    hn S hS forms hforms hε z hz hsmall

/-- The unconditional form of `rawSchmidt_eventually_linear_relation`. -/
theorem rawSchmidt_eventually_linear_relation_unconditional {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (ArithmeticPlace K)) (hS : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (hforms : ∀ v ∈ S, LinearIndependent K (forms v)) {ε : ℝ} (hε : 0 < ε)
    (z : ℕ → Fin n → K) (hz : ∀ᶠ i in atTop, z i ≠ 0)
    (hsmall : ∀ᶠ i in atTop, schmidtProduct S forms (z i) < mulHeight (z i) ^ (-(n : ℝ) - ε))
    (hstable : ∀ ℓ : (Fin n → K) →ₗ[K] K,
      (∀ᶠ i in atTop, ℓ (z i) = 0) ∨ (∀ᶠ i in atTop, ℓ (z i) ≠ 0)) :
    ∃ ℓ : (Fin n → K) →ₗ[K] K, ℓ ≠ 0 ∧ ∀ᶠ i in atTop, ℓ (z i) = 0 :=
  rawSchmidt_eventually_linear_relation (rawSchmidtSubspaceTheorem K)
    hn S hS forms hforms hε z hz hsmall hstable

/-- The unconditional form of `rawSchmidt_not_eventually_small_of_independent`. -/
theorem rawSchmidt_not_eventually_small_of_independent_unconditional {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (ArithmeticPlace K)) (hS : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (hforms : ∀ v ∈ S, LinearIndependent K (forms v)) {ε : ℝ} (hε : 0 < ε)
    (z : ℕ → Fin n → K) (hz : ∀ᶠ i in atTop, z i ≠ 0)
    (hindependent : ∀ ℓ : (Fin n → K) →ₗ[K] K, ℓ ≠ 0 → ∀ᶠ i in atTop, ℓ (z i) ≠ 0) :
    ¬ ∀ᶠ i in atTop, schmidtProduct S forms (z i) < mulHeight (z i) ^ (-(n : ℝ) - ε) :=
  rawSchmidt_not_eventually_small_of_independent (rawSchmidtSubspaceTheorem K)
    hn S hS forms hforms hε z hz hindependent

/-- Function-valued words and list-valued words count exactly the same factors. -/
theorem factorComplexity_eq_complexity {α : Type*} (a : ℕ → α) (n : ℕ) :
    factorComplexity a n = Function.complexity a n := by
  have hfactors : Function.factors a n = List.ofFn '' factorSet a n := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨factor a i n, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [Function.complexity, hfactors, Set.ncard_image_of_injective _ List.ofFn_injective]
  rfl

/-- Adamczewski–Bugeaud: the factor complexity of an algebraic irrational grows
faster than every linear function, in the factor convention of Paper 01. -/
theorem tendsto_factorComplexity_div_atTop {b : ℕ} (hb : 2 ≤ b) {a : ℕ → Fin b}
    (hirr : Irrational (Real.ofDigits a)) (halg : IsAlgebraic ℚ (Real.ofDigits a)) :
    Tendsto (fun n => (factorComplexity a n : ℝ) / n) atTop atTop := by
  simpa only [factorComplexity_eq_complexity] using
    Real.tendsto_complexity_div_atTop hb hirr halg

end DleenMath.AlgebraicBaseComplexity
