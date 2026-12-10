import DleenMath.AlgebraicBaseComplexityExtra
import DiophantineApproximation.SubspaceTheorem
import DiophantineApproximation.ComplexityTranscendence

/-!
# Unconditional subspace and complexity theorems

The two subspace products use the same number-field height and the same local weights:
ordinary archimedean modulus to the power `v.mult`, and residue-norm absolute value
with exponent one at finite places. Thus no field-degree rescaling is required.

The final section proves the periodic case of `SubspaceCoherenceInput`, its reduction to the
aperiodic core, and its unconditional integer-base case. The integer-vector `S`-adic form of
the Subspace Theorem over `ℚ` is in `DleenMath.SubspaceBiluAdapter`; the Paper 01 entry module
is `DleenMath.AlgebraicBaseCoherenceUnconditional`.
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


/-! ## Coherence: the periodic case, the aperiodic reduction, and integer bases

`SubspaceCoherenceInput` is the coherence conclusion of `thm:coherence`. Eventually periodic
words are coherent with an explicit common value (`coherence_of_eventuallyPeriodic`), so
`SubspaceCoherenceInput` is equivalent to its aperiodic core
(`subspaceCoherenceInput_iff_aperiodic`). In an integer base `t = 1/b` with digits
`{0, …, b-1}` coherence is unconditional (`coherentAt_integerBase`), by the Adamczewski–Bugeaud
theorem above, and Theorem 4.1(3) holds unconditionally there
(`no_overlap_iff_low_complexity_transcendence_unconditional_integerBase`). The general aperiodic
core (Rauzy collapse, formal vanishing, cut estimate) is not proved. -/

section Coherence

open Filter
open scoped Topology BigOperators

variable {K : Type*} [Field K]

/-- The value of an eventually periodic word with preperiod `N` and period `p`. -/
noncomputable def periodicValue (t : K) (a : ℕ → K) (N p : ℕ) : K :=
  ∑ j ∈ Finset.range N, a j * t ^ j +
    t ^ N * (wordValAt t (fun i : Fin p => a (N + i.val)) / (1 - t ^ p))

omit [Field K] in
theorem eventuallyPeriodic_shift_mul {a : ℕ → K} {N p : ℕ}
    (hper : ∀ n ≥ N, a (n + p) = a n) : ∀ q r : ℕ, a (N + r + p * q) = a (N + r) := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (by omega), ih]

/-- An eventually periodic word has its periodic value at every contracting completion. -/
theorem hasSum_of_eventuallyPeriodic {F : Type*} [NormedField F] [CompleteSpace F]
    (φ : K →+* F) {t : K} (ht : ‖φ t‖ < 1) {a : ℕ → K} {N p : ℕ} (hp : 0 < p)
    (hper : ∀ n ≥ N, a (n + p) = a n) :
    HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ (periodicValue t a N p)) := by
  classical
  have hm : 1 ≤ p := hp
  let U : Fin p → K := fun i => a (N + i.val)
  have hcode : ∀ k, algebraicBlockCode hm U U (fun _ => true) k = a (N + k) := by
    intro k
    simp only [algebraicBlockCode, ite_true, U]
    have := eventuallyPeriodic_shift_mul hper (k / p) (k % p)
    rw [Nat.add_assoc, Nat.mod_add_div k p] at this
    exact this.symm
  have htail := hasSum_algebraicBlockCode φ ht hm (A := Finset.univ.image U)
    (V := U) (U := U) rfl (w := fun _ => true) (fun j => by
      simp only [algebraicBlockCode, ite_true]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp only [hcode] at htail
  have htail' := htail.mul_left ((φ t) ^ N)
  refine (hasSum_nat_add_iff' N).mp ?_
  convert htail' using 1
  · funext n
    rw [show n + N = N + n by omega, pow_add]
    ring
  · simp only [periodicValue, map_add, map_sum, map_mul, map_pow, U]
    ring

/-- An eventually periodic word is coherent, with an explicit common value. -/
theorem coherence_of_eventuallyPeriodic [NumberField K] {F : Type*} [NormedField F]
    [CompleteSpace F] [Algebra K F] {t : K} {a : ℕ → K} (hap : EventuallyPeriodic a)
    (hcontract : ‖algebraMap K F t‖ < 1) {z : F}
    (hsum : HasSum (fun j : ℕ => algebraMap K F (a j) * (algebraMap K F t) ^ j) z) :
    ∃ α : K, HasCommonLocalValue t a α ∧ algebraMap K F α = z := by
  obtain ⟨N, p, hp, hper⟩ := hap
  refine ⟨periodicValue t a N p, ⟨fun φ hφ => hasSum_of_eventuallyPeriodic φ hφ hp hper,
    fun v hv => hasSum_of_eventuallyPeriodic _ hv hp hper⟩, ?_⟩
  exact (hasSum_of_eventuallyPeriodic (algebraMap K F) hcontract hp hper).unique hsum

/-- The aperiodic core of `SubspaceCoherenceInput`: the remaining Subspace-Theorem
consequence of `thm:coherence`. -/
structure AperiodicSubspaceCoherenceInput (K F : Type*) [Field K] [NumberField K]
    [NormedField F] [CompleteSpace F] [Algebra K F] : Prop where
  coherent : ∀ (t : K) (_ : t ≠ 0) (A : Finset K) (a : ℕ → K),
    (∀ n, a n ∈ A) → ¬ EventuallyPeriodic a → FiniteLowerLinearComplexity a →
    ‖algebraMap K F t‖ < 1 → ∀ z : F,
    HasSum (fun j : ℕ => algebraMap K F (a j) * (algebraMap K F t) ^ j) z →
    IsAlgebraic K z → ∃ α : K, HasCommonLocalValue t a α ∧ algebraMap K F α = z

/-- The periodic case is proved, so `SubspaceCoherenceInput` is equivalent to its
aperiodic core. -/
theorem subspaceCoherenceInput_of_aperiodic [NumberField K] {F : Type*} [NormedField F]
    [CompleteSpace F] [Algebra K F] (H : AperiodicSubspaceCoherenceInput K F) :
    SubspaceCoherenceInput K F := by
  refine ⟨fun t ht A a ha hlow hcontract z hsum halg => ?_⟩
  by_cases hap : EventuallyPeriodic a
  · exact coherence_of_eventuallyPeriodic hap hcontract hsum
  · exact H.coherent t ht A a ha hap hlow hcontract z hsum halg

theorem subspaceCoherenceInput_iff_aperiodic [NumberField K] {F : Type*} [NormedField F]
    [CompleteSpace F] [Algebra K F] :
    SubspaceCoherenceInput K F ↔ AperiodicSubspaceCoherenceInput K F :=
  ⟨fun H => ⟨fun t ht A a ha _ hlow hc z hs halg => H.coherent t ht A a ha hlow hc z hs halg⟩,
    subspaceCoherenceInput_of_aperiodic⟩

/-- Coherence at one base and one alphabet. -/
def CoherentAt (K F : Type*) [Field K] [NumberField K] [NormedField F] [Algebra K F]
    (t : K) (A : Finset K) : Prop :=
  ∀ a : ℕ → K, (∀ n, a n ∈ A) → FiniteLowerLinearComplexity a → ∀ z : F,
    HasSum (fun j : ℕ => algebraMap K F (a j) * (algebraMap K F t) ^ j) z →
    IsAlgebraic K z → ∃ α : K, HasCommonLocalValue t a α ∧ algebraMap K F α = z

theorem SubspaceCoherenceInput.coherentAt [NumberField K] {F : Type*} [NormedField F]
    [CompleteSpace F] [Algebra K F] (H : SubspaceCoherenceInput K F) {t : K} (ht : t ≠ 0)
    (A : Finset K) (hcontract : ‖algebraMap K F t‖ < 1) : CoherentAt K F t A :=
  fun a ha hlow z hsum halg => H.coherent t ht A a ha hlow hcontract z hsum halg

/-- Theorem 4.1(3) at one base and alphabet, from coherence there. -/
theorem no_overlap_iff_low_complexity_transcendence_of_coherentAt [NumberField K]
    {F : Type*} [NormedField F] [CompleteSpace F] [Algebra K F] {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (A : Finset K)
    (hA : ∀ x ∈ A, IsIntegral ℤ x) (hcontract : ‖algebraMap K F t‖ < 1)
    (H : CoherentAt K F t A) :
    (¬ HasExactOverlapAt t A) ↔
      ∀ a : ℕ → K, (∀ n, a n ∈ A) → ¬ EventuallyPeriodic a →
        FiniteLowerLinearComplexity a → ∀ z : F,
        HasSum (fun j : ℕ => algebraMap K F (a j) * (algebraMap K F t) ^ j) z →
        Transcendental K z := by
  constructor
  · intro hno a ha haper hlow z hsum halg
    obtain ⟨α, hcommon, _⟩ := H a ha hlow z hsum halg
    exact haper (eventually_periodic_of_no_overlap_and_common_local_value ht hhyp A hA ha hno
      hcommon)
  · intro hproperty hoverlap
    obtain ⟨a, α, ha, haper, ⟨C, D, hlinear⟩, hsum⟩ :=
      exists_aperiodic_linear_complexity_common_value_of_algebraic_overlap hoverlap
    exact hproperty a ha haper (finiteLowerLinearComplexity_of_linear_bound a hlinear)
      (algebraMap K F α) (hsum F (algebraMap K F) hcontract) (isAlgebraic_algebraMap α)

/-- Injective recoding preserves factor complexity. -/
theorem factorComplexity_comp_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (c : ℕ → α) (n : ℕ) : factorComplexity (f ∘ c) n = factorComplexity c n := by
  have h : factorSet (f ∘ c) n = (fun w : Fin n → α => f ∘ w) '' factorSet c n := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨factor c i n, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [factorComplexity, h, Set.ncard_image_of_injective _ (hf.comp_left)]
  rfl

/-- **Unconditional coherence in an integer base.** For `t = 1/b` and digits in
`{0, …, b-1}`, coherence holds at the real place, by Adamczewski–Bugeaud. -/
theorem coherentAt_integerBase {b : ℕ} (hb : 2 ≤ b) (A : Finset ℚ)
    (hA : ∀ x ∈ A, ∃ d : ℕ, d < b ∧ x = d) : CoherentAt ℚ ℝ ((b : ℚ)⁻¹) A := by
  intro a ha hlow z hsum halg
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hcontract : ‖algebraMap ℚ ℝ ((b : ℚ)⁻¹)‖ < 1 := by
    rw [map_inv₀, map_natCast, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
  by_cases hap : EventuallyPeriodic a
  · exact coherence_of_eventuallyPeriodic hap hcontract hsum
  exfalso
  have hA' : ∀ j, ∃ d : ℕ, d < b ∧ a j = d := fun j => hA _ (ha j)
  choose d hd had using hA'
  let c : ℕ → Fin b := fun j => ⟨d j, hd j⟩
  let f : Fin b → ℚ := fun i => ((i : ℕ) : ℚ)
  have hf : Function.Injective f := fun i j h => Fin.ext (by simpa [f] using h)
  have hac : a = f ∘ c := funext fun j => had j
  have hcplx : ∀ n, factorComplexity a n = factorComplexity c n := fun n => by
    rw [hac, factorComplexity_comp_injective hf]
  have hterm : (fun j : ℕ => algebraMap ℚ ℝ (a j) * (algebraMap ℚ ℝ ((b : ℚ)⁻¹)) ^ j) =
      fun j => (b : ℝ) * Real.ofDigitsTerm c j := by
    funext j
    simp only [Real.ofDigitsTerm, hac, Function.comp_apply, f, c, map_inv₀, map_natCast]
    rw [pow_succ, mul_inv, inv_pow]
    field_simp
  rw [hterm] at hsum
  have hdig : HasSum (fun j => (b : ℝ) * Real.ofDigitsTerm c j) ((b : ℝ) * Real.ofDigits c) :=
    (Real.summable_ofDigitsTerm.hasSum).mul_left _
  have hz : z = (b : ℝ) * Real.ofDigits c := hsum.unique hdig
  have halg' : IsAlgebraic ℚ (Real.ofDigits c) := by
    have h := halg.mul (isAlgebraic_algebraMap ((b : ℚ)⁻¹) (R := ℚ) (A := ℝ))
    rw [hz, map_inv₀, map_natCast] at h
    convert h using 1
    field_simp
  by_cases hirr : Irrational (Real.ofDigits c)
  · apply hlow
    have := tendsto_factorComplexity_div_atTop hb hirr halg'
    simpa only [hcplx] using this
  · apply hap
    have hper : Function.IsEventuallyPeriodic c := by
      by_contra hnp
      exact hirr (Real.irrational_ofDigits hnp)
    obtain ⟨N, p, hp, hpp⟩ := hper
    exact ⟨N, p, hp, fun n hn => by rw [hac]; simp only [Function.comp_apply, hpp n hn]⟩

/-- **Theorem 4.1(3), unconditionally, in an integer base.** For `t = 1/b` and digits in
`{0, …, b-1}` the statement holds with no coherence hypothesis. -/
theorem no_overlap_iff_low_complexity_transcendence_unconditional_integerBase {b : ℕ}
    (hb : 2 ≤ b) (A : Finset ℚ) (hA : ∀ x ∈ A, ∃ d : ℕ, d < b ∧ x = d) :
    (¬ HasExactOverlapAt ((b : ℚ)⁻¹) A) ↔
      ∀ a : ℕ → ℚ, (∀ n, a n ∈ A) → ¬ EventuallyPeriodic a →
        FiniteLowerLinearComplexity a → ∀ z : ℝ,
        HasSum (fun j : ℕ => algebraMap ℚ ℝ (a j) * (algebraMap ℚ ℝ ((b : ℚ)⁻¹)) ^ j) z →
        Transcendental ℚ z := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  refine no_overlap_iff_low_complexity_transcendence_of_coherentAt
    (inv_ne_zero (by exact_mod_cast (show b ≠ 0 by omega))) ?_ A ?_ ?_
    (coherentAt_integerBase hb A hA)
  · intro φ h
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast] at h
    have := inv_lt_one_of_one_lt₀ hb1
    linarith
  · intro x hx
    obtain ⟨d, -, rfl⟩ := hA x hx
    exact ⟨Polynomial.X - Polynomial.C (d : ℤ), Polynomial.monic_X_sub_C _, by simp⟩
  · rw [map_inv₀, map_natCast, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hb1

end Coherence

end DleenMath.AlgebraicBaseComplexity
