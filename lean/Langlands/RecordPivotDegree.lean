import Langlands.RecordPivotPrivate
import Langlands.SeamPrivateRotation
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The degree of the literal record compositum

Independent rational prime valuation columns rule out a nonzero cubic
relation in the actual Eisenstein base. The existing rotation theorem then
realizes all simultaneous phases on the actual roots. The compositum inside
`RadicalField.M3` has degree exactly the number of phase vectors.
-/

namespace Langlands.RecordPivotDegree

noncomputable section

open Polynomial RadicalField SeamPrivateRotation
open scoped BigOperators

/-- The oriented tame prime valuation column, extended by zero to all naturals. -/
def valuationColumn (a : ℚ) (p : ℕ) : ZMod 3 :=
  if p.Prime ∧ 3 < p then (padicValRat p a : ZMod 3) else 0

/-- A cube relation over the Eisenstein base was already a rational cube
relation. Each tame valuation reads a linear equation on its coefficients. -/
theorem coeff_eq_zero_of_base_cube {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hind : LinearIndependent (ZMod 3) (fun i => valuationColumn (a i)))
    (c : ι → ZMod 3) (hc : ∃ b : K, b ^ 3 = (weightedRadicand a c : K)) : c = 0 := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨r, hr⟩ := rational_cube_of_base_cube (weightedRadicand a c) b hb
  have hsum : (∑ i, c i • valuationColumn (a i)) = 0 := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hp : p.Prime ∧ 3 < p
    · let : Fact p.Prime := ⟨hp.1⟩
      simp only [valuationColumn, if_pos hp]
      rw [← weightedRadicand_valuation_mod p a ha c]
      apply (CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mpr
      rw [← hr, padicValRat.pow]
      exact dvd_mul_right _ _
    · simp [valuationColumn, hp]
  exact funext (Fintype.linearIndependent_iff.mp hind c hsum)

/-- The actual roots in the rational cubic compositum generate this field. -/
def radicalExtension {ι : Type*} (a : ι → ℚ) : IntermediateField K M3 :=
  IntermediateField.adjoin K (Set.range fun i => generator (a i))

instance radicalExtension_finite {ι : Type*} [Finite ι] (a : ι → ℚ) :
    FiniteDimensional K (radicalExtension a) := by
  let : Finite (Set.range fun i => generator (a i)) := (Set.finite_range _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

private theorem generator_degree_le (q : ℚ) :
    Module.finrank K (IntermediateField.adjoin K {generator q}) ≤ 3 := by
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (generator q))]
  have hroot : aeval (generator q) (cubicPolynomial q) = 0 := by
    simp only [cubicPolynomial, map_sub, map_pow, aeval_X, aeval_C, generator_cube, map_ratCast,
      sub_self]
  calc
    _ ≤ (cubicPolynomial q).natDegree :=
      natDegree_le_natDegree (minpoly.min K (generator q) (cubicPolynomial_monic q) hroot)
    _ = 3 := natDegree_X_pow_sub_C _

private theorem finrank_adjoin_image_le {ι : Type*} (a : ι → ℚ) (s : Finset ι) :
    Module.finrank K
      (IntermediateField.adjoin K ((fun i => generator (a i)) '' (s : Set ι))) ≤
        3 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]
      simp
  | @insert i s hi ih =>
      rw [Finset.coe_insert, ← Set.singleton_union, Set.image_union, Set.image_singleton,
        IntermediateField.adjoin_union, Finset.card_insert_of_notMem hi, pow_succ']
      exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (generator_degree_le _) ih)

/-- An upper bound that also applies to a family with relations. -/
theorem radicalExtension_degree_le {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    Module.finrank K (radicalExtension a) ≤ 3 ^ Fintype.card ι := by
  have h := finrank_adjoin_image_le a Finset.univ
  rw [Finset.coe_univ, Set.image_univ, Finset.card_univ] at h
  exact h

/-- Every vector of cubic phases acts on the original chosen roots when the
radicands have no nontrivial cube relation in the Eisenstein base. -/
theorem exists_rotation_of_cube_relations_trivial {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hrel : ∀ c : ι → ZMod 3, (∃ b : K, b ^ 3 = (weightedRadicand a c : K)) → c = 0)
    (v : ι → ZMod 3) :
    ∃ σ : FullGaloisGroup, ∀ i, σ (generator (a i)) = zeta ^ (v i).val * generator (a i) := by
  obtain ⟨σ, hσ⟩ := exists_automorphism_of_radical_relations a ha v (by
    intro c hbase
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hbase
    have hcube : b ^ 3 = (weightedRadicand a c : K) := by
      apply (algebraMap K M3).injective
      rw [map_pow, hb, generator_cube, map_ratCast]
    simp [hrel c ⟨b, hcube⟩])
  exact ⟨σ, fun i => by rw [phaseLog_action (a i) (ha i) σ, hσ i]⟩

/-- The simultaneous rotations yield distinct embeddings of the literal
compositum; the product bound for adjoining cubics gives equality. -/
theorem radicalExtension_degree_of_cube_relations_trivial {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hrel : ∀ c : ι → ZMod 3, (∃ b : K, b ^ 3 = (weightedRadicand a c : K)) → c = 0) :
    Module.finrank K (radicalExtension a) = 3 ^ Fintype.card ι := by
  classical
  apply le_antisymm (radicalExtension_degree_le a)
  choose σ hσ using exists_rotation_of_cube_relations_trivial a ha hrel
  let E := radicalExtension a
  let f : (ι → ZMod 3) → (E →ₐ[K] M3) := fun v => (σ v).toAlgHom.comp E.val
  have hf : Function.Injective f := by
    intro v w h
    funext i
    let x : E := ⟨generator (a i), IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    have hx : σ v (generator (a i)) = σ w (generator (a i)) := DFunLike.congr_fun h x
    rw [hσ v i, hσ w i] at hx
    exact ZMod.val_injective 3 (zeta_primitive.pow_inj (v i).val_lt (w i).val_lt
      (mul_right_cancel₀ (BrauerSpectrumSupport.generator_ne_zero (ha i)) hx))
  haveI : Module.Free K E := Module.Free.of_divisionRing K E
  have hcard := (Nat.card_le_card_of_injective f hf).trans (card_algHom_le_finrank K E M3)
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at hcard

/-- No field-degree premise is needed once the actual valuation columns
are independent. -/
theorem radicalExtension_degree_of_valuation_independent {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hind : LinearIndependent (ZMod 3) (fun i => valuationColumn (a i))) :
    Module.finrank K (radicalExtension a) = 3 ^ Fintype.card ι :=
  radicalExtension_degree_of_cube_relations_trivial a ha
    (fun c => coeff_eq_zero_of_base_cube a ha hind c)

open RecordPivotPath RecordPivotPrivate

/-- The `(2,2)` receiver evaluated on the actual departure two states after
the earliest owner. -/
def receiverRadicand (y n : ℕ) : ℚ :=
  CrossingThreeReceivers.Row.twoTwo.ratio (Collision.oddState y (n + 2) : ℚ)

theorem receiverRadicand_ne_zero {h u n : ℕ} (hu : 0 < u) (hn : n + 4 ≤ h) :
    receiverRadicand (seed h u) n ≠ 0 := by
  rw [receiverRadicand, ← affine_radicand_eq_twoTwo_ratio hu hn]
  exact radicand_ne_zero (fun j hj => (state_odd hu (hj.trans hn)).pos.ne')

theorem valuationColumn_receiverRadicand_eq_raw {h u n : ℕ} (hu : 0 < u) (hn : n + 4 ≤ h) :
    valuationColumn (receiverRadicand (seed h u) n) =
      (CatalogueCrossingSupport.raw (seed h u) n : ℕ → ZMod 3) := by
  rw [receiverRadicand, ← affine_radicand_eq_twoTwo_ratio hu hn]
  exact (raw_eq_projected_affine_radicand hu hn).symm

theorem receiverRadicands_independent_of_privatePrimes {h u : ℕ} (hu : 0 < u)
    (s : Finset ℕ) (hvalid : ∀ n ∈ s, n + 4 ≤ h)
    (hprivate : ∀ n ∈ s, HasPrivatePrime h (state h u n)) :
    LinearIndependent (ZMod 3)
      (fun n : s => valuationColumn (receiverRadicand (seed h u) n.val)) := by
  have hcol : (fun n : s => valuationColumn (receiverRadicand (seed h u) n.val)) =
      (fun n : s => (CatalogueCrossingSupport.raw (seed h u) n.val : ℕ → ZMod 3)) :=
    funext fun n => valuationColumn_receiverRadicand_eq_raw hu (hvalid n.val n.property)
  rw [hcol]
  exact raw_linearIndependent_of_privatePrimes hu s hvalid hprivate

/-- Each retained cut adds an independent cubic degree over the actual
Eisenstein base. The indices are earliest owners, not departure times. -/
theorem receiverRadicalExtension_degree_of_privatePrimes {h u : ℕ} (hu : 0 < u)
    (s : Finset ℕ) (hvalid : ∀ n ∈ s, n + 4 ≤ h)
    (hprivate : ∀ n ∈ s, HasPrivatePrime h (state h u n)) :
    Module.finrank K (radicalExtension (fun n : s => receiverRadicand (seed h u) n.val)) =
      3 ^ s.card := by
  simpa only [Fintype.card_coe] using
    radicalExtension_degree_of_valuation_independent
      (fun n : s => receiverRadicand (seed h u) n.val)
      (fun n => receiverRadicand_ne_zero hu (hvalid n.val n.property))
      (receiverRadicands_independent_of_privatePrimes hu s hvalid hprivate)

/-- Select the two literal receiver values at each paired departure. -/
def pairedReceiverRadicand (h u : ℕ) (P : Finset ℕ) (b : P × Fin 2) : ℚ :=
  CrossingThreeReceivers.Row.twoTwo.ratio
    (Collision.oddState (seed h u) (b.1.val + b.2.val) : ℚ)

/-- The private primes at the two earliest owners certify both fields in a
pair. Departures in different pairs are separated by the stride in
`IsDyadicPair`, so all `2 * P.card` retained columns are independent. -/
theorem pairedReceiverRadicands_independent {h u : ℕ} (hu : 0 < u) (P : Finset ℕ)
    (hpairs : ∀ i ∈ P, ∃ j, IsDyadicPair h u i j)
    (hprivate : ∀ i ∈ P,
      HasPrivatePrime h (state h u (i - 2)) ∧ HasPrivatePrime h (state h u (i - 1))) :
    (∀ b, pairedReceiverRadicand h u P b ≠ 0) ∧
      LinearIndependent (ZMod 3) (fun b => valuationColumn (pairedReceiverRadicand h u P b)) := by
  classical
  let n (b : P × Fin 2) := b.1.val + b.2.val - 2
  have hdata (i : P) : 4 ≤ i.val ∧ i.val + 5 ≤ h ∧ 50 ∣ i.val := by
    obtain ⟨j, hj⟩ := hpairs i.val i.property
    exact ⟨hj.index_lower, hj.index_upper, hj.index_stride⟩
  have hn : Function.Injective n := by
    rintro ⟨i, k⟩ ⟨j, l⟩ he
    obtain ⟨hi, _, a, ha⟩ := hdata i
    obtain ⟨hj, _, b, hb⟩ := hdata j
    have hk := k.isLt
    have hl := l.isLt
    change i.val + k.val - 2 = j.val + l.val - 2 at he
    have heij : i.val = j.val := by omega
    have hekl : k.val = l.val := by
      rw [heij] at he
      omega
    exact Prod.ext (Subtype.ext heij) (Fin.ext hekl)
  let s : Finset ℕ := Finset.univ.image n
  let f (b : P × Fin 2) : s := ⟨n b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := fun b c hbc => hn (congrArg Subtype.val hbc)
  have hvalid : ∀ k ∈ s, k + 4 ≤ h := by
    intro k hk
    change k ∈ Finset.univ.image n at hk
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hk
    have hi := (hdata b.1).2.1
    have hb := b.2.isLt
    dsimp only [n]
    omega
  have hpriv : ∀ k ∈ s, HasPrivatePrime h (state h u k) := by
    intro k hk
    change k ∈ Finset.univ.image n at hk
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hk
    have hp := hprivate b.1.val b.1.property
    have hb : b.2.val = 0 ∨ b.2.val = 1 := by have := b.2.isLt; omega
    rcases hb with hb | hb
    · simpa only [n, hb, add_zero] using hp.1
    · have he : n b = b.1.val - 1 := by
        change b.1.val + b.2.val - 2 = b.1.val - 1
        omega
      rw [he]
      exact hp.2
  have he (b : P × Fin 2) : receiverRadicand (seed h u) (f b).val = pairedReceiverRadicand h u P b := by
    have hi := (hdata b.1).1
    have hindex : n b + 2 = b.1.val + b.2.val := by dsimp only [n]; omega
    exact congrArg (fun i => CrossingThreeReceivers.Row.twoTwo.ratio
      (Collision.oddState (seed h u) i : ℚ)) hindex
  refine ⟨fun b => ?_, ?_⟩
  · rw [← he b]
    exact receiverRadicand_ne_zero hu (hvalid _ (f b).property)
  · simpa only [Function.comp_def, he] using
      (receiverRadicands_independent_of_privatePrimes hu s hvalid hpriv).comp f hf

/-- The actual receiver cube classes of the paired records have no nonzero
relation over the Eisenstein base. -/
theorem paired_coeff_eq_zero_of_base_cube {h u : ℕ} (hu : 0 < u) (P : Finset ℕ)
    (hpairs : ∀ i ∈ P, ∃ j, IsDyadicPair h u i j)
    (hprivate : ∀ i ∈ P,
      HasPrivatePrime h (state h u (i - 2)) ∧ HasPrivatePrime h (state h u (i - 1)))
    (c : P × Fin 2 → ZMod 3)
    (hc : ∃ b : K, b ^ 3 = (weightedRadicand (pairedReceiverRadicand h u P) c : K)) : c = 0 := by
  obtain ⟨hnonzero, hind⟩ := pairedReceiverRadicands_independent hu P hpairs hprivate
  exact coeff_eq_zero_of_base_cube _ hnonzero hind c hc

/-- The literal receiver compositum for `m` retained consecutive record
pairs has degree `3 ^ (2 * m)` over `ℚ(ζ₃)`. -/
theorem paired_radicalExtension_degree {h u : ℕ} (hu : 0 < u) (P : Finset ℕ)
    (hpairs : ∀ i ∈ P, ∃ j, IsDyadicPair h u i j)
    (hprivate : ∀ i ∈ P,
      HasPrivatePrime h (state h u (i - 2)) ∧ HasPrivatePrime h (state h u (i - 1))) :
    Module.finrank K (radicalExtension (pairedReceiverRadicand h u P)) = 3 ^ (2 * P.card) := by
  obtain ⟨hnonzero, hind⟩ := pairedReceiverRadicands_independent hu P hpairs hprivate
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] using
    radicalExtension_degree_of_valuation_independent (pairedReceiverRadicand h u P) hnonzero hind

end

end Langlands.RecordPivotDegree
