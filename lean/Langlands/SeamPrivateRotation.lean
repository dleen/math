import Langlands.BrauerSpectrumSupport
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# Actual private rotations in the literal rational-cubic compositum

All automorphisms in this module act on `RadicalField.M3` and fix its literal
Eisenstein base.  The finite-action construction represents every actual
conjugate of the specified finite radical family.
-/

noncomputable section

namespace Langlands.SeamPrivateRotation

open Langlands.RadicalField Langlands.Amplitude Polynomial
open scoped Classical

abbrev FullGaloisGroup := M3 ≃ₐ[K] M3

/-- The inversion-by-conjugation argument also used in
`DihedralThetaRealization.eisensteinGaloisGroup_mul_comm`. -/
theorem automorphisms_commute (σ τ : FullGaloisGroup) : σ * τ = τ * σ := by
  have hi (a b : FullGaloisGroup) : (a * b).symm = a.symm * b.symm := by
    apply AlgEquiv.ext
    intro x
    change (a * b).symm x = a.symm (b.symm x)
    rw [← conjugation_inversion (a * b) x,
      ← conjugation_inversion a (b.symm x), ← conjugation_inversion b x]
    simp only [AlgEquiv.mul_apply, conjugation_involutive]
  have h := hi σ⁻¹ τ⁻¹
  change (σ⁻¹ * τ⁻¹)⁻¹ = (σ⁻¹)⁻¹ * (τ⁻¹)⁻¹ at h
  simpa only [mul_inv_rev, inv_inv] using h.symm

instance fullGaloisGroup_commGroup : CommGroup FullGaloisGroup :=
  { (inferInstance : Group FullGaloisGroup) with mul_comm := automorphisms_commute }

/-- Every actual automorphism of the full rational-cubic field has cube one. -/
theorem automorphism_cube (σ : FullGaloisGroup) : σ ^ 3 = 1 := by
  let lhs : M3 →+* M3 := (σ ^ 3).toRingHom
  let rhs : M3 →+* M3 := (1 : FullGaloisGroup).toRingHom
  have hbase (a : K) : lhs (algebraMap K M3 a) = rhs (algebraMap K M3 a) :=
    (σ ^ 3).commutes a
  let E : IntermediateField K M3 :=
    { lhs.eqLocusField rhs with algebraMap_mem' := hbase }
  have hgen : Set.range generator ⊆ E := by
    rintro _ ⟨q, rfl⟩
    change (σ ^ 3) (generator q) = generator q
    by_cases hq : q = 0
    · simp [hq, BrauerSpectrumSupport.generator_zero]
    let ε := σ (generator q) / generator q
    have hr := BrauerSpectrumSupport.generator_ne_zero hq
    have hεcube : ε ^ 3 = 1 := by
      dsimp [ε]
      rw [div_pow, ← map_pow, generator_cube, map_ratCast,
        div_self (Rat.cast_ne_zero.mpr hq)]
    have hεbase : ε ∈ (⊥ : IntermediateField K M3) :=
      Conjugation.cubic_phase_mem presentation ⊥ hεcube
    have hεfix : σ ε = ε := Conjugation.fixed_of_mem_base σ hεbase
    have hroot : σ (generator q) = ε * generator q :=
      (div_mul_cancel₀ _ hr).symm
    calc
      (σ ^ 3) (generator q) = σ (σ (σ (generator q))) := by
        simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply]
      _ = ε ^ 3 * generator q := by simp only [hroot, map_mul, hεfix]; ring
      _ = generator q := by rw [hεcube, one_mul]
  have hle : IntermediateField.adjoin K (Set.range generator) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr hgen
  rw [generators_generate] at hle
  apply AlgEquiv.ext
  intro x
  exact hle (by trivial : x ∈ (⊤ : IntermediateField K M3))

theorem fullGaloisGroup_isMulTorsion : IsMulTorsion FullGaloisGroup :=
  fun σ => isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, automorphism_cube σ⟩

private theorem zeta_quadratic_monic : (X ^ 2 + X + 1 : ℚ[X]).Monic := by
  simpa only [add_assoc] using
    (monic_X_pow_add (R := ℚ) (p := X + 1) (n := 2) (by compute_degree; norm_num))

private theorem zeta_quadratic_root :
    (X ^ 2 + X + 1 : ℚ[X]).aeval Cell.complexZeta = 0 := by
  simpa only [map_add, map_pow, map_one, aeval_X] using Cell.complexZeta_relation

private theorem complexZeta_integral : IsIntegral ℚ Cell.complexZeta :=
  ⟨X ^ 2 + X + 1, zeta_quadratic_monic, zeta_quadratic_root⟩

instance eisenstein_finiteDimensional : FiniteDimensional ℚ K :=
  IntermediateField.adjoin.finiteDimensional complexZeta_integral

/-- Only the quadratic upper bound is needed for rational cube-class injection. -/
theorem eisenstein_finrank_le_two : Module.finrank ℚ K ≤ 2 := by
  change Module.finrank ℚ (IntermediateField.adjoin ℚ {Cell.complexZeta}) ≤ 2
  rw [IntermediateField.adjoin.finrank complexZeta_integral]
  calc
    (minpoly ℚ Cell.complexZeta).natDegree ≤ (X ^ 2 + X + 1 : ℚ[X]).natDegree :=
      natDegree_le_natDegree (minpoly.min ℚ Cell.complexZeta
        zeta_quadratic_monic zeta_quadratic_root)
    _ = 2 := by compute_degree; norm_num

/-- A rational number which becomes a cube in the literal Eisenstein base
was already a rational cube. -/
theorem rational_cube_of_base_cube (q : ℚ) (a : K) (ha : a ^ 3 = (q : K)) :
    ∃ b : ℚ, b ^ 3 = q := by
  by_contra! hq
  have hirr : Irreducible (X ^ 3 - C q : ℚ[X]) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_three hq
  have hmin : minpoly ℚ a = X ^ 3 - C q := by
    symm
    apply (minpoly.eq_iff_aeval_eq_zero hirr (monic_X_pow_sub_C q (by decide))).mpr
    have hqmap : (algebraMap ℚ K) q = (q : K) := by
      simp
    simp only [map_sub, map_pow, aeval_X, aeval_C, ha, hqmap, sub_self]
  have hle := minpoly.natDegree_le (A := ℚ) a
  rw [hmin, natDegree_X_pow_sub_C] at hle
  have htwo := eisenstein_finrank_le_two
  omega

/-- A literal rational radical in the base has every rational prime
valuation divisible by three. -/
theorem valuation_zero_of_generator_mem_base (p : ℕ) [Fact p.Prime] (q : ℚ)
    (hbase : generator q ∈ (⊥ : IntermediateField K M3)) :
    (padicValRat p q : ZMod 3) = 0 := by
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hbase
  have hacube : a ^ 3 = (q : K) := by
    apply (algebraMap K M3).injective
    rw [map_pow, ha, generator_cube, map_ratCast]
  obtain ⟨b, hb⟩ := rational_cube_of_base_cube q a hacube
  apply (CharP.intCast_eq_zero_iff (ZMod 3) 3 (padicValRat p q)).mpr
  rw [← hb, padicValRat.pow]
  exact dvd_mul_right _ _

instance fullGaloisGroup_zmodModule : Module (ZMod 3) (Additive FullGaloisGroup) :=
  AddCommGroup.zmodModule fun σ => by
    change σ.toMul ^ 3 = 1
    exact automorphism_cube σ.toMul

/-- The full action is literal evaluation of the actual automorphism. -/
def fullAction : BrauerSpectrumSupport.KummerAction (Additive FullGaloisGroup) :=
  MonoidHom.id _

private def zetaUnit : M3ˣ := Units.mk0 zeta (zeta_primitive.ne_zero (by decide))

private theorem zetaUnit_primitive : IsPrimitiveRoot zetaUnit 3 :=
  IsPrimitiveRoot.coe_units_iff.mp zeta_primitive

private def phasePowerHom (q : ℚ) (hq : q ≠ 0) :
    FullGaloisGroup →* Subgroup.zpowers zetaUnit where
  toFun σ :=
    let u := rootsOfUnity.mkOfPowEq
      (BrauerSpectrumSupport.radicalPhase fullAction q (Additive.ofMul σ))
      (BrauerSpectrumSupport.radicalPhase_cube fullAction q hq (Additive.ofMul σ))
    ⟨u.val, by rw [zetaUnit_primitive.zpowers_eq]; exact u.property⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change BrauerSpectrumSupport.radicalPhase fullAction q (Additive.ofMul 1) = 1
    change generator q / generator q = 1
    exact div_self (BrauerSpectrumSupport.generator_ne_zero hq)
  map_mul' σ τ := by
    apply Subtype.ext
    apply Units.ext
    change BrauerSpectrumSupport.radicalPhase fullAction q (Additive.ofMul (σ * τ)) =
      BrauerSpectrumSupport.radicalPhase fullAction q (Additive.ofMul σ) *
        BrauerSpectrumSupport.radicalPhase fullAction q (Additive.ofMul τ)
    exact BrauerSpectrumSupport.radicalPhase_add fullAction q hq
      (Additive.ofMul σ) (Additive.ofMul τ)

private def phaseLogHom (q : ℚ) (hq : q ≠ 0) :
    Additive FullGaloisGroup →+ ZMod 3 :=
  zetaUnit_primitive.zmodEquivZPowers.symm.toAddMonoidHom.comp
    (phasePowerHom q hq).toAdditive

/-- The exponent of the actual cubic phase, as a genuine `𝔽₃`-linear map. -/
def phaseLog (q : ℚ) (hq : q ≠ 0) : Additive FullGaloisGroup →ₗ[ZMod 3] ZMod 3 :=
  (phaseLogHom q hq).toZModLinearMap 3

/-- Taking the phase logarithm loses no information about the actual root image. -/
theorem phaseLog_action (q : ℚ) (hq : q ≠ 0) (σ : FullGaloisGroup) :
    σ (generator q) = zeta ^ (phaseLog q hq (Additive.ofMul σ)).val * generator q := by
  have heq : zetaUnit_primitive.zmodEquivZPowers
      ((phaseLog q hq (Additive.ofMul σ)).val : ZMod 3) =
      Additive.ofMul (phasePowerHom q hq σ) := by
    rw [ZMod.natCast_zmod_val]
    exact zetaUnit_primitive.zmodEquivZPowers.apply_symm_apply _
  rw [zetaUnit_primitive.zmodEquivZPowers_apply_coe_nat] at heq
  have hphase := congrArg
    (fun u : Additive (Subgroup.zpowers zetaUnit) => ((u.toMul : M3ˣ) : M3)) heq
  change zeta ^ (phaseLog q hq (Additive.ofMul σ)).val =
    σ (generator q) / generator q at hphase
  exact (div_eq_iff (BrauerSpectrumSupport.generator_ne_zero hq)).mp hphase.symm

def phaseMap {ι : Type*} (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    Additive FullGaloisGroup →ₗ[ZMod 3] (ι → ZMod 3) :=
  LinearMap.pi fun i => phaseLog (a i) (ha i)

def weightedRadicand {ι : Type*} [Fintype ι] (a : ι → ℚ) (c : ι → ZMod 3) : ℚ :=
  ∏ i, a i ^ (c i).val

theorem generator_weightedRadicand {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (c : ι → ZMod 3) :
    generator (weightedRadicand a c) = ∏ i, generator (a i) ^ (c i).val := by
  change BrauerSpectrumSupport.radicalHom (∏ i, a i ^ (c i).val) =
    ∏ i, BrauerSpectrumSupport.radicalHom (a i) ^ (c i).val
  simp only [map_prod, map_pow]

/-- A linear relation among actual phase exponents fixes the corresponding
literal weighted radical. -/
theorem weightedRadical_fixed_of_phase_relation {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (c : ι → ZMod 3) (σ : FullGaloisGroup)
    (hsum : (∑ i, c i * phaseLog (a i) (ha i) (Additive.ofMul σ)) = 0) :
    σ (generator (weightedRadicand a c)) = generator (weightedRadicand a c) := by
  let N : ℕ := ∑ i, (phaseLog (a i) (ha i) (Additive.ofMul σ)).val * (c i).val
  have hN : (N : ZMod 3) = 0 := by
    dsimp [N]
    push_cast
    simpa only [ZMod.natCast_zmod_val, mul_comm] using hsum
  have hdiv : 3 ∣ N := (ZMod.natCast_eq_zero_iff N 3).mp hN
  have haction : σ (generator (weightedRadicand a c)) =
      zeta ^ N * generator (weightedRadicand a c) := by
    calc
      σ (generator (weightedRadicand a c)) =
          ∏ i, σ (generator (a i)) ^ (c i).val := by
        rw [generator_weightedRadicand, map_prod]
        simp only [map_pow]
      _ = ∏ i, (zeta ^ (phaseLog (a i) (ha i) (Additive.ofMul σ)).val *
          generator (a i)) ^ (c i).val := by
        apply Finset.prod_congr rfl
        intro i _
        rw [phaseLog_action]
      _ = (∏ i, zeta ^ ((phaseLog (a i) (ha i) (Additive.ofMul σ)).val * (c i).val)) *
          ∏ i, generator (a i) ^ (c i).val := by
        simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib]
      _ = zeta ^ N * generator (weightedRadicand a c) := by
        rw [Finset.prod_pow_eq_pow_sum, generator_weightedRadicand]
  rw [haction, (zeta_primitive.pow_eq_one_iff_dvd N).mpr hdiv, one_mul]

/-- The finite-family Kummer duality step.  Its relation hypothesis is then
discharged by actual rational prime valuations below. -/
theorem exists_automorphism_of_radical_relations {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (v : ι → ZMod 3)
    (hrelations : ∀ c : ι → ZMod 3,
      generator (weightedRadicand a c) ∈ (⊥ : IntermediateField K M3) →
        (∑ i, c i * v i) = 0) :
    ∃ σ : FullGaloisGroup, ∀ i, phaseLog (a i) (ha i) (Additive.ofMul σ) = v i := by
  classical
  have hv : v ∈ LinearMap.range (phaseMap a ha) := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).mp
    intro φ hφ
    let c : ι → ZMod 3 := fun i => φ (Pi.single i 1)
    have hφeval (x : ι → ZMod 3) : φ x = ∑ i, c i * x i := by
      calc
        φ x = φ (∑ i, x i • Pi.single i 1) := congrArg φ (pi_eq_sum_univ' x)
        _ = ∑ i, c i * x i := by simp [c, mul_comm]
    have hbase : generator (weightedRadicand a c) ∈ (⊥ : IntermediateField K M3) := by
      apply (Conjugation.mem_iff_fixed ⊥ _).mpr
      intro σ _
      apply weightedRadical_fixed_of_phase_relation a ha c σ
      rw [← hφeval]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨Additive.ofMul σ, rfl⟩
    rw [hφeval]
    exact hrelations c hbase
  obtain ⟨σ, hσ⟩ := hv
  exact ⟨σ.toMul, fun i => congrFun hσ i⟩

theorem weightedRadicand_valuation {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (c : ι → ZMod 3) :
    padicValRat p (weightedRadicand a c) =
      ∑ i, ((c i).val : ℤ) * padicValRat p (a i) := by
  classical
  have hprod (s : Finset ι) : padicValRat p (∏ i ∈ s, a i ^ (c i).val) =
      ∑ i ∈ s, ((c i).val : ℤ) * padicValRat p (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        padicValRat.mul (pow_ne_zero _ (ha i))
          (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)),
        padicValRat.pow, ih]
  exact hprod Finset.univ

theorem weightedRadicand_valuation_mod {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (c : ι → ZMod 3) :
    (padicValRat p (weightedRadicand a c) : ZMod 3) =
      ∑ i, c i * (padicValRat p (a i) : ZMod 3) := by
  rw [weightedRadicand_valuation p a ha c]
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- An actual automorphism of the full literal radical field realizes any
specified rational prime valuation on a finite family of nonzero radicands. -/
theorem exists_valuation_automorphism {ι : Type*} [Fintype ι]
    (p : ℕ) [Fact p.Prime] (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    ∃ σ : FullGaloisGroup, ∀ i,
      σ (generator (a i)) = zeta ^ (padicValRat p (a i) : ZMod 3).val * generator (a i) := by
  obtain ⟨σ, hσ⟩ := exists_automorphism_of_radical_relations a ha
    (fun i => (padicValRat p (a i) : ZMod 3)) (by
      intro c hbase
      rw [← weightedRadicand_valuation_mod p a ha c]
      exact valuation_zero_of_generator_mem_base p _ hbase)
  exact ⟨σ, fun i => by rw [phaseLog_action (a i) (ha i) σ, hσ i]⟩

theorem zeta_pow_val_eq_one_iff (a : ZMod 3) : zeta ^ a.val = 1 ↔ a = 0 := by
  constructor
  · intro h
    have hv : a.val = 0 := zeta_primitive.pow_inj (ZMod.val_lt a) (by decide)
      (by simpa only [pow_zero] using h)
    exact (ZMod.natCast_zmod_val a).symm.trans (by rw [hv]; rfl)
  · rintro rfl
    rfl

/-- A private prime valuation gives the support API's actual automorphism:
the selected literal mark-ratio character is nontrivial and every root at
the other site is fixed. -/
theorem private_rotation_of_valuation {G I : Type*} [AddCommGroup G]
    (ρ : BrauerSpectrumSupport.KummerAction G) (sites : Finset I) (middle : I → ℚ)
    (hfull : BrauerSpectrumSupport.CoversAllEmbeddings ρ sites middle)
    (i j : I) (hi : i ∈ sites) (hj : j ∈ sites)
    (hxi : 5 ≤ middle i) (hxj : 5 ≤ middle j) (a b : Fin 4)
    (p : ℕ) [Fact p.Prime]
    (hprivate : (padicValRat p (BrauerSpectrumSupport.markCube (middle i) a /
      BrauerSpectrumSupport.markCube (middle i) b) : ZMod 3) ≠ 0)
    (hzero : ∀ k : Fin 4,
      (padicValRat p (BrauerSpectrumSupport.markCube (middle j) k) : ZMod 3) = 0) :
    ∃ g : G, BrauerSpectrumSupport.markRatioCharacter ρ (middle i) hxi a b g ≠ 1 ∧
      ∀ k : Fin 4, ρ (Multiplicative.ofAdd g)
        (generator (BrauerSpectrumSupport.markCube (middle j) k)) =
          generator (BrauerSpectrumSupport.markCube (middle j) k) := by
  let q := BrauerSpectrumSupport.markCube (middle i) a /
    BrauerSpectrumSupport.markCube (middle i) b
  have hq : q ≠ 0 := div_ne_zero (BrauerSpectrumSupport.markCube_pos hxi a).ne'
    (BrauerSpectrumSupport.markCube_pos hxi b).ne'
  let rad : Option (Fin 4) → ℚ := fun u => match u with
    | none => q
    | some k => BrauerSpectrumSupport.markCube (middle j) k
  have hrad : ∀ u, rad u ≠ 0 := by
    intro u
    cases u with
    | none => exact hq
    | some k => exact (BrauerSpectrumSupport.markCube_pos hxj k).ne'
  obtain ⟨σ, hσ⟩ := exists_valuation_automorphism p rad hrad
  have hσq : σ (generator q) = zeta ^ (padicValRat p q : ZMod 3).val * generator q :=
    hσ none
  have hmove : σ (generator q) ≠ generator q := by
    intro hfix
    have hpow : zeta ^ (padicValRat p q : ZMod 3).val = 1 :=
      mul_right_cancel₀ (BrauerSpectrumSupport.generator_ne_zero hq)
        (hσq.symm.trans (hfix.trans (one_mul _).symm))
    exact hprivate ((zeta_pow_val_eq_one_iff _).mp hpow)
  have hfix (k : Fin 4) : σ (generator (BrauerSpectrumSupport.markCube (middle j) k)) =
      generator (BrauerSpectrumSupport.markCube (middle j) k) := by
    simpa only [rad, hzero k, ZMod.val_zero, pow_zero, one_mul] using hσ (some k)
  obtain ⟨g, hg⟩ := hfull σ
  have hratio : ρ (Multiplicative.ofAdd g) (generator q) = σ (generator q) := by
    simp only [q, BrauerSpectrumSupport.generator_div, map_div₀, hg i hi a, hg i hi b]
  refine ⟨g, ?_, fun k => (hg j hj k).trans (hfix k)⟩
  rw [BrauerSpectrumSupport.markRatioCharacter_eq_radicalCharacter]
  intro h
  exact hmove (hratio.symm.trans
    ((BrauerSpectrumSupport.radicalCharacter_eq_one_iff ρ q hq g).mp h))

/-- The complete product has exactly the focal single-site coefficient at
a mark ratio with the stated private rational-prime valuation tests. -/
theorem productProfile_fourier_eq_site_of_private_valuations
    {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq I]
    (ρ : BrauerSpectrumSupport.KummerAction G) (sites : Finset I) (middle : I → ℚ)
    (hfull : BrauerSpectrumSupport.CoversAllEmbeddings ρ sites middle)
    (i : I) (hi : i ∈ sites) (hxi : ∀ j ∈ sites, 5 ≤ middle j) (a b : Fin 4)
    (ha : ∀ j ∈ sites, BrauerSpectrumSupport.seamFactor (middle j) ≠ 0)
    (hprivate : ∀ j ∈ sites, j ≠ i → ∃ p : ℕ, p.Prime ∧
      (padicValRat p (BrauerSpectrumSupport.markCube (middle i) a /
        BrauerSpectrumSupport.markCube (middle i) b) : ZMod 3) ≠ 0 ∧
      ∀ k : Fin 4,
        (padicValRat p (BrauerSpectrumSupport.markCube (middle j) k) : ZMod 3) = 0) :
    fourierCoeff (BrauerSpectrumSupport.markRatioCharacter ρ (middle i) (hxi i hi) a b)
      (BrauerSpectrumSupport.logModulus (BrauerSpectrumSupport.productProfile ρ sites middle)) =
    fourierCoeff (BrauerSpectrumSupport.markRatioCharacter ρ (middle i) (hxi i hi) a b)
      (BrauerSpectrumSupport.logModulus (BrauerSpectrumSupport.factorProfile ρ (middle i))) := by
  apply BrauerSpectrumSupport.productProfile_fourier_eq_site ρ sites middle _ i hi ha
  intro j hj hji
  obtain ⟨p, hp, hnonzero, hzero⟩ := hprivate j hj hji
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hχ, hroot⟩ := private_rotation_of_valuation ρ sites middle hfull
    i j hi hj (hxi i hi) (hxi j hj) a b p hnonzero hzero
  exact ⟨g, hχ, BrauerSpectrumSupport.seamFactor_fixed_of_roots_fixed
    (ρ (Multiplicative.ofAdd g)).toRingEquiv _ hroot⟩

/-- Inclusion of an actual subgroup is an actual Kummer action. -/
def subgroupAction (H : Subgroup FullGaloisGroup) :
    BrauerSpectrumSupport.KummerAction (Additive H) := H.subtype

private def cubeRoots (q : ℚ) : Set M3 := {y | y ^ 3 = (q : M3)}

private theorem cubeRoots_finite (q : ℚ) : (cubeRoots q).Finite := by
  have hp : (X ^ 3 - C (q : M3) : M3[X]) ≠ 0 :=
    (monic_X_pow_sub_C (q : M3) (by decide : 3 ≠ 0)).ne_zero
  simpa only [cubeRoots, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
    sub_eq_zero] using finite_setOfPred_isRoot hp

/-- Finitely many literal radicals have a finite subgroup of actual
automorphisms representing all of their simultaneous images. -/
theorem exists_finite_subgroup_covering_radicals {ι : Type*} [Fintype ι]
    (a : ι → ℚ) :
    ∃ H : Subgroup FullGaloisGroup, Finite H ∧
      ∀ σ : FullGaloisGroup, ∃ h : H, ∀ i,
        (h : FullGaloisGroup) (generator (a i)) = σ (generator (a i)) := by
  classical
  let R (i : ι) := ↥(cubeRoots (a i))
  letI : ∀ i, Fintype (R i) := fun i => (cubeRoots_finite (a i)).fintype
  let pattern (σ : FullGaloisGroup) : ∀ i, R i := fun i =>
    ⟨σ (generator (a i)), by
      change σ (generator (a i)) ^ 3 = (a i : M3)
      rw [← map_pow, generator_cube, map_ratCast]⟩
  haveI : Finite (∀ i, R i) := Pi.finite
  let P := ↥(Set.range pattern)
  haveI : Finite P := Subtype.finite
  let representative (x : P) : FullGaloisGroup := x.property.choose
  have hrepresentative (x : P) : pattern (representative x) = x.val :=
    x.property.choose_spec
  let S : Set FullGaloisGroup := Set.range representative
  have hSfin : S.Finite := Set.finite_range representative
  let H := Subgroup.closure S
  haveI : Group.FG H := Group.fg_iff.mpr ⟨Set.range (fun x : P => (⟨representative x, Subgroup.subset_closure (Set.mem_range_self x)⟩ : H)), by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact Subgroup.subset_closure ⟨x, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul a b ha hb iha ihb => exact mul_mem (iha trivial) (ihb trivial)
    | inv a ha iha => exact inv_mem (iha trivial),
    Set.finite_range _⟩
  have hfinite : Finite H := CommGroup.finite_of_fg_isMulTorsion H
    (fullGaloisGroup_isMulTorsion.subgroup H)
  refine ⟨H, hfinite, ?_⟩
  intro σ
  let x : P := ⟨pattern σ, Set.mem_range_self σ⟩
  let h : H := ⟨representative x, Subgroup.subset_closure (Set.mem_range_self x)⟩
  refine ⟨h, fun i => ?_⟩
  exact congrArg Subtype.val (congrFun (hrepresentative x) i)

/-- The finite model covers every actual embedding on every mark of every
specified site, exactly as required by the complete-product support API. -/
theorem exists_finite_action_covering_sites {I : Type*} (sites : Finset I)
    (middle : I → ℚ) :
    ∃ H : Subgroup FullGaloisGroup, Finite H ∧
      BrauerSpectrumSupport.CoversAllEmbeddings (subgroupAction H) sites middle := by
  classical
  obtain ⟨H, hfinite, hcover⟩ := exists_finite_subgroup_covering_radicals
    (fun u : sites × Fin 4 => BrauerSpectrumSupport.markCube (middle u.1) u.2)
  refine ⟨H, hfinite, ?_⟩
  intro σ
  obtain ⟨h, hh⟩ := hcover σ
  exact ⟨Additive.ofMul h, fun i hi k => hh (⟨i, hi⟩, k)⟩

theorem subgroup_three_nsmul (H : Subgroup FullGaloisGroup) (g : Additive H) :
    3 • g = 0 := by
  change g.toMul ^ 3 = 1
  apply Subtype.ext
  exact automorphism_cube g.toMul

instance subgroup_zmodModule (H : Subgroup FullGaloisGroup) :
    Module (ZMod 3) (Additive H) :=
  AddCommGroup.zmodModule (subgroup_three_nsmul H)

private theorem subgroup_characters_three_nsmul (H : Subgroup FullGaloisGroup)
    (χ : AddChar (Additive H) ℂ) : 3 • χ = 0 := by
  ext g
  change χ g ^ 3 = 1
  rw [← χ.map_nsmul_eq_pow, subgroup_three_nsmul]
  exact χ.map_zero_eq_one

instance subgroupCharacters_zmodModule (H : Subgroup FullGaloisGroup) :
    Module (ZMod 3) (AddChar (Additive H) ℂ) :=
  AddCommGroup.zmodModule (subgroup_characters_three_nsmul H)

def relativeRadicand (x : ℚ) (i : Fin 3) : ℚ :=
  BrauerSpectrumSupport.markCube x i.succ / BrauerSpectrumSupport.markCube x 0

theorem relativeRadicand_ne_zero {x : ℚ} (hx : 5 ≤ x) (i : Fin 3) :
    relativeRadicand x i ≠ 0 :=
  div_ne_zero (BrauerSpectrumSupport.markCube_pos hx i.succ).ne'
    (BrauerSpectrumSupport.markCube_pos hx 0).ne'

/-- The actual relative mark characters, with the literal constants retained. -/
def relativeCharacterMap (H : Subgroup FullGaloisGroup) (x : ℚ) (hx : 5 ≤ x) :
    (Fin 3 → ZMod 3) →+ AddChar (Additive H) ℂ where
  toFun v := ∑ i, v i • BrauerSpectrumSupport.radicalCharacter (subgroupAction H)
    (relativeRadicand x i) (relativeRadicand_ne_zero hx i)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem relativeCharacterMap_single (H : Subgroup FullGaloisGroup) (x : ℚ)
    (hx : 5 ≤ x) (i : Fin 3) :
    relativeCharacterMap H x hx (Pi.single i 1) =
      BrauerSpectrumSupport.markRatioCharacter (subgroupAction H) x hx i.succ 0 := by
  rw [BrauerSpectrumSupport.markRatioCharacter_eq_radicalCharacter]
  simp [relativeCharacterMap, relativeRadicand]

theorem zmod_smul_eq_val_nsmul {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    (a : ZMod 3) (m : M) : a • m = a.val • m := by
  calc
    a • m = (a.val : ZMod 3) • m :=
      congrArg (fun r : ZMod 3 => r • m) (ZMod.natCast_zmod_val a).symm
    _ = a.val • m := Nat.cast_smul_eq_nsmul (ZMod 3) a.val m

theorem weightedRadicand_ne_zero {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (c : ι → ZMod 3) :
    weightedRadicand a c ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ha i)

theorem radicalCharacter_weightedRadicand {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (ρ : BrauerSpectrumSupport.KummerAction G)
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (c : ι → ZMod 3) :
    BrauerSpectrumSupport.radicalCharacter ρ (weightedRadicand a c)
      (weightedRadicand_ne_zero a ha c) =
        ∑ i, (c i).val • BrauerSpectrumSupport.radicalCharacter ρ (a i) (ha i) := by
  ext g
  have hm : BrauerSpectrumSupport.radicalPhase ρ (weightedRadicand a c) g =
      ∏ i, BrauerSpectrumSupport.radicalPhase ρ (a i) g ^ (c i).val := by
    simp only [BrauerSpectrumSupport.radicalPhase, generator_weightedRadicand,
      map_prod, map_pow, div_pow, Finset.prod_div_distrib]
  have hc : (BrauerSpectrumSupport.radicalPhase ρ (weightedRadicand a c) g : ℂ) =
      ∏ i, (BrauerSpectrumSupport.radicalPhase ρ (a i) g : ℂ) ^ (c i).val := by
    exact_mod_cast hm
  simpa only [BrauerSpectrumSupport.radicalCharacter_apply,
    AddChar.sum_apply, AddChar.nsmul_apply] using hc

theorem relativeCharacterMap_eq_radicalCharacter (H : Subgroup FullGaloisGroup)
    (x : ℚ) (hx : 5 ≤ x) (v : Fin 3 → ZMod 3) :
    relativeCharacterMap H x hx v =
      BrauerSpectrumSupport.radicalCharacter (subgroupAction H)
        (weightedRadicand (relativeRadicand x) v)
        (weightedRadicand_ne_zero _ (relativeRadicand_ne_zero hx) v) := by
  rw [radicalCharacter_weightedRadicand (subgroupAction H) (relativeRadicand x)
    (relativeRadicand_ne_zero hx) v]
  change (∑ i, v i • BrauerSpectrumSupport.radicalCharacter (subgroupAction H)
    (relativeRadicand x i) (relativeRadicand_ne_zero hx i)) = _
  simp only [zmod_smul_eq_val_nsmul]

theorem relative_root_image_eq (σ τ : FullGaloisGroup) (x : ℚ)
    (hroot : ∀ i : Fin 4, σ (generator (BrauerSpectrumSupport.markCube x i)) =
      τ (generator (BrauerSpectrumSupport.markCube x i))) (i : Fin 3) :
    σ (generator (relativeRadicand x i)) = τ (generator (relativeRadicand x i)) := by
  simp only [relativeRadicand, BrauerSpectrumSupport.generator_div, map_div₀,
    hroot i.succ, hroot 0]

/-- A trivial actual relative character fixes its weighted radical under
every actual automorphism, once the finite action covers all four mark roots. -/
theorem weighted_relative_mem_base_of_character_zero (H : Subgroup FullGaloisGroup)
    (x : ℚ) (hx : 5 ≤ x)
    (hcover : ∀ σ : FullGaloisGroup, ∃ g : Additive H, ∀ i : Fin 4,
      subgroupAction H (Multiplicative.ofAdd g) (generator (BrauerSpectrumSupport.markCube x i)) =
        σ (generator (BrauerSpectrumSupport.markCube x i)))
    (v : Fin 3 → ZMod 3) (hv : relativeCharacterMap H x hx v = 0) :
    generator (weightedRadicand (relativeRadicand x) v) ∈
      (⊥ : IntermediateField K M3) := by
  apply (Conjugation.mem_iff_fixed ⊥ _).mpr
  intro σ _
  obtain ⟨g, hg⟩ := hcover σ
  have hc := congrArg (fun χ : AddChar (Additive H) ℂ => χ g) hv
  rw [relativeCharacterMap_eq_radicalCharacter] at hc
  have hfixed := (BrauerSpectrumSupport.radicalCharacter_eq_one_iff
    (subgroupAction H) _ (weightedRadicand_ne_zero _ (relativeRadicand_ne_zero hx) v) g).mp hc
  have himages : subgroupAction H (Multiplicative.ofAdd g)
      (generator (weightedRadicand (relativeRadicand x) v)) =
        σ (generator (weightedRadicand (relativeRadicand x) v)) := by
    simp only [generator_weightedRadicand, map_prod, map_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [relative_root_image_eq _ σ x hg i]
  exact himages.symm.trans hfixed

/-- The unscaled charges in the same `b,d,c,z` order as the actual word CRT. -/
def rationalCharge (x : ℚ) : Fin 4 → ℚ := ![x + 1, x + 5, x + 10, 3 * x + 1]

def markLeftCharge : Fin 4 → Fin 4 := ![0, 0, 2, 1]
def markRightCharge : Fin 4 → Fin 4 := ![2, 3, 1, 3]

theorem markCube_valuation_eq_charge_sum (p : ℕ) [Fact p.Prime] (hp : 29 < p)
    (x : ℚ) (hx : 5 ≤ x) (k : Fin 4) :
    padicValRat p (BrauerSpectrumSupport.markCube x k) =
      padicValRat p (rationalCharge x (markLeftCharge k)) +
        padicValRat p (rationalCharge x (markRightCharge k)) := by
  have hx0 : 0 < x := by linarith
  have hv (n : ℕ) (hn : 0 < n) (hnp : n < p) : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hn hnp)]
    rfl
  have h2 : padicValRat p (2 : ℚ) = 0 := hv 2 (by decide) (by omega)
  have h3 : padicValRat p (3 : ℚ) = 0 := hv 3 (by decide) (by omega)
  have h5 : padicValRat p (5 : ℚ) = 0 := hv 5 (by decide) (by omega)
  have h7 : padicValRat p (7 : ℚ) = 0 := hv 7 (by decide) (by omega)
  have h4 : padicValRat p (4 : ℚ) = 0 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2, mul_zero]
  have h81 : padicValRat p (81 : ℚ) = 0 := by
    rw [show (81 : ℚ) = 3 ^ 4 by norm_num, padicValRat.pow, h3, mul_zero]
  have h25 : padicValRat p (25 : ℚ) = 0 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, padicValRat.pow, h5, mul_zero]
  have h49 : padicValRat p (49 : ℚ) = 0 := by
    rw [show (49 : ℚ) = 7 ^ 2 by norm_num, padicValRat.pow, h7, mul_zero]
  fin_cases k
  · change padicValRat p (4 * (x + 1) * (x + 10) / 81) =
      padicValRat p (x + 1) + padicValRat p (x + 10)
    rw [padicValRat.div (by positivity) (by norm_num),
      padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by norm_num) (by positivity), h4, h81]
    ring
  · change padicValRat p (3 * (x + 1) * (3 * x + 1)) =
      padicValRat p (x + 1) + padicValRat p (3 * x + 1)
    rw [padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by norm_num) (by positivity), h3]
    ring
  · change padicValRat p (4 * (x + 10) * (x + 5) / 25) =
      padicValRat p (x + 10) + padicValRat p (x + 5)
    rw [padicValRat.div (by positivity) (by norm_num),
      padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by norm_num) (by positivity), h4, h25]
    ring
  · change padicValRat p (3 * (x + 5) * (3 * x + 1) / 49) =
      padicValRat p (x + 5) + padicValRat p (3 * x + 1)
    rw [padicValRat.div (by positivity) (by norm_num),
      padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by norm_num) (by positivity), h3, h49]
    ring

def chargeDirection : Fin 4 → Fin 3 → ZMod 3 :=
  ![![0, -1, -1], ![0, 1, 1], ![-1, 0, -1], ![1, 0, 1]]

theorem relative_valuations_of_private_charge (p : ℕ) [Fact p.Prime] (hp : 29 < p)
    (x : ℚ) (hx : 5 ≤ x) (a : Fin 4)
    (hval : ∀ k : Fin 4, padicValRat p (rationalCharge x k) = if k = a then 1 else 0)
    (i : Fin 3) :
    (padicValRat p (relativeRadicand x i) : ZMod 3) = chargeDirection a i := by
  rw [relativeRadicand,
    padicValRat.div (BrauerSpectrumSupport.markCube_pos hx i.succ).ne'
      (BrauerSpectrumSupport.markCube_pos hx 0).ne',
    markCube_valuation_eq_charge_sum p hp x hx i.succ,
    markCube_valuation_eq_charge_sum p hp x hx 0]
  fin_cases a <;> fin_cases i <;>
    simp only [markLeftCharge, markRightCharge, hval, chargeDirection] <;> decide

theorem mark_valuations_zero_of_charge_valuations_zero
    (p : ℕ) [Fact p.Prime] (hp : 29 < p) (x : ℚ) (hx : 5 ≤ x)
    (hval : ∀ k : Fin 4, padicValRat p (rationalCharge x k) = 0) (k : Fin 4) :
    (padicValRat p (BrauerSpectrumSupport.markCube x k) : ZMod 3) = 0 := by
  rw [markCube_valuation_eq_charge_sum p hp x hx k, hval, hval]
  rfl

/-- The constant projective coordinate is retained over the Eisenstein base. -/
def constantDelta : ℚ := 25 / (81 * 49)

theorem relativeRadicand_delta (x : ℚ) (hx : 5 ≤ x) :
    relativeRadicand x 2 / (relativeRadicand x 0 * relativeRadicand x 1) = constantDelta := by
  have h1 : x + 1 ≠ 0 := by linarith
  have h5 : x + 5 ≠ 0 := by linarith
  have h10 : x + 10 ≠ 0 := by linarith
  have hz : 3 * x + 1 ≠ 0 := by linarith
  dsimp [relativeRadicand, BrauerSpectrumSupport.markCube, constantDelta]
  field_simp [h1, h5, h10, hz]

theorem constantDelta_valuation_five : padicValRat 5 constantDelta = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv (n : ℕ) (hn : ¬5 ∣ n) : padicValRat 5 (n : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
    rfl
  have h3 : padicValRat 5 (3 : ℚ) = 0 := hv 3 (by decide)
  have h7 : padicValRat 5 (7 : ℚ) = 0 := hv 7 (by decide)
  have h5 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (by decide : 1 < 5)
  have h9 : padicValRat 5 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = 3 ^ 2 by norm_num, padicValRat.pow, h3, mul_zero]
  rw [show constantDelta = ((5 : ℚ) / (9 * 7)) ^ 2 by norm_num [constantDelta],
    padicValRat.pow, padicValRat.div (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num),
    h5, h9, h7]
  norm_num

theorem relative_valuation_five_delta (x : ℚ) (hx : 5 ≤ x) :
    (padicValRat 5 (relativeRadicand x 2) : ZMod 3) -
      (padicValRat 5 (relativeRadicand x 0) : ZMod 3) -
        (padicValRat 5 (relativeRadicand x 1) : ZMod 3) = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : padicValRat 5 (relativeRadicand x 2 /
      (relativeRadicand x 0 * relativeRadicand x 1)) = 2 := by
    rw [relativeRadicand_delta x hx, constantDelta_valuation_five]
  rw [padicValRat.div (relativeRadicand_ne_zero hx 2)
    (mul_ne_zero (relativeRadicand_ne_zero hx 0) (relativeRadicand_ne_zero hx 1)),
    padicValRat.mul (relativeRadicand_ne_zero hx 0) (relativeRadicand_ne_zero hx 1)] at h
  have h' : padicValRat 5 (relativeRadicand x 2) - padicValRat 5 (relativeRadicand x 0) -
      padicValRat 5 (relativeRadicand x 1) = 2 := by linear_combination h
  have hc := congrArg (fun z : ℤ => (z : ZMod 3)) h'
  push_cast at hc
  exact hc

/-- Two private variable rows and the literal constant `δ` make the three
relative mark characters independent over the Eisenstein base. -/
theorem relativeCharacterMap_injective_of_valuation_rows
    (H : Subgroup FullGaloisGroup) (x : ℚ) (hx : 5 ≤ x)
    (hcover : ∀ σ : FullGaloisGroup, ∃ g : Additive H, ∀ i : Fin 4,
      subgroupAction H (Multiplicative.ofAdd g) (generator (BrauerSpectrumSupport.markCube x i)) =
        σ (generator (BrauerSpectrumSupport.markCube x i)))
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : ∀ i : Fin 3, (padicValRat p (relativeRadicand x i) : ZMod 3) = ![0, 1, 1] i)
    (hq : ∀ i : Fin 3, (padicValRat q (relativeRadicand x i) : ZMod 3) = ![1, 0, 1] i) :
    Function.Injective (relativeCharacterMap H x hx) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hbase := weighted_relative_mem_base_of_character_zero H x hx hcover v hv
  have hP := valuation_zero_of_generator_mem_base p _ hbase
  rw [weightedRadicand_valuation_mod p _ (relativeRadicand_ne_zero hx) v,
    Fin.sum_univ_three, hp 0, hp 1, hp 2] at hP
  dsimp at hP
  have hD : v 1 + v 2 = 0 := by
    simpa only [mul_zero, mul_one, zero_add] using hP
  have hQ := valuation_zero_of_generator_mem_base q _ hbase
  rw [weightedRadicand_valuation_mod q _ (relativeRadicand_ne_zero hx) v,
    Fin.sum_univ_three, hq 0, hq 1, hq 2] at hQ
  dsimp at hQ
  have hZ : v 0 + v 2 = 0 := by
    simpa only [mul_zero, mul_one, add_zero] using hQ
  have hv0 : v 0 = -v 2 := by linear_combination hZ
  have hv1 : v 1 = -v 2 := by linear_combination hD
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF := valuation_zero_of_generator_mem_base 5 _ hbase
  rw [weightedRadicand_valuation_mod 5 _ (relativeRadicand_ne_zero hx) v,
    Fin.sum_univ_three, hv0, hv1] at hF
  have hδ := relative_valuation_five_delta x hx
  have hmul : v 2 * (2 : ZMod 3) = 0 := by
    calc
      v 2 * 2 = v 2 * ((padicValRat 5 (relativeRadicand x 2) : ZMod 3) -
          (padicValRat 5 (relativeRadicand x 0) : ZMod 3) -
            (padicValRat 5 (relativeRadicand x 1) : ZMod 3)) :=
        congrArg (fun c : ZMod 3 => v 2 * c) hδ.symm
      _ = 0 := by linear_combination hF
  have hv2 : v 2 = 0 := (mul_eq_zero.mp hmul).resolve_right (by decide)
  funext i
  fin_cases i
  · have h0 : v 0 = 0 := hv0.trans (by rw [hv2, neg_zero])
    exact (congrArg v (by decide : (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) = 0)).trans h0
  · have h1 : v 1 = 0 := hv1.trans (by rw [hv2, neg_zero])
    exact (congrArg v (by decide :
      (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ : Fin 3) = 1)).trans h1
  · exact hv2

/-- The actual charge-private panel supplies the two rows used above.
All four charge directions are accepted to match the complete-word CRT API. -/
theorem relativeCharacterMap_injective_of_private_charges
    (H : Subgroup FullGaloisGroup) (x : ℚ) (hx : 5 ≤ x)
    (hcover : ∀ σ : FullGaloisGroup, ∃ g : Additive H, ∀ i : Fin 4,
      subgroupAction H (Multiplicative.ofAdd g) (generator (BrauerSpectrumSupport.markCube x i)) =
        σ (generator (BrauerSpectrumSupport.markCube x i)))
    (hprivate : ∀ a : Fin 4, ∃ p : ℕ, p.Prime ∧ 29 < p ∧
      ∀ k : Fin 4, padicValRat p (rationalCharge x k) = if k = a then 1 else 0) :
    Function.Injective (relativeCharacterMap H x hx) := by
  obtain ⟨p, hp, hp29, hdp⟩ := hprivate 1
  obtain ⟨q, hq, hq29, hzq⟩ := hprivate 3
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  apply relativeCharacterMap_injective_of_valuation_rows H x hx hcover p q
  · intro i
    exact relative_valuations_of_private_charge p hp29 x hx 1 hdp i
  · intro i
    exact relative_valuations_of_private_charge q hq29 x hx 3 hzq i

end Langlands.SeamPrivateRotation

end
