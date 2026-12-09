import Langlands.EisensteinThetaSeries
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Arithmetic tests for the actual Eisenstein cubic character

This module works with the literal radical field and its actual Frobenius
relation.  The first lemmas prove the reduction-to-Frobenius comparison for
any displayed integral cubic residue value.  Constructing a periodic
character and obtaining its values from cubic reciprocity are separate
steps; they are not postulated here.
-/

noncomputable section

namespace Langlands.EisensteinCubicWeight

open Langlands.RadicalField Langlands.EisensteinThetaSeries
open Langlands.DihedralThetaRealization

/-- A root of unity has valuation one in every valuation subring. -/
theorem valuation_eq_one_of_cube_eq_one {F : Type*} [Field F]
    (V : ValuationSubring F) (x : F) (hx : x ^ 3 = 1) : V.valuation x = 1 := by
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ V.valuation x from zero_le)
    (by decide : 3 ≠ 0)).mp
  rw [← map_pow, hx, map_one]

/-- Away from residue characteristic three, two cubic roots of unity with
the same residue are equal. -/
theorem cube_roots_eq_of_valuation_lt_one {F : Type*} [Field F]
    (V : ValuationSubring F) (x y : F) (hx : x ^ 3 = 1) (hy : y ^ 3 = 1)
    (hthree : V.valuation (3 : F) = 1)
    (hclose : V.valuation (x - y) < 1) : x = y := by
  by_contra hne
  have hsum : x ^ 2 + x * y + y ^ 2 = 0 := by
    have h : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
      linear_combination hx - hy
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hid : (x - y) ^ 2 = -3 * x * y := by linear_combination hsum
  have hlt := pow_lt_one₀ (show 0 ≤ V.valuation (x - y) from zero_le)
    hclose (by decide : 2 ≠ 0)
  rw [← map_pow, hid, map_mul, map_mul, V.valuation.map_neg, hthree,
    valuation_eq_one_of_cube_eq_one V x hx, valuation_eq_one_of_cube_eq_one V y hy] at hlt
  norm_num at hlt

/-- A Frobenius power congruence gives the predicted cubic phase modulo the
valuation ideal.  The exponent `3*m+1` is shown rather than hidden. -/
theorem phase_congruent_of_frobenius_power {F : Type*} [Field F]
    (V : ValuationSubring F) (r q image : F) (m : ℕ)
    (hr : r ≠ 0) (hr3 : r ^ 3 = q) (hrval : V.valuation r = 1)
    (hF : V.valuation (image - r ^ (3 * m + 1)) < 1) :
    V.valuation (image / r - q ^ m) < 1 := by
  have hp : r ^ (3 * m + 1) = q ^ m * r := by
    rw [pow_add, pow_one, pow_mul, hr3]
  have he : image / r - q ^ m = (image - r ^ (3 * m + 1)) / r := by
    rw [hp]
    field_simp
  rw [he, map_div₀, hrval, div_one]
  exact hF

/-- The actual Kummer phase at an actual residue Frobenius has the expected
power residue, once the radicand is a valuation unit and the norm exponent
is written as `3*m+1`. -/
theorem actual_phase_congruent_of_residue_frobenius
    (P : Ideal EisensteinInteger) (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (q : ℚ) (hq : q ≠ 0) (m : ℕ) (hN : Ideal.absNorm P = 3 * m + 1)
    (hqval : V.valuation (q : M3) = 1) :
    V.valuation (rationalPhase q (σ.restrictScalars ℚ) - (q : M3) ^ m) < 1 := by
  have hr : generator q ≠ 0 := generator_ne_zero hq
  have hrval : V.valuation (generator q) = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ V.valuation (generator q) from zero_le)
      (by decide : 3 ≠ 0)).mp
    rw [← map_pow, generator_cube, hqval]
  have hrmem : generator q ∈ V := (V.valuation_le_one_iff _).mp hrval.le
  have hf := hF.residue_power (⟨generator q, hrmem⟩ : V)
  rw [hN] at hf
  exact phase_congruent_of_frobenius_power V (generator q) (q : M3) (σ (generator q))
    m hr (generator_cube q) hrval hf

/-- A displayed cubic root with the correct residue is exactly the actual
Kummer character value, not merely congruent to it. -/
theorem actual_frobenius_phase_eq_of_cubic_residue
    (P : Ideal EisensteinInteger) (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (q : ℚ) (hq : q ≠ 0) (m : ℕ) (hN : Ideal.absNorm P = 3 * m + 1)
    (hqval : V.valuation (q : M3) = 1) (hthree : V.valuation (3 : M3) = 1)
    (μ : M3) (hμ : μ ^ 3 = 1) (hres : V.valuation (μ - (q : M3) ^ m) < 1) :
    rationalPhase q (σ.restrictScalars ℚ) = μ := by
  have hphase := actual_phase_congruent_of_residue_frobenius P V σ hF q hq m hN hqval
  have hdiff : V.valuation (rationalPhase q (σ.restrictScalars ℚ) - μ) < 1 := by
    have he : rationalPhase q (σ.restrictScalars ℚ) - μ =
        (rationalPhase q (σ.restrictScalars ℚ) - (q : M3) ^ m) -
          (μ - (q : M3) ^ m) := by ring
    rw [he]
    exact (V.valuation.map_sub _ _).trans_lt (max_lt hphase hres)
  exact cube_roots_eq_of_valuation_lt_one V _ _
    (rationalPhase_cube q hq (σ.restrictScalars ℚ)) hμ hthree hdiff

/-- A rational integer outside the prime ideal is a unit for the actual
valuation appearing in the Frobenius datum. -/
theorem integer_valuation_one_of_not_mem
    (P : Ideal EisensteinInteger) (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (a : ℤ) (ha : (a : EisensteinInteger) ∉ P) : V.valuation (a : M3) = 1 := by
  have hmem : (a : M3) ∈ V := intCast_mem V.toSubring a
  have hle : V.valuation (a : M3) ≤ 1 := (V.valuation_le_one_iff _).mpr hmem
  have hnlt : ¬ V.valuation (a : M3) < 1 := by
    intro h
    apply ha
    apply (hF.liesOver (a : EisensteinInteger)).mp
    simpa using h
  exact le_antisymm hle (le_of_not_gt hnlt)

/-- The Frobenius comparison for a literal integral residue root.  Its
congruence in `P` and the exclusions of `a` and `3` are explicit. -/
theorem actual_frobenius_phase_eq_of_integral_residue
    (P : Ideal EisensteinInteger) (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (a : ℤ) (ha : a ≠ 0) (m : ℕ) (hN : Ideal.absNorm P = 3 * m + 1)
    (haP : (a : EisensteinInteger) ∉ P) (h3P : (3 : EisensteinInteger) ∉ P)
    (μ : EisensteinInteger) (hμ : μ ^ 3 = 1)
    (hres : μ - (a : EisensteinInteger) ^ m ∈ P) :
    rationalPhase (a : ℚ) (σ.restrictScalars ℚ) =
      algebraMap K M3 (μ : K) := by
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hqval : V.valuation ((a : ℚ) : M3) = 1 := by
    simpa using integer_valuation_one_of_not_mem P V σ hF a haP
  have hthree : V.valuation (3 : M3) = 1 := by
    simpa using integer_valuation_one_of_not_mem P V σ hF 3 h3P
  have hμ' : (algebraMap K M3 (μ : K)) ^ 3 = 1 := by
    rw [← map_pow]
    change algebraMap K M3 ((μ ^ 3 : EisensteinInteger) : K) = 1
    rw [hμ]
    simp
  have hres' : V.valuation (algebraMap K M3 (μ : K) - ((a : ℚ) : M3) ^ m) < 1 := by
    have h := (hF.liesOver (μ - (a : EisensteinInteger) ^ m)).mpr hres
    simpa using h
  exact actual_frobenius_phase_eq_of_cubic_residue P V σ hF (a : ℚ) hq m hN
    hqval hthree _ hμ' hres'

/-- The literal cubic character is anticyclotomic: ordinary conjugation
acts on the Eisenstein Galois group by inversion and conjugates the value. -/
theorem actual_cubic_character_anticyclotomic (q : ℚ) (hq : q ≠ 0)
    (σ : EisensteinGaloisGroup) :
    cubicCharacter q hq (Additive.ofMul σ⁻¹) =
      (starRingEnd ℂ) (cubicCharacter q hq (Additive.ofMul σ)) ∧
    ∀ x : M3, conjugation (σ (conjugation x)) = σ⁻¹ x := by
  constructor
  · have hn : ‖cubicCharacter q hq (Additive.ofMul σ)‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _ :
        0 ≤ ‖cubicCharacter q hq (Additive.ofMul σ)‖) (by decide : 3 ≠ 0)).mp
      rw [← norm_pow, cubicCharacter_cube, norm_one]
    change cubicCharacter q hq (-(Additive.ofMul σ)) = _
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hn]
  · exact conjugation_inversion σ

/-- If the radicand has no cube root in the literal Eisenstein base, the
actual cubic character on the full radical Galois group is nontrivial. -/
theorem actual_cubic_character_nontrivial_of_noncube_base (q : ℚ) (hq : q ≠ 0)
    (hnc : ¬ ∃ x : K, x ^ 3 = (q : K)) : cubicCharacter q hq ≠ 0 := by
  intro hχ
  have hfix (σ : EisensteinGaloisGroup) : σ (generator q) = generator q := by
    have hval := congrArg (fun ψ : AddChar (Additive EisensteinGaloisGroup) ℂ =>
      ψ (Additive.ofMul σ)) hχ
    have he : (rationalPhase q (σ.restrictScalars ℚ) : ℂ) = 1 := by
      simpa [cubicCharacter] using hval
    have he' : rationalPhase q (σ.restrictScalars ℚ) = 1 := by exact_mod_cast he
    change σ (generator q) / generator q = 1 at he'
    exact (div_eq_one_iff_eq (generator_ne_zero hq)).mp he'
  have hmem : generator q ∈ (⊥ : IntermediateField K M3) := by
    apply (Langlands.Conjugation.mem_iff_fixed (⊥ : IntermediateField K M3) _).mpr
    intro σ _
    exact hfix σ
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
  apply hnc
  refine ⟨x, ?_⟩
  apply (algebraMap K M3).injective
  rw [map_pow, hx, generator_cube, map_ratCast]

/-- A rational noncube remains a noncube in the quadratic Eisenstein field.
Taking norms reduces a hypothetical root to `t³ = q²`. -/
theorem rational_noncube_remains_noncube_in_eisenstein (q : ℚ) (hq : q ≠ 0)
    (hnc : ¬ ∃ x : ℚ, x ^ 3 = q) : ¬ ∃ x : K, x ^ 3 = (q : K) := by
  rintro ⟨x, hx⟩
  have hdeg : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 3 K]
    rw [Nat.totient_prime (by decide : Nat.Prime 3)]
  let t : ℚ := Algebra.norm ℚ x
  have ht : t ^ 3 = q ^ 2 := by
    have hnorm : Algebra.norm ℚ (q : K) = q ^ 2 := by
      have hcast : (algebraMap ℚ K) q = (q : K) := by simp
      rw [← hcast, Algebra.norm_algebraMap, hdeg]
    have h := congrArg (Algebra.norm ℚ) hx
    rw [map_pow, hnorm] at h
    exact h
  have ht0 : t ≠ 0 := by
    intro h
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero _ hq
    apply hq2
    rw [← ht, h, zero_pow (by decide : 3 ≠ 0)]
  apply hnc
  refine ⟨q / t, ?_⟩
  calc
    (q / t) ^ 3 = q ^ 3 / q ^ 2 := by rw [div_pow, ht]
    _ = q := by field_simp

/-- A noncube rational radicand gives a nontrivial actual cubic character. -/
theorem actual_cubic_character_nontrivial_of_rational_noncube (q : ℚ) (hq : q ≠ 0)
    (hnc : ¬ ∃ x : ℚ, x ^ 3 = q) : cubicCharacter q hq ≠ 0 :=
  actual_cubic_character_nontrivial_of_noncube_base q hq
    (rational_noncube_remains_noncube_in_eisenstein q hq hnc)

/-- A nonzero rational of zero `p`-valuation has numerator and denominator
both prime to `p`; reduction of the fraction is used essentially. -/
theorem rational_num_den_not_dvd_of_valuation_zero (p : ℕ) (hp : p.Prime)
    (q : ℚ) (hq : q ≠ 0) (hval : padicValRat p q = 0) :
    ¬ (p : ℤ) ∣ q.num ∧ ¬ p ∣ q.den := by
  let : Fact p.Prime := ⟨hp⟩
  have hnumne : q.num.natAbs ≠ 0 := by
    exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hv : (multiplicity p q.num.natAbs : ℤ) = (multiplicity p q.den : ℤ) := by
    rw [padicValRat_def p q, padicValInt] at hval
    omega
  have hv' : multiplicity p q.num.natAbs = multiplicity p q.den := by exact_mod_cast hv
  have hcommon (hn : p ∣ q.num.natAbs) (hd : p ∣ q.den) : False := by
    apply hp.not_dvd_one
    rw [← q.reduced.gcd_eq_one]
    exact Nat.dvd_gcd hn hd
  have hn : ¬ p ∣ q.num.natAbs := by
    intro hn
    have hd : ¬ p ∣ q.den := fun hd => hcommon hn hd
    have hd0 := multiplicity_eq_zero_of_not_dvd hd
    have hn1 := one_le_multiplicity_of_dvd hnumne hn
    omega
  have hd : ¬ p ∣ q.den := by
    intro hd
    have hn0 := multiplicity_eq_zero_of_not_dvd hn
    have hd1 := one_le_multiplicity_of_dvd q.den_ne_zero hd
    omega
  exact ⟨fun h => hn (Int.ofNat_dvd_left.mp h), hd⟩

/-- A ratio of 3-adic valuation `-3` has a nonzero integer representative
prime to 3, with the exact rational cube factor exhibited. -/
theorem integer_representative_of_valuation_neg_three (q : ℚ) (hq : q ≠ 0)
    (hval : padicValRat 3 q = -3) :
    ∃ (a : ℤ) (t : ℚ), a ≠ 0 ∧ ¬ (3 : ℤ) ∣ a ∧ t ≠ 0 ∧
      q = (a : ℚ) * t ^ 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hself : padicValRat 3 (3 : ℚ) = 1 := by
    simpa only [Nat.cast_ofNat] using (padicValRat.self (p := 3) (by decide : 1 < 3))
  have h27 : padicValRat 3 (27 : ℚ) = 3 := by
    calc
      padicValRat 3 (27 : ℚ) = padicValRat 3 ((3 : ℚ) ^ 3) := by norm_num
      _ = 3 := by rw [padicValRat.pow, hself]; norm_num
  have hz : 27 * q ≠ 0 := mul_ne_zero (by norm_num) hq
  have hzero : padicValRat 3 (27 * q) = 0 := by
    rw [padicValRat.mul (by norm_num) hq, h27, hval]
    norm_num
  obtain ⟨hnum, hden⟩ := rational_num_den_not_dvd_of_valuation_zero 3
    (by decide) (27 * q) hz hzero
  apply exists_integer_representative_of_scaled_three_units q hnum
  intro h
  exact hden (by exact_mod_cast h)

/-- Frobenius comparison for an actual rational mode, transported through an
explicit rational-cube representative. -/
theorem actual_character_eq_of_integral_residue
    (P : Ideal EisensteinInteger) (V : ValuationSubring M3)
    (σ : EisensteinGaloisGroup) (hF : IsResidueFrobenius P V σ)
    (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha : a ≠ 0) (t : ℚ) (ht : t ≠ 0)
    (hrep : q = (a : ℚ) * t ^ 3) (m : ℕ) (hN : Ideal.absNorm P = 3 * m + 1)
    (haP : (a : EisensteinInteger) ∉ P) (h3P : (3 : EisensteinInteger) ∉ P)
    (μ : EisensteinInteger) (hμ : μ ^ 3 = 1)
    (hres : μ - (a : EisensteinInteger) ^ m ∈ P) :
    cubicCharacter q hq (Additive.ofMul σ) = ((μ : K) : ℂ) := by
  rw [cubicCharacter_eq_integer_representative q hq a ha t ht hrep]
  change (rationalPhase (a : ℚ) (σ.restrictScalars ℚ) : ℂ) = ((μ : K) : ℂ)
  rw [actual_frobenius_phase_eq_of_integral_residue P V σ hF a ha m hN haP h3P μ hμ hres]
  rfl

end Langlands.EisensteinCubicWeight

end
