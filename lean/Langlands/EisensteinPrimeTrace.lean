import Langlands.EisensteinResidueDatum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Prime traces of the actual reciprocal cubic weight

At a split good rational prime the two reciprocal cubic weights have sum
equal to the number of roots of the actual cubic polynomial minus one.
The finite-field comparison is proved here, rather than included as a field
of the residue datum.
-/

noncomputable section

open scoped Classical ComplexConjugate

namespace Langlands.EisensteinPrimeTrace

open Langlands.RadicalField Langlands.EisensteinThetaSeries
open Langlands.EisensteinResidueDatum Langlands.EisensteinCubicReciprocity

/-- In a finite cyclic group, the image of a divisor power map is the
kernel of the complementary power map. -/
theorem cyclic_pow_range_eq_ker {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (d : ℕ) (hd : d ∣ Nat.card G) :
    (powMonoidHom d : G →* G).range = (powMonoidHom (Nat.card G / d) : G →* G).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro x ⟨y, rfl⟩
    change (y ^ d) ^ (Nat.card G / d) = 1
    rw [← pow_mul, Nat.mul_div_cancel' hd, pow_card_eq_one']
  · rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range,
      Nat.gcd_eq_right hd, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]

theorem cyclic_exists_pow_eq_iff {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    (d : ℕ) (hd : d ∣ Nat.card G) (x : G) :
    (∃ y : G, y ^ d = x) ↔ x ^ (Nat.card G / d) = 1 := by
  change x ∈ (powMonoidHom d : G →* G).range ↔
    x ∈ (powMonoidHom (Nat.card G / d) : G →* G).ker
  rw [cyclic_pow_range_eq_ker d hd]

def cubeRootsEquivUnits {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    {y : F // y ^ 3 = x} ≃ {y : Fˣ // y ^ 3 = Units.mk0 x hx} where
  toFun y := ⟨Units.mk0 y.1 (by intro h; apply hx; rw [← y.2, h]; norm_num), by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using y.2⟩
  invFun y := ⟨(y.1 : F), by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg (Units.val) y.2⟩
  left_inv y := Subtype.ext rfl
  right_inv y := Subtype.ext (Units.ext rfl)

theorem field_exists_cube_iff {F : Type*} [Field F] [Fintype F]
    (hd : 3 ∣ Fintype.card F - 1) (x : F) (hx : x ≠ 0) :
    (∃ y : F, y ^ 3 = x) ↔ x ^ ((Fintype.card F - 1) / 3) = 1 := by
  have hu : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hd' : 3 ∣ Nat.card Fˣ := by rw [hu]; exact hd
  have he := cyclic_exists_pow_eq_iff 3 hd' (Units.mk0 x hx)
  rw [hu] at he
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by intro h; apply hx; rw [← hy, h]; norm_num
    have hh := he.mp ⟨Units.mk0 y hy0, by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hy⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      congrArg Units.val hh
  · intro hxpow
    obtain ⟨y, hy⟩ := he.mpr (by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using hxpow)
    refine ⟨(y : F), ?_⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hy

theorem field_cube_root_card {F : Type*} [Field F] [Fintype F]
    (hd : 3 ∣ Fintype.card F - 1) (x : F) (hx : x ≠ 0) :
    Nat.card {y : F // y ^ 3 = x} =
      if x ^ ((Fintype.card F - 1) / 3) = 1 then 3 else 0 := by
  split_ifs with h
  · obtain ⟨y, hy⟩ := (field_exists_cube_iff hd x hx).mpr h
    have hy0 : y ≠ 0 := by intro hz; apply hx; rw [← hy, hz]; norm_num
    let v : Fˣ := Units.mk0 y hy0
    have hv : v ^ 3 = Units.mk0 x hx := by
      apply Units.ext
      simpa only [v, Units.val_pow_eq_pow_val, Units.val_mk0] using hy
    let e := (cubeRootsEquivUnits x hx).trans
      ((Equiv.subtypeEquivRight (fun z : Fˣ => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, powMonoidHom_apply, hv])).trans
        ((powMonoidHom 3 : Fˣ →* Fˣ).fiberEquivKer v))
    calc
      _ = Nat.card (powMonoidHom 3 : Fˣ →* Fˣ).ker := Nat.card_congr e
      _ = (Nat.card Fˣ).gcd 3 := IsCyclic.card_powMonoidHom_ker Fˣ 3
      _ = 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.gcd_eq_right hd]
  · have he : ¬ ∃ y : F, y ^ 3 = x := (field_exists_cube_iff hd x hx).not.mpr h
    have : IsEmpty {y : F // y ^ 3 = x} := ⟨fun y => he ⟨y.1, y.2⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero

theorem cubicRootCount_intCast (a : ℤ) (p : ℕ) (hp : p.Prime) :
    cubicRootCount (a : ℚ) p hp = Nat.card {x : ZMod p // x ^ 3 = (a : ZMod p)} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  simp only [cubicRootCount, Rat.den_intCast, Rat.num_intCast, Nat.cast_one, one_mul]
  exact (Fintype.card_subtype _).symm

theorem cubic_trace_eq (z : ℂ) (hz : z ^ 3 = 1) :
    z + conj z = if z = 1 then 2 else -1 := by
  by_cases h1 : z = 1
  · norm_num [h1]
  · rw [if_neg h1]
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
    have hnorm := Complex.norm_eq_one_of_pow_eq_one hz (by decide : 3 ≠ 0)
    have hbar : conj z = z ^ 2 := by
      apply mul_left_cancel₀ hz0
      rw [← Complex.inv_eq_conj hnorm, mul_inv_cancel₀ hz0]
      linear_combination -hz
    have hrel : z ^ 2 + z + 1 = 0 := by
      have hprod : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h1)
    rw [hbar]
    linear_combination hrel

/-- The prime residue symbol over the actual Eisenstein integers detects
the roots in the actual rational finite field.  A prime norm supplies the
canonical residue-field identification. -/
theorem primeSymbol_trace (P : Ideal O) [P.IsMaximal] (p : ℕ) (hp : p.Prime)
    (hN : Ideal.absNorm P = p) (hp3 : p.Coprime 3) (a : ℤ) (haP : (a : O) ∉ P) :
    complexEmbedding (Ideal.powerResidueSymbol P 3 (Ideal.Quotient.mk P (a : O))) +
      conj (complexEmbedding (Ideal.powerResidueSymbol P 3 (Ideal.Quotient.mk P (a : O)))) =
        (cubicRootCount (a : ℚ) p hp : ℂ) - 1 := by
  let _ := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (O ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
    exact hN
  let e : ZMod p ≃+* (O ⧸ P) := ZMod.ringEquivOfPrime (O ⧸ P) hp hcard
  have hae : e (a : ZMod p) = Ideal.Quotient.mk P (a : O) := by
    simp only [map_intCast]
  have ha0 : Ideal.Quotient.mk P (a : O) ≠ 0 := by
    intro h
    exact haP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have haZ : (a : ZMod p) ≠ 0 := by
    intro h
    apply ha0
    rw [← hae, h, map_zero]
  have hcop : (Ideal.absNorm P).Coprime 3 := by rw [hN]; exact hp3
  have hdiv : 3 ∣ p - 1 := by
    rw [← hN]
    exact NumberField.dvd_absNorm_sub_one hcop
  let μ : O := Ideal.powerResidueSymbol P 3 (Ideal.Quotient.mk P (a : O))
  let z : ℂ := complexEmbedding μ
  have hz : z ^ 3 = 1 := by
    have he := congrArg complexEmbedding (Ideal.powerResidueSymbol_pow_eq_one hcop ha0)
    simpa only [map_pow, map_one] using he
  have hz1 : z = 1 ↔ μ = 1 := by
    change complexEmbedding μ = 1 ↔ μ = 1
    constructor
    · intro h
      apply complexEmbedding_injective
      simpa only [map_one] using h
    · intro h
      rw [h, map_one]
  have hμ1 : μ = 1 ↔ (Ideal.Quotient.mk P (a : O)) ^ ((p - 1) / 3) = 1 := by
    dsimp [μ]
    rw [Ideal.powerResidueSymbol_eq_iff hcop ha0 (one_pow 3), hN, map_one]
    exact eq_comm
  have he1 : (Ideal.Quotient.mk P (a : O)) ^ ((p - 1) / 3) = 1 ↔
      (a : ZMod p) ^ ((p - 1) / 3) = 1 := by
    rw [← hae, ← map_pow, ← map_one e]
    exact e.injective.eq_iff
  have hchar : z = 1 ↔ (a : ZMod p) ^ ((p - 1) / 3) = 1 := hz1.trans (hμ1.trans he1)
  have hcount : cubicRootCount (a : ℚ) p hp =
      if (a : ZMod p) ^ ((p - 1) / 3) = 1 then 3 else 0 := by
    rw [cubicRootCount_intCast]
    have he := field_cube_root_card (F := ZMod p) (by simpa only [ZMod.card] using hdiv)
      (a : ZMod p) haZ
    simpa only [ZMod.card] using he
  change z + conj z = _
  rw [cubic_trace_eq z hz, hcount]
  by_cases h : z = 1
  · rw [if_pos h, if_pos (hchar.mp h)]
    norm_num
  · rw [if_neg h, if_neg (hchar.not.mp h)]
    norm_num

/-- Primary normalization changes the generator, while reciprocity recovers
the prime symbol at its unchanged principal ideal. -/
theorem reciprocalWeight_eq_primeSymbolIdeal (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (π : O) (hπ : Prime π) (h3 : (3 : O) ∉ Ideal.span {π}) :
    reciprocalWeight a π = complexEmbedding
      (Ideal.powerResidueSymbolIdeal (Ideal.span {π}) 3 (Ideal.Quotient.mk _ (a : O))) := by
  have hx : ¬ lambda ∣ π := by
    intro hd
    have hassoc : Associated lambda π :=
      (lambda_prime.irreducible.dvd_irreducible_iff_associated hπ.irreducible).mp hd
    exact h3 (Ideal.mem_span_singleton.mpr (hassoc.symm.dvd.trans lambda_dvd_three))
  let γ : O := normalizedPrimary π hx
  have hγp : Prime γ := by
    change Prime ((primaryUnit π hx : O) * π)
    exact (prime_isUnit_mul (primaryUnit π hx).isUnit).mpr hπ
  have hγideal : Ideal.span {γ} = Ideal.span {π} := by
    dsimp [γ, normalizedPrimary]
    rw [← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr (primaryUnit π hx).isUnit, Ideal.top_mul]
  rw [reciprocalWeight, dif_pos hx]
  apply congrArg complexEmbedding
  have he := (actual_cubic_reciprocity_integer
    (normalizedPrimary_isPrimary π hx) hγp ha3).symm
  rwa [hγideal] at he

theorem reciprocalWeight_prime_trace (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (π : O) (hπ : Prime π) (p : ℕ) (hp : p.Prime)
    (hN : Ideal.absNorm (Ideal.span {π}) = p) (hcop : IsCoprime (p : ℤ) (3 * a)) :
    reciprocalWeight a π + conj (reciprocalWeight a π) =
      (cubicRootCount (a : ℚ) p hp : ℂ) - 1 := by
  have : (Ideal.span {π}).IsMaximal :=
    ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ).isMaximal (by simpa using hπ.ne_zero)
  have hp3 : p.Coprime 3 := Nat.isCoprime_iff_coprime.mp hcop.of_mul_right_left
  have h3 : (3 : O) ∉ Ideal.span {π} :=
    Ideal.natCast_notMem_of_coprime_absNorm Ideal.IsPrime.ne_top' (by
      rw [hN]
      exact hp3.symm)
  have haP : (a : O) ∉ Ideal.span {π} := by
    have hpaZ : IsCoprime (p : ℤ) a := hcop.of_mul_right_right
    have hpa : IsCoprime (p : O) (a : O) := by
      simpa only [Int.cast_natCast] using hpaZ.intCast (R := O)
    have hpP : (p : O) ∈ Ideal.span {π} := by
      simpa only [hN] using Ideal.absNorm_mem (Ideal.span {π})
    intro ha
    obtain ⟨r, s, hrs⟩ := hpa
    have h1 : (1 : O) ∈ Ideal.span {π} := by
      rw [← hrs]
      exact (Ideal.span {π}).add_mem
        ((Ideal.span {π}).mul_mem_left r hpP) ((Ideal.span {π}).mul_mem_left s ha)
    exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one _).mpr h1)
  simpa only [reciprocalWeight_eq_primeSymbolIdeal a ha3 π hπ h3,
    Ideal.powerResidueSymbolIdeal_of_isMaximal] using
      primeSymbol_trace (Ideal.span {π}) p hp hN hp3 a haP

theorem finiteWeight_prime_trace (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (u : ℤ × ℤ) (hπ : Prime (integerPoint u)) (p : ℕ) (hp : p.Prime)
    (hN : Ideal.absNorm (Ideal.span {integerPoint u}) = p)
    (hcop : IsCoprime (p : ℤ) (3 * a)) :
    residueWeight (modulus a) (finiteWeight a) u +
      conj (residueWeight (modulus a) (finiteWeight a) u) =
        (cubicRootCount (a : ℚ) p hp : ℂ) - 1 := by
  have ha : a ≠ 0 := by intro h; apply ha3; simp [h]
  rw [residueWeight_finiteWeight a ha]
  exact reciprocalWeight_prime_trace a ha3 (integerPoint u) hπ p hp hN hcop

theorem datum_prime_trace (q : ℚ) (hq : q ≠ 0) (a : ℤ) (ha3 : ¬ (3 : ℤ) ∣ a)
    (t : ℚ) (ht : t ≠ 0) (hrep : q = (a : ℚ) * t ^ 3)
    (u : ℤ × ℤ) (hπ : Prime (integerPoint u)) (p : ℕ) (hp : p.Prime)
    (hN : Ideal.absNorm (Ideal.span {integerPoint u}) = p)
    (hcop : IsCoprime (p : ℤ) (3 * a)) :
    (datum q hq a ha3 t ht hrep).liftedWeight u +
      conj ((datum q hq a ha3 t ht hrep).liftedWeight u) =
        (cubicRootCount (a : ℚ) p hp : ℂ) - 1 :=
  finiteWeight_prime_trace a ha3 u hπ p hp hN hcop

end Langlands.EisensteinPrimeTrace
