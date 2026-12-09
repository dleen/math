import Langlands.Conjugation
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Basic

/-!
# The literal Eisenstein rational-cubic field inside `ℂ`

The base is exactly `ℚ(Cell.complexZeta)`. The extension is generated over
that base by the real cube roots of all rational numbers. Ordinary complex
conjugation is restricted to the resulting subfield. No torsion inventory or
chronological division is an input to this construction.
-/

noncomputable section

namespace Langlands.RadicalField

open Polynomial IntermediateField
open scoped Classical

/-- The concrete Eisenstein subfield `ℚ(ζ₃)` of the complex numbers. -/
def eisenstein : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Cell.complexZeta}

abbrev K : Type := ↥eisenstein

theorem complexZeta_mem : Cell.complexZeta ∈ eisenstein :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

def baseZeta : K := ⟨Cell.complexZeta, complexZeta_mem⟩

/-- The real cube root, including negative rational radicands. -/
def realRationalCubeRoot (q : ℚ) : ℝ :=
  if 0 ≤ (q : ℝ) then Cell.positiveCubeRoot q else -Cell.positiveCubeRoot (-(q : ℝ))

theorem realRationalCubeRoot_cube (q : ℚ) : realRationalCubeRoot q ^ 3 = (q : ℝ) := by
  unfold realRationalCubeRoot
  split_ifs with hq
  · exact Cell.positiveCubeRoot_cube hq
  · have hneg : 0 ≤ -(q : ℝ) := le_of_lt (neg_pos.mpr (lt_of_not_ge hq))
    calc
      (-Cell.positiveCubeRoot (-(q : ℝ))) ^ 3 =
          -(Cell.positiveCubeRoot (-(q : ℝ)) ^ 3) := by ring
      _ = (q : ℝ) := by rw [Cell.positiveCubeRoot_cube hneg]; ring

def rationalRadical (q : ℚ) : ℂ := (realRationalCubeRoot q : ℂ)

theorem rationalRadical_cube (q : ℚ) : rationalRadical q ^ 3 = (q : ℂ) := by
  unfold rationalRadical
  exact_mod_cast realRationalCubeRoot_cube q

theorem rationalRadical_real (q : ℚ) : (starRingEnd ℂ) (rationalRadical q) = rationalRadical q :=
  Complex.conj_ofReal _

/-- The literal rational-cubic compositum over the concrete Eisenstein base. -/
def radicals : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range rationalRadical)

abbrev M3 : Type := ↥radicals

theorem rationalRadical_mem (q : ℚ) : rationalRadical q ∈ radicals :=
  IntermediateField.subset_adjoin K _ (Set.mem_range_self q)

def generator (q : ℚ) : M3 := ⟨rationalRadical q, rationalRadical_mem q⟩

@[simp]
theorem coe_generator (q : ℚ) : (generator q : ℂ) = rationalRadical q := rfl

theorem generator_cube (q : ℚ) : generator q ^ 3 = (q : M3) := by
  apply Subtype.ext
  exact rationalRadical_cube q

def zeta : M3 := algebraMap K M3 baseZeta

@[simp]
theorem coe_zeta : (zeta : ℂ) = Cell.complexZeta := rfl

theorem zeta_relation : zeta ^ 2 + zeta + 1 = 0 := by
  apply Subtype.ext
  exact Cell.complexZeta_relation

theorem primitive_of_relation {F : Type*} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : IsPrimitiveRoot ζ 3 := by
  have hz3 := Cell.zeta_cube ζ hζ
  have hz1 := Cell.zeta_ne_one ζ hζ
  apply IsPrimitiveRoot.mk_of_lt ζ (by decide) hz3
  intro n hn hn3
  have hn' : n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl | rfl
  · simpa only [pow_one] using hz1
  · intro hz2
    apply hz1
    calc
      ζ = ζ ^ 3 * ζ := by rw [hz3, one_mul]
      _ = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hz2]; ring

theorem zeta_primitive : IsPrimitiveRoot zeta 3 := primitive_of_relation zeta zeta_relation

theorem baseZeta_primitive : IsPrimitiveRoot baseZeta 3 := by
  apply primitive_of_relation
  apply Subtype.ext
  exact Cell.complexZeta_relation

/-- The base-field inclusion is the literal inclusion of complex subfields. -/
theorem eisenstein_le_radicals {x : ℂ} (hx : x ∈ eisenstein) : x ∈ radicals :=
  radicals.algebraMap_mem (⟨x, hx⟩ : K)

@[simp]
theorem coe_base_inclusion (a : K) : ((algebraMap K M3 a : M3) : ℂ) = (a : ℂ) := rfl

theorem conjugate_mem_eisenstein {x : ℂ} (hx : x ∈ eisenstein) :
    (starRingEnd ℂ) x ∈ eisenstein := by
  refine IntermediateField.adjoin_induction (F := ℚ) (s := {Cell.complexZeta})
    (motive := fun x _ => (starRingEnd ℂ) x ∈ eisenstein) ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [Cell.conj_complexZeta]
    exact eisenstein.pow_mem complexZeta_mem 2
  · intro q
    change (starRingEnd ℂ) (q : ℂ) ∈ eisenstein
    rw [map_ratCast]
    exact eisenstein.algebraMap_mem q
  · intro x y _ _ hx hy
    rw [map_add]
    exact eisenstein.add_mem hx hy
  · intro x _ hx
    rw [map_inv₀]
    exact eisenstein.inv_mem hx
  · intro x y _ _ hx hy
    rw [map_mul]
    exact eisenstein.mul_mem hx hy

theorem conjugate_mem_radicals {x : ℂ} (hx : x ∈ radicals) : (starRingEnd ℂ) x ∈ radicals := by
  refine IntermediateField.adjoin_induction (F := K) (s := Set.range rationalRadical)
    (motive := fun x _ => (starRingEnd ℂ) x ∈ radicals) ?_ ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨q, rfl⟩ := hx
    rw [rationalRadical_real]
    exact rationalRadical_mem q
  · intro a
    exact radicals.algebraMap_mem ⟨(starRingEnd ℂ) (a : ℂ), conjugate_mem_eisenstein a.property⟩
  · intro x y _ _ hx hy
    rw [map_add]
    exact radicals.add_mem hx hy
  · intro x _ hx
    rw [map_inv₀]
    exact radicals.inv_mem hx
  · intro x y _ _ hx hy
    rw [map_mul]
    exact radicals.mul_mem hx hy

/-- Ordinary complex conjugation restricted to the literal radical subfield. -/
def conjugation : M3 ≃+* M3 where
  toFun x := ⟨(starRingEnd ℂ) (x : ℂ), conjugate_mem_radicals x.property⟩
  invFun x := ⟨(starRingEnd ℂ) (x : ℂ), conjugate_mem_radicals x.property⟩
  left_inv x := Subtype.ext (star_star (x : ℂ))
  right_inv x := Subtype.ext (star_star (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))

@[simp]
theorem coe_conjugation (x : M3) : (conjugation x : ℂ) = (starRingEnd ℂ) (x : ℂ) := rfl

theorem conjugation_involutive (x : M3) : conjugation (conjugation x) = x :=
  conjugation.left_inv x

theorem conjugation_generator (q : ℚ) : conjugation (generator q) = generator q :=
  Subtype.ext (rationalRadical_real q)

theorem conjugation_zeta : conjugation zeta = zeta ^ 2 :=
  Subtype.ext Cell.conj_complexZeta

theorem conjugation_base_stable (a : K) :
    conjugation (algebraMap K M3 a) ∈ (⊥ : IntermediateField K M3) := by
  apply IntermediateField.mem_bot.mpr
  refine ⟨⟨(starRingEnd ℂ) (a : ℂ), conjugate_mem_eisenstein a.property⟩, ?_⟩
  rfl

set_option maxHeartbeats 800000 in
/-- The displayed real radical generators generate this exact subfield. -/
theorem generators_generate : IntermediateField.adjoin K (Set.range generator) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  refine IntermediateField.adjoin_induction (F := K) (s := Set.range rationalRadical)
    (motive := fun z hz => (⟨z, hz⟩ : M3) ∈ IntermediateField.adjoin K (Set.range generator))
    ?_ ?_ ?_ ?_ ?_ x.property
  · intro z hz
    obtain ⟨q, rfl⟩ := hz
    exact IntermediateField.subset_adjoin K _ (Set.mem_range_self q)
  · intro a
    exact (IntermediateField.adjoin K (Set.range generator)).algebraMap_mem a
  · intro a b _ _ ha hb
    exact (IntermediateField.adjoin K (Set.range generator)).add_mem ha hb
  · intro a _ ha
    exact (IntermediateField.adjoin K (Set.range generator)).inv_mem ha
  · intro a b _ _ ha hb
    exact (IntermediateField.adjoin K (Set.range generator)).mul_mem ha hb

/-- All fields in the previously checked presentation are now supplied by literal subfields of ℂ. -/
def presentation : Conjugation.RealCubicPresentation K M3 where
  c := conjugation
  involutive := conjugation_involutive
  base_stable := conjugation_base_stable
  zeta := zeta
  zeta_relation := zeta_relation
  zeta_base := IntermediateField.mem_bot.mpr ⟨baseZeta, rfl⟩
  conjugate_zeta := conjugation_zeta
  generators := Set.range generator
  generated := generators_generate
  generators_real := by rintro _ ⟨q, rfl⟩; exact conjugation_generator q
  generators_cubic := by
    rintro _ ⟨q, rfl⟩
    rw [generator_cube]
    exact IntermediateField.mem_bot.mpr ⟨(q : K), map_ratCast _ q⟩

/-- R1 for the actual rational-cubic compositum. -/
theorem conjugation_inversion (g : M3 ≃ₐ[K] M3) (x : M3) :
    conjugation (g (conjugation x)) = g.symm x :=
  Conjugation.inversion presentation g x

/-- Every radical has its literal monic cubic over the concrete base. -/
def cubicPolynomial (q : ℚ) : K[X] := X ^ 3 - C (q : K)

theorem cubicPolynomial_monic (q : ℚ) : (cubicPolynomial q).Monic :=
  monic_X_pow_sub_C _ (by decide)

theorem cubicPolynomial_aeval (q : ℚ) : aeval (rationalRadical q) (cubicPolynomial q) = 0 := by
  simp [cubicPolynomial, rationalRadical_cube]

theorem rationalRadical_integral (q : ℚ) : IsIntegral K (rationalRadical q) :=
  ⟨cubicPolynomial q, cubicPolynomial_monic q, cubicPolynomial_aeval q⟩

theorem cubicPolynomial_splits (q : ℚ) :
    ((cubicPolynomial q).map (algebraMap K M3)).Splits := by
  simpa only [cubicPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, map_ratCast] using
    X_pow_sub_C_splits_of_isPrimitiveRoot zeta_primitive (generator_cube q)

theorem radical_minpoly_splits (q : ℚ) :
    ((minpoly K (rationalRadical q)).map (algebraMap K M3)).Splits := by
  apply (cubicPolynomial_splits q).of_dvd
    (Polynomial.map_ne_zero (cubicPolynomial_monic q).ne_zero)
  exact Polynomial.map_dvd _ (minpoly.dvd K (rationalRadical q) (cubicPolynomial_aeval q))

instance radicalField_isAlgebraic : Algebra.IsAlgebraic K M3 :=
  IntermediateField.isAlgebraic_adjoin (by
    rintro _ ⟨q, rfl⟩
    exact rationalRadical_integral q)

/-- Normality is proved inside this exact radical compositum, without adjoining any more roots. -/
instance radicalField_normal : Normal K M3 where
  toIsAlgebraic := inferInstance
  splits' x := by
    rw [IntermediateField.minpoly_eq]
    exact IntermediateField.splits_of_mem_adjoin (F := K) (K := ℂ)
      (fun y hy => by
        obtain ⟨q, rfl⟩ := hy
        exact ⟨rationalRadical_integral q, radical_minpoly_splits q⟩) x.property

/-- The literal rational-cubic compositum is Galois over the literal Eisenstein base. -/
instance radicalField_isGalois : IsGalois K M3 where
  to_isSeparable := inferInstance
  to_normal := inferInstance

/-- Every intermediate field of this actual extension is stable under ordinary conjugation. -/
theorem intermediateField_conjugation_stable (L : IntermediateField K M3)
    {x : M3} (hx : x ∈ L) : conjugation x ∈ L :=
  Conjugation.intermediateField_conjugation_stable presentation L hx

/-- Literal R3 for the actual `E₆(M₃)` and the actual CM endomorphism. -/
theorem literal_point_return (L : IntermediateField K M3)
    (Q Z : Conjugation.E6Point M3) (hQ : Conjugation.DefinedOver L Q)
    (hQanti : Cell.conjugateHom conjugation Q = -Q)
    (hZ : Cell.cmJHom zeta zeta_relation Z = Q) : Conjugation.DefinedOver L Z :=
  Conjugation.literal_point_return presentation L Q Z hQ hQanti hZ

/-- Literal R6 for this same concrete extension; the base norm condition remains essential. -/
theorem cube_return (L : IntermediateField K M3) (β : M3) (hβ : β ∈ L)
    (hnorm : Conjugation.HasCubeRootIn L (β * conjugation β)) :
    Cell.HasCubeRoot β ↔ Conjugation.HasCubeRootIn L β :=
  Conjugation.cube_return presentation L β hβ hnorm

/-- The real-point field equality is now an unconditional theorem about this actual extension. -/
theorem pointField_J_eq (Z : Conjugation.E6Point M3)
    (hreal : Cell.conjugateHom conjugation Z = Z) :
    Conjugation.pointField (K := K) (Cell.cmJHom zeta zeta_relation Z) =
      Conjugation.pointField (K := K) Z :=
  Conjugation.pointField_J_eq presentation Z hreal

theorem realRationalCubeRoot_mul (q r : ℚ) :
    realRationalCubeRoot (q * r) = realRationalCubeRoot q * realRationalCubeRoot r := by
  apply (show Odd (3 : ℕ) by decide).pow_injective
  simp only [mul_pow, realRationalCubeRoot_cube, Rat.cast_mul]

theorem rationalRadical_mul (q r : ℚ) :
    rationalRadical (q * r) = rationalRadical q * rationalRadical r := by
  unfold rationalRadical
  exact_mod_cast realRationalCubeRoot_mul q r

theorem generator_mul (q r : ℚ) : generator (q * r) = generator q * generator r :=
  Subtype.ext (rationalRadical_mul q r)

/-- On nonnegative inputs these are exactly the positive real branches used in `Cell`. -/
theorem coe_generator_of_nonneg (q : ℚ) (hq : 0 ≤ q) :
    (generator q : ℂ) = (Cell.positiveCubeRoot (q : ℝ) : ℂ) := by
  have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  simp only [coe_generator, rationalRadical, realRationalCubeRoot, if_pos hqR]

/-- The paid small field `F₂=k(∛2)`, inside the same `M₃`. -/
def F2 : IntermediateField K M3 := IntermediateField.adjoin K {generator 2}

theorem generator_four_eq : generator 4 = generator 2 ^ 2 := by
  calc
    generator 4 = generator (2 * 2) := by norm_num
    _ = generator 2 * generator 2 := generator_mul 2 2
    _ = generator 2 ^ 2 := by ring

theorem generator_four_mem_F2 : generator 4 ∈ F2 := by
  rw [generator_four_eq]
  exact F2.pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) 2

theorem source_difference (q : ℚ) : generator (q + 1) ^ 3 - generator q ^ 3 = 1 := by
  simp only [generator_cube, Rat.cast_add, Rat.cast_one]
  ring

/-- The original literal source cell, now a point of the actual `E₆(M₃)`. -/
def sourceCell (q : ℚ) : Conjugation.E6Point M3 :=
  Cell.sourcePoint (generator 4) (1 + 2 * zeta) (generator (q + 1)) (generator q)
    (generator_cube 4) (Cell.eisenstein_square zeta zeta_relation) (source_difference q)

/-- The compact mark with its literal real cube root of `4q(q+1)`. -/
def compactCell (q : ℚ) : Conjugation.E6Point M3 :=
  Cell.compactPoint (q : M3) (generator (4 * q * (q + 1))) (by
    simp only [generator_cube, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one])

theorem sourceCell_image (q : ℚ) :
    -Cell.cmJHom zeta zeta_relation (sourceCell q) = compactCell q := by
  have hm := Cell.neg_cmJ_sourcePoint zeta (generator 4) (generator (q + 1)) (generator q)
    zeta_relation (generator_cube 4) (source_difference q)
  change -Cell.cmJHom zeta zeta_relation (sourceCell q) = _ at hm
  rw [hm]
  simp only [Cell.compactPoint, compactCell, Cell.point,
    WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · rw [← generator_mul, ← generator_mul]
    congr 1
    ring
  · rw [generator_cube]

theorem conjugation_J : conjugation (1 + 2 * zeta) = -(1 + 2 * zeta) := by
  simp only [map_add, map_one, map_mul, map_ofNat, conjugation_zeta]
  linear_combination 2 * zeta_relation

theorem sourceCell_antireal (q : ℚ) : Cell.conjugateHom conjugation (sourceCell q) = -sourceCell q := by
  change Cell.conjugate conjugation (sourceCell q) = -sourceCell q
  unfold sourceCell
  apply Cell.conjugate_sourcePoint
  · exact conjugation_generator 4
  · exact conjugation_J
  · exact conjugation_generator (q + 1)
  · exact conjugation_generator q

/-- An actual J-preimage of the original source cell returns to its coordinate field. -/
theorem sourceCell_division_return (L : IntermediateField K M3) (q : ℚ)
    (hq : Conjugation.DefinedOver L (sourceCell q)) (Z : Conjugation.E6Point M3)
    (hZ : Cell.cmJHom zeta zeta_relation Z = sourceCell q) : Conjugation.DefinedOver L Z :=
  literal_point_return L (sourceCell q) Z hq (sourceCell_antireal q) hZ

/-- The literal shifted-root field `S=k(∛(q+1))`. -/
def shiftedField (q : ℚ) : IntermediateField K M3 :=
  IntermediateField.adjoin K {generator (q + 1)}

def sourceScalar (q : ℚ) : M3 := Cell.shiftedScalar zeta (generator (q + 1))

theorem shifted_root_mem (q : ℚ) : generator (q + 1) ∈ shiftedField q :=
  IntermediateField.subset_adjoin K _ (Set.mem_singleton _)

theorem sourceScalar_mem (q : ℚ) : sourceScalar q ∈ shiftedField q := by
  have hz : zeta ∈ shiftedField q := (bot_le : (⊥ : IntermediateField K M3) ≤ shiftedField q)
    presentation.zeta_base
  unfold sourceScalar Cell.shiftedScalar
  exact (shiftedField q).mul_mem
    ((shiftedField q).pow_mem ((shiftedField q).sub_mem (shifted_root_mem q) hz) 2)
    ((shiftedField q).sub_mem (shifted_root_mem q) ((shiftedField q).pow_mem hz 2))

theorem sourceScalar_norm_cube (q : ℚ) :
    Conjugation.HasCubeRootIn (shiftedField q) (sourceScalar q * conjugation (sourceScalar q)) := by
  let t := generator (q + 1)
  refine ⟨t ^ 2 + t + 1, ?_, ?_⟩
  · exact (shiftedField q).add_mem
      ((shiftedField q).add_mem ((shiftedField q).pow_mem (shifted_root_mem q) 2)
        (shifted_root_mem q)) (shiftedField q).one_mem
  · exact (Cell.shiftedScalar_norm conjugation zeta t zeta_relation conjugation_zeta
      (conjugation_generator (q + 1))).symm

/-- R6 applied to the literal shifted source scalar and its literal smaller field. -/
theorem sourceScalar_cube_return (q : ℚ) :
    Cell.HasCubeRoot (sourceScalar q) ↔ Conjugation.HasCubeRootIn (shiftedField q) (sourceScalar q) :=
  cube_return (shiftedField q) (sourceScalar q) (sourceScalar_mem q) (sourceScalar_norm_cube q)

theorem sourceScalar_ne_zero (q : ℚ) (hq : q ≠ 0) : sourceScalar q ≠ 0 := by
  apply Cell.shiftedScalar_ne_zero_of_cube_ne_one zeta (generator (q + 1)) zeta_relation
  intro he
  rw [generator_cube, Rat.cast_add, Rat.cast_one] at he
  have hh : (q : M3) = 0 := by linear_combination he
  apply hq
  exact_mod_cast hh

/-- The actual source readout is cubical in M3 exactly when C(t) is cubical in k(t).
This is the scalar part of S15; the elliptic Kummer/readout criterion is separate. -/
theorem source_readout_shifted_cube_iff (q : ℚ) (hq : 0 < q) :
    Cell.HasCubeRoot (Cell.readout (Cell.yCoord (sourceCell q))) ↔
      Conjugation.HasCubeRootIn (shiftedField q) (sourceScalar q) := by
  change Cell.HasCubeRoot
    (Cell.readout (Cell.phiY (1 + 2 * zeta) (generator (q + 1)) (-generator q))) ↔ _
  rw [Cell.source_readout_hasCubeRoot_iff zeta (generator (q + 1)) (generator q)
    zeta_relation (source_difference q) (sourceScalar_ne_zero q hq.ne')]
  exact sourceScalar_cube_return q

/-- The literal complex coordinates agree with the physical positive-root source cell from `Cell`. -/
theorem sourceCell_coordinates (q : ℚ) (hq : 0 < q) :
    ((Cell.xCoord (sourceCell q) : M3) : ℂ) =
        Cell.xCoord (Cell.complexSourceCell (q : ℝ) (by exact_mod_cast hq)) ∧
      ((Cell.yCoord (sourceCell q) : M3) : ℂ) =
        Cell.yCoord (Cell.complexSourceCell (q : ℝ) (by exact_mod_cast hq)) := by
  have h4 := coe_generator_of_nonneg 4 (by norm_num)
  have ht := coe_generator_of_nonneg (q + 1) (by linarith)
  have hy := coe_generator_of_nonneg q hq.le
  have hJ : ((1 + 2 * zeta : M3) : ℂ) = Cell.complexJ := by
    change 1 + 2 * Cell.complexZeta = Cell.complexJ
    exact Cell.complexJ_from_zeta
  constructor
  · change -(generator 4 : ℂ) / ((generator (q + 1) : ℂ) + -(generator q : ℂ)) =
      -(Cell.positiveCubeRoot 4 : ℂ) /
        ((Cell.positiveCubeRoot ((q : ℝ) + 1) : ℂ) + -(Cell.positiveCubeRoot (q : ℝ) : ℂ))
    rw [h4, ht, hy]
    simp only [Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
  · change ((1 + 2 * zeta : M3) : ℂ) *
        ((generator (q + 1) : ℂ) - -(generator q : ℂ)) /
          ((generator (q + 1) : ℂ) + -(generator q : ℂ)) =
      Cell.complexJ * ((Cell.positiveCubeRoot ((q : ℝ) + 1) : ℂ) -
        -(Cell.positiveCubeRoot (q : ℝ) : ℂ)) /
          ((Cell.positiveCubeRoot ((q : ℝ) + 1) : ℂ) + -(Cell.positiveCubeRoot (q : ℝ) : ℂ))
    rw [hJ, ht, hy]
    simp only [Rat.cast_add, Rat.cast_one]

/-!
The extension, its Galois property, the real cubic presentation, and the literal
source attachment are proved here. The full torsion inventory and the
elliptic Kummer assertion equating J-division with the readout's cubeness are
not proved by this file. No chronological division is supplied.
-/

end Langlands.RadicalField
