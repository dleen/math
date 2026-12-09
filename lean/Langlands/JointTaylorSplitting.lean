import Langlands.JointTaylorConstants
import Langlands.JointTaylorRational
import Langlands.JointTranslationProjection

/-!
# Actual Frobenius coefficient splitting

This supplies the finite scalar splitting used by the minimal-relation argument
for the literal embedding `F₂(z) → F₂((z))`.
-/

open scoped BigOperators RatFunc

namespace Langlands.History

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := F₂)) 2

/-- The image of the iterated Frobenius in the actual Laurent field. -/
noncomputable def laurentFrobeniusSubfield (s : ℕ) : Subfield Laurent :=
  (iterateFrobenius Laurent 2 s).fieldRange

theorem mem_laurentFrobeniusSubfield (s : ℕ) (x : Laurent) :
    x ∈ laurentFrobeniusSubfield s ↔ ∃ y : Laurent, y ^ (2 ^ s) = x := Iff.rfl

theorem rational_frobenius_residue_independent (s : ℕ) (c : Fin (2 ^ s) → Base)
    (h : ∑ i, RatFunc.X ^ i.val * c i ^ (2 ^ s) = 0) : ∀ i, c i = 0 := by
  have hh := congrArg (algebraMap Base Laurent) h
  simp only [map_sum, map_mul, map_pow, map_zero] at hh
  have hx : algebraMap Base Laurent RatFunc.X = HahnSeries.single (1 : ℤ) (1 : F₂) :=
    RatFunc.coe_X
  simp only [hx, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one] at hh
  have hz := frobenius_residue_independent s (fun i => algebraMap Base Laurent (c i)) hh
  intro i
  apply (algebraMap Base Laurent).injective
  simpa only [map_zero] using hz i

/-- The finite rational Frobenius coordinates are unique. -/
theorem rational_frobenius_decomposition_unique (s : ℕ) (a : Base)
    (c d : Fin (2 ^ s) → Base)
    (hc : a = ∑ i, RatFunc.X ^ i.val * c i ^ (2 ^ s))
    (hd : a = ∑ i, RatFunc.X ^ i.val * d i ^ (2 ^ s)) : c = d := by
  have hzero : ∑ i, RatFunc.X ^ i.val * (c i - d i) ^ (2 ^ s) = 0 := by
    simp_rw [sub_pow_char_pow, mul_sub]
    rw [Finset.sum_sub_distrib, ← hc, ← hd, sub_self]
  have hz := rational_frobenius_residue_independent s (fun i => c i - d i) hzero
  funext i
  exact sub_eq_zero.mp (hz i)

/-- Chosen roots of the unique finite rational Frobenius coordinates. -/
noncomputable def rationalFrobeniusRoots (s : ℕ) (a : Base) : Fin (2 ^ s) → Base :=
  Classical.choose (rational_frobenius_decomposition s a)

theorem rationalFrobeniusRoots_spec (s : ℕ) (a : Base) :
    a = ∑ i, RatFunc.X ^ i.val * rationalFrobeniusRoots s a i ^ (2 ^ s) :=
  Classical.choose_spec (rational_frobenius_decomposition s a)

theorem rationalFrobeniusRoots_zero (s : ℕ) (i : Fin (2 ^ s)) :
    rationalFrobeniusRoots s 0 i = 0 :=
  rational_frobenius_residue_independent s _ (rationalFrobeniusRoots_spec s 0).symm i

theorem rationalFrobeniusRoots_one (s : ℕ) :
    rationalFrobeniusRoots s 1 = fun i => if i.val = 0 then 1 else 0 := by
  apply rational_frobenius_decomposition_unique s 1 _ _ (rationalFrobeniusRoots_spec s 1)
  classical
  let z : Fin (2 ^ s) := ⟨0, by positivity⟩
  rw [Finset.sum_eq_single z]
  · simp [z]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
    simp [hi0]
  · simp

/-- The actual rational and Laurent Frobenius splitting satisfies the abstract
finite coefficient interface used to project polynomial relations. -/
noncomputable def frobeniusCoefficientSplitting (s : ℕ) :
    Langlands.JointTranslation.CoefficientSplitting (algebraMap Base Laurent)
      (laurentFrobeniusSubfield s) (Fin (2 ^ s)) where
  distinguished := ⟨0, by positivity⟩
  coord i a := rationalFrobeniusRoots s a i ^ (2 ^ s)
  coord_zero i := by rw [rationalFrobeniusRoots_zero]; simp
  coord_one_off i hi := by
    rw [rationalFrobeniusRoots_one]
    have hi0 : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
    simp [hi0]
  weight i := HahnSeries.single (i.val : ℤ) 1
  weight_distinguished := by
    change HahnSeries.C (1 : F₂) = 1
    exact map_one _
  decomposition a := by
    have hh := congrArg (algebraMap Base Laurent) (rationalFrobeniusRoots_spec s a)
    simp only [map_sum, map_mul, map_pow] at hh
    have hx : algebraMap Base Laurent RatFunc.X = HahnSeries.single (1 : ℤ) (1 : F₂) :=
      RatFunc.coe_X
    simpa only [hx, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, map_pow] using hh
  coord_mem i a := by
    apply (mem_laurentFrobeniusSubfield s _).mpr
    refine ⟨algebraMap Base Laurent (rationalFrobeniusRoots s a i), ?_⟩
    exact (map_pow _ _ _).symm
  independent c hc hh := by
    choose d hd using fun i => (mem_laurentFrobeniusSubfield s (c i)).mp (hc i)
    have hz := frobenius_residue_independent s d (by simpa only [hd] using hh)
    intro i
    rw [← hd i, hz i]
    simp

/-- Intersecting all of these concrete subfields leaves precisely constants. -/
theorem mem_all_laurentFrobeniusSubfields (x : Laurent)
    (h : ∀ s, x ∈ laurentFrobeniusSubfield s) :
    ∃ c : F₂, x = algebraMap F₂ Laurent c := by
  obtain ⟨c, hc⟩ := frobenius_inf_constants x (fun s => by
    obtain ⟨y, hy⟩ := (mem_laurentFrobeniusSubfield s x).mp (h s)
    exact ⟨y, hy.symm⟩)
  exact ⟨c, by simpa only [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] using hc⟩

end Langlands.History
