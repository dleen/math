import Mathlib

/-!
# Finite-conductor Syracuse arithmetic for P12

Only distribution-independent affine and reduction facts are extracted from the
author's `N03ActualCylinderLaw`. All maps act on the actual `ZMod (3^n)`.
-/
noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace Collatz.TiltedSyracuseLaws.Arithmetic

abbrev Residue (n : ℕ) := ZMod (3 ^ n)

def step (n : ℕ) (y : Residue n) (a : ℕ+) : Residue (n + 1) :=
  (((2 : Residue (n + 1)) ^ (a : ℕ))⁻¹) *
    (3 * (y.val : Residue (n + 1)) + 1)

theorem step_clear (n : ℕ) (y : Residue n) (a : ℕ+) :
    (2 : Residue (n + 1)) ^ (a : ℕ) * step n y a =
      3 * (y.val : Residue (n + 1)) + 1 := by
  have hcop : Nat.Coprime (2 ^ (a : ℕ)) (3 ^ (n + 1)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hc : (2 : Residue (n + 1)) ^ (a : ℕ) *
      ((2 : Residue (n + 1)) ^ (a : ℕ))⁻¹ = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one _ hcop
  simp only [step, ← mul_assoc, hc, one_mul]

theorem step_injective (n : ℕ) (a : ℕ+) : Function.Injective (fun y => step n y a) := by
  intro y z h
  have he := congrArg (fun x : Residue (n + 1) => (2 : Residue (n + 1)) ^ (a : ℕ) * x) h
  rw [step_clear, step_clear] at he
  have hc := add_right_cancel he
  have hm : Nat.ModEq (3 ^ (n + 1)) (3 * y.val) (3 * z.val) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
  have hm' : Nat.ModEq (3 ^ n) y.val z.val :=
    Nat.ModEq.mul_left_cancel' (by decide : (3 : ℕ) ≠ 0) (by simpa [pow_succ'] using hm)
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm'
  simpa only [ZMod.natCast_zmod_val] using hh

/-- An actual affine image, including the conductor-zero case. -/
def legal (n : ℕ) (u : Residue (n + 1)) (a : ℕ+) : Prop :=
  ∃ y : Residue n, step n y a = u

def sourceChild (n : ℕ) (u : Residue (n + 1)) (a : ℕ+) : Residue n :=
  if h : legal n u a then h.choose else 0

theorem sourceChild_spec (n : ℕ) (u : Residue (n + 1)) (a : ℕ+)
    (h : legal n u a) : step n (sourceChild n u a) a = u := by
  simp only [sourceChild, dite_eq_left h]
  exact h.choose_spec

theorem sourceChild_unique (n : ℕ) (u : Residue (n + 1)) (a : ℕ+)
    (y : Residue n) (h : step n y a = u) : sourceChild n u a = y := by
  apply step_injective n a
  exact (sourceChild_spec n u a ⟨y, h⟩).trans h.symm

/-- Reducing a child by one ternary conductor commutes with multiplication by three. -/
theorem triple_cast (n v : ℕ) :
    (3 : Residue (n + 1)) * ((v : Residue n).val : Residue (n + 1)) =
      3 * (v : Residue (n + 1)) := by
  have hm : Nat.ModEq (3 ^ n) (v : Residue n).val v := by
    simp [ZMod.val_natCast, Nat.ModEq]
  have hm' : Nat.ModEq (3 ^ (n + 1)) (3 * (v : Residue n).val) (3 * v) := by
    simpa [pow_succ'] using hm.mul_left' 3
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm'
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc

/-- The actual integer inverse gives the canonical affine preimage. -/
theorem step_arithmetic_child (n u : ℕ) (a : ℕ+)
    (hlegal : (2 ^ (a : ℕ) * u) % 3 = 1) :
    step n (((2 ^ (a : ℕ) * u - 1) / 3 : ℕ) : Residue n) a =
      (u : Residue (n + 1)) := by
  have hdiv : 3 * ((2 ^ (a : ℕ) * u - 1) / 3) + 1 = 2 ^ (a : ℕ) * u := by omega
  have hc : (3 : Residue (n + 1)) *
      (((2 ^ (a : ℕ) * u - 1) / 3 : ℕ) : Residue (n + 1)) + 1 =
      (2 : Residue (n + 1)) ^ (a : ℕ) * (u : Residue (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      using congrArg (fun x : ℕ => (x : Residue (n + 1))) hdiv
  have hcop : Nat.Coprime (2 ^ (a : ℕ)) (3 ^ (n + 1)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hinv : ((2 : Residue (n + 1)) ^ (a : ℕ))⁻¹ *
      (2 : Residue (n + 1)) ^ (a : ℕ) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      ZMod.coe_mul_inv_eq_one _ hcop
  rw [step, triple_cast, hc, ← mul_assoc, hinv, one_mul]

/-- The choice in the PMF recurrence is exactly `(2^a*u-1)/3` modulo `3^n`. -/
theorem sourceChild_arithmetic (n u : ℕ) (a : ℕ+)
    (hlegal : (2 ^ (a : ℕ) * u) % 3 = 1) :
    sourceChild n (u : Residue (n + 1)) a =
      (((2 ^ (a : ℕ) * u - 1) / 3 : ℕ) : Residue n) :=
  sourceChild_unique n _ a _ (step_arithmetic_child n u a hlegal)

def reduceHom (n : ℕ) : Residue (n + 1) →+* Residue n :=
  ZMod.castHom (show 3 ^ n ∣ 3 ^ (n + 1) from ⟨3, by rw [pow_succ]⟩) _

def reduceResidue (n : ℕ) : Residue (n + 1) → Residue n := reduceHom n

theorem reduceResidue_natCast (n v : ℕ) :
    reduceResidue n (v : Residue (n + 1)) = (v : Residue n) :=
  map_natCast (reduceHom n) v

theorem reduceResidue_val (n : ℕ) (u : Residue (n + 1)) :
    reduceResidue n u = (u.val : Residue n) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  exact reduceResidue_natCast n u.val

theorem reduceResidue_step (n : ℕ) (y : Residue (n + 1)) (a : ℕ+) :
    reduceResidue (n + 1) (step (n + 1) y a) =
      step n (reduceResidue n y) a := by
  have hc := congrArg (reduceHom (n + 1)) (step_clear (n + 1) y a)
  simp only [map_mul, map_pow, map_ofNat, map_add, map_natCast, map_one] at hc
  have ht : (3 : Residue (n + 1)) *
      ((reduceResidue n y).val : Residue (n + 1)) = 3 * y := by
    rw [reduceResidue_val, triple_cast]
    simp only [ZMod.natCast_zmod_val]
  have hm : (2 : Residue (n + 1)) ^ (a : ℕ) *
      reduceResidue (n + 1) (step (n + 1) y a) =
      (2 : Residue (n + 1)) ^ (a : ℕ) * step n (reduceResidue n y) a := by
    rw [step_clear, ht]
    simpa only [reduceResidue, ZMod.natCast_zmod_val] using hc
  have hcop : Nat.Coprime (2 ^ (a : ℕ)) (3 ^ (n + 1)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hinv : ((2 : Residue (n + 1)) ^ (a : ℕ))⁻¹ *
      (2 : Residue (n + 1)) ^ (a : ℕ) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      ZMod.coe_mul_inv_eq_one _ hcop
  have he := congrArg (fun z : Residue (n + 1) =>
    ((2 : Residue (n + 1)) ^ (a : ℕ))⁻¹ * z) hm
  simpa only [← mul_assoc, hinv, one_mul] using he

def affine (m : ℕ) (x : Residue m) (a : ℕ+) : Residue m :=
  ((2 : Residue m) ^ (a : ℕ))⁻¹ * (3 * x + 1)

theorem affine_clear (m : ℕ) (x : Residue m) (a : ℕ+) :
    (2 : Residue m) ^ (a : ℕ) * affine m x a = 3 * x + 1 := by
  have hcop : Nat.Coprime (2 ^ (a : ℕ)) (3 ^ m) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hc : (2 : Residue m) ^ (a : ℕ) * ((2 : Residue m) ^ (a : ℕ))⁻¹ = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one _ hcop
  simp only [affine, ← mul_assoc, hc, one_mul]

theorem affine_factor_reduce (n : ℕ) (x : Residue (n + 1)) (a : ℕ+) :
    affine (n + 1) x a = step n (reduceResidue n x) a := by
  simp only [affine, step, reduceResidue_val]
  rw [triple_cast]
  simp only [ZMod.natCast_zmod_val]

theorem reduceResidue_affine (n : ℕ) (x : Residue (n + 1)) (a : ℕ+) :
    reduceResidue n (affine (n + 1) x a) = affine n (reduceResidue n x) a := by
  have hc := congrArg (reduceHom n) (affine_clear (n + 1) x a)
  simp only [map_mul, map_pow, map_ofNat, map_add, map_one] at hc
  have hm : (2 : Residue n) ^ (a : ℕ) * reduceResidue n (affine (n + 1) x a) =
      (2 : Residue n) ^ (a : ℕ) * affine n (reduceResidue n x) a := by
    rw [affine_clear]
    exact hc
  have hcop : Nat.Coprime (2 ^ (a : ℕ)) (3 ^ n) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hinv : ((2 : Residue n) ^ (a : ℕ))⁻¹ * (2 : Residue n) ^ (a : ℕ) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
      ZMod.coe_mul_inv_eq_one _ hcop
  have he := congrArg (fun z : Residue n => ((2 : Residue n) ^ (a : ℕ))⁻¹ * z) hm
  simpa only [← mul_assoc, hinv, one_mul] using he

/-- A finite original prefix, evaluated modulo an arbitrary ternary conductor. -/
def wordValue (m : ℕ) : List ℕ+ → Residue m
  | [] => 0
  | a :: w => affine m (wordValue m w) a

theorem wordValue_reduce (n : ℕ) (w : List ℕ+) :
    reduceResidue n (wordValue (n + 1) w) = wordValue n w := by
  induction w with
  | nil => exact map_zero (reduceHom n)
  | cons a w ih => rw [wordValue, reduceResidue_affine, ih, wordValue]

theorem legal_iff_arithmetic (n : ℕ) (u : Residue (n + 1)) (a : ℕ+) :
    legal n u a ↔ (2 ^ (a : ℕ) * u.val) % 3 = 1 := by
  constructor
  · rintro ⟨y, hy⟩
    have he := step_clear n y a
    rw [hy, ← ZMod.natCast_zmod_val u] at he
    have hm : Nat.ModEq (3 ^ (n + 1)) (2 ^ (a : ℕ) * u.val) (3 * y.val + 1) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        using he
    have hd : 3 ∣ 3 ^ (n + 1) := by
      rw [pow_succ]
      exact dvd_mul_left _ _
    have hm3 := hm.of_dvd hd
    change (2 ^ (a : ℕ) * u.val) % 3 = (3 * y.val + 1) % 3 at hm3
    have hr : (3 * y.val + 1) % 3 = 1 := by omega
    exact hm3.trans hr
  · intro h
    refine ⟨(((2 ^ (a : ℕ) * u.val - 1) / 3 : ℕ) : Residue n), ?_⟩
    simpa only [ZMod.natCast_zmod_val] using step_arithmetic_child n u.val a h

theorem legal_reduce_iff (n : ℕ) (u : Residue (n + 2)) (a : ℕ+) :
    legal (n + 1) u a ↔ legal n (reduceResidue (n + 1) u) a := by
  rw [legal_iff_arithmetic, legal_iff_arithmetic, reduceResidue_val, ZMod.val_natCast]
  have hd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ]; exact dvd_mul_left _ _
  rw [Nat.mul_mod (2 ^ (a : ℕ)) u.val 3,
    Nat.mul_mod (2 ^ (a : ℕ)) (u.val % 3 ^ (n + 1)) 3,
    Nat.mod_mod_of_dvd u.val hd]

theorem sourceChild_reduce (n : ℕ) (u : Residue (n + 2)) (a : ℕ+)
    (h : legal (n + 1) u a) :
    reduceResidue n (sourceChild (n + 1) u a) =
      sourceChild n (reduceResidue (n + 1) u) a := by
  symm
  apply sourceChild_unique
  rw [← reduceResidue_step, sourceChild_spec _ _ _ h]


end Collatz.TiltedSyracuseLaws.Arithmetic
