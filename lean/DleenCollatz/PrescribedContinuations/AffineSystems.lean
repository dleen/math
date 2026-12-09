import Mathlib

/-!
# Paper 25: coprime affine paths, translations, and the zero-count obstruction

The arithmetic and finite counting statements here do not use a Fourier
estimate. In particular the signed fixed-point obstruction is unconditional.
-/

namespace Collatz.PrescribedContinuations

def affineConstant (P D : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => P^cs.length*c + D*affineConstant P D cs

def AffinePath (P D : ℤ) : List ℤ → ℤ → ℤ → Prop
  | [], x, y => x = y
  | c :: cs, x, y => ∃ z, D*z = P*x+c ∧ AffinePath P D cs z y

/-- The final cleared equation characterizes the full integral path in a
coprime affine system, for actual integer constants of either sign. -/
theorem affine_path_iff {P D : ℤ} (hD : D ≠ 0) (hcop : IsCoprime D P)
    (cs : List ℤ) (x y : ℤ) :
    AffinePath P D cs x y ↔ D^cs.length*y = P^cs.length*x+affineConstant P D cs := by
  induction cs generalizing x with
  | nil => simp [AffinePath, affineConstant, eq_comm]
  | cons c cs ih =>
    simp only [AffinePath]
    constructor
    · rintro ⟨z,hstep,hpath⟩
      have hi := (ih z).mp hpath
      simp only [affineConstant, List.length_cons, pow_succ]
      linear_combination D*hi + P^cs.length*hstep
    · intro h
      have hd : D ∣ P^cs.length*(P*x+c) := by
        refine ⟨D^cs.length*y-affineConstant P D cs, ?_⟩
        simp only [affineConstant, List.length_cons, pow_succ] at h
        linear_combination -h
      obtain ⟨z,hz⟩ := hcop.pow_right.dvd_of_dvd_mul_left hd
      refine ⟨z, hz.symm, (ih z).mpr ?_⟩
      apply mul_left_cancel₀ hD
      simp only [affineConstant, List.length_cons, pow_succ] at h
      linear_combination h + P^cs.length*hz

theorem affine_restart {P D : ℤ} (hD : D ≠ 0) (hcop : IsCoprime D P)
    {cs : List ℤ} {x y : ℤ} (h : AffinePath P D cs x y) (v : ℤ) :
    AffinePath P D cs (x+D^cs.length*v) (y+P^cs.length*v) := by
  rw [affine_path_iff hD hcop] at h ⊢
  linear_combination h

/-- A nonzero numerator makes every fixed word/endpoint fibre have at most
one source. Multiplicities arise from different words. -/
theorem affine_source_unique {P D : ℤ} (hD : D ≠ 0) (hP : P ≠ 0)
    (hcop : IsCoprime D P) {cs : List ℤ} {x x' y : ℤ}
    (h : AffinePath P D cs x y) (h' : AffinePath P D cs x' y) : x = x' := by
  rw [affine_path_iff hD hcop] at h h'
  exact mul_left_cancel₀ (pow_ne_zero _ hP) (by linarith)

/-- Remark `aff:anchored`: the letter `D-P` fixes the positive source one
through every finite horizon. -/
theorem affine_fixed_one (P D : ℤ) (s : ℕ) :
    AffinePath P D (List.replicate s (D-P)) 1 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [List.replicate_succ, AffinePath]
    exact ⟨1, by ring, ih⟩

open Finset

/-- Counts every offset separately, including repeated residues. -/
noncomputable def translatedCount {G ι : Type*} [AddGroup G] [DecidableEq G]
    (R : Finset G) (I : Finset ι) (offset : ι → G) (a : G) : ℕ :=
  ∑ j ∈ I, if a+offset j ∈ R then 1 else 0

/-- Proposition `aff:translated`, before division by the period. It applies
to any finite residue group and any length of the integer source interval. -/
theorem translated_count_sum {G ι : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) (I : Finset ι) (offset : ι → G) :
    ∑ a : G, translatedCount R I offset a = R.card*I.card := by
  classical
  unfold translatedCount
  rw [sum_comm]
  have hj (j : ι) : (∑ a : G, if a+offset j ∈ R then 1 else 0) = R.card := by
    calc
      _ = ∑ a : G, if a ∈ R then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (offset j)) _
      _ = _ := by simp
  simp only [hj, sum_const, nsmul_eq_mul]
  exact Nat.mul_comm _ _

/-- Any bound uniform in the translate is at least the translation average. -/
theorem uniform_majorant_ge_mean {G ι : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (R : Finset G) (I : Finset ι) (offset : ι → G) (U : ℝ)
    (hU : ∀ a, (translatedCount R I offset a : ℝ) ≤ U) :
    (R.card : ℝ)*I.card ≤ Fintype.card G*U := by
  have h := sum_le_sum (s := (univ : Finset G)) (fun a _ => hU a)
  rw [← Nat.cast_sum, translated_count_sum] at h
  simpa using h

/-- Even below mean count one, some translate contains an accepted source.
A translation-uniform estimate smaller than one therefore cannot hold. -/
theorem some_translate_nonempty {G ι : Type*} [AddGroup G] [DecidableEq G]
    (R : Finset G) (I : Finset ι) (offset : ι → G)
    (hR : R.Nonempty) (hI : I.Nonempty) :
    ∃ a, 1 ≤ translatedCount R I offset a := by
  classical
  obtain ⟨r,hr⟩ := hR
  obtain ⟨j,hj⟩ := hI
  refine ⟨r-offset j, ?_⟩
  have h := single_le_sum (f := fun i => if r-offset j+offset i ∈ R then 1 else 0)
    (fun i _ => Nat.zero_le _) hj
  simpa [translatedCount, hr] using h

end Collatz.PrescribedContinuations
