import DleenMath.NegativeHaarDrift.GeneralExact
import DleenMath.NegativeHaarDrift.RawWord

/-! # The exact numerator quotient and the complete-residue factor bound -/
namespace DleenMath.NegativeHaarDrift.GeneralExact
open Polynomial
open scoped Classical
variable {k : Type*} [Field k]

theorem residue_add (b : ℕ) (f g : k[X]) : residue b (f + g) = residue b f + residue b g := by
  rw [residue, drop_add, residue, residue]
  ring

@[simp] theorem residue_X_pow (b : ℕ) (g : k[X]) : residue b (X ^ b * g) = 0 := by
  rw [residue, drop_X_pow, sub_self]

/-- The fixed-divisor formula is an exact quotient on every polynomial. -/
theorem numerator_identity {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (f : k[X]) :
    X ^ b * U b p f =
      (if residue b f = 0 ∨ residue b f = 1 then 1 + X ^ (b * p) else 1) * f - residue b f := by
  let m : k[X] := if residue b f = 0 ∨ residue b f = 1 then 1 + X ^ (b * p) else 1
  have hres : residue b (m * f) = residue b f := by
    dsimp [m]
    split_ifs
    · rw [add_mul, one_mul, show X ^ (b * p) * f = X ^ b * (X ^ (b * (p - 1)) * f) by
        have hh : b * p = b + b * (p - 1) := by nlinarith [Nat.sub_add_cancel hp]
        rw [hh, pow_add]; ring,
        residue_add, residue_X_pow, add_zero]
    · rw [one_mul]
  change X ^ b * drop b (m * f) = m * f - residue b f
  have he : X ^ b * drop b (m * f) = m * f - residue b (m * f) := by rw [residue]; ring
  rw [he, hres]

noncomputable def residueFactorComplexity (b p L : ℕ) : ℕ :=
  (Set.range (fun start : ℕ => fun i : Fin L => residue b ((U b p)^[start + i] (1 : k[X])))).ncard

/-- The complexity assertion is for the full polynomial residue word. -/
theorem full_residue_factor_bound (p : ℕ) [Fact p.Prime] [CharP k p]
    {b L : ℕ} (hb : 0 < b) (hL : 0 < L) : residueFactorComplexity (k := k) b p L ≤ 3 * L + 1 := by
  let F : (Fin L → k) → (Fin L → k[X]) := fun w i => C (w i)
  have hF : Function.Injective F := by
    intro w v he
    funext i
    exact C_injective (congrFun he i)
  have he : Set.range (fun start : ℕ => fun i : Fin L => residue b ((U b p)^[start + i] (1 : k[X]))) =
      F '' Set.range (ExactRaw.window (k := k) p L) := by
    ext w
    constructor
    · rintro ⟨start, rfl⟩
      refine ⟨ExactRaw.window p L start, ⟨start, rfl⟩, ?_⟩
      funext i
      exact (raw_residue p hb (start + i)).symm
    · rintro ⟨v, ⟨start, rfl⟩, rfl⟩
      refine ⟨start, ?_⟩
      funext i
      exact raw_residue p hb (start + i)
  rw [residueFactorComplexity, he, Set.ncard_image_of_injective _ hF]
  exact ExactRaw.factor_complexity_bound (Fact.out : Nat.Prime p).two_le hL


/-- Aperiodicity for the actual complete polynomial residue itinerary. -/
theorem actual_raw_not_eventually_periodic (p : ℕ) [Fact p.Prime] [CharP k p]
    {b : ℕ} (hb : 0 < b) :
    ¬ ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n →
      residue b ((U b p)^[n + P] (1 : k[X])) = residue b ((U b p)^[n] 1) := by
  rintro ⟨N, P, hP, hper⟩
  apply ExactRaw.not_eventually_periodic (k := k) (Fact.out : Nat.Prime p).two_le
  refine ⟨N, P, hP, ?_⟩
  intro n hn
  apply C_injective
  rw [← raw_residue p hb (n + P), ← raw_residue p hb n]
  exact hper n hn

/-- The explicit sparse series is the literal series of the actual branch
residue coefficients, not a separately assigned symbolic word. -/
theorem actual_raw_series (p : ℕ) [Fact p.Prime] [CharP k p] {b : ℕ} (hb : 0 < b) :
    PowerSeries.mk (fun n => (residue b ((U b p)^[n] (1 : k[X]))).coeff 0) = ExactRaw.series p := by
  ext n
  simp only [PowerSeries.coeff_mk, raw_residue p hb, coeff_C_zero, ExactRaw.coeff_series]

end DleenMath.NegativeHaarDrift.GeneralExact
