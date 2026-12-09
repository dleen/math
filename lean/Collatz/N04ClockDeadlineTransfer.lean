import Collatz.N04ActualExcursionLimit

/-!
# Integer rare-clock cutoffs supply the actual moving real deadline

This is an exact interface adapter. Its hypothesis is the remaining literal
integer rare-clock estimate; the walk, small-clock and canonical sum inputs
are already constructed in the imported source modules.
-/

namespace Collatz.N04ClockDeadlineTransfer

noncomputable section

open Set Filter MeasureTheory
open Collatz.N04ClockMartingale Collatz.N04DeparturePayloads
open Collatz.N04DirectionExtraction Collatz.N04ExcursionTail
open Collatz.N04ActualExcursionLimit Collatz.N04CanonicalTailAssembly
open scoped Topology

def integerClockError (x : OddOffset) (q : ℝ) (n : ℕ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧
    q * ((K x W : ℝ) + 1) < |excursionLength x W - 2 * ((K x W : ℝ) + 1)|}

def ActualIntegerClockError : Prop :=
  ∀ (x : OddOffset) (q : ℝ), 0 < q →
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * clockTapeLaw.real (integerClockError x q n))
      atTop (𝓝 0)

theorem floor_clock_error_payment (x : OddOffset) (q η t : ℝ) (hη : 0 < η) (ht : 0 ≤ t) :
    clockTapeLaw.real (clockError (fun W => (K x W : ℝ)) (excursionLength x) q (η * t)) ≤
      clockTapeLaw.real (integerClockError x q (Nat.floor (η * t))) := by
  let E := clockError (fun W => (K x W : ℝ)) (excursionLength x) q (η * t)
  have he : E =ᵐ[clockTapeLaw] {W | returns x W ∧ W ∈ E} := by
    filter_upwards [returns_ae x] with W hW
    exact ⟨fun h => ⟨hW, h⟩, And.right⟩
  rw [measureReal_congr he]
  have hsub : {W | returns x W ∧ W ∈ E} ⊆ integerClockError x q (Nat.floor (η * t)) := by
    rintro W ⟨hW, hE⟩
    have hn := Nat.floor_le (mul_nonneg hη.le ht)
    have hlong : η * t < (K x W : ℝ) := hE.1
    have hnk : (Nat.floor (η * t) : ℝ) ≤ (K x W : ℝ) := hn.trans hlong.le
    exact ⟨hW, by exact_mod_cast hnk, hE.2⟩
  exact measureReal_mono hsub

theorem moving_sqrt_floor_bound {η t : ℝ} (hη : 0 < η) (ht : 2 / η ≤ t) :
    Real.sqrt t ≤ Real.sqrt (2 / η) * Real.sqrt (Nat.floor (η * t) : ℝ) := by
  have hηt : 2 ≤ η * t := by
    have h := (div_le_iff₀ hη).mp ht
    simpa only [mul_comm] using h
  have hf := Nat.lt_floor_add_one (η * t)
  have hp : η * t ≤ 2 * (Nat.floor (η * t) : ℝ) := by linarith
  have hratio : t ≤ (2 / η) * (Nat.floor (η * t) : ℝ) := by
    have hh := (le_div_iff₀ hη).mpr (show t * η ≤ 2 * (Nat.floor (η * t) : ℝ) by
      simpa only [mul_comm] using hp)
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
  have hs := Real.sqrt_le_sqrt hratio
  rwa [Real.sqrt_mul (by positivity : 0 ≤ 2 / η)] at hs

/-- The integer cutoff estimate suffices at every positive real scaling.
No clock estimate is hidden in the floor or square-root normalization. -/
theorem actual_joint_clock_error_of_integer (hrare : ActualIntegerClockError) : ActualJointClockError := by
  intro x q η hq hη
  have ht : Tendsto (fun t : ℝ => η * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hη).mpr tendsto_id
  have hn : Tendsto (fun t : ℝ => Nat.floor (η * t)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht
  have hlimit := ((hrare x q hq).comp hn).const_mul (Real.sqrt (2 / η))
  simp only [mul_zero] at hlimit
  apply squeeze_zero' (Eventually.of_forall (fun t =>
    mul_nonneg (Real.sqrt_nonneg t) measureReal_nonneg)) _ hlimit
  filter_upwards [eventually_ge_atTop (max (0 : ℝ) (2 / η))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2 / η ≤ t := (le_max_right _ _).trans ht
  have hmass := floor_clock_error_payment x q η t hη ht0
  have hscale := moving_sqrt_floor_bound hη ht2
  calc
    _ ≤ Real.sqrt t * clockTapeLaw.real (integerClockError x q (Nat.floor (η * t))) :=
      mul_le_mul_of_nonneg_left hmass (Real.sqrt_nonneg t)
    _ ≤ (Real.sqrt (2 / η) * Real.sqrt (Nat.floor (η * t) : ℝ)) *
        clockTapeLaw.real (integerClockError x q (Nat.floor (η * t))) :=
      mul_le_mul_of_nonneg_right hscale measureReal_nonneg
    _ = _ := by dsimp only [Function.comp_def]; ring

theorem actual_one_excursion_limit_of_integer (hrare : ActualIntegerClockError) :
    PhysicalOneExcursionLimit :=
  actual_one_excursion_limit (actual_joint_clock_error_of_integer hrare)

end
end Collatz.N04ClockDeadlineTransfer
