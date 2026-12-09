import Collatz.N04ClockMartingale
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint state and future law at prefix-measurable cuts

The state at a cut may depend arbitrarily on the exposed prefix. The joint
law is its possibly defective state law times the untouched future tape.
No IID assertion about successive state-dependent excursions is made.
-/

namespace Collatz.N04StoppedStateLaw

noncomputable section

open Set MeasureTheory Function
open Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open scoped ENNReal ProbabilityTheory

variable {S : Type*} [MeasurableSpace S]

def prefixState (n : ℕ) (g : (Fin n → Bool) → S) (Z : Tape) : S :=
  g (tapePrefix n Z)

theorem measurable_prefixState (n : ℕ) (g : (Fin n → Bool) → S) :
    Measurable (prefixState n g) := (measurable_of_finite g).comp (measurable_prefix n)

def cutStateLaw (n : ℕ) (C : Set (Fin n → Bool)) (g : (Fin n → Bool) → S) : Measure S :=
  Measure.map (prefixState n g) (clockTapeLaw.restrict (prefixEvent n C))

def cutJointLaw (n : ℕ) (C : Set (Fin n → Bool)) (g : (Fin n → Bool) → S) :
    Measure (S × Tape) :=
  Measure.map (fun Z => (prefixState n g Z, shift n Z))
    (clockTapeLaw.restrict (prefixEvent n C))

/-- A state-dependent prefix event and the entire future factor exactly. -/
theorem prefix_state_event_factorization (n : ℕ) (C : Set (Fin n → Bool))
    (hC : MeasurableSet C) (g : (Fin n → Bool) → S)
    (A : Set S) (hA : MeasurableSet A) (B : Set Tape) (hB : MeasurableSet B) :
    clockTapeLaw ((prefixEvent n C ∩ prefixState n g ⁻¹' A) ∩ shift n ⁻¹' B) =
      clockTapeLaw (prefixEvent n C ∩ prefixState n g ⁻¹' A) * clockTapeLaw B := by
  have h := prefix_event_factorization fairBitLaw n (C ∩ g ⁻¹' A)
    (hC.inter (hA.preimage (measurable_of_finite g))) B hB
  change clockTapeLaw (prefixEvent n (C ∩ g ⁻¹' A) ∩ shift n ⁻¹' B) =
    clockTapeLaw (prefixEvent n (C ∩ g ⁻¹' A)) * clockTapeLaw B at h
  have heq : prefixEvent n (C ∩ g ⁻¹' A) =
      prefixEvent n C ∩ prefixState n g ⁻¹' A := by
    ext Z
    rfl
  rw [heq] at h
  exact h

theorem cutJointLaw_eq_prod (n : ℕ) (C : Set (Fin n → Bool))
    (hC : MeasurableSet C) (g : (Fin n → Bool) → S) :
    cutJointLaw n C g = (cutStateLaw n C g).prod clockTapeLaw := by
  have hg := measurable_prefixState n g
  have hp : Measurable (fun Z : Tape => (prefixState n g Z, shift n Z)) :=
    hg.prodMk (measurable_shift n)
  let : IsFiniteMeasure (cutJointLaw n C g) :=
    (clockTapeLaw.restrict (prefixEvent n C)).isFiniteMeasure_map _
  apply Measure.ext_prod
  intro A B hA hB
  rw [cutJointLaw, Measure.map_apply hp (hA.prod hB),
    Measure.restrict_apply (hp (hA.prod hB)), Measure.prod_prod,
    cutStateLaw, Measure.map_apply hg hA, Measure.restrict_apply (hg hA)]
  have heq : (fun Z : Tape => (prefixState n g Z, shift n Z)) ⁻¹' (A ×ˢ B) ∩
      prefixEvent n C = (prefixEvent n C ∩ prefixState n g ⁻¹' A) ∩ shift n ⁻¹' B := by
    ext Z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [heq, Set.inter_comm (prefixState n g ⁻¹' A) (prefixEvent n C)]
  exact prefix_state_event_factorization n C hC g A hA B hB

def stoppedStateLaw (C : (n : ℕ) → Set (Fin n → Bool))
    (g : (n : ℕ) → (Fin n → Bool) → S) : Measure S :=
  Measure.sum (fun n => cutStateLaw n (C n) (g n))

def stoppedJointLaw (C : (n : ℕ) → Set (Fin n → Bool))
    (g : (n : ℕ) → (Fin n → Bool) → S) : Measure (S × Tape) :=
  Measure.sum (fun n => cutJointLaw n (C n) (g n))

/-- The countable cut law retains its state distribution and nonarrival
mass while giving the complete future its original probability law. -/
theorem stoppedJointLaw_eq_prod (C : (n : ℕ) → Set (Fin n → Bool))
    (hC : ∀ n, MeasurableSet (C n)) (g : (n : ℕ) → (Fin n → Bool) → S) :
    stoppedJointLaw C g = (stoppedStateLaw C g).prod clockTapeLaw := by
  unfold stoppedJointLaw stoppedStateLaw
  simp_rw [cutJointLaw_eq_prod _ _ (hC _) _]
  exact (Measure.prod_sum_left _ _).symm

theorem stoppedStateLaw_mass (C : (n : ℕ) → Set (Fin n → Bool))
    (g : (n : ℕ) → (Fin n → Bool) → S)
    (hC : ∀ n, MeasurableSet (C n))
    (hd : Pairwise (Disjoint on fun n => prefixEvent n (C n))) :
    stoppedStateLaw C g univ = clockTapeLaw (⋃ n, prefixEvent n (C n)) := by
  rw [stoppedStateLaw, Measure.sum_apply _ MeasurableSet.univ,
    measure_iUnion hd (fun n => measurableSet_prefixEvent n (C n) (hC n))]
  apply tsum_congr
  intro n
  rw [cutStateLaw, Measure.map_apply (measurable_prefixState n (g n)) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

theorem stoppedStateLaw_mass_le_one (C : (n : ℕ) → Set (Fin n → Bool))
    (g : (n : ℕ) → (Fin n → Bool) → S) (hC : ∀ n, MeasurableSet (C n))
    (hd : Pairwise (Disjoint on fun n => prefixEvent n (C n))) :
    stoppedStateLaw C g univ ≤ 1 := by
  rw [stoppedStateLaw_mass C g hC hd]
  exact prob_le_one

/-- Nonnegative future rewards, including unbounded holding clocks, have
the exact state-dependent expectation under the stopped law. -/
theorem lintegral_stoppedJointLaw (C : (n : ℕ) → Set (Fin n → Bool))
    (g : (n : ℕ) → (Fin n → Bool) → S) (hC : ∀ n, MeasurableSet (C n))
    (F : S × Tape → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F w ∂stoppedJointLaw C g) =
      ∫⁻ s, (∫⁻ Z, F (s, Z) ∂clockTapeLaw) ∂stoppedStateLaw C g := by
  rw [stoppedJointLaw_eq_prod C hC g]
  exact lintegral_prod F hF.aemeasurable

end
end Collatz.N04StoppedStateLaw
