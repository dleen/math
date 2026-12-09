import DleenCollatz.TiltedSyracuseLaws.Collision
import Mathlib.Probability.Distributions.Geometric

/-! # Actual geometric gap PMFs and their collision obstruction (P12) -/
noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace Collatz.TiltedSyracuseLaws.Geometric
open Arithmetic Information Collision

/-- The geometric parameter as an element of the closed unit interval. -/
def probability (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) : unitInterval :=
  ⟨θ, h0.le, h1.le⟩

/-- Geometric waiting time before shifting to positive gaps. -/
def gapNat (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) : PMF ℕ :=
  (ProbabilityTheory.geometricMeasure (probability θ h0 h1)).toPMF

/-- The exact positive geometric gap distribution of P12. -/
def gap (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) : PMF ℕ+ :=
  (gapNat θ h0 h1).map Nat.succPNat

theorem gapNat_toReal (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (k : ℕ) :
    (gapNat θ h0 h1 k).toReal = θ * (1 - θ) ^ k := by
  have hp : probability θ h0 h1 ≠ 0 := by
    intro h
    have := congrArg (fun x : unitInterval => (x : ℝ)) h
    exact h0.ne' this
  rw [gapNat, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.geometricMeasure_singleton hp]
  simp only [probability, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 - θ) ^ k * θ)]
  ring

theorem gap_apply (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (a : ℕ+) :
    gap θ h0 h1 a = gapNat θ h0 h1 a.natPred := by
  rw [gap, PMF.map_apply, tsum_eq_single a.natPred]
  · simp only [PNat.succPNat_natPred, ite_true]
  · intro k hk
    have hn : a ≠ Nat.succPNat k := by
      intro h
      have := congrArg PNat.natPred h
      simp only [Nat.natPred_succPNat] at this
      exact hk this.symm
    simp only [ite_eq_right hn]

theorem gap_toReal (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (a : ℕ+) :
    (gap θ h0 h1 a).toReal = θ * (1 - θ) ^ a.natPred := by
  rw [gap_apply, gapNat_toReal]

/-- Exact `s₂` for the actual PMF, not just for a formal geometric series. -/
theorem gapCollision_eq (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    gapCollision (gap θ h0 h1) = θ / (2 - θ) := by
  unfold gapCollision
  simp_rw [gap_toReal]
  rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  exact (geometric_square_hasSum h0 h1).tsum_eq

/-- Proposition `prop:collision` for every actual geometric cylinder law. -/
theorem geometric_cylinderEnergy_ge (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) (n : ℕ) :
    (3 * θ / (2 - θ)) ^ n ≤ cylinderEnergy (gap θ h0 h1) n := by
  have h := cylinderEnergy_ge_pow (gap θ h0 h1) n
  rw [gapCollision_eq, ← mul_div_assoc] at h
  exact h

/-- For `θ>1/2` the cylinder energies are unbounded: the finite obstruction
needed to exclude a square-integrable Haar density. -/
theorem geometric_energy_unbounded (θ : ℝ) (hθ : (1 / 2 : ℝ) < θ) (h1 : θ < 1)
    (C : ℝ) : ∃ n, C < cylinderEnergy (gap θ (by linarith) h1) n := by
  have h0 : 0 < θ := by linarith
  have hb : 1 < 3 * θ / (2 - θ) := (geometric_supercritical_iff h0 h1).mpr hθ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hb
  exact ⟨n, hn.trans_le (geometric_cylinderEnergy_ge θ h0 h1 n)⟩

end Collatz.TiltedSyracuseLaws.Geometric
