import DleenCollatz.FlatCycles.AmplitudeBounds
import DleenCollatz.FlatCycles.ResidueVisits

/-! # Actual-cycle prefix counts supplied by uniform real rotation bounds -/
namespace Collatz.FlatCycles.OddCycle
open RotationCount Tails
noncomputable section
variable {R : ℕ} [NeZero R]

theorem amplitude_eta_pos : 0 < logTwo ((243/100)/2) :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The real-arc interface includes the full upward-rounding error `1/R`. -/
theorem amplitude_prefix_of_visits (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) {n M N : ℕ} {u : ℝ}
    (hm : 0 < M) (hM : (n+1)*R ≤ M*C.period)
    (hspan : C.maxState-C.minState < 2^n)
    (hu : logTwo ((243/100)/2)+C.normalizedDefect+1/(R : ℝ) ≤ u) (hu1 : u ≤ 1)
    (hvis : maxVisits ((C.period : ℝ)/R) M u ≤ N) : R ≤ 2*M*2^N := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  let s : ℝ := logTwo ((243/100)/2)+C.normalizedDefect
  let S : ℕ := ⌈(R : ℝ)*s⌉₊
  have hs : 0 < s := add_pos amplitude_eta_pos C.normalizedDefect_pos
  have hS : (R : ℝ)*s ≤ S := Nat.le_ceil _
  have hScap : (S : ℝ)/R ≤ u := by
    have hc := (Nat.ceil_lt_add_one (show 0 ≤ (R : ℝ)*s by positivity)).le
    change (S : ℝ) ≤ (R : ℝ)*s+1 at hc
    have hh : (S : ℝ)/R ≤ s+1/(R : ℝ) := by
      apply (div_le_iff₀ hRp).mpr
      field_simp
      nlinarith only [hc]
    exact hh.trans hu
  have hSR : S ≤ R := by
    have hh := (div_le_iff₀ hRp).mp (hScap.trans hu1)
    exact_mod_cast (by simpa only [one_mul] using hh : (S : ℝ) ≤ R)
  have hallowed (r : ℕ) (_hr : r < R) : (PhaseEncoding.allowed C.period R M S r).card ≤ N := by
    rw [allowed_eq_visits (NeZero.pos R)]
    exact (visit_le_max _ _ _ _).trans ((max_mono_width _ _ hScap).trans hvis)
  obtain ⟨i, P, hd, hphase⟩ := C.narrow_amplitude_profile hR hamp
  have hp := C.phase_prefix_bound i hd P.equation (fun t ht => P.phase_residue hphase hS ht)
    hM (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan
  exact hp.trans (PhaseEncoding.budget_le (NeZero.pos R) hm hSR hallowed)

/-- The unrestricted count at any supplied diameter and odd-window threshold. -/
theorem amplitude_unrestricted_prefix (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) {n M : ℕ}
    (hM : (n+1)*R ≤ M*C.period) (hspan : C.maxState-C.minState < 2^n) : R ≤ M*2^M := by
  obtain ⟨i, P, hd, _⟩ := C.narrow_amplitude_profile hR hamp
  have hh := Spacing.unrestricted_prefix_count (c₀ := 0) (NeZero.pos R) hd
    (fun t => by simpa only [Nat.add_zero] using P.equation t) (C.clock_strictMono i)
    (C.parityWord_ones i) hM (Finset.range R)
  rwa [C.actual_factor_card i (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan] at hh

end
end Collatz.FlatCycles.OddCycle
