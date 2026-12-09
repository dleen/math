import DleenCollatz.FlatCycles.FiniteAmplitudeCertificates
import DleenCollatz.FlatCycles.AmplitudeGroupCertificates
import DleenCollatz.FlatCycles.AmplitudeTail

/-! # Assembly of every amplitude period range -/
namespace Collatz.FlatCycles.AmplitudeGroups

/-- The checked two-dimensional cover contains exactly the manuscript's 2654 groups. -/
theorem group_count_certificate : pieces.length = 26 ∧
    (pieces.map fun P => (P.slabs.map fun S => S.groups.length).sum).sum = 2654 := by
  decide +kernel

end Collatz.FlatCycles.AmplitudeGroups

namespace Collatz.FlatCycles.OddCycle
variable {R : ℕ} [NeZero R]

/-- All finite amplitude ranges, including individual periods, 2654 groups,
and 2320 octaves, require no Salikhov hypothesis. -/
theorem amplitude_below_tail (C : OddCycle R) (hR : R ≠ 1) (hfinite : R < 2^2380) :
    (243/100 : ℝ) < C.amplitude := by
  by_cases hsmall : R ≤ 65536
  · exact C.amplitude_individual_periods hR hsmall
  · by_cases hgroup : R < 2^60
    · exact AmplitudeGroups.grouped_amplitude C hR (by omega) hgroup
    · exact C.amplitude_octave_periods hR (by omega) hfinite

/-- Theorem `thm:amp` at every odd period, conditional only on the precisely stated
all-height Salikhov input. No finite cover hypothesis remains in this theorem. -/
theorem amplitude_of_effectiveSalikhov (C : OddCycle R) (H : EffectiveSalikhovInput) (hR : R ≠ 1) :
    (243/100 : ℝ) < C.amplitude := by
  by_cases hfinite : R < 2^2380
  · exact C.amplitude_below_tail hR hfinite
  · exact C.amplitude_infinite_tail H hR (by omega)

end Collatz.FlatCycles.OddCycle
