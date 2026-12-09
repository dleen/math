import DleenCollatz.FlatCycles.Certificates

/-! # Paper 20: analytic continuation of the two tail inequalities -/

namespace Collatz.FlatCycles.Tails

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Binary logarithm, with natural logarithms as in the manuscript. -/
def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Amplitude-tail window majorant `M(z)`. -/
def amplitudeWindow (z : ℝ) : ℝ := ((39/7)*z+56)/(1054/665)+1

/-- A global tangent estimate for the logarithmic overhead. -/
theorem amplitude_log_envelope {z : ℝ} (hz : 2380 ≤ z) :
    logTwo (2*amplitudeWindow z) ≤
      141/10 + (3/2)*(amplitudeWindow z-amplitudeWindow 2380)/amplitudeWindow 2380 := by
  have hL : (2/3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm : 0 < amplitudeWindow z := by unfold amplitudeWindow; linarith
  have hdiff : 0 ≤ amplitudeWindow z-amplitudeWindow 2380 := by unfold amplitudeWindow; linarith
  have hb : 0 < amplitudeWindow 2380 := by norm_num [amplitudeWindow]
  have hpower : (2*amplitudeWindow 2380)^10 < (2 : ℝ)^141 := by
    norm_num [amplitudeWindow]
  have hbase := Real.log_lt_log (by positivity : (0 : ℝ) < (2*amplitudeWindow 2380)^10) hpower
  rw [Real.log_pow, Real.log_pow] at hbase
  norm_num only [Nat.cast_ofNat] at hbase
  have ht := Real.log_le_sub_one_of_pos (div_pos hm hb)
  rw [Real.log_div hm.ne' hb.ne'] at ht
  have hlog : Real.log (2*amplitudeWindow z) =
      Real.log (2*amplitudeWindow 2380)+Real.log (amplitudeWindow z)-Real.log (amplitudeWindow 2380) := by
    rw [Real.log_mul (by norm_num) hm.ne', Real.log_mul (by norm_num) hb.ne']
    ring
  have hr : amplitudeWindow z/amplitudeWindow 2380-1 =
      (amplitudeWindow z-amplitudeWindow 2380)/amplitudeWindow 2380 := by
    field_simp
  have ht2 := mul_nonneg (div_nonneg hdiff hb.le) (show 0 ≤ (3/2)*Real.log 2-1 by linarith)
  apply (div_le_iff₀ (show 0 < Real.log (2 : ℝ) by linarith)).mpr
  rw [hr] at ht
  rw [hlog]
  norm_num [amplitudeWindow] at hbase ht ht2 ⊢
  nlinarith

/-- Section 4: the strict amplitude counting margin over the entire infinite tail. -/
theorem amplitude_tail {z : ℝ} (hz : 2380 ≤ z) :
    logTwo (2*amplitudeWindow z) + (703/2500)*amplitudeWindow z + 3 < z := by
  have hl := amplitude_log_envelope hz
  have hs : (0 : ℝ) < 1-(39/7)/(1054/665)*((703/2500)+(3/2)/amplitudeWindow 2380) := by
    norm_num [amplitudeWindow]
  have hp := mul_nonneg (show 0 ≤ z-2380 by linarith) hs.le
  unfold amplitudeWindow at hl hp
  norm_num at hl hp
  unfold amplitudeWindow
  linarith

/-- A logarithmic version of the final amplitude contradiction, with explicit count inputs. -/
theorem no_amplitude_tail_packing {z m : ℝ} (hz : 2380 ≤ z) (hm : 0 < m)
    (hM : m ≤ amplitudeWindow z)
    (hpack : z ≤ logTwo (2*m)+(703/2500)*m+3) : False := by
  have hlog : logTwo (2*m) ≤ logTwo (2*amplitudeWindow z) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith))
      (Real.log_pos (by norm_num)).le
  have ht := amplitude_tail hz
  linarith

/-- Spacing-tail window majorant `M(n)`. -/
def spacingWindow (n : ℝ) : ℝ := (n+1)/(1054/665)+1

/-- Spacing-tail number of candidate double-step ranks `V(n)`. -/
def spacingRanks (n : ℝ) : ℝ := (spacingWindow n-1)*(317/200-1)+3

/-- Tangent bound replacing the derivative argument in Section 5. -/
theorem spacing_log_envelope {n : ℝ} (hn : 111979 ≤ n) :
    logTwo (2*spacingWindow n) ≤
      18+(3/2)*(spacingWindow n-spacingWindow 111979)/spacingWindow 111979 := by
  have hL : (2/3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm : 0 < spacingWindow n := by unfold spacingWindow; linarith
  have hb : 0 < spacingWindow 111979 := by norm_num [spacingWindow]
  have hd : 0 ≤ spacingWindow n-spacingWindow 111979 := by unfold spacingWindow; linarith
  have hbase : Real.log (2*spacingWindow 111979) < 18*Real.log 2 := by
    have hh := Real.log_lt_log (show (0 : ℝ) < 2*spacingWindow 111979 by positivity)
      (show 2*spacingWindow 111979 < (2 : ℝ)^18 by norm_num [spacingWindow])
    rw [Real.log_pow] at hh
    norm_num at hh ⊢
    exact hh
  have ht := Real.log_le_sub_one_of_pos (div_pos hm hb)
  rw [Real.log_div hm.ne' hb.ne'] at ht
  have hlog : Real.log (2*spacingWindow n) =
      Real.log (2*spacingWindow 111979)+Real.log (spacingWindow n)-Real.log (spacingWindow 111979) := by
    rw [Real.log_mul (by norm_num) hm.ne', Real.log_mul (by norm_num) hb.ne']
    ring
  have hr : spacingWindow n/spacingWindow 111979-1 =
      (spacingWindow n-spacingWindow 111979)/spacingWindow 111979 := by
    field_simp
  have ht2 := mul_nonneg (div_nonneg hd hb.le) (show 0 ≤ (3/2)*Real.log 2-1 by linarith)
  change Real.log (2*spacingWindow n)/Real.log 2 ≤ _
  apply (div_le_iff₀ (show 0 < Real.log (2 : ℝ) by linarith)).mpr
  rw [hr] at ht
  rw [hlog]
  norm_num [spacingWindow] at hbase ht ht2 ⊢
  nlinarith

/-- Section 5: a uniform strict margin for `μ log₂ H(n) < n-57`. -/
theorem spacing_tail {n : ℝ} (hn : 111979 ≤ n) :
    (39/7)*(logTwo (2*spacingWindow n)+(15/32)*spacingRanks n) < n-57 := by
  have hl := spacing_log_envelope hn
  have hs : (0 : ℝ) < 1-(39/7)*((15/32)*(317/200-1)+(3/2)/spacingWindow 111979)/(1054/665) := by
    norm_num [spacingWindow]
  have hp := mul_nonneg (show 0 ≤ n-111979 by linarith) hs.le
  unfold spacingWindow at hl hp
  norm_num at hl hp
  unfold spacingRanks spacingWindow
  linarith

end
end Collatz.FlatCycles.Tails
