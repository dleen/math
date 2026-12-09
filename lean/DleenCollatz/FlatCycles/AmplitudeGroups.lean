import DleenCollatz.FlatCycles.FiniteAmplitude
import DleenCollatz.FlatCycles.ResidueVisits
import DleenCollatz.FlatCycles.ContinuedFractionCover

/-! # Sound grouped amplitude certificates, including all endpoint rounding -/
namespace Collatz.FlatCycles.AmplitudeGroups
open OddCycle RotationCount ContinuedFractionCover ContinuedFractionData

structure Group where
  last : ℕ
  n : ℕ
  m : ℕ
  visits : ℕ
  width : ℕ
  deriving DecidableEq

/-- The extra `1/start` pays for rounding the actual cycle support width upward. -/
def Valid (start : ℕ) (dl dh : ℚ) (G : Group) : Prop :=
  0 < start ∧ start ≤ G.last ∧ 0 < dl ∧ dl < dh ∧ 0 < G.m ∧
  G.width ≤ FiniteAmplitude.scale ∧
  (281/1000 : ℚ)+dh+1/start ≤ 1 ∧
  (143/207 : ℚ)*G.last ≤ 2^G.n*dl ∧
  (G.n+1)*FiniteAmplitude.scale ≤ G.m*FiniteAmplitude.betaLo ∧
  (FiniteAmplitude.scale : ℚ)*
    (281/1000+dh+1/start+G.m*(dh/start+1/FiniteAmplitude.scale)) ≤ G.width ∧
  (∀ r ∈ PhaseEncoding.breaks FiniteAmplitude.betaLo FiniteAmplitude.scale G.m G.width,
    (PhaseEncoding.allowed FiniteAmplitude.betaLo FiniteAmplitude.scale G.m G.width r).card ≤ G.visits) ∧
  2*G.m*2^G.visits < start

instance (start : ℕ) (dl dh : ℚ) (G : Group) : Decidable (Valid start dl dh G) := by
  unfold Valid
  infer_instance

/-- Every accepted rectangle excludes every actual narrow cycle in its full real domain. -/
theorem excludes {R : ℕ} [NeZero R] (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) {start : ℕ} {dl dh : ℚ} {G : Group}
    (hv : Valid start dl dh G) (hloR : start ≤ R) (hhiR : R ≤ G.last)
    (hloD : (dl : ℝ) < C.normalizedDefect) (hhiD : C.normalizedDefect ≤ (dh : ℝ)) : False := by
  rcases hv with ⟨hstart, hlast, hdl, hdd, hm, hwidth, hu, hsize, hwindow, htransport, hN, hbudget⟩
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hstartR : (0 : ℝ) < start := by positivity
  have hscale : (0 : ℝ) < FiniteAmplitude.scale := by norm_num [FiniteAmplitude.scale]
  have hD := C.normalizedDefect_pos
  have hdlR : (0 : ℝ) < (dl : ℝ) := Rat.cast_pos.mpr hdl
  have hdhR : (0 : ℝ) ≤ (dh : ℝ) := hD.le.trans hhiD
  have hRle : (start : ℝ) ≤ R := by exact_mod_cast hloR
  have hRhi : (R : ℝ) ≤ G.last := by exact_mod_cast hhiR
  have hbeta := FiniteAmplitude.beta_enclosed
  have hα : (FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale ≤ (C.period : ℝ)/R := by
    apply (le_div_iff₀ hRp).mpr
    unfold normalizedDefect at hD
    have hh := mul_le_mul_of_nonneg_left hbeta.1 hRp.le
    nlinarith only [hh, hD]
  have hαe : (C.period : ℝ)/R-(FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale ≤
      (dh : ℝ)/start+1/FiniteAmplitude.scale := by
    have he : (C.period : ℝ)/R-(FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale =
        C.normalizedDefect/R+(Real.log 3/Real.log 2-(FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale) := by
      unfold normalizedDefect
      field_simp
      ring
    have hprec : Real.log 3/Real.log 2-(FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale ≤
        1/FiniteAmplitude.scale := by
      have hh : (FiniteAmplitude.betaHi : ℝ)/FiniteAmplitude.scale-
          (FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale = 1/FiniteAmplitude.scale := by
        norm_num [FiniteAmplitude.betaHi, FiniteAmplitude.betaLo, FiniteAmplitude.scale]
      linarith only [hbeta.2, hh]
    rw [he]
    apply add_le_add ?_ hprec
    exact (div_le_div_of_nonneg_right hhiD hRp.le).trans
      (div_le_div_of_nonneg_left hdhR hstartR hRle)
  have hM : (G.n+1)*R ≤ G.m*C.period := by
    have hh : ((G.n+1)*FiniteAmplitude.scale : ℕ) ≤ G.m*FiniteAmplitude.betaLo := hwindow
    have hhR : ((G.n : ℝ)+1)*FiniteAmplitude.scale ≤ (G.m : ℝ)*FiniteAmplitude.betaLo := by exact_mod_cast hh
    have hαclear := (le_div_iff₀ hRp).mp hα
    have hmR : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
    have hmul₁ := mul_le_mul_of_nonneg_right hhR hRp.le
    have hmul₂ := mul_le_mul_of_nonneg_left hαclear hmR
    have hgoal : ((G.n : ℝ)+1)*R ≤ (G.m : ℝ)*C.period := by
      have hscalemul := mul_le_mul_of_nonneg_left hmul₂ hscale.le
      field_simp at hscalemul
      nlinarith only [hmul₁, hscalemul, hscale]
    exact_mod_cast hgoal
  have hsizeR := (Rat.cast_le (K := ℝ)).mpr hsize
  push_cast at hsizeR
  have hspread := (C.amplitude_head_bounds hR hamp).2.2.2
  have hspread' := (lt_div_iff₀ hD).mp hspread
  have hsize' : (143/207 : ℝ)*R ≤ (2 : ℝ)^G.n*C.normalizedDefect := by
    have hh := mul_le_mul_of_nonneg_left hloD.le (show (0 : ℝ) ≤ (2 : ℝ)^G.n by positivity)
    nlinarith only [hsizeR, hRhi, hh]
  have hspan : C.maxState-C.minState < 2^G.n := by
    have hh := (mul_lt_mul_iff_of_pos_right hD).mp (hspread'.trans_le hsize')
    have hsub : ((C.maxState-C.minState : ℕ) : ℝ) = (C.maxState : ℝ)-C.minState :=
      Nat.cast_sub (show C.minState ≤ C.maxState from C.minState_le C.maxIndex)
    rw [← hsub] at hh
    exact_mod_cast hh
  let s : ℝ := Tails.logTwo ((243/100)/2)+C.normalizedDefect
  let S : ℕ := ⌈(R : ℝ)*s⌉₊
  have hspos : 0 < s := by
    have hη : 0 < Tails.logTwo ((243/100)/2) := by
      exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    dsimp [s]
    linarith only [hη, hD]
  have hSreal : (R : ℝ)*s ≤ S := Nat.le_ceil _
  have hScap : (S : ℝ)/R ≤ 281/1000+(dh : ℝ)+1/start := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (R : ℝ)*s by positivity)).le
    change (S : ℝ) ≤ (R : ℝ)*s+1 at hceil
    have hceil' : (S : ℝ)/R ≤ s+1/(R : ℝ) := by
      apply (div_le_iff₀ hRp).mpr
      field_simp
      nlinarith only [hceil]
    have hrecip := one_div_le_one_div_of_le hstartR hRle
    dsimp [s] at hceil'
    linarith only [hceil', hhiD, amplitude_eta_lt_tau, hrecip]
  have huR := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at huR
  have hSR : S ≤ R := by
    have hh := hScap.trans huR
    have hh' := (div_le_iff₀ hRp).mp hh
    exact_mod_cast (by simpa only [one_mul] using hh' : (S : ℝ) ≤ R)
  have htransR := (Rat.cast_le (K := ℝ)).mpr htransport
  push_cast at htransR
  have hmax : maxVisits ((C.period : ℝ)/R) G.m ((S : ℝ)/R) ≤ G.visits :=
    maxVisits_of_enclosure (by norm_num [FiniteAmplitude.scale]) hm hwidth hα hαe hScap htransR hN
  have hallowed (r : ℕ) (_hr : r < R) : (PhaseEncoding.allowed C.period R G.m S r).card ≤ G.visits := by
    rw [allowed_eq_visits (NeZero.pos R)]
    exact (visit_le_max _ _ _ _).trans hmax
  have hB := (PhaseEncoding.budget_le (NeZero.pos R) hm hSR hallowed).trans_lt
    (lt_of_lt_of_le hbudget hloR)
  exact C.exclude_amplitude_packet hR hamp hM hSreal hspan hB

end Collatz.FlatCycles.AmplitudeGroups
