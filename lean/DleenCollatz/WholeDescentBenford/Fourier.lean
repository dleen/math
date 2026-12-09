import DleenCollatz.WholeDescentBenford.WeightedET

/-!
# Paper 23: finite-frequency transfer to the uniform joint interval law

`MarkedFourierInput` exposes only convergence of word masses and each marked
Fourier mode. The weighted Erdős--Turán inequality is proved unconditionally. In
particular the joint-law conclusion is not a field of this structure.
-/

namespace Collatz.WholeDescentBenford

open Finset Filter
open scoped Topology Classical

noncomputable def character (h : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x : ℂ))

noncomputable def markedFourier (B : ℝ) (j n : ℕ) (u : Fin j → Bool) (h : ℤ) : ℂ :=
  (∑ k ∈ range (stop n), if parityWord j n k = u then
    character h (mantissa B (orbit n k)) else 0) / stop n

theorem wordMass_bounds (j n : ℕ) (u : Fin j → Bool) :
    0 ≤ wordMass j n u ∧ wordMass j n u ≤ 1 := by
  constructor
  · unfold wordMass; positivity
  · by_cases hn : stop n = 0
    · simp [wordMass, hn]
    · unfold wordMass
      apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      simp only [one_mul]
      calc
        (∑ k ∈ range (stop n), if parityWord j n k = u then (1 : ℝ) else 0) ≤
            ∑ _k ∈ range (stop n), (1 : ℝ) := by
          apply sum_le_sum
          intro k hk
          split_ifs <;> norm_num
        _ = (stop n : ℝ) := by simp

/-- The word-restricted weighted Erdős–Turán estimate, with absolute constant 12.
It holds for every base, start, word, and half-open interval, including empty samples. -/
theorem marked_weighted_erdos_turan (B : ℝ) (j n H : ℕ) (hH : 0 < H)
    (u : Fin j → Bool) (a b : ℝ) (hab : UnitInterval a b) :
    |jointMass B j n u a b - fairMass j * (b - a)| ≤
      |wordMass j n u - fairMass j| + 12 *
        (wordMass j n u / (H + 1) + ∑ h ∈ range H,
          ‖markedFourier B j n u (h + 1)‖ / (h + 1)) := by
  by_cases hn : stop n = 0
  · have hlen : |b - a| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab.2.1)]
      linarith [hab.1, hab.2.2]
    have h := mul_le_mul_of_nonneg_left hlen (abs_nonneg (fairMass j))
    simpa [jointMass, wordMass, markedFourier, hn, abs_mul] using h
  let s := (range (stop n)).filter (fun k => parityWord j n k = u)
  have hx : ∀ k ∈ s, mantissa B (orbit n k) ∈ Set.Ico (0 : ℝ) 1 := by
    intro k hk
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h := weighted_erdos_turan s (fun k => mantissa B (orbit n k)) hx
    (stop n) (fairMass j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) H hH a b hab
  have hcard : (s.card : ℝ) = ∑ k ∈ range (stop n),
      if parityWord j n k = u then (1 : ℝ) else 0 := by simp [s]
  simpa only [hcard, s, sum_filter, character, jointMass, wordMass, markedFourier,
    Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one, Complex.ofReal_natCast] using h

/-- Only the genuinely unresolved convergence inputs remain. ET is a theorem. -/
structure MarkedFourierInput (B : ℝ) (j : ℕ) where
  word_limit : ∀ u : Fin j → Bool,
    ConvergesInDensity (fun n => wordMass j n u) (fairMass j)
  fourier_limit : ∀ (u : Fin j → Bool) (h : ℕ), 0 < h →
    Vanishes naturalSource (fun _ n => ‖markedFourier B j n u h‖)

/-- The absolute ET constant, derived independently of the analytic input. -/
noncomputable def MarkedFourierInput.C {B : ℝ} {j : ℕ}
    (_h : MarkedFourierInput B j) : ℝ := 12

theorem MarkedFourierInput.C_nonneg {B : ℝ} {j : ℕ} (h : MarkedFourierInput B j) :
    0 ≤ h.C := by norm_num [MarkedFourierInput.C]

noncomputable def fourierEnvelope {B : ℝ} {j : ℕ} (h : MarkedFourierInput B j)
    (H n : ℕ) : ℝ := ∑ u : Fin j → Bool,
      (|wordMass j n u - fairMass j| + h.C * ∑ k ∈ range H,
        ‖markedFourier B j n u (k + 1)‖ / (k + 1))

theorem fourierEnvelope_nonneg {B : ℝ} {j : ℕ} (h : MarkedFourierInput B j) (H n : ℕ) :
    0 ≤ fourierEnvelope h H n := by
  apply sum_nonneg
  intro u hu
  apply add_nonneg (abs_nonneg _)
  exact mul_nonneg h.C_nonneg (sum_nonneg (by intros; positivity))

theorem fourierEnvelope_vanishes {B : ℝ} {j : ℕ} (h : MarkedFourierInput B j) (H : ℕ) :
    Vanishes naturalSource (fun _ n => fourierEnvelope h H n) := by
  apply Vanishes.finset_sum univ
  intro u hu
  have hm : Vanishes naturalSource (fun _ n => |wordMass j n u - fairMass j|) :=
    (h.word_limit u).mono (by intro X n; simp)
  apply hm.add
  apply Vanishes.const_mul
  apply Vanishes.finset_sum (range H)
  intro k hk
  have hf := (h.fourier_limit u (k + 1) (by omega)).const_mul (1 / ((k : ℝ) + 1))
  simpa only [one_div_mul_eq_div, mul_comm, Nat.cast_add, Nat.cast_one] using hf

theorem joint_error_le_fourierEnvelope {B : ℝ} {j : ℕ} (h : MarkedFourierInput B j)
    (H : ℕ) (hH : 0 < H) (n : ℕ) (u : Fin j → Bool) (a b : ℝ) (hab : UnitInterval a b) :
    |jointMass B j n u a b - fairMass j * (b - a)| ≤
      h.C / (H + 1) + fourierEnvelope h H n := by
  have hu : |wordMass j n u - fairMass j| + h.C * ∑ k ∈ range H,
      ‖markedFourier B j n u (k + 1)‖ / (k + 1) ≤ fourierEnvelope h H n := by
    apply single_le_sum _ (mem_univ u)
    intro v hv
    exact add_nonneg (abs_nonneg _) (mul_nonneg h.C_nonneg (sum_nonneg (by intros; positivity)))
  have hword : wordMass j n u / (H + 1) ≤ (1 : ℝ) / (H + 1) :=
    div_le_div_of_nonneg_right (wordMass_bounds j n u).2 (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hword h.C_nonneg
  have hET := marked_weighted_erdos_turan B j n H hH u a b hab
  change _ ≤ h.C / ((H : ℝ) + 1) + _
  change _ ≤ _ + h.C * _ at hET
  simp only [mul_add, mul_div, mul_one] at hET hmul
  linarith

/-- Finitely many modes at a fixed cutoff, followed by increasing that cutoff,
prove uniformity over all half-open intervals and the finite set of words. -/
theorem joint_law_of_marked_fourier {B : ℝ} {j : ℕ} (h : MarkedFourierInput B j) : JointLaw B j := by
  intro ε hε
  have hscale : Tendsto (fun H : ℕ => H + 1) atTop atTop :=
    tendsto_atTop_mono (fun H => show H ≤ H + 1 by omega) tendsto_id
  have hcut : Tendsto (fun H : ℕ => h.C / ((H : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat h.C).comp hscale
  obtain ⟨H, hH, hc⟩ := (Filter.Eventually.and (eventually_gt_atTop (0 : ℕ))
    ((tendsto_order.1 hcut).2 (ε / 2) (by linarith))).exists
  apply squeeze_zero (fun X => (naturalSource X).nonneg _) _
    (fourierEnvelope_vanishes h H (ε / 2) (by linarith))
  intro X
  apply (naturalSource X).mono
  rintro n ⟨u, a, b, hab, hbad⟩
  have hb := joint_error_le_fourierEnvelope h H hH n u a b hab
  have he := fourierEnvelope_nonneg h H n
  change ε / 2 < |fourierEnvelope h H n|
  rw [abs_of_nonneg he]
  linarith

end Collatz.WholeDescentBenford
