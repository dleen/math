import Mathlib

/-!
# Paper 25: the explicit Bugeaud Theorem 2 input and its transfer

`BugeaudTheorem2` records exactly the numerical `c₁` specialization quoted in
`path:bugeaud`. It is a hypothesis structure, not an axiom or an instance.
The logarithmic simplification to `K log H (log(3s))²` is proved below.
The structure imposes no multiplicative-independence or sign restriction.
-/

namespace Collatz.PrescribedContinuations

noncomputable def rationalHeight (a : ℚ) : ℝ :=
  max 3 (max |(a.num : ℝ)| (a.den : ℝ))

theorem rationalHeight_ge_three (a : ℚ) : 3 ≤ rationalHeight a := le_max_left _ _

/-- The base-two, modulus-three, `g=2`, `μ=4`, `(s,1)` specialization
of the external Theorem 2. The unit and nonvanishing restrictions are explicit.
In particular `a = ±1` and negative units are not excluded. -/
structure BugeaudTheorem2 : Prop where
  c₁ : ∀ (a : ℚ) (s : ℕ), a ≠ 0 → padicValRat 3 a = 0 → 1 ≤ s → (2 : ℚ)^s ≠ a →
    (padicValRat 3 ((2 : ℚ)^s-a) : ℝ) ≤
      (133.6 / (Real.log 3)^3) * Real.log (rationalHeight a) *
        (max (Real.log ((s : ℝ)/Real.log (rationalHeight a)+1/Real.log 3) +
          Real.log (Real.log 3)+0.64) (4*Real.log 3))^2

private theorem logarithm_max_bound {H s : ℝ} (hH : 3 ≤ H) (hs : 1 ≤ s) :
    max (Real.log (s/Real.log H+1/Real.log 3)+Real.log (Real.log 3)+0.64)
      (4*Real.log 3) ≤ (4+0.64/Real.log 3)*Real.log (3*s) := by
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hH₀ : 0 < H := by linarith
  have hlog : Real.log 3 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have hHlog : 0 < Real.log H := h₃.trans_le hlog
  have hs₀ : 0 < s := by linarith
  have hL : Real.log 3 ≤ Real.log (3*s) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hb₀ : 0 < s/Real.log H+1/Real.log 3 := by positivity
  have hb : (s/Real.log H+1/Real.log 3)*Real.log 3 ≤ s+1 := by
    have hfrac : s/Real.log H ≤ s/Real.log 3 :=
      div_le_div_of_nonneg_left hs₀.le h₃ hlog
    have hf := mul_le_mul_of_nonneg_right hfrac h₃.le
    field_simp at hf ⊢
    nlinarith
  have hfirst : Real.log (s/Real.log H+1/Real.log 3)+Real.log (Real.log 3) ≤
      Real.log (3*s) := by
    rw [← Real.log_mul (ne_of_gt hb₀) (ne_of_gt h₃)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hc : 0 ≤ 0.64/Real.log 3 := by positivity
  have hprod := mul_le_mul_of_nonneg_left hL hc
  have hconst : (0.64/Real.log 3)*Real.log 3 = 0.64 := by field_simp
  rw [hconst] at hprod
  apply max_le
  · nlinarith
  · have hnon : 0 ≤ Real.log (3*s) := h₃.le.trans hL
    nlinarith

/-- Lemma `path:bugeaud`, transferred from the explicit numerical Theorem 2
input. All signs, dependent bases, and unit degeneracies allowed by that input
are preserved; only the vanishing logarithmic form is excluded. -/
theorem bugeaud_logarithm_transfer (hB : BugeaudTheorem2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℚ) (s : ℕ), a ≠ 0 → padicValRat 3 a = 0 →
      1 ≤ s → (2 : ℚ)^s ≠ a →
      (padicValRat 3 ((2 : ℚ)^s-a) : ℝ) ≤
        K*Real.log (rationalHeight a)*(Real.log (3*(s : ℝ)))^2 := by
  let K := (133.6/(Real.log 3)^3)*(4+0.64/Real.log 3)^2
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro a s ha hu hs hne
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hH := rationalHeight_ge_three a
  have hmax := logarithm_max_bound hH hs'
  have hnon : 0 ≤ max (Real.log ((s : ℝ)/Real.log (rationalHeight a)+1/Real.log 3)+
      Real.log (Real.log 3)+0.64) (4*Real.log 3) :=
    (by positivity : (0 : ℝ) ≤ 4*Real.log 3).trans (le_max_right _ _)
  have hsq := pow_le_pow_left₀ hnon hmax 2
  have hHlog : 0 ≤ Real.log (rationalHeight a) :=
    Real.log_nonneg (by linarith)
  calc
    _ ≤ _ := hB.c₁ a s ha hu hs hne
    _ ≤ (133.6/(Real.log 3)^3)*Real.log (rationalHeight a)*
        ((4+0.64/Real.log 3)*Real.log (3*(s : ℝ)))^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by dsimp [K]; ring

end Collatz.PrescribedContinuations
