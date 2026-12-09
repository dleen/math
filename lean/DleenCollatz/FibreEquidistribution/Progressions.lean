import DleenCollatz.FibreEquidistribution.Words
import Mathlib

/-!
# Paper 24: progression filling and balanced coalescence

`BalancedAbsorptionInput` is the precise P05/P07 input, on actual shortcut
endpoints and actual odd counts. No prime distribution assertion is included.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Finset FirstReturn

/-- The two coordinates preserved by balanced absorption. -/
def coordinates (t n : ℕ) : ℕ × ℕ := (shortcutStep^[t] n, J (parityWord n t))

/-- External pair-absorption theorem, with its dyadic residue dictionary. -/
structure BalancedAbsorptionInput (B₀ : ℝ) where
  constant_ge_one : 1 ≤ B₀
  bad : (t d : ℕ) → Finset (ZMod (2 ^ t))
  fraction : ∀ t d, 0 < t →
    ((bad t d).card : ℝ) / (2 : ℝ)^t ≤
      min 1 (B₀ * Real.sqrt ((1 + Real.log (1 + (d : ℝ))) / t))
  outside : ∀ (t d n : ℕ), (n : ZMod (2^t)) ∉ bad t d →
    coordinates t n = coordinates t (n+d)

/-- Quotient and residue give an injection into blocks times bad classes. -/
theorem residue_count_blocks {M Q : ℕ} (B : Finset (ZMod M)) :
    ((range Q).filter fun (j : ℕ) => (j : ZMod M) ∈ B).card ≤ (Q/M+1) * B.card := by
  classical
  let S := (range Q).filter fun (j : ℕ) => (j : ZMod M) ∈ B
  let f : S → Fin (Q/M+1) × B := fun x =>
    (⟨x.val/M, by
      have h := Nat.div_le_div_right (c := M) (mem_range.mp (mem_filter.mp x.property).1).le
      omega⟩, ⟨(x.val : ZMod M), (mem_filter.mp x.property).2⟩)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hq : x.val/M = y.val/M := congrArg (fun z => z.1.val) h
    have hr : (x.val : ZMod M) = (y.val : ZMod M) := congrArg (fun z => z.2.val) h
    have hm : x.val % M = y.val % M := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hr
    have hx := Nat.mod_add_div x.val M
    have hy := Nat.mod_add_div y.val M
    calc
      x.val = x.val % M + M * (x.val/M) := hx.symm
      _ = y.val % M + M * (y.val/M) := by rw [hq, hm]
      _ = y.val := hy
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

/-- An invertible affine multiplier permutes the bad dyadic residue classes. -/
theorem progression_residue_count {M Q q : ℕ} (hM : 0 < M) (hq : Nat.Coprime q M)
    (J₀ v : ℕ) (B : Finset (ZMod M)) :
    ((range Q).filter fun j => ((q*(J₀+j)+v : ℕ) : ZMod M) ∈ B).card ≤
      (Q/M+1) * B.card := by
  classical
  let : NeZero M := ⟨hM.ne'⟩
  let f : ZMod M → ZMod M := fun z => q * (J₀+z) + v
  have hf : Function.Injective f := by
    intro x y h
    have hu := (ZMod.isUnit_iff_coprime q M).mpr hq
    exact add_left_cancel (hu.mul_left_cancel (add_right_cancel h))
  let A : Finset (ZMod M) := univ.filter fun x => f x ∈ B
  have hcard : A.card ≤ B.card := by
    have hs : A.image f ⊆ B := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
    simpa only [card_image_of_injective _ hf] using card_le_card hs
  have he : ((range Q).filter fun j => ((q*(J₀+j)+v : ℕ) : ZMod M) ∈ B) =
      ((range Q).filter fun (j : ℕ) => (j : ZMod M) ∈ A) := by
    ext j
    simp [A,f]
  rw [he]
  exact (residue_count_blocks A).trans (Nat.mul_le_mul_left _ hcard)

/-- Residue counting with the additive M/Q rounding error, rather than
multiplying the main bound by a potentially large atom factor. -/
theorem progression_residue_probability {M Q q : ℕ} (hM : 0 < M) (hQ : 0 < Q)
    (hq : Nat.Coprime q M) (J₀ v : ℕ) (B : Finset (ZMod M)) :
    ((((range Q).filter fun j => ((q*(J₀+j)+v : ℕ) : ZMod M) ∈ B).card : ℝ)) / Q ≤
      (B.card : ℝ) / M + (M : ℝ) / Q := by
  let : NeZero M := ⟨hM.ne'⟩
  have hc : (B.card : ℝ) ≤ M := by
    exact_mod_cast (B.card_le_univ.trans_eq (ZMod.card M))
  have hd : ((Q/M : ℕ) : ℝ) ≤ (Q : ℝ)/M := by
    apply (le_div_iff₀ (by exact_mod_cast hM : (0 : ℝ) < M)).mpr
    exact_mod_cast Nat.div_mul_le_self Q M
  have hb : ((((range Q).filter fun j => ((q*(J₀+j)+v : ℕ) : ZMod M) ∈ B).card : ℝ)) ≤
      (((Q/M : ℕ) : ℝ)+1)*B.card := by
    exact_mod_cast progression_residue_count hM hq J₀ v B
  apply (div_le_iff₀ (by exact_mod_cast hQ : (0 : ℝ) < Q)).mpr
  have hm := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg B.card : (0 : ℝ) ≤ _)
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have he : ((B.card : ℝ)/M + (M : ℝ)/Q) * Q = (Q : ℝ)/M*B.card + M := by
    field_simp
  rw [he]
  nlinarith only [hb,hm,hc]

/-- Theorem (ap), first for each fixed independently sampled offset.
Averaging this uniform bound preserves the same constant. -/
theorem progression_failure_bound {B₀ : ℝ} (input : BalancedAbsorptionInput B₀)
    {q Q t d : ℕ} (hq : Odd q) (hQ : 0 < Q) (ht : 0 < t) (hd : d < q)
    (J₀ v : ℕ) :
    ((((range Q).filter fun j =>
      coordinates t (q*(J₀+j)+v) ≠ coordinates t (q*(J₀+j)+v+d)).card : ℝ)) / Q ≤
      B₀ * Real.sqrt ((1 + Real.log q) / t) + (2 : ℝ)^t / Q := by
  classical
  have hcop : Nat.Coprime q (2^t) := (Nat.coprime_two_right.mpr hq).pow_right t
  have hsubset : ((range Q).filter fun j =>
      coordinates t (q*(J₀+j)+v) ≠ coordinates t (q*(J₀+j)+v+d)) ⊆
      ((range Q).filter fun j => ((q*(J₀+j)+v : ℕ) : ZMod (2^t)) ∈ input.bad t d) := by
    intro j hj
    obtain ⟨hj,hfail⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj, ?_⟩
    by_contra hbad
    exact hfail (input.outside t d _ hbad)
  have hc := progression_residue_probability (M := 2^t) (by positivity) hQ hcop J₀ v (input.bad t d)
  have hf := input.fraction t d ht
  have hlog : Real.log (1+(d:ℝ)) ≤ Real.log q := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 1+d ≤ q by omega)
  have hsqrt : Real.sqrt ((1+Real.log (1+(d:ℝ)))/(t:ℝ)) ≤
      Real.sqrt ((1+Real.log q)/(t:ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg t))
  have hb0 : 0 ≤ B₀ := le_trans (by norm_num) input.constant_ge_one
  have hmul := mul_le_mul_of_nonneg_left hsqrt hb0
  have hcard : (((range Q).filter fun j =>
      coordinates t (q*(J₀+j)+v) ≠ coordinates t (q*(J₀+j)+v+d)).card : ℝ) ≤
      (((range Q).filter fun j => ((q*(J₀+j)+v : ℕ) : ZMod (2^t)) ∈ input.bad t d).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsubset)
  have hdiv := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg Q : (0 : ℝ) ≤ _)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hc hf
  exact hdiv.trans (hc.trans (add_le_add ((hf.trans (min_le_right _ _)).trans hmul) le_rfl))

/-- Filling q-blocks is an actual bijection, hence preserves uniformity. -/
def fillBlocks (Q q : ℕ) : Fin Q × Fin q ≃ Fin (Q*q) := finProdFinEquiv

/-- The sharpened polynomial witness threshold, with the exact log 3. -/
theorem polynomial_threshold_iff {B₀ h E : ℝ} (hB : 0 ≤ B₀) (hh : 0 < h) (hE : 0 < E) :
    B₀ * Real.sqrt (Real.log 3 / E) < h ↔ B₀^2 * Real.log 3 / h^2 < E := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs := Real.sq_sqrt (div_nonneg hl.le hE.le)
  have hp : 0 ≤ B₀ * Real.sqrt (Real.log 3/E) := mul_nonneg hB (Real.sqrt_nonneg _)
  have heq : (B₀ * Real.sqrt (Real.log 3/E))^2 * E = B₀^2 * Real.log 3 := by
    rw [mul_pow, mul_assoc, hs, div_mul_cancel₀ _ hE.ne']
  rw [div_lt_iff₀ (sq_pos_of_pos hh)]
  constructor
  · intro hlt
    have hsq : (B₀ * Real.sqrt (Real.log 3/E))^2 < h^2 := sq_lt_sq₀ hp hh.le |>.mpr hlt
    have hmul := mul_lt_mul_of_pos_right hsq hE
    rw [heq] at hmul
    nlinarith only [hmul]
  · intro hlt
    have hsq : (B₀ * Real.sqrt (Real.log 3/E))^2 < h^2 := by
      apply (mul_lt_mul_iff_right₀ hE).mp
      nlinarith only [heq,hlt]
    exact (sq_lt_sq₀ hp hh.le).mp hsq

end
end Collatz.FibreEquidistribution
