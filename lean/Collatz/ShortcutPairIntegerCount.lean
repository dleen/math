import Collatz.ShortcutPairCylinders
import Collatz.ShortcutPairStopping

/-!
# Deterministic finite counting and conditional quantitative transfer

The failure count uses the ordinary full-map deadline `logb 2 x` from the
frozen pair-theorem contract. Its finite-horizon bound follows from actual
integer absorption, equal odd counts, and the exact residue cylinders.
The logarithmic quantitative result explicitly assumes a named uniform
binary-survival bound; this file does not supply that analytic estimate.
-/

namespace Collatz.ShortcutPair

noncomputable section

/-- Precisely the positive shifted inputs missing the prescribed ordinary-clock deadline. -/
def failureInputs (N : ℕ) (D : ℤ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun x => 0 < (x : ℤ) + D ∧
    ¬ ∃ m : ℕ, (m : ℝ) ≤ Real.logb 2 (x : ℝ) ∧
      Collatz.step^[m] x = Collatz.step^[m] ((x : ℤ) + D).toNat

/-- The exact finite failure count in the frozen shortcut-pair theorem contract. -/
def failureCount (N : ℕ) (D : ℤ) : ℕ := (failureInputs N D).card

theorem failureCount_le_N (N : ℕ) (D : ℤ) : failureCount N D ≤ N := by
  classical
  have h := Finset.card_le_card (Finset.filter_subset (s := Finset.Icc 1 N)
    (p := fun x : ℕ => 0 < (x : ℤ) + D ∧ ¬ ∃ m : ℕ,
      (m : ℝ) ≤ Real.logb 2 (x : ℝ) ∧ Collatz.step^[m] x =
        Collatz.step^[m] ((x : ℤ) + D).toNat))
  simpa [failureCount, failureInputs] using h

/-- Actual integer states at a fixed horizon depend only on the exact residue cylinder. -/
theorem integerStateAt_congr (s n : ℕ) (D x y : ℤ)
    (h : (x : ZMod (2^n)) = (y : ZMod (2^n))) :
    integerStateAt s D x n = integerStateAt s D y n := by
  rw [integerStateAt_eq_run, integerStateAt_eq_run,
    (actualLabels_eq_iff_cast_eq n ⟨s, D⟩ x y).mpr h]

/-- Above `2^(2*n)`, absorption meets the exact logarithmic ordinary-map deadline. -/
theorem absorption_collisionByLog (x n : ℕ) (D : ℤ) (hx : 0 < x)
    (hy : 0 < (x : ℤ) + D) (hsize : 2^(2*n) ≤ x)
    (habs : integerStateAt 0 D (x : ℤ) n = absorbed) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.logb 2 (x : ℝ) ∧
      Collatz.step^[m] x = Collatz.step^[m] ((x : ℤ) + D).toNat := by
  obtain ⟨m, hm, heq⟩ := absorption_same_clock D (x : ℤ) n (by exact_mod_cast hx) hy habs
  have hlog : 2*n ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hsize
  have hm' : (m : ℝ) ≤ Real.logb 2 (x : ℝ) :=
    (show (m : ℝ) ≤ (Nat.log 2 x : ℝ) by exact_mod_cast hm.trans hlog).trans
      (Real.natLog_le_logb x 2)
  exact ⟨m, hm', by simpa using heq⟩

/-- Residues whose actual integer state is still nonabsorbed at the fixed horizon. -/
def countNonabsorbedResidues (n : ℕ) (D : ℤ) : Finset (ZMod (2^n)) :=
  Finset.univ.filter fun r => integerStateAt 0 D (r.val : ℤ) n ≠ absorbed

theorem countNonabsorbedResidues_card_le (n : ℕ) (D : ℤ) :
    (countNonabsorbedResidues n D).card ≤ 2^n := by
  have h := Finset.card_le_card (Finset.filter_subset
    (s := (Finset.univ : Finset (ZMod (2^n))))
    (p := fun r => integerStateAt 0 D (r.val : ℤ) n ≠ absorbed))
  simpa [countNonabsorbedResidues] using h

/-- Counting a set in `[0,N]` by its quotient and an allowed residue gives an exact finite bound. -/
theorem card_le_quotient_blocks {q N : ℕ} (S : Finset ℕ) (B : Finset (ZMod q))
    (hN : ∀ x ∈ S, x ≤ N) (hB : ∀ x ∈ S, (x : ZMod q) ∈ B) :
    S.card ≤ (N/q+1) * B.card := by
  classical
  let f : S → Fin (N/q+1) × B := fun x =>
    (⟨x.val/q, by have := Nat.div_le_div_right (c := q) (hN x.val x.property); omega⟩,
      ⟨(x.val : ZMod q), hB x.val x.property⟩)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hq : x.val/q = y.val/q := congrArg (fun z => z.1.val) h
    have hr : (x.val : ZMod q) = (y.val : ZMod q) := congrArg (fun z => z.2.val) h
    have hm : x.val % q = y.val % q := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hr
    calc
      x.val = x.val % q + q * (x.val/q) := (Nat.mod_add_div _ _).symm
      _ = y.val % q + q * (y.val/q) := by rw [hq, hm]
      _ = y.val := Nat.mod_add_div _ _
  simpa using Fintype.card_le_of_injective f hf

/-- The elementary discrepancy bound for finitely many residue classes. -/
theorem card_le_real_residue_bound {q N : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (B : Finset (ZMod q))
    (hN : ∀ x ∈ S, x ≤ N) (hB : ∀ x ∈ S, (x : ZMod q) ∈ B)
    (hcard : B.card ≤ q) :
    (S.card : ℝ) ≤ (N : ℝ) * ((B.card : ℝ) / q) + q := by
  have hbase : (S.card : ℝ) ≤ (((N/q : ℕ) : ℝ)+1) * (B.card : ℝ) := by
    exact_mod_cast card_le_quotient_blocks S B hN hB
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hd : ((N/q : ℕ) : ℝ) ≤ (N : ℝ)/q := by
    apply (le_div_iff₀ hqR).mpr
    exact_mod_cast Nat.div_mul_le_self N q
  have hmul := mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ B.card by positivity)
  have hc : (B.card : ℝ) ≤ q := by exact_mod_cast hcard
  have halg : (N : ℝ)/q * B.card = (N : ℝ) * ((B.card : ℝ)/q) := by ring
  nlinarith

/-- The deterministic horizon bound: small seeds plus a residue survival term and discrepancy. -/
theorem failureCount_le_residue_horizon (N : ℕ) (D : ℤ) (n : ℕ) :
    (failureCount N D : ℝ) ≤ (2 : ℝ)^(2*n) +
      (N : ℝ) * ((countNonabsorbedResidues n D).card / (2 : ℝ)^n) + (2 : ℝ)^n := by
  classical
  let S := (failureInputs N D).filter fun x => 2^(2*n) ≤ x
  have hsub : failureInputs N D ⊆ Finset.range (2^(2*n)) ∪ S := by
    intro x hx
    by_cases hs : x < 2^(2*n)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hs)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  have hc : failureCount N D ≤ 2^(2*n) + S.card := by
    exact (Finset.card_le_card hsub).trans (by
      simpa only [Finset.card_range] using
        (Finset.card_union_le (Finset.range (2^(2*n))) S))
  have hSN : ∀ x ∈ S, x ≤ N := by
    intro x hx
    have hi := (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).1)).1
    exact (Finset.mem_Icc.mp hi).2
  have hSB : ∀ x ∈ S, (x : ZMod (2^n)) ∈ countNonabsorbedResidues n D := by
    intro x hx
    have hf := (Finset.mem_filter.mp hx).1
    have hsize := (Finset.mem_filter.mp hx).2
    have hi := (Finset.mem_filter.mp hf).1
    have hp := (Finset.mem_filter.mp hf).2
    have hnot : integerStateAt 0 D (x : ℤ) n ≠ absorbed := by
      intro ha
      exact hp.2 (absorption_collisionByLog x n D (by have := (Finset.mem_Icc.mp hi).1; omega)
        hp.1 hsize ha)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have he := integerStateAt_congr 0 n D (x : ℤ) (((x : ZMod (2^n)).val : ℕ) : ℤ) (by
      simpa only [Int.cast_natCast] using (ZMod.natCast_zmod_val (x : ZMod (2^n))).symm)
    exact fun ha => hnot (he.trans ha)
  have hs := card_le_real_residue_bound (by positivity : 0 < 2^n) S (countNonabsorbedResidues n D)
    hSN hSB (countNonabsorbedResidues_card_le n D)
  have hcR : (failureCount N D : ℝ) ≤ (2 : ℝ)^(2*n) + (S.card : ℝ) := by exact_mod_cast hc
  push_cast at hs
  linarith

/-- Expectations at symbolic absorption remain at the absorbing value. -/
theorem expect_absorbed (n : ℕ) (f : State → ℝ) :
    Binary.expect advance n f absorbed = f absorbed := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Binary.expect, Binary.avg, ih]

/-- For this absorbing kernel, survival is the expectation of the terminal nonabsorption indicator. -/
theorem count_survival_eq_expect_nonabsorbed (n : ℕ) (p : State) :
    Binary.survival advance (fun p => p = absorbed) n p =
      Binary.expect advance n (fun p => if p = absorbed then 0 else 1) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases hp : p = absorbed
    · subst p
      rw [expect_absorbed]
      simp [Binary.survival]
    · simp only [Binary.survival, hp, ite_false, Binary.expect_succ, Binary.avg]
      rw [ih, ih]

/-- Exact identification of binary survival with the finite nonabsorbed residue proportion. -/
theorem count_survival_eq_residue_ratio (n : ℕ) (D : ℤ) :
    Binary.survival advance (fun p => p = absorbed) n ⟨0, D⟩ =
      (countNonabsorbedResidues n D).card / (2 : ℝ)^n := by
  rw [count_survival_eq_expect_nonabsorbed, expect_eq_residue_average]
  congr 1
  simpa only [countNonabsorbedResidues, ite_not] using
    (Finset.sum_boole (R := ℝ) (fun r : ZMod (2^n) => integerStateAt 0 D (r.val : ℤ) n ≠ absorbed)
      Finset.univ)

/-- The actual integer failure count is bounded by binary survival at any chosen horizon. -/
theorem failureCount_le_horizon (N : ℕ) (D : ℤ) (n : ℕ) :
    (failureCount N D : ℝ) ≤ (2 : ℝ)^(2*n) +
      (N : ℝ) * Binary.survival advance (fun p => p = absorbed) n ⟨0, D⟩ + (2 : ℝ)^n := by
  rw [count_survival_eq_residue_ratio]
  exact failureCount_le_residue_horizon N D n

/-- A natural-logarithm horizon with ample deterministic ordinary-clock room. -/
def countHorizon (N : ℕ) : ℕ := Nat.log 2 N / 4

/-- Every `N ≥ 16` has a positive counting horizon and both residue errors fit under `sqrt N`. -/
theorem countHorizon_bounds (N : ℕ) (hN : 16 ≤ N) :
    1 ≤ countHorizon N ∧
      (2 : ℝ)^(2 * countHorizon N) ≤ Real.sqrt N ∧
      (2 : ℝ)^(countHorizon N) ≤ Real.sqrt N ∧
      Real.log N ≤ 8 * (countHorizon N : ℝ) := by
  let L := Nat.log 2 N
  let n := countHorizon N
  have hL : 4 ≤ L := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hn : 1 ≤ n := by dsimp [n, countHorizon]; omega
  have h4 : 4*n ≤ L := by dsimp [n, countHorizon, L]; omega
  have h8 : L+1 ≤ 8*n := by dsimp [n, countHorizon, L] at *; omega
  have hp : 2^(4*n) ≤ N :=
    (Nat.pow_le_pow_right (by decide) h4).trans (Nat.pow_log_le_self 2 (by omega))
  have hpR : (2 : ℝ)^(4*n) ≤ (N : ℝ) := by exact_mod_cast hp
  have hpSq : ((2 : ℝ)^(2*n))^2 ≤ (N : ℝ) := by
    calc
      ((2 : ℝ)^(2*n))^2 = (2 : ℝ)^(2*n*2) := (pow_mul _ _ _).symm
      _ = (2 : ℝ)^(4*n) := by congr 1; omega
      _ ≤ (N : ℝ) := hpR
  have hroot : (2 : ℝ)^(2*n) ≤ Real.sqrt N := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    have hn0 : 0 ≤ (2 : ℝ)^(2*n) := by positivity
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  have hroot' : (2 : ℝ)^n ≤ Real.sqrt N := by
    exact (show (2 : ℝ)^n ≤ (2 : ℝ)^(2*n) by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 2*n)).trans hroot
  have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hlog : Real.log (N : ℝ) < Real.log ((2 : ℝ)^(L+1)) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hm := mul_le_mul_of_nonneg_left htwo (show (0 : ℝ) ≤ (L+1 : ℕ) by positivity)
  have h8R : ((L+1 : ℕ) : ℝ) ≤ 8*(n : ℝ) := by exact_mod_cast h8
  exact ⟨hn, hroot, hroot', by linarith⟩

/-- The offset-size expression occurring in the accepted uniform survival estimate. -/
def offsetLogSize (D : ℤ) : ℝ := 1 + Real.log (1 + |(D : ℝ)|)

theorem offsetLogSize_pos (D : ℤ) : 0 < offsetLogSize D := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ 1 + |(D : ℝ)| by linarith [abs_nonneg (D : ℝ)])
  dsimp [offsetLogSize]
  linarith

/-- The chosen horizon loses at most an absolute factor in the logarithmic square-root term. -/
theorem countHorizon_sqrt_bound (N : ℕ) (hN : 16 ≤ N) (D : ℤ) :
    Real.sqrt (offsetLogSize D / (countHorizon N : ℝ)) ≤
      4 * Real.sqrt (offsetLogSize D / Real.log N) := by
  obtain ⟨hn, _, _, hlog⟩ := countHorizon_bounds N hN
  have hnR : (0 : ℝ) < countHorizon N := by exact_mod_cast (by omega : 0 < countHorizon N)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hh := offsetLogSize_pos D
  have hr : 0 ≤ offsetLogSize D / Real.log N := by positivity
  have hm := mul_le_mul_of_nonneg_left hlog hr
  have hc : (offsetLogSize D / Real.log N) * Real.log N = offsetLogSize D :=
    div_mul_cancel₀ _ hl.ne'
  have hratio : offsetLogSize D / (countHorizon N : ℝ) ≤
      16 * (offsetLogSize D / Real.log N) := by
    apply (div_le_iff₀ hnR).mpr
    nlinarith [mul_nonneg hr hnR.le]
  calc
    Real.sqrt (offsetLogSize D / (countHorizon N : ℝ)) ≤
        Real.sqrt (16 * (offsetLogSize D / Real.log N)) := Real.sqrt_le_sqrt hratio
    _ = 4 * Real.sqrt (offsetLogSize D / Real.log N) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
      norm_num

/-- The explicitly named analytic premise to be discharged by the uniform survival proof. -/
def UniformBinarySurvivalBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℤ) (n : ℕ), 1 ≤ n →
    Binary.survival advance (fun p => p = absorbed) n ⟨0, D⟩ ≤
      C * Real.sqrt ((1 + Real.log (1 + |(D : ℝ)|)) / n)

/-- Conditional transfer from uniform binary survival to the exact finite integer failure bound. -/
theorem finite_count_bound_of_survival_bound (hSurv : UniformBinarySurvivalBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ D : ℤ,
      (failureCount N D : ℝ) ≤ min (N : ℝ) (C * ((N : ℝ) *
        Real.sqrt ((1 + Real.log (1 + |(D : ℝ)|)) / Real.log N) + Real.sqrt N)) := by
  obtain ⟨C, hC, hsurv⟩ := hSurv
  refine ⟨2 + 4*C, by linarith, ?_⟩
  intro N hN D
  apply le_min
  · exact_mod_cast failureCount_le_N N D
  · obtain ⟨hn, he1, he2, _⟩ := countHorizon_bounds N hN
    have hc := failureCount_le_horizon N D (countHorizon N)
    have hs := hsurv D (countHorizon N) hn
    have hroot := countHorizon_sqrt_bound N hN D
    have hC0 : 0 ≤ C := by linarith
    have hs' : Binary.survival advance (fun p => p = absorbed) (countHorizon N) ⟨0, D⟩ ≤
        4*C * Real.sqrt (offsetLogSize D / Real.log N) := by
      have hm := mul_le_mul_of_nonneg_left hroot hC0
      dsimp [offsetLogSize] at *
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ N by positivity)
    have hr0 : 0 ≤ (N : ℝ) * Real.sqrt (offsetLogSize D / Real.log N) := by positivity
    have hrc : 0 ≤ C * Real.sqrt (N : ℝ) := by positivity
    dsimp [offsetLogSize] at *
    nlinarith

#print axioms failureCount_le_horizon
#print axioms finite_count_bound_of_survival_bound

end
end Collatz.ShortcutPair
