import Collatz.Terras.Probability.Bitstrings
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! A ballot count for shortcut parity words at the zero-drift slope. -/

namespace Langlands.PassageDescentBook

open Collatz.Terras Filter
open scoped BigOperators

/-! ## Finite stopped-walk estimates -/

private noncomputable def bernoulliStep (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  p * f (x + (1 - p)) + (1 - p) * f (x - p)

private lemma step_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : ℝ → ℝ} {x : ℝ}
    (hu : f (x + (1 - p)) ≤ g (x + (1 - p))) (hd : f (x - p) ≤ g (x - p)) :
    bernoulliStep p f x ≤ bernoulliStep p g x :=
  add_le_add (mul_le_mul_of_nonneg_left hu hp) (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hp'))

private noncomputable def lowerProb (p : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 0 ≤ x then 1 else 0
  | n + 1, x => if 0 ≤ x then bernoulliStep p (lowerProb p n) x else 0

private noncomputable def stripProb (p B : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 0 ≤ x ∧ x ≤ B then 1 else 0
  | n + 1, x => if 0 ≤ x ∧ x ≤ B then bernoulliStep p (stripProb p B n) x else 0

private noncomputable def topProb (p B : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if B < x then 1 else 0
  | n + 1, x => if B < x then 1 else if 0 ≤ x then bernoulliStep p (topProb p B n) x else 0

private noncomputable def stripCost (p B : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if 0 ≤ x ∧ x ≤ B then 1 else 0
  | n + 1, x => if 0 ≤ x ∧ x ≤ B then 1 + bernoulliStep p (stripCost p B n) x else 0

private lemma lowerProb_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) (x : ℝ) :
    lowerProb p n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [lowerProb]; split <;> norm_num
  | succ n ih =>
    rw [lowerProb]
    split
    · calc
        _ ≤ bernoulliStep p (fun _ => 1) x := step_mono hp hp' (ih _) (ih _)
        _ = _ := by simp [bernoulliStep]
    · norm_num

private lemma lowerProb_le_exit_add {p B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (x : ℝ) : lowerProb p n x ≤ topProb p B n x + stripProb p B n x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : 0 ≤ x <;> by_cases hxx : x ≤ B <;>
      simp [lowerProb, topProb, stripProb, hx, hxx, not_lt.mpr, lt_of_not_ge]
  | succ n ih =>
    by_cases hxb : B < x
    · rw [topProb, if_pos hxb, stripProb, if_neg (fun h => hxb.not_ge h.2), add_zero]
      exact lowerProb_le_one hp hp' _ _
    have hxB : x ≤ B := le_of_not_gt hxb
    by_cases hx : 0 ≤ x
    · rw [lowerProb, if_pos hx, topProb, if_neg hxb, if_pos hx, stripProb, if_pos ⟨hx, hxB⟩]
      exact (step_mono hp hp' (g := fun y => topProb p B n y + stripProb p B n y)
        (ih _) (ih _)).trans_eq (by unfold bernoulliStep; ring)
    · simp [lowerProb, topProb, stripProb, hx, hxb]

-- The stopped linear potential bounds the chance of exiting through the top.
private lemma topProb_le_linear {p B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hB : 0 ≤ B)
    (n : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    topProb p B n x ≤ (x + 1) / (B + 1) := by
  have hb : 0 < B + 1 := by linarith
  induction n generalizing x with
  | zero =>
    rw [topProb]
    split
    · exact (le_div_iff₀ hb).mpr (by linarith)
    · exact div_nonneg (by linarith) hb.le
  | succ n ih =>
    rw [topProb]
    split
    · exact (le_div_iff₀ hb).mpr (by linarith)
    split
    · calc
        _ ≤ bernoulliStep p (fun y => (y + 1) / (B + 1)) x :=
          step_mono hp hp' (ih (by linarith)) (ih (by linarith))
        _ = _ := by unfold bernoulliStep; ring
    · exact div_nonneg (by linarith) hb.le

-- The stopped quadratic potential decreases by the variance at each active step.
private lemma stripCost_le_quadratic {p B : ℝ} (hp : 0 < p) (hp' : p < 1) (hB : 0 ≤ B)
    (n : ℕ) {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ B + 1) :
    stripCost p B n x ≤ (x + 1) * (B + 1 - x) / (p * (1 - p)) := by
  have hv : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp')
  have hnonneg (x : ℝ) (h : -1 ≤ x) (h' : x ≤ B + 1) :
      0 ≤ (x + 1) * (B + 1 - x) / (p * (1 - p)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hv.le
  induction n generalizing x with
  | zero =>
    rw [stripCost]
    split
    · rename_i h
      apply (le_div_iff₀ hv).mpr
      nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2), hB, sq_nonneg (p - 1 / 2)]
    · exact hnonneg x hx hx'
  | succ n ih =>
    rw [stripCost]
    split
    · rename_i h
      calc
        _ ≤ 1 + bernoulliStep p (fun y => (y + 1) * (B + 1 - y) / (p * (1 - p))) x :=
          add_le_add_right (step_mono hp.le hp'.le
            (f := stripCost p B n) (g := fun y => (y + 1) * (B + 1 - y) / (p * (1 - p)))
            (ih (by linarith only [h.1, hp']) (by linarith only [h.2, hp]))
            (ih (by linarith only [h.1, hp']) (by linarith only [h.2, hp]))) 1
        _ = _ := by unfold bernoulliStep; field_simp [hp.ne', ne_of_gt (sub_pos.mpr hp')]; ring
    · exact hnonneg x hx hx'

private lemma stripProb_antitone {p B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (x : ℝ) : stripProb p B (n + 1) x ≤ stripProb p B n x := by
  induction n generalizing x with
  | zero =>
    rw [stripProb, stripProb]
    split
    · have hpoint (y : ℝ) : stripProb p B 0 y ≤ 1 := by rw [stripProb]; split <;> norm_num
      exact (step_mono hp hp' (g := fun _ => 1) (hpoint _) (hpoint _)).trans_eq (by simp [bernoulliStep])
    · rfl
  | succ n ih =>
    rw [stripProb, stripProb]
    split
    · exact step_mono hp hp' (ih _) (ih _)
    · rfl

private lemma stripProb_mul_le_cost {p B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (x : ℝ) : ((n : ℝ) + 1) * stripProb p B n x ≤ stripCost p B n x := by
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero, zero_add, one_mul, stripProb, stripCost, le_refl]
  | succ n ih =>
    by_cases h : 0 ≤ x ∧ x ≤ B
    · have hle : stripProb p B (n + 1) x ≤ 1 := by
        have hh : Antitone fun j => stripProb p B j x :=
          antitone_nat_of_succ_le (fun j => stripProb_antitone hp hp' j x)
        exact (hh (Nat.zero_le _)).trans_eq (by simp [stripProb, h])
      have hcost : ((n : ℝ) + 1) * stripProb p B (n + 1) x ≤
          bernoulliStep p (stripCost p B n) x := by
        rw [stripProb, if_pos h]
        have hh := step_mono hp hp' (f := fun y => ((n : ℝ) + 1) * stripProb p B n y)
          (ih (x + (1 - p))) (ih (x - p))
        exact (show _ = bernoulliStep p (fun y => ((n : ℝ) + 1) * stripProb p B n y) x
          by unfold bernoulliStep; ring).trans_le hh
      rw [stripCost, if_pos h, Nat.cast_succ]
      linarith only [hcost, hle]
    · simp [stripProb, stripCost, h]

private lemma lowerProb_survival {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n : ℕ}
    (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    lowerProb p n x ≤ (1 + 3 / (p * (1 - p))) * (x + 1) / Real.sqrt n := by
  let B := Real.sqrt (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 < B := Real.sqrt_pos.2 hnR
  have hB1 : 1 ≤ B := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hB2 : B ^ 2 = n := Real.sq_sqrt hnR.le
  have hv : 0 < p * (1 - p) := mul_pos hp (sub_pos.mpr hp')
  by_cases hxb : B < x
  · refine (lowerProb_le_one hp.le hp'.le _ _).trans ?_
    apply (le_div_iff₀ hB).mpr
    have hh := mul_nonneg (show 0 ≤ 3 / (p * (1 - p)) by positivity) (show 0 ≤ x + 1 by linarith)
    nlinarith only [hxb, hh]
  have hxB := le_of_not_gt hxb
  have htop : topProb p B n x ≤ (x + 1) / B :=
    (topProb_le_linear hp.le hp'.le hB.le n (by linarith)).trans
      (div_le_div_of_nonneg_left (by linarith) hB (by linarith))
  have hcost := (stripProb_mul_le_cost hp.le hp'.le n x).trans
    (stripCost_le_quadratic hp hp' hB.le n (by linarith) (by linarith))
  have hstrip : stripProb p B n x ≤ (3 / (p * (1 - p))) * (x + 1) / B := by
    apply (le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity))
    calc
      _ ≤ (x + 1) * (B + 1 - x) / (p * (1 - p)) := hcost
      _ ≤ (x + 1) * (3 * B) / (p * (1 - p)) := by
        gcongr
        linarith only [hB1, hx]
      _ ≤ _ := by
        conv_rhs => rw [← mul_div_assoc]
        apply (le_div_iff₀ hB).mpr
        have hh : (x + 1) * (3 * B) / (p * (1 - p)) * B =
            (n : ℝ) * (3 / (p * (1 - p)) * (x + 1)) := by
          rw [← hB2]
          ring
        rw [hh]
        gcongr
        linarith
  exact (lowerProb_le_exit_add hp.le hp'.le n x).trans
    ((add_le_add htop hstrip).trans_eq (by ring))

/-! ## Weighted parity words -/

private noncomputable def bitWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

private noncomputable def bitStep (p : ℝ) (b : Bool) : ℝ :=
  (if b then 1 else 0) - p

private noncomputable def wordWeight {n : ℕ} (p : ℝ) (w : ParityWord n) : ℝ :=
  ∏ i, bitWeight p (w i)

private noncomputable def walk {n : ℕ} (p : ℝ) (w : ParityWord n) (i : ℕ) : ℝ :=
  ∑ j : Fin n, if j.val < i then bitStep p (w j) else 0

private lemma walk_full {n : ℕ} (p : ℝ) (w : ParityWord n) :
    walk p w n = (numOdd w : ℝ) - (n : ℝ) * p := by
  classical
  simp only [walk, Fin.isLt, if_pos, bitStep, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, numOdd, Finset.card_filter]
  push_cast
  rfl

private lemma wordWeight_numOdd {n : ℕ} (p : ℝ) (w : ParityWord n) :
    wordWeight p w = p ^ numOdd w * (1 - p) ^ (n - numOdd w) := by
  classical
  simp only [wordWeight, bitWeight]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, numOdd]
  congr 2
  have hc : (Finset.univ.filter fun i : Fin n => ¬w i = true) =
      (Finset.univ.filter fun i : Fin n => w i = true)ᶜ := by ext i; simp
  rw [hc, Finset.card_compl, Fintype.card_fin]

private noncomputable def ballotExpect {n : ℕ} (p : ℝ) (f : ParityWord n → ℝ) : ℝ :=
  ∑ w, wordWeight p w * f w

private noncomputable def ballotProb {n : ℕ} (p : ℝ) (f : ParityWord n → Prop) : ℝ :=
  open Classical in ballotExpect p (fun w => if f w then 1 else 0)

private lemma ballotProb_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : ParityWord n → Prop} (h : ∀ w, f w → g w) : ballotProb p f ≤ ballotProb p g := by
  classical
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (by rw [wordWeight_numOdd]; positivity)
  by_cases hf : f w
  · simp [hf, h w hf]
  · by_cases hg : g w <;> simp [hf, hg]

private lemma ballotExpect_cons {n : ℕ} (p : ℝ) (f : ParityWord (n + 1) → ℝ) :
    ballotExpect p f =
      p * ballotExpect p (fun w => f (Fin.cons true w)) +
      (1 - p) * ballotExpect p (fun w => f (Fin.cons false w)) := by
  let e : Bool × ParityWord n ≃ ParityWord (n + 1) := Fin.consEquiv (fun _ => Bool)
  have he (b : Bool) (w : ParityWord n) : e (b, w) = Fin.cons b w := rfl
  rw [ballotExpect, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ballotExpect, he, wordWeight, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, bitWeight, Bool.false_eq_true, if_false, if_true]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro w _ <;> ring

private lemma walk_cons {n : ℕ} (p : ℝ) (b : Bool) (w : ParityWord n) (i : ℕ) :
    walk p (Fin.cons b w) (i + 1) = bitStep p b + walk p w i := by
  simp only [walk, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ, if_pos,
    Fin.cons_zero, Fin.val_succ, Fin.cons_succ, Nat.add_lt_add_iff_right]

private def staysLower {n : ℕ} (p x : ℝ) (w : ParityWord n) : Prop :=
  ∀ i ≤ n, 0 ≤ x + walk p w i

private lemma staysLower_cons {n : ℕ} (p x : ℝ) (b : Bool) (w : ParityWord n) :
    staysLower p x (Fin.cons b w) ↔ 0 ≤ x ∧ staysLower p (x + bitStep p b) w := by
  constructor
  · intro h
    exact ⟨by simpa [walk] using h 0 (Nat.zero_le _),
      fun i hi => by simpa only [walk_cons, ← add_assoc] using h (i + 1) (Nat.succ_le_succ hi)⟩
  · rintro ⟨hx, h⟩ (i | i) hi
    · simpa [walk] using hx
    · simpa only [walk_cons, ← add_assoc] using h i (Nat.le_of_succ_le_succ hi)

private lemma ballotProb_lower {n : ℕ} (p x : ℝ) :
    ballotProb p (staysLower (n := n) p x) = lowerProb p n x := by
  classical
  induction n generalizing x with
  | zero =>
    have he (w : ParityWord 0) : staysLower p x w ↔ 0 ≤ x := by simp [staysLower, walk]
    by_cases hx : 0 ≤ x <;> simp [ballotProb, ballotExpect, lowerProb, wordWeight, he, hx]
  | succ n ih =>
    rw [ballotProb, ballotExpect_cons, lowerProb]
    have h (b : Bool) :
        ballotExpect p (fun w : ParityWord n => if staysLower p x (Fin.cons b w) then 1 else 0) =
        if 0 ≤ x then lowerProb p n (x + bitStep p b) else 0 := by
      by_cases hx : 0 ≤ x
      · simpa only [staysLower_cons, hx, true_and, if_pos, ballotProb] using ih (x + bitStep p b)
      · simp [ballotExpect, staysLower_cons, hx]
    rw [h, h]
    split
    · simp [bernoulliStep, bitStep, sub_eq_add_neg]
    · simp

/-! ## Binomial point mass from Stirling’s bounds -/

private noncomputable def binomMass (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

private lemma binomMass_eq_prob (p : ℝ) (n k : ℕ) :
    binomMass p n k = ballotProb p (fun w : ParityWord n => numOdd w = k) := by
  classical
  rw [ballotProb, ballotExpect]
  simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  unfold binomMass
  have h (w : ParityWord n) (hw : numOdd w = k) : wordWeight p w = p ^ k * (1 - p) ^ (n - k) := by
    rw [wordWeight_numOdd, hw]
  rw [Finset.sum_congr rfl (fun w hw => h w (Finset.mem_filter.mp hw).2), Finset.sum_const]
  rw [← Fintype.card_subtype, card_words_with_numOdd, nsmul_eq_mul, mul_assoc]

private lemma binomMass_recurrence {p : ℝ} (n k : ℕ) (hk : k < n) :
    ((k : ℝ) + 1) * (1 - p) * binomMass p n (k + 1) =
      ((n : ℝ) - k) * p * binomMass p n k := by
  have he : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le] using h
  unfold binomMass
  rw [pow_succ p, show n - k = n - (k + 1) + 1 by omega, pow_succ (1 - p)]
  linear_combination ((1 - p) * p ^ k * p * (1 - p) ^ (n - (k + 1))) * he

private lemma binomMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n k : ℕ) :
    0 ≤ binomMass p n k := by unfold binomMass; positivity

private lemma binomMass_le_mode {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n k : ℕ) :
    binomMass p n k ≤ binomMass p n ⌊((n : ℝ) + 1) * p⌋₊ := by
  let j := ⌊((n : ℝ) + 1) * p⌋₊
  have hu : (j : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hl : ((n : ℝ) + 1) * p < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : j ≤ n := by
    have h : (j : ℝ) < (n : ℝ) + 1 := hu.trans_lt (mul_lt_of_lt_one_right (by positivity) hp')
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  have hup : ∀ i < j, binomMass p n i ≤ binomMass p n (i + 1) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hi
    have h := binomMass_recurrence (p := p) n i (hi.trans_le hn)
    apply le_of_mul_le_mul_left _ (show 0 < ((i : ℝ) + 1) * (1 - p) by positivity)
    rw [h]
    exact mul_le_mul_of_nonneg_right (by linarith only [hi'.trans hu])
      (binomMass_nonneg hp.le hp'.le _ _)
  have hdown : ∀ i ≥ j, binomMass p n (i + 1) ≤ binomMass p n i := by
    intro i hi
    by_cases hin : i < n
    · have hi' : (j : ℝ) ≤ i := Nat.cast_le.mpr hi
      have h := binomMass_recurrence (p := p) n i hin
      apply le_of_mul_le_mul_left _ (show 0 < ((i : ℝ) + 1) * (1 - p) by positivity)
      rw [h]
      exact mul_le_mul_of_nonneg_right (by linarith only [hi', hl])
        (binomMass_nonneg hp.le hp'.le _ _)
    · have he : n.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simpa only [binomMass, he, Nat.cast_zero, zero_mul] using binomMass_nonneg hp.le hp'.le n i
  have hup' (d i : ℕ) (hi : i + d ≤ j) : binomMass p n i ≤ binomMass p n (i + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by omega)).trans (hup (i + d) (by omega))
  have hdown' := antitoneOn_nat_Ici_of_succ_le hdown
  rcases le_total k j with h | h
  · simpa only [Nat.add_sub_of_le h] using hup' (j - k) k (by omega)
  · exact hdown' (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

private lemma factorial_upper_stirling {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hseq : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hseq
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)).mp at hseq
  refine hseq.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

private lemma factorial_lower_stirling (n : ℕ) :
    Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)).trans
    (Stirling.le_factorial_stirling n)
  have hπ := Real.pi_gt_three
  nlinarith only [mul_nonneg (show 0 ≤ 2 * Real.pi - 1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]

private lemma binomMass_sqrt_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < n → binomMass p n k ≤ C / Real.sqrt n := by
  let δ := min p (1 - p) / 2
  have hδ : 0 < δ := by dsimp only [δ]; exact div_pos (lt_min hp (sub_pos.mpr hp')) (by norm_num)
  have hpδ : 2 * δ ≤ p := by dsimp only [δ]; linarith only [min_le_left p (1 - p)]
  have hqδ : 2 * δ ≤ 1 - p := by dsimp only [δ]; linarith only [min_le_right p (1 - p)]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max (Real.sqrt N) (Real.exp 1 / δ), by positivity, ?_⟩
  intro n k hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hprob : binomMass p n k ≤ 1 := by
    have htotal (m : ℕ) : ballotExpect (n := m) p (fun _ => 1) = 1 := by
      induction m with
      | zero => simp [ballotExpect, wordWeight]
      | succ m ih => rw [ballotExpect_cons, ih]; ring
    rw [binomMass_eq_prob]
    refine (ballotProb_mono hp.le hp'.le (g := fun _ => True) (fun _ _ => trivial)).trans_eq ?_
    simpa [ballotProb] using htotal n
  by_cases h : n < N
  · refine hprob.trans ((le_div_iff₀ hsqrt).mpr ?_)
    simpa only [one_mul] using (Real.sqrt_le_sqrt (Nat.cast_le.mpr h.le)).trans (le_max_left _ _)
  let j := ⌊((n : ℝ) + 1) * p⌋₊
  let l := n - j
  have hlarge := (div_lt_iff₀ hδ).mp (hN.trans_le (Nat.cast_le.mpr (le_of_not_gt h)))
  have hfloor := Nat.floor_le (show 0 ≤ ((n : ℝ) + 1) * p by positivity)
  have hceil := Nat.lt_floor_add_one (((n : ℝ) + 1) * p)
  change (j : ℝ) ≤ ((n : ℝ) + 1) * p at hfloor
  change ((n : ℝ) + 1) * p < (j : ℝ) + 1 at hceil
  have hj : j ≤ n := by
    have he : (j : ℝ) < (n : ℝ) + 1 := hfloor.trans_lt
      (mul_lt_of_lt_one_right (by positivity) hp')
    exact Nat.lt_succ_iff.mp (by exact_mod_cast he)
  have hjl : (j : ℝ) + (l : ℝ) = n := by exact_mod_cast Nat.add_sub_of_le hj
  have hjlo : δ * (n : ℝ) ≤ j := by
    have hh := mul_le_mul_of_nonneg_right hpδ hnR.le
    nlinarith only [hh, hlarge, hceil, hp]
  have hllo : δ * (n : ℝ) ≤ l := by
    have hh := mul_le_mul_of_nonneg_right hqδ hnR.le
    nlinarith only [hh, hlarge, hfloor, hjl, hp']
  have hjR : 0 < (j : ℝ) := (mul_pos hδ hnR).trans_le hjlo
  have hlR : 0 < (l : ℝ) := (mul_pos hδ hnR).trans_le hllo
  let e := Real.exp 1
  have he : 0 < e := by dsimp [e]; positivity
  have hlower := mul_le_mul (factorial_lower_stirling j) (factorial_lower_stirling l) (by positivity) (by positivity)
  change Real.sqrt j * ((j : ℝ) / e) ^ j * (Real.sqrt l * ((l : ℝ) / e) ^ l) ≤ _ at hlower
  have hfac : (n.choose j : ℝ) * ((j.factorial : ℝ) * l.factorial) = n.factorial := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hupper : (n.factorial : ℝ) ≤ e * Real.sqrt n * ((n : ℝ) / e) ^ n := factorial_upper_stirling hn
  have hratio (v : ℝ) (hv : 0 < v) (u : ℝ) (hu : 0 < u) :
      v * Real.log (u / v) ≤ u - v := calc
    _ ≤ v * (u / v - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hv)) hv.le
    _ = _ := by field_simp
  have hent : (((n : ℝ) * p / j) ^ j) * (((n : ℝ) * (1 - p) / l) ^ l) ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    linarith only [hratio _ hjR _ (by positivity : 0 < (n : ℝ) * p),
      hratio _ hlR _ (by positivity : 0 < (n : ℝ) * (1 - p)), hjl]
  have hmulti :
      (n.choose j : ℝ) * (Real.sqrt j * ((j : ℝ) / e) ^ j * (Real.sqrt l * ((l : ℝ) / e) ^ l)) ≤
        e * Real.sqrt n * ((n : ℝ) / e) ^ n :=
    (mul_le_mul_of_nonneg_left hlower (by positivity)).trans (hfac.trans_le hupper)
  have hs : δ * (n : ℝ) ≤ Real.sqrt j * Real.sqrt l := by
    rw [← Real.sqrt_mul hjR.le]
    have hm := mul_le_mul hjlo hllo (by positivity) hjR.le
    exact (Real.sqrt_sq (by positivity : 0 ≤ δ * (n : ℝ))).symm.trans_le (Real.sqrt_le_sqrt (by simpa only [pow_two] using hm))
  have hbin : binomMass p n j ≤ e / (δ * Real.sqrt n) := by
    have hcancel : 0 < ((j : ℝ) / e) ^ j * ((l : ℝ) / e) ^ l := by positivity
    have hfactor : binomMass p n j * (Real.sqrt j * Real.sqrt l) ≤ e * Real.sqrt n := by
      apply (le_of_mul_le_mul_right _ hcancel)
      have hprod := mul_le_mul_of_nonneg_right hmulti (show 0 ≤ p ^ j * (1 - p) ^ l by positivity)
      calc
        _ ≤ e * Real.sqrt n * ((n : ℝ) / e) ^ n * (p ^ j * (1 - p) ^ l) := by
          calc
            _ = (n.choose j : ℝ) * (Real.sqrt j * ((j : ℝ) / e) ^ j *
                (Real.sqrt l * ((l : ℝ) / e) ^ l)) * (p ^ j * (1 - p) ^ l) := by
              change (n.choose j : ℝ) * p ^ j * (1 - p) ^ l * (Real.sqrt j * Real.sqrt l) *
                (((j : ℝ) / e) ^ j * ((l : ℝ) / e) ^ l) = _
              ring
            _ ≤ _ := hprod
        _ = e * Real.sqrt n * ((((n : ℝ) * p / j) ^ j) * (((n : ℝ) * (1 - p) / l) ^ l)) *
            (((j : ℝ) / e) ^ j * ((l : ℝ) / e) ^ l) := by
          rw [show ((n : ℝ) / e) ^ n = ((n : ℝ) / e) ^ j * ((n : ℝ) / e) ^ l by
            rw [← pow_add, Nat.add_sub_of_le hj]]
          have hu : (n : ℝ) / e * p = ((n : ℝ) * p / j) * ((j : ℝ) / e) := by field_simp
          have hv : (n : ℝ) / e * (1 - p) = ((n : ℝ) * (1 - p) / l) * ((l : ℝ) / e) := by field_simp
          calc
            _ = e * Real.sqrt n * (((n : ℝ) / e * p) ^ j * ((n : ℝ) / e * (1 - p)) ^ l) := by
              rw [mul_pow, mul_pow]
              ring
            _ = _ := by rw [hu, hv, mul_pow, mul_pow]; ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hent (show 0 ≤ e * Real.sqrt n by positivity)
          simpa only [mul_one] using mul_le_mul_of_nonneg_right h hcancel.le
    have h := (mul_le_mul_of_nonneg_left hs (binomMass_nonneg hp.le hp'.le n j)).trans hfactor
    apply (le_div_iff₀ (by positivity)).mpr
    apply (le_of_mul_le_mul_right _ hsqrt)
    calc
      _ = δ * (n : ℝ) * binomMass p n j := by
        have hh := Real.sq_sqrt hnR.le
        linear_combination (δ * binomMass p n j) * hh
      _ ≤ _ := by simpa only [mul_comm (δ * (n : ℝ))] using h
  refine (binomMass_le_mode hp hp' n k).trans (hbin.trans ?_)
  rw [div_mul_eq_div_div]
  gcongr
  exact le_max_right _ _

/-! ## Three-block decomposition -/

private def wordAppendEquiv (a b : ℕ) : (ParityWord a × ParityWord b) ≃ ParityWord (a + b) where
  toFun w := Fin.append w.1 w.2
  invFun w := (fun i => w (i.castAdd b), fun i => w (i.natAdd a))
  left_inv w := by rcases w with ⟨u, v⟩; simp [Fin.append_left, Fin.append_right]
  right_inv w := Fin.append_castAdd_natAdd

private lemma wordWeight_append {a b : ℕ} (p : ℝ) (u : ParityWord a) (v : ParityWord b) :
    wordWeight p (Fin.append u v) = wordWeight p u * wordWeight p v := by
  simp only [wordWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private lemma walk_append_left {a b : ℕ} (p : ℝ) (u : ParityWord a) (v : ParityWord b)
    {i : ℕ} (hi : i ≤ a) : walk p (Fin.append u v) i = walk p u i := by
  rw [walk, Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
  have h (j : Fin b) : ¬a + j.val < i := by omega
  simp only [h, if_false, Finset.sum_const_zero, add_zero, walk]

private lemma walk_append_right {a b : ℕ} (p : ℝ) (u : ParityWord a) (v : ParityWord b) (i : ℕ) :
    walk p (Fin.append u v) (a + i) = walk p u a + walk p v i := by
  rw [walk, Fin.sum_univ_add]
  have h (j : Fin a) : j.val < a + i := by omega
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right, h, if_pos,
    Nat.add_lt_add_iff_left, walk, Fin.isLt]

private def flipReverse {n : ℕ} : ParityWord n ≃ ParityWord n where
  toFun w i := !(w i.rev)
  invFun w i := !(w i.rev)
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

private lemma flipReverse_weight {n : ℕ} (p : ℝ) (w : ParityWord n) :
    wordWeight (1 - p) (flipReverse w) = wordWeight p w := by
  unfold wordWeight
  have he (f : Fin n → ℝ) : (∏ j, f (Fin.revPerm j)) = ∏ j, f j := Equiv.prod_comp _ _
  rw [← he]
  apply Finset.prod_congr rfl
  intro i _
  change bitWeight (1 - p) (!(w i.rev.rev)) = bitWeight p (w i)
  rw [Fin.rev_rev]
  cases w i <;> simp [bitWeight]

private lemma flipReverse_walk {n : ℕ} (p : ℝ) (w : ParityWord n) {i : ℕ} (hi : i ≤ n) :
    walk (1 - p) (flipReverse w) i = walk p w (n - i) - walk p w n := by
  unfold walk
  have he (f : Fin n → ℝ) : (∑ j, f (Fin.revPerm j)) = ∑ j, f j := Equiv.sum_comp _ _
  rw [← he (fun j => if j.val < i then bitStep (1 - p) (flipReverse w j) else 0),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h : j.rev.val < i ↔ ¬j.val < n - i := by rw [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, flipReverse, Equiv.coe_fn_mk, Fin.rev_rev, Fin.isLt, if_pos, h, ite_not]
  by_cases hj : j.val < n - i <;> cases w j <;> simp [hj, bitStep]

private lemma ballotProb_flipReverse {n : ℕ} (p : ℝ) (f : ParityWord n → Prop) :
    ballotProb p (fun w => f (flipReverse w)) = ballotProb (1 - p) f := by
  classical
  unfold ballotProb ballotExpect
  rw [← (flipReverse (n := n)).sum_comp (fun w => wordWeight (1 - p) w * if f w then 1 else 0)]
  simp only [flipReverse_weight]

private lemma ballotExpect_append {a b : ℕ} (p : ℝ) (f : ParityWord (a + b) → ℝ) :
    ballotExpect p f = ∑ u : ParityWord a, ∑ v : ParityWord b,
      wordWeight p u * wordWeight p v * f (Fin.append u v) := by
  rw [ballotExpect, ← (wordAppendEquiv a b).sum_comp, Fintype.sum_prod_type]
  simp only [wordAppendEquiv, Equiv.coe_fn_mk, wordWeight_append]

-- The first block survives above zero. The reversed last block stays
-- below the endpoint excess. The middle block has one prescribed count.
private lemma three_block_ballot {a b c : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {D : ℝ} (C : ℝ)
    (hC : 0 ≤ C) (hpoint : ∀ k : ℕ, binomMass p b k ≤ C) :
    ballotProb p (fun w : ParityWord ((a + b) + c) =>
      staysLower p 0 w ∧ walk p w ((a + b) + c) = D) ≤
        C * lowerProb p a 0 * lowerProb (1 - p) c D := by
  classical
  let A (u : ParityWord a) : Prop := staysLower p 0 u
  let Z (z : ParityWord c) : Prop := staysLower (1 - p) D (flipReverse z)
  let R (u : ParityWord a) (v : ParityWord b) (z : ParityWord c) : Prop :=
    staysLower p 0 (Fin.append (Fin.append u v) z) ∧
      walk p (Fin.append (Fin.append u v) z) ((a + b) + c) = D
  have hR (u : ParityWord a) (v : ParityWord b) (z : ParityWord c) (h : R u v z) :
      A u ∧ Z z ∧ walk p v b = D - walk p u a - walk p z c := by
    have he := h.2
    rw [walk_append_right, walk_append_right] at he
    refine ⟨?_, ?_, by linarith only [he]⟩
    · intro i hi
      have hh := h.1 i (by omega)
      rw [walk_append_left p _ _ (by omega : i ≤ a + b), walk_append_left p _ _ hi] at hh
      exact hh
    · intro i hi
      rw [flipReverse_walk p z hi]
      have hh := h.1 ((a + b) + (c - i)) (by omega)
      rw [walk_append_right] at hh
      have he' := h.2
      rw [walk_append_right] at he'
      linarith only [hh, he']
  have hmass (E : ℝ) : ballotProb p (fun v : ParityWord b => walk p v b = E) ≤ C := by
    by_cases h : ∃ k : ℕ, (k : ℝ) - (b : ℝ) * p = E
    · obtain ⟨k, hk⟩ := h
      refine (ballotProb_mono hp.le hp'.le (g := fun v => numOdd v = k) (fun v hv => ?_)).trans ?_
      · rw [walk_full, ← hk] at hv
        exact Nat.cast_injective (R := ℝ) (sub_left_injective hv)
      · rw [← binomMass_eq_prob]
        exact hpoint k
    · have he (v : ParityWord b) : ¬walk p v b = E := fun hv => h ⟨numOdd v, by simpa [walk_full] using hv⟩
      simpa [ballotProb, ballotExpect, he] using hC
  have hrewrite : ballotProb p (fun w : ParityWord ((a + b) + c) =>
      staysLower p 0 w ∧ walk p w ((a + b) + c) = D) =
      ∑ u : ParityWord a, ∑ z : ParityWord c, wordWeight p u * wordWeight p z *
        ballotProb p (fun v : ParityWord b => R u v z) := by
    rw [ballotProb, ballotExpect_append, ← (wordAppendEquiv a b).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [ballotProb, ballotExpect, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change wordWeight p (Fin.append u v) * wordWeight p z *
      (@ite ℝ (R u v z) (Classical.propDecidable _) 1 0) = _
    rw [wordWeight_append]
    by_cases h : R u v z <;> simp [h]
    ring
  rw [hrewrite]
  have hbound (u : ParityWord a) (z : ParityWord c) :
      ballotProb p (fun v : ParityWord b => R u v z) ≤ (if A u then C else 0) * (if Z z then 1 else 0) := by
    by_cases hu : A u <;> by_cases hz : Z z
    · simpa only [hu, hz, if_pos, mul_one] using
        (ballotProb_mono hp.le hp'.le (fun v h => (hR u v z h).2.2)).trans (hmass _)
    all_goals
      have he (v : ParityWord b) : ¬R u v z := fun hv => by
        have hh := hR u v z hv
        tauto
      simp [ballotProb, ballotExpect, he, hu, hz]
  calc
    _ ≤ ∑ u : ParityWord a, ∑ z : ParityWord c, wordWeight p u * wordWeight p z *
        ((if A u then C else 0) * (if Z z then 1 else 0)) := by
      exact Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_left (hbound u z) (by simp only [wordWeight_numOdd]; positivity)))
    _ = C * ballotProb p A * ballotProb p Z := by
      simp only [ballotProb, ballotExpect, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (ParityWord a)))]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : A u <;> by_cases hz : Z z <;> simp [hu, hz]
      ring
    _ = _ := by rw [show ballotProb p A = lowerProb p a 0 from ballotProb_lower _ _,
      show ballotProb p Z = ballotProb (1 - p) (staysLower (n := c) (1 - p) D) from
        ballotProb_flipReverse _ _, ballotProb_lower]

private lemma endpoint_ballot_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n → ∀ D : ℝ, 0 ≤ D →
      ballotProb p (fun w : ParityWord n => staysLower p 0 w ∧ walk p w n = D) ≤
        C * (D + 1) / (Real.sqrt (n : ℝ)) ^ (3 : ℕ) := by
  obtain ⟨B, hB, hbin⟩ := binomMass_sqrt_bound hp hp'
  let L (q : ℝ) := 1 + 3 / (q * (1 - q))
  have hL : 0 < L p := by dsimp only [L]; positivity
  have hL' : 0 < L (1 - p) := by
    dsimp only [L]
    rw [sub_sub_cancel]
    positivity
  refine ⟨27 * B * L p * L (1 - p), by positivity, ?_⟩
  intro n hn D hD
  let a := n / 3
  let c := n - (a + a)
  have he : (a + a) + c = n := by dsimp only [a, c]; omega
  have ha : 0 < a := by dsimp only [a]; omega
  have hc : 0 < c := by dsimp only [a, c]; omega
  have hs (j : ℕ) (hj : n ≤ 9 * j) : Real.sqrt (n : ℝ) / 3 ≤ Real.sqrt j := by
    have h : (n : ℝ) ≤ 9 * (j : ℝ) := by exact_mod_cast hj
    have hh := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by norm_num] at hh
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hh])
  have hsa : Real.sqrt (n : ℝ) / 3 ≤ Real.sqrt a := hs a (by dsimp only [a]; omega)
  have hsc : Real.sqrt (n : ℝ) / 3 ≤ Real.sqrt c := hs c (by dsimp only [a, c]; omega)
  have hsa' : 0 < Real.sqrt (a : ℝ) := by positivity
  have hsc' : 0 < Real.sqrt (c : ℝ) := by positivity
  have hs' : 0 < Real.sqrt (n : ℝ) := by
    exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have h := three_block_ballot (a := a) (b := a) (c := c) hp hp' (D := D)
    (B / Real.sqrt a) (by positivity) (fun k => hbin a k ha)
  have hlo := lowerProb_survival hp hp' ha (show (0 : ℝ) ≤ 0 from le_rfl)
  have hhi := lowerProb_survival (sub_pos.mpr hp') (show 1 - p < 1 by linarith) hc hD
  rw [he] at h
  refine h.trans ?_
  calc
    _ ≤ (B / Real.sqrt a) * (L p / Real.sqrt a) * (L (1 - p) * (D + 1) / Real.sqrt c) := by
      have hlo' : lowerProb p a 0 ≤ L p / Real.sqrt a := by simpa only [L, zero_add, mul_one] using hlo
      have nonneg : 0 ≤ lowerProb (1 - p) c D := by
        rw [← ballotProb_lower, ballotProb, ballotExpect]
        apply Finset.sum_nonneg
        intro w _
        apply mul_nonneg
        · rw [wordWeight_numOdd, sub_sub_cancel]
          positivity
        · split <;> norm_num
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlo' (by positivity)) hhi nonneg (by positivity)
    _ ≤ (B / (Real.sqrt (n : ℝ) / 3)) * (L p / (Real.sqrt (n : ℝ) / 3)) *
        (L (1 - p) * (D + 1) / (Real.sqrt (n : ℝ) / 3)) := by
      exact mul_le_mul
        (mul_le_mul (div_le_div_of_nonneg_left hB.le (by positivity) hsa)
          (div_le_div_of_nonneg_left hL.le (by positivity) hsa) (by positivity) (by positivity))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hsc) (by positivity) (by positivity)
    _ = _ := by ring

/-! ## Change of weights and summation over endpoints -/

private lemma tilted_count_identity {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n : ℕ}
    (w : ParityWord n) :
    ((1 - p) / p) ^ walk p w n * wordWeight p w =
      Real.exp (-(n : ℝ) * Real.binEntropy p) := by
  have hr : 0 < (1 - p) / p := div_pos (sub_pos.mpr hp') hp
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have hk : numOdd w ≤ n := numOdd_le w
  rw [wordWeight_numOdd, Real.rpow_def_of_pos hr, ← Real.exp_log (pow_pos hp (numOdd w)),
    ← Real.exp_log (pow_pos hq (n - numOdd w)), ← Real.exp_add, ← Real.exp_add,
    Real.log_div hq.ne' hp.ne', Real.log_pow, Real.log_pow, Real.binEntropy, Real.log_inv, Real.log_inv,
    walk_full, Nat.cast_sub hk]
  congr 1
  ring

private lemma ballot_shifted_sum {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    open Classical in
    ((Finset.univ.filter (staysLower (n := n) p 0)).card : ℝ) *
        Real.exp (-(n : ℝ) * Real.binEntropy p) =
      ∑ j ∈ Finset.range (n + 1),
        ((1 - p) / p) ^ ((⌈(n : ℝ) * p⌉₊ : ℝ) + j - (n : ℝ) * p) *
          ballotProb p (fun w : ParityWord n => staysLower p 0 w ∧
            walk p w n = (⌈(n : ℝ) * p⌉₊ : ℝ) + j - (n : ℝ) * p) := by
  classical
  let r := ⌈(n : ℝ) * p⌉₊
  let ρ := (1 - p) / p
  change _ = ∑ j ∈ Finset.range (n + 1), ρ ^ ((r : ℝ) + j - (n : ℝ) * p) * _
  simp only [ballotProb, ballotExpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : staysLower p 0 w
  · rw [if_pos hw]
    have hr : r ≤ numOdd w := by
      have h := hw n le_rfl
      rw [walk_full, zero_add] at h
      exact Nat.ceil_le.mpr (sub_nonneg.mp h)
    let j := numOdd w - r
    have hj : j ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.sub_le _ _).trans (numOdd_le w)))
    have hj' : (r : ℝ) + (j : ℝ) = (numOdd w : ℝ) := by exact_mod_cast Nat.add_sub_of_le hr
    have he (k : ℕ) :
        walk p w n = (⌈(n : ℝ) * p⌉₊ : ℝ) + k - (n : ℝ) * p ↔ k = j := by
      change walk p w n = (r : ℝ) + k - (n : ℝ) * p ↔ k = j
      rw [walk_full, sub_left_inj, ← hj']
      constructor
      · intro hh
        exact_mod_cast (add_left_cancel hh).symm
      · rintro rfl
        rfl
    simp only [hw, true_and, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hj, if_true]
    rw [hj', ← walk_full]
    exact (tilted_count_identity hp hp' w).symm
  · simp [hw]

private lemma logTwoDivLogThree_bounds :
    1 / 2 < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 1 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · apply (lt_div_iff₀ h3).mpr
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h]
  · apply (div_lt_iff₀ h3).mpr
    simpa using Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)

private lemma card_staysLower_bound {p : ℝ} (hp : 1 / 2 < p) (hp' : p < 1) :
    open Classical in
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ((Finset.univ.filter (staysLower (n := n) p 0)).card : ℝ) ≤
        C * Real.exp ((n : ℝ) * Real.binEntropy p) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  classical
  have hp₀ : 0 < p := by linarith
  obtain ⟨C, hC, hbound⟩ := endpoint_ballot_bound hp₀ hp'
  let ρ := (1 - p) / p
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hp') hp₀
  have hρ' : ρ < 1 := (div_lt_iff₀ hp₀).mpr (by linarith)
  have hnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ.le]
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 2) * ρ ^ j) := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have h₂ := (summable_geometric_of_norm_lt_one hnorm).mul_left 2
    exact (h₁.add h₂).congr (fun j => by simp only [pow_one]; ring)
  let U := ∑' j : ℕ, ((j : ℝ) + 2) * ρ ^ j
  have hU : 0 < U := by
    have h := hsum.sum_le_tsum ({0} : Finset ℕ) (fun j _ => by positivity)
    simp at h
    exact (by norm_num : (0 : ℝ) < 2).trans_le h
  let V := (2 : ℝ) ^ (6 : ℕ) * (6 : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨max (C * U) V, by positivity, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h₆ : 6 ≤ n
  · let r := ⌈(n : ℝ) * p⌉₊
    have hr₀ : (n : ℝ) * p ≤ (r : ℝ) := Nat.le_ceil _
    have hr₁ : (r : ℝ) < (n : ℝ) * p + 1 := Nat.ceil_lt_add_one (by positivity)
    have hterm (j : ℕ) :
        ρ ^ ((r : ℝ) + j - (n : ℝ) * p) *
          ballotProb p (fun w : ParityWord n => staysLower p 0 w ∧
            walk p w n = (r : ℝ) + j - (n : ℝ) * p) ≤
            (C / (Real.sqrt (n : ℝ)) ^ (3 : ℕ)) * (((j : ℝ) + 2) * ρ ^ j) := by
      have hj : 0 ≤ (r : ℝ) + j - (n : ℝ) * p := by linarith only [hr₀, Nat.cast_nonneg (α := ℝ) j]
      have he : ((r : ℝ) + j - (n : ℝ) * p) + 1 ≤ (j : ℝ) + 2 := by linarith only [hr₁]
      have hbase : ρ ^ ((r : ℝ) + j - (n : ℝ) * p) ≤ ρ ^ j := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hρ hρ'.le (by linarith only [hr₀])
      calc
        _ ≤ ρ ^ ((r : ℝ) + j - (n : ℝ) * p) *
            (C * ((r : ℝ) + j - (n : ℝ) * p + 1) / (Real.sqrt (n : ℝ)) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left (hbound n h₆ _ hj) (by positivity)
        _ ≤ ρ ^ j * (C * ((j : ℝ) + 2) / (Real.sqrt (n : ℝ)) ^ (3 : ℕ)) := by
          exact mul_le_mul hbase (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left he hC.le) (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have hsum' := Finset.sum_le_sum (s := Finset.range (n + 1)) (fun j _ => hterm j)
    rw [← ballot_shifted_sum hp₀ hp' n, ← Finset.mul_sum] at hsum'
    have hsum₂ := hsum.sum_le_tsum (Finset.range (n + 1)) (fun j _ => by positivity)
    have hh := hsum'.trans (mul_le_mul_of_nonneg_left hsum₂ (by positivity))
    apply (le_of_mul_le_mul_right _ (Real.exp_pos (-(n : ℝ) * Real.binEntropy p)))
    refine hh.trans ?_
    have hroot : (Real.sqrt (n : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      norm_num
    rw [hroot, Real.rpow_neg hnR.le]
    have hE : Real.exp ((n : ℝ) * Real.binEntropy p) * Real.exp (-((n : ℝ) * Real.binEntropy p)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      _ = C * U * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
      _ ≤ max (C * U) V * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max (C * U) V * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ *
          (Real.exp ((n : ℝ) * Real.binEntropy p) * Real.exp (-((n : ℝ) * Real.binEntropy p))) := by
        rw [hE, mul_one]
      _ = _ := by
        rw [show -(n : ℝ) * Real.binEntropy p = -((n : ℝ) * Real.binEntropy p) by ring]
        ring
  · have hN : (n : ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
    have hcard : ((Finset.univ.filter (staysLower (n := n) p 0)).card : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by
      have hh := Finset.card_filter_le (s := (Finset.univ : Finset (ParityWord n)))
        (staysLower p 0)
      have hh' : ((Finset.univ.filter (staysLower (n := n) p 0)).card : ℝ) ≤ (2 : ℝ) ^ n := by
        simpa using (Nat.cast_le.mpr hh : (_ : ℝ) ≤ _)
      exact hh'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have he : 1 ≤ Real.exp ((n : ℝ) * Real.binEntropy p) := by
      exact Real.one_le_exp (mul_nonneg hnR.le (Real.binEntropy_nonneg hp₀.le hp'.le))
    refine hcard.trans ?_
    have hv : 1 ≤ (6 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hnR.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow hnR.le hN (by norm_num)
    have hh := mul_le_mul (le_max_right (C * U) V) he (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    have hhh := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) by positivity)
    refine le_trans ?_ hhh
    dsimp only [V]
    rw [mul_one, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hv

private lemma walk_prefix {n : ℕ} (p : ℝ) (w : ParityWord n) (i : ℕ) (hi : i ≤ n) :
    walk p w i = ((Finset.univ.filter (fun j : Fin n => j.val < i ∧ w j)).card : ℝ) -
      (i : ℝ) * p := by
  classical
  have hcard : (Finset.univ.filter (fun j : Fin n => j.val < i)).card = i := by
    let e : { j : Fin n // j.val < i } ≃ Fin i :=
      { toFun := fun j => ⟨j.1.val, j.2⟩
        invFun := fun j => ⟨⟨j.val, j.isLt.trans_le hi⟩, j.isLt⟩
        left_inv := fun j => rfl
        right_inv := fun j => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  calc
    walk p w i = (∑ j : Fin n, if j.val < i ∧ w j then (1 : ℝ) else 0) -
        (∑ j : Fin n, if j.val < i then 1 else 0) * p := by
      rw [walk, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val < i <;> simp [hj, bitStep]
    _ = _ := by rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, hcard]

/-- The number of length-`n` Terras parity words whose multiplicative
prefixes all stay at or above one. The tilt is at `log 2 / log 3`, and
`Real.binEntropy p / Real.log 2` is binary entropy in bits. -/
theorem ballot_survival_bound :
    open Classical in
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      let p := Real.log 2 / Real.log 3
      let κ := 1 - Real.binEntropy p / Real.log 2
      (((Finset.univ : Finset (ParityWord n)).filter (fun w => ∀ i ≤ n,
        (2 : ℕ) ^ i ≤ 3 ^ (Finset.univ.filter (fun j : Fin n => j.val < i ∧ w j)).card)).card : ℝ)
        ≤ C * (2 : ℝ) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (-κ * (n : ℝ)) := by
  classical
  let p := Real.log 2 / Real.log 3
  obtain ⟨C, hC, h⟩ := card_staysLower_bound logTwoDivLogThree_bounds.1 logTwoDivLogThree_bounds.2
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hfilter :
      ((Finset.univ : Finset (ParityWord n)).filter (fun w => ∀ i ≤ n,
        (2 : ℕ) ^ i ≤ 3 ^ (Finset.univ.filter (fun j : Fin n => j.val < i ∧ w j)).card)) =
          Finset.univ.filter (staysLower p 0) := by
    apply Finset.filter_congr
    intro w _
    unfold staysLower
    simp only [zero_add]
    refine forall_congr' (fun i => ?_)
    refine forall_congr' (fun hi => ?_)
    rw [walk_prefix p w i hi, sub_nonneg]
    change _ ↔ (i : ℝ) * (Real.log 2 / Real.log 3) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num))]
    have hcast : (((2 : ℕ) ^ i : ℕ) ≤ 3 ^ (Finset.univ.filter (fun j : Fin n => j.val < i ∧ w j)).card) ↔
        ((2 : ℝ) ^ i ≤ 3 ^ (Finset.univ.filter (fun j : Fin n => j.val < i ∧ w j)).card) := by
      exact_mod_cast (Iff.rfl : ((2 : ℕ) ^ i ≤ 3 ^ (Finset.univ.filter (fun j : Fin n => j.val < i ∧ w j)).card) ↔ _)
    rw [hcast, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [hfilter]
  refine (h n hn).trans_eq ?_
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(1 - Real.binEntropy p / Real.log 2) * (n : ℝ)) =
      Real.exp ((n : ℝ) * Real.binEntropy p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp
    ring
  rw [← he]
  ring

end Langlands.PassageDescentBook
