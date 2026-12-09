import Collatz.FiniteFirstEntrance
import Collatz.Terras.Parity.Residue
import Collatz.Terras.Probability.Bitstrings

/-!
# Finite first-passage descent

The stopping times refer to the Terras shortcut map. The time conversion
counts the extra ordinary step on each odd branch. The transport estimates
test the original weighted sample at every admissible clock, and the ladder
uses genuine first landings on the same orbit.
-/

open Function
open scoped BigOperators

namespace Langlands.PassageDescentBook

open Collatz.Terras

/-- The nominal multiplier at shortcut time `t` with `b` odd steps. -/
noncomputable def multiplier (t b : ℕ) : ℝ := 3 ^ b / 2 ^ t

/-- A genuine first passage at positive time. -/
def FirstPassage (n Y t : ℕ) : Prop :=
  0 < t ∧ (∀ i < t, Y < accelerated^[i] n) ∧ accelerated^[t] n ≤ Y

private lemma count_odd (t n : ℕ) :
    numOdd (parityPrefix t n) =
      ((Finset.range t).filter fun i => Odd (accelerated^[i] n)).card := by
  classical
  unfold numOdd
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simpa [parityPrefix, parityBit, Nat.not_even_iff_odd] using hi
  · intro i _ j _ h
    exact Fin.ext h
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    refine ⟨⟨i, Finset.mem_range.mp hi'.1⟩, ?_, rfl⟩
    simpa [parityPrefix, parityBit, Nat.not_even_iff_odd] using hi'.2

private lemma accelerated_eq_step_or_two (n : ℕ) :
    accelerated n = Collatz.step^[1 + if Odd n then 1 else 0] n := by
  by_cases hn : Even n
  · simp [accelerated, Collatz.step, hn, Nat.not_odd_iff_even.mpr hn]
  · have ho := Nat.not_even_iff_odd.mp hn
    have he : Even (3 * n + 1) := by
      obtain ⟨a, ha⟩ := ho
      exact ⟨3 * a + 2, by omega⟩
    simp [accelerated, Collatz.step, hn, ho, iterate_succ_apply', he]

/-- An accelerated orbit takes exactly one ordinary step per shortcut step,
plus one more per odd shortcut input. -/
theorem accelerated_iter_eq_collatz_step_iter (t n : ℕ) :
    accelerated^[t] n = Collatz.step^[t + numOdd (parityPrefix t n)] n := by
  induction t with
  | zero => simp [count_odd]
  | succ t ih =>
      classical
      simp only [count_odd] at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert, iterate_succ_apply']
      have hc : ((if Odd (accelerated^[t] n) then
          insert t ((Finset.range t).filter fun i => Odd (accelerated^[i] n))
          else (Finset.range t).filter fun i => Odd (accelerated^[i] n))).card =
          ((Finset.range t).filter fun i => Odd (accelerated^[i] n)).card +
            if Odd (accelerated^[t] n) then 1 else 0 := by
        split_ifs
        · rw [Finset.card_insert_of_notMem (by simp)]
        · simp
      rw [hc]
      let b := ((Finset.range t).filter fun i => Odd (accelerated^[i] n)).card
      let e : ℕ := if Odd (accelerated^[t] n) then 1 else 0
      change accelerated (accelerated^[t] n) = Collatz.step^[t + 1 + (b + e)] n
      rw [show t + 1 + (b + e) = (1 + e) + (t + b) by omega, iterate_add_apply]
      calc
        _ = Collatz.step^[1 + e] (accelerated^[t] n) := accelerated_eq_step_or_two _
        _ = _ := congrArg (Collatz.step^[1 + e]) ih

/-- Shortcut time `t` can be realized within ordinary time `2 * t`. -/
theorem exists_collatz_step_iter_eq (t n : ℕ) :
    ∃ k ≤ 2 * t, Collatz.step^[k] n = accelerated^[t] n := by
  have h := numOdd_le (parityPrefix t n)
  exact ⟨_, by omega, (accelerated_iter_eq_collatz_step_iter t n).symm⟩

/-- Sum of the odd-branch reciprocal corrections through time `t`. -/
noncomputable def oddSum (n t : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range t).filter (fun i => Odd (accelerated^[i] n)),
    1 / (3 * (accelerated^[i] n : ℝ))

private lemma nominal_le_iterate_le_exp {n t : ℕ} (hn : 0 < n) :
    let q := multiplier t (numOdd (parityPrefix t n))
    q * n ≤ (accelerated^[t] n : ℝ) ∧
      (accelerated^[t] n : ℝ) ≤ q * n * Real.exp (oddSum n t) := by
  dsimp
  open Collatz.FiniteFirstEntrance in
  have heq : (accelerated^[t] n : ℝ) =
      multiplier t (numOdd (parityPrefix t n)) * n * (correctionProduct n t : ℝ) := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) (iterate_eq_nominal_mul_correction n t hn)
    push_cast at h
    simpa [multiplier, mul_comm (n : ℝ)] using h
  rw [heq]
  constructor
  · have h : (1 : ℝ) ≤ (Collatz.FiniteFirstEntrance.correctionProduct n t : ℝ) := by
      exact_mod_cast Collatz.FiniteFirstEntrance.correctionProduct_one_le n t
    simpa using mul_le_mul_of_nonneg_left h (show
      0 ≤ multiplier t (numOdd (parityPrefix t n)) * n by unfold multiplier; positivity)
  · apply mul_le_mul_of_nonneg_left _ (by unfold multiplier; positivity)
    rw [Collatz.FiniteFirstEntrance.correctionProduct, Rat.cast_prod, oddSum, Real.exp_sum]
    rw [Finset.prod_filter]
    have h0 : ∀ i : ℕ, (0 : ℝ) ≤ (Collatz.FiniteFirstEntrance.oddCorrection (accelerated^[i] n) : ℝ) := fun i => by
      unfold Collatz.FiniteFirstEntrance.oddCorrection; split_ifs <;> positivity
    have hle : ∀ i : ℕ, (Collatz.FiniteFirstEntrance.oddCorrection (accelerated^[i] n) : ℝ) ≤
        if Odd (accelerated^[i] n) then Real.exp (1 / (3 * (accelerated^[i] n : ℝ))) else 1 := fun i => by
      by_cases hi : Even (accelerated^[i] n)
      · simp [Collatz.FiniteFirstEntrance.oddCorrection, hi, Nat.not_odd_iff_even.mpr hi]
      · simpa [Collatz.FiniteFirstEntrance.oddCorrection, hi, Nat.not_even_iff_odd.mp hi,
          add_comm]
          using Real.add_one_le_exp (1 / (3 * (accelerated^[i] n : ℝ)))
    induction Finset.range t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a) ih (Finset.prod_nonneg fun i _ => h0 i) ((h0 a).trans (hle a))

/-- The first crossing is a halving. Its carry is at most the landing
height times the sum of the reciprocal odd corrections. -/
theorem firstPassage_carry_le_oddSum {n Y t : ℕ} (h : FirstPassage n Y t) :
    let y := accelerated^[t] n
    let q := multiplier t (numOdd (parityPrefix t n))
    (Y < 2 * y ∧ y ≤ Y) ∧
      (q * n ≤ (y : ℝ) ∧ (y : ℝ) ≤ q * n * Real.exp (oddSum n t)) ∧
      (0 ≤ (y : ℝ) - q * n ∧ (y : ℝ) - q * n ≤ (y : ℝ) * oddSum n t) := by
  obtain ⟨ht, hbefore, hafter⟩ := h
  have hn : 0 < n := by simpa using (Nat.zero_le Y).trans_lt (hbefore 0 ht)
  have hband : Y < 2 * accelerated^[t] n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    have hx := hbefore t (Nat.lt_succ_self t)
    rw [iterate_succ_apply'] at hafter ⊢
    by_cases he : Even (accelerated^[t] n)
    · rwa [two_mul_accelerated_eq_of_even he]
    · have ho := two_mul_accelerated_eq_of_not_even he
      omega
  have hb := nominal_le_iterate_le_exp (t := t) hn
  refine ⟨⟨hband, hafter⟩, hb, sub_nonneg.mpr hb.1, ?_⟩
  have he := Real.exp_pos (oddSum n t)
  have h₁ := (div_le_iff₀ he).mpr hb.2
  rw [div_eq_mul_inv, ← Real.exp_neg] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-oddSum n t))
    (show (0 : ℝ) ≤ (accelerated^[t] n : ℝ) by positivity)
  linarith

/-- Uniform carry bound in terms of the number of odd inputs and elapsed time. -/
theorem firstPassage_carry_le {n Y t : ℕ} (h : FirstPassage n Y t) :
    let y := accelerated^[t] n
    let b := numOdd (parityPrefix t n)
    let q := multiplier t b
    (0 ≤ (y : ℝ) - q * n ∧ (y : ℝ) - q * n ≤ (b : ℝ) / 3) ∧
      (b : ℝ) / 3 ≤ (t : ℝ) / 3 := by
  have hc := (firstPassage_carry_le_oddSum h).2.2
  refine ⟨⟨hc.1, hc.2.trans ?_⟩, ?_⟩
  · rw [oddSum, Finset.mul_sum, count_odd]
    calc
      _ ≤ ∑ _i ∈ (Finset.range t).filter (fun i => Odd (accelerated^[i] n)), (1 : ℝ) / 3 := by
        apply Finset.sum_le_sum
        intro i hi
        have hx := h.2.1 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have hxy : (accelerated^[t] n : ℝ) ≤ (accelerated^[i] n : ℝ) := by
          exact_mod_cast h.2.2.trans hx.le
        have hpos : (0 : ℝ) < (accelerated^[i] n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      _ = _ := by simp [div_eq_mul_inv]
  · exact div_le_div_of_nonneg_right (by exact_mod_cast numOdd_le (parityPrefix t n)) (by norm_num)

/-- The sign of the carry uses the plus branch. For the minus shortcut,
the first passage from seven below six follows `7 → 10 → 5`. -/
theorem minusShortcut_negative_carry :
    let T := fun n : ℕ => if Even n then n / 2 else (3 * n - 1) / 2
    T 7 = 10 ∧ T^[2] 7 = 5 ∧ (5 : ℝ) - multiplier 2 1 * 7 < 0 := by
  norm_num [Nat.even_iff, multiplier, iterate_succ_apply']

/-! ## Clock counts and weighted first-passage transport -/

/-- At a fixed elapsed time, an interval of multipliers permits only
logarithmically many odd counts in its endpoint ratio. -/
theorem clock_oddCount_card_le (t : ℕ) {L U : ℝ} (hL : 0 < L) :
    ((Finset.range (t + 1)).filter
      (fun b => L ≤ multiplier t b ∧ multiplier t b ≤ U)).card ≤
        Nat.clog 3 ⌈U / L⌉₊ + 1 := by
  classical
  let A := (Finset.range (t + 1)).filter
    (fun b => L ≤ multiplier t b ∧ multiplier t b ≤ U)
  change A.card ≤ _
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    let c := Nat.clog 3 ⌈U / L⌉₊
    have ha := (Finset.mem_filter.mp (A.min'_mem hA)).2.1
    have hsub : A ⊆ Finset.Icc a (a + c) := by
      intro b hb
      have hab : a ≤ b := A.min'_le b hb
      have hU := (Finset.mem_filter.mp hb).2.2
      have heq : multiplier t b = multiplier t a * (3 : ℝ) ^ (b - a) := by
        unfold multiplier
        nth_rw 1 [show b = a + (b - a) by omega]
        rw [pow_add]
        ring
      have hp : (3 : ℝ) ^ (b - a) ≤ U / L := by
        apply (le_div_iff₀ hL).mpr
        rw [heq] at hU
        calc
          _ ≤ multiplier t a * (3 : ℝ) ^ (b - a) := by
            rw [mul_comm _ L]
            exact mul_le_mul_of_nonneg_right ha (by positivity)
          _ ≤ U := hU
      have hc : (U / L : ℝ) ≤ (3 : ℝ) ^ c :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 3) ⌈U / L⌉₊)
      have hbc := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp (hp.trans hc)
      exact Finset.mem_Icc.mpr ⟨hab, by omega⟩
    calc
      A.card ≤ (Finset.Icc a (a + c)).card := Finset.card_le_card hsub
      _ = c + 1 := by rw [Nat.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

/-- Membership in a closed arc of width one on the circle of circumference
`R`. Dividing the coordinate by `R` gives an arc of length `1 / R`. -/
def Arc (R : ℕ) (a x : ℝ) : Prop :=
  ∃ k : ℤ, a + (k : ℝ) * R ≤ x ∧ x ≤ a + (k : ℝ) * R + 1

/-- The total weight of the sample entries satisfying a predicate. -/
noncomputable def mass {ι : Type*} (S : Finset ι) (w : ι → ℝ) (p : ι → Prop) : ℝ :=
  open Classical in ∑ x ∈ S.filter p, w x

private lemma mass_cover_le {ι κ : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (J : Finset κ) (p : ι → Prop) (A : κ → ι → Prop)
    (hcover : ∀ x ∈ S, p x → ∃ j ∈ J, A j x) :
    mass S w p ≤ ∑ j ∈ J, mass S w (A j) := by
  classical
  simp only [mass, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp : p x
  · obtain ⟨j, hj, hA⟩ := hcover x hx hp
    rw [if_pos hp]
    calc
      w x = (if A j x then w x else 0) := (if_pos hA).symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun i => if A i x then w x else 0)
        (fun i _ => by split_ifs; exacts [hw x hx, le_rfl]) hj
  · rw [if_neg hp]
    exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [hw x hx, le_rfl]

/-- The finite first-passage transport bound. The clock set can be any cover
of the actual clock pairs. The arc estimate refers to the original sample,
including entries whose orbits have a different clock or no passage. -/
theorem singleStage_firstPassage_transport {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (Y Tmax r : ℕ) (B : Finset (ZMod (2 ^ r))) (clocks : Finset (ℕ × ℕ))
    {C : ℝ} (hC : 0 ≤ C)
    (hclock : ∀ m ∈ S, ∀ t ≤ Tmax, FirstPassage (x m) Y t →
      (t, numOdd (parityPrefix t (x m))) ∈ clocks)
    (harc : ∀ c ∈ clocks, ∀ a : ℝ,
      mass S w (fun m => Arc (2 ^ r) a (multiplier c.1 c.2 * x m)) ≤ C / (2 ^ r : ℕ)) :
    mass S w (fun m => ∃ t ≤ Tmax, FirstPassage (x m) Y t ∧
      ((accelerated^[t] (x m) : ℕ) : ZMod (2 ^ r)) ∈ B) ≤
        (clocks.card : ℝ) * B.card * ((Tmax : ℝ) / 3 + 2) * (C / (2 ^ r : ℕ)) := by
  classical
  let J := (clocks ×ˢ B) ×ˢ Finset.range (⌊(Tmax : ℝ) / 3⌋₊ + 1)
  let A := fun (j : ((ℕ × ℕ) × ZMod (2 ^ r)) × ℕ) (m : ι) =>
    Arc (2 ^ r) ((j.1.2.val : ℝ) - j.2 - 1) (multiplier j.1.1.1 j.1.1.2 * x m)
  let p : ι → Prop := fun m => ∃ t ≤ Tmax, FirstPassage (x m) Y t ∧
    ((accelerated^[t] (x m) : ℕ) : ZMod (2 ^ r)) ∈ B
  have hcover := mass_cover_le S w hw J p A (by
    intro m hm hp
    obtain ⟨t, ht, hpass, hbad⟩ := hp
    let y := accelerated^[t] (x m)
    let c := (t, numOdd (parityPrefix t (x m)))
    let E : ℝ := y - multiplier c.1 c.2 * x m
    let j := ⌊E⌋₊
    have hc := firstPassage_carry_le hpass
    have hE : 0 ≤ E := hc.1.1
    have hEj : E ≤ (Tmax : ℝ) / 3 :=
      hc.1.2.trans (hc.2.trans (by gcongr))
    have hj : j ≤ ⌊(Tmax : ℝ) / 3⌋₊ := Nat.floor_mono hEj
    refine ⟨((c, (y : ZMod (2 ^ r))), j), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hclock m hm t ht hpass, hbad⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
    · refine ⟨(y / 2 ^ r : ℕ), ?_⟩
      have hy : (y : ℝ) = ((y : ZMod (2 ^ r)).val : ℝ) +
          (y / 2 ^ r : ℕ) * (2 ^ r : ℕ) := by
        rw [ZMod.val_natCast]
        exact_mod_cast (Nat.mod_add_div y (2 ^ r)).symm.trans (by rw [Nat.mul_comm])
      have hjlo : (j : ℝ) ≤ E := Nat.floor_le hE
      have hjhi : E < (j : ℝ) + 1 := Nat.lt_floor_add_one E
      change ((y : ZMod (2 ^ r)).val : ℝ) - j - 1 + (y / 2 ^ r : ℕ) * (2 ^ r : ℕ)
          ≤ multiplier c.1 c.2 * x m ∧ multiplier c.1 c.2 * x m ≤
        ((y : ZMod (2 ^ r)).val : ℝ) - j - 1 + (y / 2 ^ r : ℕ) * (2 ^ r : ℕ) + 1
      dsimp only [E] at hjlo hjhi
      constructor <;> linarith only [hy, hjlo, hjhi])
  refine hcover.trans ?_
  calc
    ∑ j ∈ J, mass S w (A j) ≤ ∑ _j ∈ J, C / (2 ^ r : ℕ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact harc j.1.1 (Finset.mem_product.mp (Finset.mem_product.mp hj).1).1 _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, J, Finset.card_product, Finset.card_range,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfloor : (⌊(Tmax : ℝ) / 3⌋₊ : ℝ) ≤ (Tmax : ℝ) / 3 := Nat.floor_le (by positivity)
      gcongr
      linarith

/-- Clock pairs with elapsed time at most `Tmax` and multiplier in `[L,U]`. -/
noncomputable def admissibleClocks (Tmax : ℕ) (L U : ℝ) : Finset (ℕ × ℕ) :=
  open Classical in
  (Finset.Icc 1 Tmax).biUnion fun t =>
    ((Finset.range (t + 1)).filter (fun b => L ≤ multiplier t b ∧ multiplier t b ≤ U)).image
      (Prod.mk t)

/-- A bounded endpoint ratio costs a bounded number of odd counts per elapsed time. -/
theorem admissibleClocks_card_le (Tmax : ℕ) {L U : ℝ} (hL : 0 < L) :
    (admissibleClocks Tmax L U).card ≤ Tmax * (Nat.clog 3 ⌈U / L⌉₊ + 1) := by
  classical
  unfold admissibleClocks
  have h := Finset.card_biUnion_le_card_mul (Finset.Icc 1 Tmax)
    (fun t => ((Finset.range (t + 1)).filter
      (fun b => L ≤ multiplier t b ∧ multiplier t b ≤ U)).image (Prod.mk t))
    (Nat.clog 3 ⌈U / L⌉₊ + 1)
    (fun t _ => Finset.card_image_le.trans (clock_oddCount_card_le t hL))
  simpa using h

/-- When the passage height dominates the carry, support bounds place each
actual clock in a fixed interval of multipliers. -/
theorem firstPassage_mem_admissibleClocks {n Y t Tmax : ℕ} {Xlo Xhi : ℝ}
    (ht : t ≤ Tmax) (h : FirstPassage n Y t) (hlo : 0 < Xlo)
    (hnlo : Xlo ≤ n) (hnhi : (n : ℝ) ≤ Xhi)
    (hheight : (Tmax : ℝ) / 3 ≤ (Y : ℝ) / 4) :
    (t, numOdd (parityPrefix t n)) ∈
      admissibleClocks Tmax (Y / (4 * Xhi)) (Y / Xlo) := by
  classical
  let b := numOdd (parityPrefix t n)
  let q := multiplier t b
  have hq : 0 ≤ q := by unfold q multiplier; positivity
  have hhi : 0 < Xhi := hlo.trans_le (hnlo.trans hnhi)
  have hband := (firstPassage_carry_le_oddSum h).1
  have hl : (Y : ℝ) < 2 * (accelerated^[t] n : ℝ) := by exact_mod_cast hband.1
  have hU : (accelerated^[t] n : ℝ) ≤ Y := by exact_mod_cast hband.2
  have hqlo : (Y : ℝ) / 4 ≤ q * n := by
    have hb := firstPassage_carry_le h
    have hT : (t : ℝ) / 3 ≤ (Tmax : ℝ) / 3 := by gcongr
    linarith only [hl, hb.1.2, hb.2, hT, hheight]
  have hqup : q * n ≤ (Y : ℝ) :=
    (firstPassage_carry_le_oddSum h).2.1.1.trans hU
  have hL : (Y : ℝ) / (4 * Xhi) ≤ q := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hqlo.trans (mul_le_mul_of_nonneg_left hnhi hq)]
  have hU' : q ≤ (Y : ℝ) / Xlo := (le_div_iff₀ hlo).mpr
    ((mul_le_mul_of_nonneg_left hnlo hq).trans hqup)
  unfold admissibleClocks
  apply Finset.mem_biUnion.mpr
  refine ⟨t, Finset.mem_Icc.mpr ⟨h.1, ht⟩, Finset.mem_image.mpr ⟨b, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (numOdd_le _)), hL, hU'⟩

/-! ## Parity tails and descent through a threshold ladder -/

/-- A residue is bad when none of its positive-length prefixes up to `r`
has a multiplier bounded by the cutoff. -/
noncomputable def badPrefixes (r : ℕ) (cutoff : ℝ) : Finset (ZMod (2 ^ r)) :=
  open Classical in
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  Finset.univ.filter fun u =>
    ∀ j ∈ Finset.Icc 1 r, cutoff < multiplier j (numOdd (parityPrefix j u.val))

private lemma oddSum_le_time_div {n Y t : ℕ} (hY : 0 < Y)
    (h : ∀ i < t, Y < accelerated^[i] n) :
    oddSum n t ≤ (t : ℝ) / (3 * Y) := by
  classical
  unfold oddSum
  calc
    _ ≤ ∑ _i ∈ (Finset.range t).filter (fun i => Odd (accelerated^[i] n)),
        (1 : ℝ) / (3 * Y) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := h i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hx : (Y : ℝ) ≤ (accelerated^[i] n : ℝ) := by exact_mod_cast hi'.le
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    _ ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) / (3 * Y) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = _ := by simp [div_eq_mul_inv]

/-- A good block forces a crossing whenever its nominal contraction can pay
for all odd corrections while the orbit stays above the target. -/
theorem goodPrefix_forces_passage {n Y r : ℕ} {cutoff : ℝ} (hY : 0 < Y)
    (hgood : (n : ZMod (2 ^ r)) ∉ badPrefixes r cutoff)
    (hsize : cutoff * n * Real.exp ((r : ℝ) / (3 * Y)) ≤ Y) :
    ∃ j ≤ r, accelerated^[j] n ≤ Y := by
  classical
  by_contra hmiss
  push Not at hmiss
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  simp only [badPrefixes, Finset.mem_filter, Finset.mem_univ, true_and] at hgood
  push Not at hgood
  obtain ⟨j, hj, hq⟩ := hgood
  have hjr := (Finset.mem_Icc.mp hj).2
  have hmod : Nat.ModEq (2 ^ r) n (n % (2 ^ r)) :=
    (Nat.mod_modEq n (2 ^ r)).symm
  have hword := parityPrefix_eq_of_modEq_twoPow
    (k := j) (hmod.of_dvd (pow_dvd_pow 2 hjr))
  rw [ZMod.val_natCast, ← hword] at hq
  have hn : 0 < n := by simpa using hY.trans (hmiss 0 (Nat.zero_le r))
  have hS := oddSum_le_time_div hY (t := j)
    (fun i hi => hmiss i (hi.le.trans hjr))
  have hSj : oddSum n j ≤ (r : ℝ) / (3 * Y) :=
    hS.trans (div_le_div_of_nonneg_right (by exact_mod_cast hjr) (by positivity))
  have hqpos : 0 ≤ multiplier j (numOdd (parityPrefix j n)) := by
    unfold multiplier
    positivity
  have hcontra : (accelerated^[j] n : ℝ) ≤ Y := calc
    _ ≤ multiplier j (numOdd (parityPrefix j n)) * n * Real.exp (oddSum n j) :=
      (nominal_le_iterate_le_exp (t := j) hn).2
    _ ≤ cutoff * n * Real.exp ((r : ℝ) / (3 * Y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hq (by positivity)) (Real.exp_le_exp.mpr hSj)
        (Real.exp_pos _).le (mul_nonneg (hqpos.trans hq) (by positivity))
    _ ≤ Y := hsize
  exact (hmiss j hjr).not_ge (by exact_mod_cast hcontra)

private lemma firstPassage_of_hit {n Y t : ℕ} (hn : Y < n) (ht : accelerated^[t] n ≤ Y) :
    ∃ j ≤ t, FirstPassage n Y j := by
  let h : ∃ j, accelerated^[j] n ≤ Y := ⟨t, ht⟩
  refine ⟨Nat.find h, Nat.find_min' h ht, ?_, ?_, Nat.find_spec h⟩
  · by_contra! hz
    have he : Nat.find h = 0 := by omega
    have hle := Nat.find_spec h
    rw [he] at hle
    exact hn.not_ge hle
  · intro j hj
    exact lt_of_not_ge (Nat.find_min h hj)

/-- Given a first passage at a larger threshold, a suitable block from its
landing yields a genuine first passage on the original orbit at the smaller
threshold. Both arrivals can occur at the same time. -/
private lemma firstPassage_extend {n Y Z t r : ℕ} (hYZ : Z ≤ Y)
    (hpass : FirstPassage n Y t)
    (hblock : ∃ j ≤ r, accelerated^[j] (accelerated^[t] n) ≤ Z) :
    ∃ u ≤ t + r, FirstPassage n Z u := by
  obtain ⟨j, hj, hh⟩ := hblock
  have hn : Z < n := hYZ.trans_lt (by simpa using hpass.2.1 0 hpass.1)
  rw [← iterate_add_apply] at hh
  obtain ⟨u, hu, hp⟩ := firstPassage_of_hit hn hh
  exact ⟨u, by omega, hp⟩

/-- Descent through a finite threshold ladder on a single orbit. At the
startup and each subsequent stage the block condition gives a quantitative
criterion for continuing. Avoidance is tested at genuine first landings. -/
theorem multiStage_passage_descent
    (Y r : ℕ → ℕ) (cutoff : ℕ → ℝ) (s rStart n : ℕ) (cutoffStart : ℝ)
    (hYpos : ∀ i ≤ s, 0 < Y i) (hY : ∀ i < s, Y (i + 1) ≤ Y i)
    (hstart : Y 0 < n)
    (hsizeStart : cutoffStart * n * Real.exp ((rStart : ℝ) / (3 * Y 0)) ≤ Y 0)
    (hsize : ∀ i < s, 0 ≤ cutoff i ∧
      cutoff i * Y i * Real.exp ((r i : ℝ) / (3 * Y (i + 1))) ≤ Y (i + 1))
    (hgoodStart : (n : ZMod (2 ^ rStart)) ∉ badPrefixes rStart cutoffStart)
    (hgood : ∀ i < s, ∀ t ≤ rStart + ∑ j ∈ Finset.range i, r j,
      FirstPassage n (Y i) t →
      ((accelerated^[t] n : ℕ) : ZMod (2 ^ r i)) ∉ badPrefixes (r i) (cutoff i)) :
    ∃ k ≤ 2 * (rStart + ∑ j ∈ Finset.range s, r j), Collatz.step^[k] n ≤ Y s := by
  have H : ∀ i ≤ s, ∃ t ≤ rStart + ∑ j ∈ Finset.range i, r j,
      FirstPassage n (Y i) t := by
    intro i
    induction i with
    | zero =>
        intro _
        obtain ⟨j, hj, hhit⟩ := goodPrefix_forces_passage (hYpos 0 (Nat.zero_le s))
          hgoodStart hsizeStart
        obtain ⟨u, hu, hp⟩ := firstPassage_of_hit hstart hhit
        exact ⟨u, by simpa using hu.trans hj, hp⟩
    | succ i ih =>
        intro his
        have hil : i < s := his
        obtain ⟨t, ht, hp⟩ := ih hil.le
        have hcast : (accelerated^[t] n : ℝ) ≤ (Y i : ℝ) := by exact_mod_cast hp.2.2
        have hb := goodPrefix_forces_passage (hYpos (i + 1) his) (hgood i hil t ht hp)
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (hsize i hil).1)
            (Real.exp_pos _).le).trans (hsize i hil).2)
        obtain ⟨u, hu, hpass⟩ := firstPassage_extend (hY i hil) hp hb
        refine ⟨u, hu.trans ?_, hpass⟩
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        exact Nat.add_le_add_right ht _
  obtain ⟨t, ht, hp⟩ := H s le_rfl
  obtain ⟨k, hk, he⟩ := exists_collatz_step_iter_eq t n
  exact ⟨k, hk.trans (Nat.mul_le_mul_left 2 ht), he ▸ hp.2.2⟩

/-- The terminal odd-count tail bounds the smaller bad set that tests all
prefixes. The right side is the exponential of binary entropy times the
block length. -/
theorem card_badPrefix_le (r : ℕ) {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    ((badPrefixes r ((3 : ℝ) ^ (θ * r) / 2 ^ r)).card : ℝ) ≤
      2 ^ r * (1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))) ^ r := by
  classical
  have : NeZero (2 ^ r) := ⟨by positivity⟩
  have hθpos : 0 < θ := by linarith
  have hμ : 0 < 1 - θ := sub_pos.mpr hθ'
  let W := fun w : ParityWord r => ∏ i : Fin r, if w i then θ else 1 - θ
  let p : ℝ := θ ^ θ * (1 - θ) ^ (1 - θ)
  have hp : 0 < p := by dsimp [p]; positivity
  have hW (w : ParityWord r) : W w = θ ^ numOdd w * (1 - θ) ^ (r - numOdd w) := by
    have hcards : ((Finset.univ : Finset (Fin r)).filter (fun i => w i = true)).card +
        ((Finset.univ : Finset (Fin r)).filter (fun i => w i ≠ true)).card = r := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
          (fun i => w i = true)
    have hcard : ((Finset.univ : Finset (Fin r)).filter (fun i => w i ≠ true)).card =
        r - numOdd w := by
      change _ = r - ((Finset.univ : Finset (Fin r)).filter (fun i => w i = true)).card
      omega
    dsimp only [W]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => w i = true)]
    congr 1
    · rw [numOdd, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi => if_pos (Finset.mem_filter.mp hi).2)
    · rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)
  have htotal : ∑ w : ParityWord r, W w = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) => if b then θ else 1 - θ)]
    simp
  let B := badPrefixes r ((3 : ℝ) ^ (θ * r) / 2 ^ r)
  have hweight : ∀ u ∈ B, p ^ r ≤ W (parityPrefixOfResidue r u) := by
    intro u hu
    let b := numOdd (parityPrefixOfResidue r u)
    have hbr := numOdd_le (parityPrefixOfResidue r u)
    have hθb : θ * r ≤ (b : ℝ) := by
      by_cases hr : r = 0
      · simp [hr]
      have hmem : r ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hbad : (3 : ℝ) ^ (θ * r) / 2 ^ r < multiplier r b := by
        simp only [B, badPrefixes, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu r hmem
      unfold multiplier at hbad
      have hpow := (div_lt_div_iff_of_pos_right (show (0 : ℝ) < 2 ^ r by positivity)).mp hbad
      rw [← Real.rpow_natCast] at hpow
      exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hpow |>.le
    have hlog : Real.log (1 - θ) ≤ Real.log θ :=
      Real.log_le_log hμ (by linarith)
    have hd := mul_nonneg (sub_nonneg.mpr hθb) (sub_nonneg.mpr hlog)
    rw [hW]
    change p ^ r ≤ θ ^ b * (1 - θ) ^ (r - b)
    have hpr : p ^ r =
        Real.exp ((Real.log θ * θ + Real.log (1 - θ) * (1 - θ)) * r) := by
      dsimp [p]
      rw [Real.rpow_def_of_pos hθpos, Real.rpow_def_of_pos hμ, ← Real.exp_add,
        ← Real.rpow_natCast, ← Real.exp_mul]
    rw [hpr, ← Real.rpow_natCast θ b, ← Real.rpow_natCast (1 - θ) (r - b),
      Real.rpow_def_of_pos hθpos, Real.rpow_def_of_pos hμ, ← Real.exp_add,
      Real.exp_le_exp, Nat.cast_sub hbr]
    linarith
  have hprod : (B.card : ℝ) * p ^ r ≤ 1 := by
    calc
      _ = ∑ _u ∈ B, p ^ r := by simp
      _ ≤ ∑ u ∈ B, W (parityPrefixOfResidue r u) := Finset.sum_le_sum hweight
      _ ≤ ∑ u : ZMod (2 ^ r), W (parityPrefixOfResidue r u) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
          intro u _ _
          apply Finset.prod_nonneg
          intro i _
          split_ifs <;> positivity)
      _ = 1 := (Fintype.sum_equiv
        (Equiv.ofBijective _ (parityPrefixOfResidue_bijective r)) _ W (fun _ => rfl)).trans htotal
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ 1 / p ^ r := (le_div_iff₀ (pow_pos hp r)).mpr hprod
    _ = _ := by
      rw [show (1 : ℝ) / p ^ r = (1 / p) ^ r by simp, ← mul_pow]
      congr 1
      change 1 / p = 2 * (1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ)))
      have he : (2 : ℝ) * θ ^ θ * (1 - θ) ^ (1 - θ) = 2 * p := by dsimp [p]; ring
      rw [he]
      field_simp

/-- The entropy factor in the parity tail is strictly contracting for
every odd-count fraction strictly between one half and one. -/
theorem badPrefix_entropy_factor_lt_one {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ)) < 1 := by
  have hp : 0 < θ := by linarith
  have hq : 0 < 1 - θ := by linarith
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have he : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hJ := Real.strictConvexOn_mul_log.2
    (Set.mem_Ici.mpr hp.le) (Set.mem_Ici.mpr hq.le)
    (by linarith : θ ≠ 1 - θ) hh hh he
  simp only [smul_eq_mul] at hJ
  rw [show 1 / 2 * θ + 1 / 2 * (1 - θ) = (1 / 2 : ℝ) by ring, Real.log_div (by norm_num)
    (by norm_num), Real.log_one, zero_sub] at hJ
  have hd : 1 < 2 * θ ^ θ * (1 - θ) ^ (1 - θ) := by
    conv_lhs => rw [← Real.exp_zero]
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add, ← Real.exp_add,
      Real.exp_lt_exp]
    linarith
  exact (div_lt_iff₀ (by linarith)).mpr (by simpa using hd)

/-- The exception mass is bounded by the startup mass and the sum of the
stagewise arc-cover costs. The clock sets and arc constants may vary by
threshold. -/
theorem multiStage_passage_exception_mass {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (Y r : ℕ → ℕ) (cutoff : ℕ → ℝ) (s rStart : ℕ) (cutoffStart : ℝ)
    (clocks : ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℝ)
    (hYpos : ∀ i ≤ s, 0 < Y i) (hY : ∀ i < s, Y (i + 1) ≤ Y i)
    (hstart : ∀ m ∈ S, Y 0 < x m)
    (hsizeStart : ∀ m ∈ S, cutoffStart * x m * Real.exp ((rStart : ℝ) / (3 * Y 0)) ≤ Y 0)
    (hsize : ∀ i < s, 0 ≤ cutoff i ∧
      cutoff i * Y i * Real.exp ((r i : ℝ) / (3 * Y (i + 1))) ≤ Y (i + 1))
    (hC : ∀ i < s, 0 ≤ C i)
    (hclock : ∀ i < s, ∀ m ∈ S, ∀ t ≤ rStart + ∑ j ∈ Finset.range i, r j,
      FirstPassage (x m) (Y i) t → (t, numOdd (parityPrefix t (x m))) ∈ clocks i)
    (harc : ∀ i < s, ∀ c ∈ clocks i, ∀ a : ℝ,
      mass S w (fun m => Arc (2 ^ r i) a (multiplier c.1 c.2 * x m)) ≤ C i / (2 ^ r i : ℕ)) :
    let T := fun i => rStart + ∑ j ∈ Finset.range i, r j
    mass S w (fun m => ∀ k ≤ 2 * T s, Y s < Collatz.step^[k] (x m)) ≤
      mass S w (fun m => (x m : ZMod (2 ^ rStart)) ∈ badPrefixes rStart cutoffStart) +
        ∑ i ∈ Finset.range s, ((clocks i).card : ℝ) * (badPrefixes (r i) (cutoff i)).card *
          ((T i : ℝ) / 3 + 2) * (C i / (2 ^ r i : ℕ)) := by
  classical
  dsimp
  let T := fun i => rStart + ∑ j ∈ Finset.range i, r j
  let P := fun m => ∀ k ≤ 2 * T s, Y s < Collatz.step^[k] (x m)
  let A := fun i m =>
    if i = s then (x m : ZMod (2 ^ rStart)) ∈ badPrefixes rStart cutoffStart
    else ∃ t ≤ T i, FirstPassage (x m) (Y i) t ∧
      ((accelerated^[t] (x m) : ℕ) : ZMod (2 ^ r i)) ∈ badPrefixes (r i) (cutoff i)
  have hcover : ∀ m ∈ S, P m → ∃ i ∈ Finset.range (s + 1), A i m := by
    intro m hm hmiss
    by_contra h
    have hn : (x m : ZMod (2 ^ rStart)) ∉ badPrefixes rStart cutoffStart := by
      intro hbad
      exact h ⟨s, Finset.mem_range.mpr (Nat.lt_succ_self s), by simpa [A] using hbad⟩
    have hpass : ∀ i < s, ∀ t ≤ T i, FirstPassage (x m) (Y i) t →
        ((accelerated^[t] (x m) : ℕ) : ZMod (2 ^ r i)) ∉ badPrefixes (r i) (cutoff i) := by
      intro i hi t ht hp hbad
      exact h ⟨i, Finset.mem_range.mpr (by omega),
        by simpa [A, hi.ne] using (show ∃ t ≤ T i, FirstPassage (x m) (Y i) t ∧
          ((accelerated^[t] (x m) : ℕ) : ZMod (2 ^ r i)) ∈ badPrefixes (r i) (cutoff i) from
          ⟨t, ht, hp, hbad⟩)⟩
    obtain ⟨k, hk, hhit⟩ := multiStage_passage_descent Y r cutoff s rStart (x m) cutoffStart
      hYpos hY (hstart m hm) (hsizeStart m hm) hsize hn hpass
    exact (hmiss k hk).not_ge hhit
  refine (mass_cover_le S w hw _ P A hcover).trans ?_
  rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range s, mass S w (A i))]
  have hs : A s = fun m => (x m : ZMod (2 ^ rStart)) ∈ badPrefixes rStart cutoffStart := by
    funext m
    simp [A]
  rw [hs]
  refine add_le_add le_rfl ?_
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simpa [A, T, hi'.ne] using
    singleStage_firstPassage_transport S w x hw (Y i) (T i) (r i)
      (badPrefixes (r i) (cutoff i)) (clocks i) (hC i hi') (hclock i hi') (harc i hi')

/-! ## Dyadic startup for integer polynomials -/

private lemma twoAdicVal_eq_of_dvd_add {a b : ℤ} {h : ℕ}
    (ha : ¬ (2 : ℤ) ^ h ∣ a) (hab : (2 : ℤ) ^ h ∣ b - a) :
    b ≠ 0 ∧ padicValInt 2 b = padicValInt 2 a := by
  have dvd_iff (i : ℕ) (hi : i ≤ h) : (2 : ℤ) ^ i ∣ b ↔ (2 : ℤ) ^ i ∣ a := by
    have hd := (pow_dvd_pow (2 : ℤ) hi).trans hab
    exact dvd_iff_dvd_of_dvd_sub hd
  have ha' := not_or.mp (mt (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) h a).mpr ha)
  have hv : padicValInt 2 a < h := Nat.lt_of_not_ge ha'.2
  have hb : b ≠ 0 := fun hz => ha ((dvd_iff h le_rfl).mp (hz.symm ▸ dvd_zero _))
  have hlow := (dvd_iff _ hv.le).mpr (padicValInt_dvd (p := 2) a)
  have hu : ¬ (2 : ℤ) ^ (padicValInt 2 a + 1) ∣ b := by
    rw [dvd_iff _ (Nat.succ_le_of_lt hv)]
    intro hdiv
    exact ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) _ _).mp hdiv).elim
      ha'.1 (by omega)
  have hle := ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) _ _).mp hlow).resolve_left hb
  have hlt := mt (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) _ _).mpr hu
  exact ⟨hb, le_antisymm (by omega) hle⟩

/-- The exact valuation shift on a dyadic input class outside the
high-valuation derivative locus. The difference is nonzero when the
inputs differ. -/
theorem poly_taylor_valuation_shift (P : Polynomial ℤ) {m m' : ℤ} {h : ℕ}
    (hmm : m' ≠ m) (hcong : (2 : ℤ) ^ h ∣ m' - m)
    (hderiv : ¬ (2 : ℤ) ^ h ∣ P.derivative.eval m) :
    P.eval m' - P.eval m ≠ 0 ∧
      padicValInt 2 (P.eval m' - P.eval m) =
        padicValInt 2 (m' - m) + padicValInt 2 (P.derivative.eval m) := by
  let δ := m' - m
  let D := P.derivative.eval m
  obtain ⟨c, hc⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add m δ
  have he : P.eval m' - P.eval m = δ * (D + c * δ) := by
    have heval : m + δ = m' := by dsimp [δ]; ring
    rw [heval] at hc
    rw [← hc]
    dsimp only [D]
    ring
  have hc' : (2 : ℤ) ^ h ∣ (D + c * δ) - D := by
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hcong _
  obtain ⟨hn, hv⟩ := twoAdicVal_eq_of_dvd_add hderiv hc'
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hmm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [he, padicValInt.mul hδ hn, hv]
  exact ⟨mul_ne_zero hδ hn, rfl⟩

private lemma twoPow_dvd_of_mul {a b : ℤ} {h l : ℕ}
    (ha : ¬ (2 : ℤ) ^ l ∣ a) (hab : (2 : ℤ) ^ h ∣ a * b) :
    (2 : ℤ) ^ (h - (l - 1)) ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₁ := not_or.mp (mt (padicValInt_dvd_iff (p := 2) l a).mpr ha)
  have h₂ := ((padicValInt_dvd_iff (p := 2) h (a * b)).mp hab).resolve_left
    (mul_ne_zero h₁.1 hb)
  rw [padicValInt.mul h₁.1 hb] at h₂
  exact (padicValInt_dvd_iff (p := 2) _ _).mpr (Or.inr (by omega))

/-- The root-class bound underlying derivative excision. Synthetic division
removes one distinct root class at a cost of at most `ℓ - 1` powers of two,
preserving the leading coefficient. -/
theorem poly_dyadic_root_classes_le (P : Polynomial ℤ) (S : Finset ℤ) (h ℓ : ℕ)
    (hroot : ∀ m ∈ S, (2 : ℤ) ^ h ∣ P.eval m)
    (hlc : ¬ (2 : ℤ) ^ (h - P.natDegree * (ℓ - 1)) ∣ P.leadingCoeff) :
    (S.image (fun m => m % (2 : ℤ) ^ ℓ)).card ≤ P.natDegree := by
  classical
  generalize he : P.natDegree = e at hlc ⊢
  induction e generalizing P S h with
  | zero =>
      have hc : P = Polynomial.C P.leadingCoeff := by
        simpa [Polynomial.leadingCoeff, he] using Polynomial.eq_C_of_natDegree_eq_zero he
      have hs : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro m hm
        have hr := hroot m hm
        rw [hc, Polynomial.eval_C] at hr
        exact hlc (by simpa using hr))
      simp [hs]
  | succ e ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨a, ha⟩ := hs
        let Q := P /ₘ (Polynomial.X - Polynomial.C a)
        have hQ : Q.natDegree = e := by
          dsimp only [Q]
          rw [Polynomial.natDegree_divByMonic P (Polynomial.monic_X_sub_C a),
            Polynomial.natDegree_X_sub_C, he, Nat.add_sub_cancel]
        have hlead : Q.leadingCoeff = P.leadingCoeff := by
          unfold Polynomial.leadingCoeff
          rw [hQ]
          change (P /ₘ (Polynomial.X - Polynomial.C a)).coeff e = P.coeff P.natDegree
          rw [Polynomial.coeff_divByMonic_X_sub_C_rec, he,
            Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < e + 1 by omega),
            mul_zero, add_zero]
        let S' := S.filter (fun m => m % (2 : ℤ) ^ ℓ ≠ a % (2 : ℤ) ^ ℓ)
        have hroot' : ∀ m ∈ S', (2 : ℤ) ^ (h - (ℓ - 1)) ∣ Q.eval m := by
          intro m hm
          have hm' := Finset.mem_filter.mp hm
          have hd : ¬ (2 : ℤ) ^ ℓ ∣ m - a :=
            fun hd => hm'.2 (Int.modEq_iff_dvd.mpr hd).symm
          apply twoPow_dvd_of_mul hd
          have heval := congrArg (Polynomial.eval m) (P.modByMonic_add_div
            (Polynomial.X - Polynomial.C a))
          rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at heval
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X] at heval
          rw [← show P.eval m - P.eval a = (m - a) * Q.eval m by dsimp [Q]; linarith]
          exact dvd_sub (hroot m hm'.1) (hroot a ha)
        have hlc' : ¬ (2 : ℤ) ^ (h - (ℓ - 1) - e * (ℓ - 1)) ∣ Q.leadingCoeff := by
          rw [hlead, Nat.sub_sub, add_comm (ℓ - 1), ← Nat.succ_mul]
          exact hlc
        have hcard := ih Q S' (h - (ℓ - 1)) hroot' hQ hlc'
        have himage : S'.image (fun m => m % (2 : ℤ) ^ ℓ) =
            (S.image (fun m => m % (2 : ℤ) ^ ℓ)).erase (a % (2 : ℤ) ^ ℓ) := by
          ext m
          simp only [Finset.mem_image, S', Finset.mem_filter, Finset.mem_erase]
          aesop
        rw [himage, Finset.card_erase_of_mem (Finset.mem_image_of_mem _ ha)] at hcard
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Outside the high-valuation derivative locus, each output class
modulo `2^k` has at most `2^(2h)` preimages per input period. -/
theorem poly_dyadic_fiber_card_le (P : Polynomial ℤ) (M k h : ℕ) (hh : h ≤ k)
    (u : ZMod (2 ^ k)) :
    ((Finset.Ico M (M + 2 ^ k)).filter
      (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) = u ∧
        ¬ (2 : ℤ) ^ h ∣ P.derivative.eval m)).card ≤ 2 ^ (2 * h) := by
  classical
  let F := (Finset.Ico M (M + 2 ^ k)).filter
    (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) = u ∧
      ¬ (2 : ℤ) ^ h ∣ P.derivative.eval m)
  let D : ℕ := 2 ^ (k - h)
  let f := fun m : ℕ => (m % 2 ^ h, (m - M) / D)
  let J := Finset.range (2 ^ h) ×ˢ Finset.range (2 ^ h)
  have hD : 0 < D := by dsimp [D]; positivity
  have hpow : 2 ^ h * D = 2 ^ k := by dsimp [D]; rw [← pow_add, Nat.add_sub_of_le hh]
  have hmaps : ∀ m ∈ F, f m ∈ J := by
    intro m hm
    have hm' := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr (by rw [hpow]; omega))⟩
  have hinj : Set.InjOn f (↑F : Set ℕ) := by
    intro a ha b hb he
    by_contra hne
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hab₁ : Nat.ModEq (2 ^ h) a b := congrArg Prod.fst he
    have hab₂ : (a - M) / D = (b - M) / D := congrArg Prod.snd he
    have hInt : (2 : ℤ) ^ h ∣ (b : ℤ) - a :=
      Int.modEq_iff_dvd.mp (by exact_mod_cast hab₁)
    have hne' : (b : ℤ) ≠ (a : ℤ) := by exact_mod_cast Ne.symm hne
    have hs := poly_taylor_valuation_shift P hne' hInt ha'.2.2
    have hout : (2 : ℤ) ^ k ∣ P.eval (b : ℤ) - P.eval (a : ℤ) := by
      have heq := ha'.2.1.trans hb'.2.1.symm
      have hdvd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp heq)
      exact_mod_cast hdvd
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv := ((padicValInt_dvd_iff (p := 2) k _).mp hout).resolve_left hs.1
    have hu := not_or.mp (mt (padicValInt_dvd_iff (p := 2) h _).mpr ha'.2.2)
    have hdiv : (2 : ℤ) ^ (k - h) ∣ (b : ℤ) - a := by
      apply (padicValInt_dvd_iff (p := 2) _ _).mpr
      rw [hs.2] at hv
      exact Or.inr (by omega)
    have hmod : Nat.ModEq D a b := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      exact_mod_cast hdiv
    have haM := (Finset.mem_Ico.mp ha'.1).1
    have hbM := (Finset.mem_Ico.mp hb'.1).1
    have hemod : (a - M) % D = (b - M) % D :=
      hmod.sub haM hbM (Nat.ModEq.refl M)
    have haD := Nat.mod_add_div (a - M) D
    have hbD := Nat.mod_add_div (b - M) D
    rw [hemod, hab₂] at haD
    omega
  calc
    F.card ≤ J.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = 2 ^ (2 * h) := by simp [J, two_mul, pow_add]

private lemma card_interval_modEq_le (M N d a : ℕ) :
    ((Finset.Ico M (M + N)).filter (fun n => n ≡ a [MOD d])).card ≤ N / d + 1 := by
  classical
  let F := (Finset.Ico M (M + N)).filter (fun n => n ≡ a [MOD d])
  let f := fun n : ℕ => (n - M) / d
  have hmaps : ∀ n ∈ F, f n ∈ Finset.range (N / d + 1) := by
    intro n hn
    have hn' := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hinj : Set.InjOn f (↑F : Set ℕ) := by
    intro n hn m hm hnm
    have hn' := Finset.mem_filter.mp hn
    have hm' := Finset.mem_filter.mp hm
    have hnM := (Finset.mem_Ico.mp hn'.1).1
    have hmM := (Finset.mem_Ico.mp hm'.1).1
    have hmod : (n - M) % d = (m - M) % d :=
      (hn'.2.trans hm'.2.symm).sub hnM hmM (Nat.ModEq.refl M)
    have hs := Nat.mod_add_div (n - M) d
    have ht := Nat.mod_add_div (m - M) d
    change (n - M) / d = (m - M) / d at hnm
    rw [hmod, hnm] at hs
    omega
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using hc

/-- The number of derivative exceptions on an integer parameter interval.
The leading-coefficient test determines the admissible modulus exponent. -/
theorem poly_derivative_excision_card_le (P : Polynomial ℤ) (M N h ℓ : ℕ)
    (hlc : ¬ (2 : ℤ) ^ (h - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff) :
    ((Finset.Ico M (M + N)).filter
      (fun m : ℕ => (2 : ℤ) ^ h ∣ P.derivative.eval (m : ℤ))).card ≤
        (P.natDegree - 1) * (N / 2 ^ ℓ + 1) := by
  classical
  let S := (Finset.Ico M (M + N)).filter
    (fun m : ℕ => (2 : ℤ) ^ h ∣ P.derivative.eval (m : ℤ))
  let I := S.image (fun n => n % 2 ^ ℓ)
  have hI : I.card ≤ P.derivative.natDegree := by
    let C := S.map (Nat.castEmbedding : ℕ ↪ ℤ)
    have hr : ∀ m ∈ C, (2 : ℤ) ^ h ∣ P.derivative.eval m := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hm
      exact (Finset.mem_filter.mp hn).2
    have hC : C.image (fun m => m % (2 : ℤ) ^ ℓ) = I.map Nat.castEmbedding := by
      ext i
      simp only [C, I, Finset.mem_image, Finset.mem_map, Nat.castEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n % 2 ^ ℓ, ⟨n, hn, rfl⟩, by push_cast; rfl⟩
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, ⟨n, hn, rfl⟩, by push_cast; rfl⟩
    have hc := poly_dyadic_root_classes_le P.derivative C h ℓ hr hlc
    rwa [hC, Finset.card_map] at hc
  have hcover : S ⊆ I.biUnion (fun u =>
      (Finset.Ico M (M + N)).filter (fun n => n ≡ u [MOD 2 ^ ℓ])) := by
    intro n hn
    apply Finset.mem_biUnion.mpr
    exact ⟨n % 2 ^ ℓ, Finset.mem_image_of_mem _ hn,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, (Nat.mod_modEq n (2 ^ ℓ)).symm⟩⟩
  have hc := Finset.card_biUnion_le_card_mul I
    (fun u => (Finset.Ico M (M + N)).filter (fun n => n ≡ u [MOD 2 ^ ℓ]))
    (N / 2 ^ ℓ + 1) (fun u _ => card_interval_modEq_le M N (2 ^ ℓ) u)
  exact (Finset.card_le_card hcover).trans <| hc.trans <|
    Nat.mul_le_mul_right _ (hI.trans (Polynomial.natDegree_derivative_le P))

/-- Pullback of any set of bad dyadic output residues on a parameter
interval of at most one period. The first term is the derivative excision
cost and the second counts regular fibers. -/
theorem poly_dyadic_startup_bound (P : Polynomial ℤ) (M N k h ℓ : ℕ)
    (hN : N ≤ 2 ^ k) (hh : h ≤ k) (B : Finset (ZMod (2 ^ k)))
    (hlc : ¬ (2 : ℤ) ^ (h - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff) :
    ((Finset.Ico M (M + N)).filter
      (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) ∈ B)).card ≤
        (P.natDegree - 1) * (N / 2 ^ ℓ + 1) + B.card * 2 ^ (2 * h) := by
  classical
  let I := Finset.Ico M (M + N)
  let E := I.filter (fun m : ℕ => (2 : ℤ) ^ h ∣ P.derivative.eval (m : ℤ))
  let F := fun u : ZMod (2 ^ k) =>
    (Finset.Ico M (M + 2 ^ k)).filter
      (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) = u ∧
        ¬ (2 : ℤ) ^ h ∣ P.derivative.eval (m : ℤ))
  have hsub : (I.filter (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) ∈ B)) ⊆
      E ∪ B.biUnion F := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    by_cases hd : (2 : ℤ) ^ h ∣ P.derivative.eval (m : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm'.1, hd⟩)
    · have hmI := Finset.mem_Ico.mp hm'.1
      apply Finset.mem_union_right _
      exact Finset.mem_biUnion.mpr ⟨_, hm'.2, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hmI.1, by omega⟩, rfl, hd⟩⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_union_le _ _ |>.trans <|
    Nat.add_le_add (poly_derivative_excision_card_le P M N h ℓ hlc)
      (Finset.card_biUnion_le_card_mul B F _ (fun u _ => poly_dyadic_fiber_card_le P M k h hh u))

/-- Fixing an odd-count fraction gives explicit dyadic power decay at
startup for every nonconstant integer polynomial. The parameter `j`
can grow linearly in the input period exponent `k`. -/
theorem poly_dyadic_startup_power_bound (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    let e := P.natDegree - 1
    let v := padicValInt 2 P.derivative.leadingCoeff
    ∃ q : ℕ, 0 < q ∧ ∀ j k M N : ℕ, N ≤ 2 ^ k →
      4 * q * ((e + 1) * j + v + 1) ≤ k →
      let B := badPrefixes k ((3 : ℝ) ^ (θ * k) / 2 ^ k)
      (((Finset.Ico M (M + N)).filter
        (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) ∈ B)).card : ℝ) ≤
          (e * (N / 2 ^ (j + 1) + 1) : ℕ) + (2 : ℝ) ^ k / 2 ^ (2 * j) := by
  classical
  let ρ : ℝ := 1 / (2 * θ ^ θ * (1 - θ) ^ (1 - θ))
  let e := P.natDegree - 1
  let v := padicValInt 2 P.derivative.leadingCoeff
  have hθp : 0 < θ := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ < 1 := badPrefix_entropy_factor_lt_one hθ hθ'
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ'
  have hqp : 0 < q := by
    by_contra! h
    have hqz : q = 0 := by omega
    norm_num [hqz] at hq
  refine ⟨q, hqp, ?_⟩
  intro j k M N hN hk
  let h := (e + 1) * j + v + 1
  have hJ : j ≤ h := calc
    j = 1 * j := by simp
    _ ≤ (e + 1) * j := Nat.mul_le_mul_right j (by omega)
    _ ≤ h := by dsimp [h]; omega
  have hhk : h ≤ k := calc
    h = 1 * h := by simp
    _ ≤ 4 * q * h := Nat.mul_le_mul_right h (by omega)
    _ ≤ k := hk
  have hlc : ¬ (2 : ℤ) ^ (h - P.derivative.natDegree * (j + 1 - 1)) ∣
      P.derivative.leadingCoeff := by
    have hne : P.derivative.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.derivative_ne_zero.mpr (Nat.ne_of_gt hP))
    have hlt : v < h - P.derivative.natDegree * (j + 1 - 1) := by
      rw [Polynomial.natDegree_derivative, Nat.add_sub_cancel]
      change v < h - e * j
      dsimp [h]
      rw [Nat.add_mul]
      omega
    intro hd
    exact hlt.not_ge (((padicValInt_dvd_iff_of_ne_one
      (by decide : (2 : ℕ) ≠ 1) _ _).mp hd).resolve_left hne)
  let B := badPrefixes k ((3 : ℝ) ^ (θ * k) / 2 ^ k)
  have hB : (B.card : ℝ) ≤ (2 : ℝ) ^ k * ρ ^ k := card_badPrefix_le k hθ hθ'
  have hdecay : ρ ^ k ≤ (1 / 2 : ℝ) ^ (4 * h) := calc
    _ ≤ ρ ^ (4 * q * h) := pow_le_pow_of_le_one hρ.le hρ'.le hk
    _ = (ρ ^ q) ^ (4 * h) := by rw [← pow_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hq.le _
  have hcost : (B.card : ℝ) * (2 : ℝ) ^ (2 * h) ≤ (2 : ℝ) ^ k / 2 ^ (2 * j) := calc
    _ ≤ ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (4 * h)) * 2 ^ (2 * h) :=
      mul_le_mul_of_nonneg_right (hB.trans (mul_le_mul_of_nonneg_left hdecay (by positivity)))
        (by positivity)
    _ = (2 : ℝ) ^ k / 2 ^ (2 * h) := by
      rw [div_pow, one_pow, show 4 * h = 2 * h + 2 * h by omega, pow_add]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb := poly_dyadic_startup_bound P M N k h (j + 1) hN hhk B hlc
  have hb' :
      (((Finset.Ico M (M + N)).filter
        (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ k)) ∈ B)).card : ℝ) ≤
          (e * (N / 2 ^ (j + 1) + 1) : ℕ) + (B.card : ℝ) * 2 ^ (2 * h) := by
    exact_mod_cast hb
  exact hb'.trans (add_le_add_right hcost _)

/-! ## Direct interval bounds -/

/-- A single lifted interval of width `W` has at most `1 + W / Δ`
preimages for a sequence with successive spacing at least `Δ`. -/
theorem monotone_lowHeight_arc_bound (S : Finset ℕ) (f : ℕ → ℝ)
    {a W Δ : ℝ} (hW : 0 ≤ W) (hΔ : 0 < Δ)
    (hgap : ∀ m ∈ S, ∀ n ∈ S, m ≤ n → Δ * ((n : ℝ) - m) ≤ f n - f m) :
    ((S.filter (fun m => a ≤ f m ∧ f m ≤ a + W)).card : ℝ) ≤ 1 + W / Δ := by
  classical
  let A := S.filter (fun m => a ≤ f m ∧ f m ≤ a + W)
  change (A.card : ℝ) ≤ _
  by_cases hA : A.Nonempty
  · let m := A.min' hA
    let n := A.max' hA
    have hm := Finset.mem_filter.mp (A.min'_mem hA)
    have hn := Finset.mem_filter.mp (A.max'_mem hA)
    have hmn : m ≤ n := A.min'_le n (A.max'_mem hA)
    have hsub : A ⊆ Finset.Icc m n := fun j hj =>
      Finset.mem_Icc.mpr ⟨A.min'_le j hj, A.le_max' j hj⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcast : (A.card : ℝ) ≤ (n : ℝ) + 1 - m := by
      have hcast' : (A.card : ℝ) ≤ ((n + 1 - m : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa [Nat.cast_sub (hmn.trans (Nat.le_succ n))] using hcast'
    have hdiff : (n : ℝ) - m ≤ W / Δ := by
      apply (le_div_iff₀ hΔ).mpr
      linarith [hgap m hm.1 n hn.1 hmn, hm.2.1, hn.2.2]
    linarith
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero]
    positivity

/-- For a separated ordered phase in a real interval, only finitely many
integer lifts of the arc can meet the phase range. -/
theorem monotone_periodic_arc_bound (S : Finset ℕ) (f : ℕ → ℝ) (R : ℕ)
    (hR : 0 < R) {lo hi Δ : ℝ} (hspan : lo ≤ hi) (hΔ : 0 < Δ)
    (hrange : ∀ m ∈ S, lo ≤ f m ∧ f m ≤ hi)
    (hgap : ∀ m ∈ S, ∀ n ∈ S, m ≤ n → Δ * ((n : ℝ) - m) ≤ f n - f m)
    (a : ℝ) :
    open Classical in
    ((S.filter (fun m => Arc R a (f m))).card : ℝ) ≤
      (1 + (hi - lo + 1) / R) * (1 + 1 / Δ) := by
  classical
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  let l : ℤ := ⌈(lo - a - 1) / R⌉
  let u : ℤ := ⌊(hi - a) / R⌋
  let J := Finset.Icc l u
  let A := fun k : ℤ => S.filter (fun m => a + (k : ℝ) * R ≤ f m ∧
    f m ≤ a + (k : ℝ) * R + 1)
  have hcover : S.filter (fun m => Arc R a (f m)) ⊆ J.biUnion A := by
    intro m hm
    obtain ⟨hmS, k, hkl, hku⟩ := Finset.mem_filter.mp hm
    have hr := hrange m hmS
    apply Finset.mem_biUnion.mpr
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨hmS, hkl, hku⟩⟩
    · exact Int.ceil_le.mpr ((div_le_iff₀ hRp).mpr (by linarith only [hr.1, hku]))
    · exact Int.le_floor.mpr ((le_div_iff₀ hRp).mpr (by linarith only [hr.2, hkl]))
  have hcardJ : (J.card : ℝ) ≤ 1 + (hi - lo + 1) / R := by
    by_cases hj : J.Nonempty
    · obtain ⟨k, hk⟩ := hj
      have hlu : l ≤ u := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
      have hj' : ((J.card : ℕ) : ℝ) = (u : ℝ) + 1 - l := by
        have h := Int.card_Icc_of_le (a := l) (b := u) (by omega)
        exact_mod_cast h
      have hlo : (lo - a - 1) / (R : ℝ) ≤ (l : ℝ) := Int.le_ceil _
      have hhi : (u : ℝ) ≤ (hi - a) / (R : ℝ) := Int.floor_le _
      rw [hj']
      simp only [add_div, sub_div] at hlo hhi ⊢
      linarith only [hlo, hhi]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hj, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcards : ((J.biUnion A).card : ℝ) ≤ ∑ k ∈ J, (A k).card := by
    exact_mod_cast Finset.card_biUnion_le (s := J) (t := A)
  calc
    _ ≤ ((J.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ k ∈ J, ((A k).card : ℝ) := by simpa only [Nat.cast_sum] using hcards
    _ ≤ ∑ _k ∈ J, (1 + 1 / Δ) := Finset.sum_le_sum (fun k _ =>
      monotone_lowHeight_arc_bound S f (a := a + (k : ℝ) * R) (by norm_num) hΔ hgap)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcardJ (by positivity)

/-- A uniform finite startup bound for consecutive parameters in an
odd-step arithmetic progression. The hypothesis gives the target that
the single good block can force. -/
theorem collatz_affine_shortInterval_first_block (M H a d r Y : ℕ) {cutoff : ℝ}
    (hd : Odd d) (hY : 0 < Y) (hc : 0 ≤ cutoff)
    (hsize : cutoff * ((a + d * (M + H) : ℕ) : ℝ) *
      Real.exp ((r : ℝ) / (3 * Y)) ≤ Y) :
    ((Finset.Ico M (M + H)).filter (fun m => ∀ k ≤ 2 * r,
      Y < Collatz.step^[k] (a + d * m))).card ≤
        (badPrefixes r cutoff).card * (H / 2 ^ r + 1) := by
  classical
  let I := Finset.Ico M (M + H)
  let B := badPrefixes r cutoff
  let u := fun m : ℕ => ((a + d * m : ℕ) : ZMod (2 ^ r))
  let A := fun v => I.filter (fun m => u m = v)
  have hcop : Nat.Coprime (2 ^ r) d := hd.coprime_two_left.pow_left r
  have hfiber (v : ZMod (2 ^ r)) : (A v).card ≤ H / 2 ^ r + 1 := by
    by_cases hv : (A v).Nonempty
    · obtain ⟨m, hm⟩ := hv
      have hsub : A v ⊆ I.filter (fun n => n ≡ m [MOD 2 ^ r]) := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have heq := hn'.2.trans (Finset.mem_filter.mp hm).2.symm
        have hmod := (ZMod.natCast_eq_natCast_iff (a + d * n) (a + d * m) (2 ^ r)).mp heq
        have hmul : Nat.ModEq (2 ^ r) (d * n) (d * m) := by
          have hh := hmod.sub (show a ≤ a + d * n by omega) (show a ≤ a + d * m by omega)
            (Nat.ModEq.refl a)
          simpa using hh
        exact Finset.mem_filter.mpr ⟨hn'.1, Nat.ModEq.cancel_left_of_coprime hcop hmul⟩
      exact (Finset.card_le_card hsub).trans (card_interval_modEq_le M H (2 ^ r) m)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hv]
  have hcover : I.filter (fun m => ∀ k ≤ 2 * r, Y < Collatz.step^[k] (a + d * m)) ⊆
      B.biUnion A := by
    intro m hm
    obtain ⟨hmI, hmfail⟩ := Finset.mem_filter.mp hm
    have hmle := (Finset.mem_Ico.mp hmI).2.le
    have hcast : ((a + d * m : ℕ) : ℝ) ≤ ((a + d * (M + H) : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left d hmle) a
    have hbad : u m ∈ B := by
      by_contra hgood
      have hs := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hc)
        (Real.exp_pos _).le).trans hsize
      obtain ⟨t, ht, hh⟩ := goodPrefix_forces_passage hY hgood hs
      obtain ⟨k, hk, he⟩ := exists_collatz_step_iter_eq t (a + d * m)
      exact (hmfail k (hk.trans (Nat.mul_le_mul_left 2 ht))).not_ge (he ▸ hh)
    exact Finset.mem_biUnion.mpr ⟨u m, hbad, Finset.mem_filter.mpr ⟨hmI, rfl⟩⟩
  exact (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le_card_mul B A _ (fun v _ => hfiber v))

/-! ## Fourier arc bounds -/

/-- The unit-circle phase `exp(2π i u)`. -/
noncomputable def phase (u : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ))

private lemma phase_zero : phase 0 = 1 := by simp [phase]

private lemma phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma phase_nat_mul (n : ℕ) (u : ℝ) : phase (n * u) = phase u ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  have h : Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
      n * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma phase_neg (u : ℝ) : phase (-u) = starRingEnd ℂ (phase u) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  rw [show 2 * Real.pi * -u = -(2 * Real.pi * u) by ring, Complex.ofReal_neg, mul_neg, neg_mul]

private lemma norm_phase_sub_one (u : ℝ) : ‖phase u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show 2 * Real.pi * u / 2 = Real.pi * u by ring]

/-- The finite, nonnegative Fejér kernel. -/
noncomputable def fejerKernel (R : ℕ) (u : ℝ) : ℝ :=
  (1 / R) * ‖∑ m ∈ Finset.range R, phase (m * u)‖ ^ 2

private lemma fejerKernel_nonneg (R : ℕ) (u : ℝ) : 0 ≤ fejerKernel R u := by
  unfold fejerKernel
  positivity

private lemma fejerKernel_neg (R : ℕ) (u : ℝ) : fejerKernel R (-u) = fejerKernel R u := by
  unfold fejerKernel
  simp only [mul_neg, phase_neg, ← map_sum, Complex.norm_conj]

private lemma fejerKernel_add_int (R : ℕ) (u : ℝ) (k : ℤ) :
    fejerKernel R (u + k) = fejerKernel R u := by
  unfold fejerKernel
  simp only [phase_nat_mul, phase_add, phase_int, mul_one]

/-- On the centered arc of length `1/R` the kernel is at least `R/4`. -/
theorem fejerKernel_lower (R : ℕ) (hR : 0 < R) {u : ℝ}
    (hu : |u| ≤ 1 / (2 * R)) : (R : ℝ) / 4 ≤ fejerKernel R u := by
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  suffices haux : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / (2 * R) → (R : ℝ) / 4 ≤ fejerKernel R v by
    by_cases h : 0 ≤ u
    · exact haux u h (by rwa [← abs_of_nonneg h])
    · rw [← fejerKernel_neg]
      exact haux (-u) (by linarith) (by rwa [← abs_of_neg (lt_of_not_ge h)])
  intro v hv hvR
  rcases hv.eq_or_lt with rfl | hv
  · simp [fejerKernel, phase_zero, ← div_eq_inv_mul]
    apply (le_div_iff₀ hRp).mpr
    nlinarith
  let A := ‖∑ m ∈ Finset.range R, phase (m * v)‖
  have heq : A * ‖phase v - 1‖ = ‖phase ((R : ℝ) * v) - 1‖ := by
    dsimp only [A]
    simp_rw [phase_nat_mul]
    rw [← norm_mul, geom_sum_mul]
  have hv' : (R : ℝ) * v ≤ 1 / 2 := by
    have ht := (le_div_iff₀ (show 0 < 2 * (R : ℝ) by positivity)).mp hvR
    linarith
  have hvπ : 0 ≤ Real.pi * v := by positivity
  have hRvπ : Real.pi * ((R : ℝ) * v) ≤ Real.pi / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv' Real.pi_pos.le]
  have hden : ‖phase v - 1‖ ≤ 2 * Real.pi * v := by
    rw [norm_phase_sub_one]
    linarith [Real.abs_sin_le_abs (x := Real.pi * v), abs_of_nonneg hvπ]
  have hnum : 4 * (R : ℝ) * v ≤ ‖phase ((R : ℝ) * v) - 1‖ := by
    rw [norm_phase_sub_one]
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * ((R : ℝ) * v) by positivity) hRvπ
    have he : 2 / Real.pi * (Real.pi * ((R : ℝ) * v)) = 2 * R * v := by
      field_simp [Real.pi_ne_zero]
    rw [he] at h
    linarith [le_abs_self (Real.sin (Real.pi * ((R : ℝ) * v)))]
  have hA : (R : ℝ) / 2 ≤ A := by
    have hchain : 4 * (R : ℝ) * v ≤ A * (2 * Real.pi * v) :=
      hnum.trans (heq ▸ mul_le_mul_of_nonneg_left hden (norm_nonneg _))
    have hπ : A * (2 * Real.pi * v) ≤ A * (8 * v) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hv.le]
    apply (mul_le_mul_iff_right₀ (show 0 < 8 * v by positivity)).mp
    linarith only [hchain.trans hπ]
  change (R : ℝ) / 4 ≤ (1 / R) * A ^ 2
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hRp).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A + (R : ℝ) / 2 by positivity)]

/-- The weighted exponential sum at frequency `j`. -/
noncomputable def exponentialSum {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ) (j : ℝ) : ℂ :=
  ∑ m ∈ S, (w m : ℂ) * phase (j * f m)

private lemma norm_exponentialSum_shift {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ) (a j : ℝ) :
    ‖exponentialSum S w (fun m => f m - a) j‖ = ‖exponentialSum S w f j‖ := by
  have he : exponentialSum S w (fun m => f m - a) j =
      exponentialSum S w f j * phase (-(j * a)) := by
    unfold exponentialSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [show j * (f m - a) = j * f m + -(j * a) by ring, phase_add, mul_assoc]
  rw [he, norm_mul, phase, Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma exponentialSum_neg {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (f : ι → ℝ) (j : ℝ) :
    exponentialSum S w f (-j) = starRingEnd ℂ (exponentialSum S w f j) := by
  simp only [exponentialSum, neg_mul, phase_neg, map_sum, map_mul, Complex.conj_ofReal]

private lemma sum_natAbs_diff_le (R i : ℕ) (hi : i < R) (g : ℕ → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    ∑ k ∈ Finset.range R, g ((k : ℤ) - i).natAbs ≤
      g 0 + 2 * ∑ j ∈ Finset.Ico 1 R, g j := by
  classical
  let S := Finset.range R
  let L := S.filter (· < i)
  let U := S.filter (i < ·)
  have hL :
      ∑ k ∈ L, g (i - k) ≤ ∑ j ∈ Finset.Ico 1 R, g j := by
    rw [← Finset.sum_image (f := g) (g := fun k : ℕ => i - k) (s := L)
      (by intro a ha b hb he
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp at he
          omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hg j)
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hk' := (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hU :
      ∑ k ∈ U, g (k - i) ≤ ∑ j ∈ Finset.Ico 1 R, g j := by
    rw [← Finset.sum_image (f := g) (g := fun k : ℕ => k - i) (s := U)
      (by intro a ha b hb he
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          dsimp at he
          omega)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hg j)
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hk', hki⟩ := Finset.mem_filter.mp hk
    have hkr := Finset.mem_range.mp hk'
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hs : (∑ k ∈ S, if k = i then g 0 else 0) = g 0 := by
    simp [S, hi]
  have hsplit : ∑ k ∈ S, g ((k : ℤ) - i).natAbs =
      (∑ k ∈ S, if k = i then g 0 else 0) + (∑ k ∈ L, g (i - k)) +
        ∑ k ∈ U, g (k - i) := by
    simp only [L, U, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy k i with hk | rfl | hk
    · have hk' : (k : ℤ) - i = -((i - k : ℕ) : ℤ) := by rw [Int.natCast_sub hk.le]; ring
      simp [hk', hk, hk.ne, hk.not_gt]
    · simp
    · have hk' : (k : ℤ) - i = ((k - i : ℕ) : ℤ) := by rw [Int.natCast_sub hk.le]
      simp [hk', hk, hk.ne', hk.not_gt]
  change ∑ k ∈ S, g ((k : ℤ) - i).natAbs ≤ _
  rw [hsplit, hs]
  linarith only [hL, hU]

private lemma fejerKernel_weighted_le {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (f : ι → ℝ) (hw : ∀ m ∈ S, 0 ≤ w m) (R : ℕ) (hR : 0 < R) :
    ∑ m ∈ S, w m * fejerKernel R (f m) ≤
      (∑ m ∈ S, w m) + 2 * ∑ j ∈ Finset.Ico 1 R, ‖exponentialSum S w f j‖ := by
  let g := fun j : ℕ => ‖exponentialSum S w f j‖
  have hzero : g 0 = ∑ m ∈ S, w m := by
    have hnonneg : 0 ≤ ∑ m ∈ S, w m := Finset.sum_nonneg hw
    simpa [g, exponentialSum, phase_zero, ← Complex.ofReal_sum] using
      (abs_of_nonneg hnonneg)
  have hnorm (k i : ℕ) :
      ‖exponentialSum S w f ((k : ℝ) - i)‖ = g ((k : ℤ) - i).natAbs := by
    by_cases hi : i ≤ k
    · have h₁ : (k : ℝ) - i = (k - i : ℕ) := (Nat.cast_sub hi).symm
      have h₂ : (k : ℤ) - i = (k - i : ℕ) := (Int.natCast_sub hi).symm
      simp [h₁, h₂, g]
    · have hik : k ≤ i := by omega
      have h₁ : (k : ℝ) - i = -((i - k : ℕ) : ℝ) := by rw [Nat.cast_sub hik]; ring
      have h₂ : (k : ℤ) - i = -((i - k : ℕ) : ℤ) := by rw [Int.natCast_sub hik]; ring
      simp [h₁, h₂, g, exponentialSum_neg]
  have hK (u : ℝ) : (R : ℝ) * fejerKernel R u =
      (∑ i ∈ Finset.range R, ∑ k ∈ Finset.range R, phase (((k : ℝ) - i) * u)).re := by
    unfold fejerKernel
    have hRp : (R : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hRp, one_mul]
    let z := ∑ m ∈ Finset.range R, phase (m * u)
    have heq : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_re]
    rw [← heq]
    congr 1
    dsimp only [z]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← phase_neg, ← phase_add]
    congr 1
    ring
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  apply (mul_le_mul_iff_right₀ hRp).mp
  rw [Finset.mul_sum]
  calc
    ∑ m ∈ S, (R : ℝ) * (w m * fejerKernel R (f m)) =
        ∑ i ∈ Finset.range R, ∑ k ∈ Finset.range R,
          (exponentialSum S w f ((k : ℝ) - i)).re := by
      simp_rw [← mul_assoc, mul_comm (R : ℝ) (w _), mul_assoc, hK]
      simp only [exponentialSum, Complex.re_sum]
      simp_rw [Finset.mul_sum, ← Complex.re_ofReal_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ Finset.range R, (g 0 + 2 * ∑ j ∈ Finset.Ico 1 R, g j) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (Finset.sum_le_sum (fun k _ => Complex.re_le_norm _)).trans ?_
      simp_rw [hnorm]
      exact sum_natAbs_diff_le R i (Finset.mem_range.mp hi) g (fun _ => norm_nonneg _)
    _ = _ := by simp [hzero, g, mul_add, mul_comm]

/-- Arc mass on the original weighted sample is controlled by the
nonnegative Fejér kernel and the sum of the nonzero Fourier norms. -/
theorem fejer_arc_mass_le {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (f : ι → ℝ) (hw : ∀ m ∈ S, 0 ≤ w m) (R : ℕ) (hR : 0 < R)
    (a : ℝ) :
    mass S w (fun m => Arc R a (f m)) ≤
      (4 * ((∑ m ∈ S, w m) +
        2 * ∑ j ∈ Finset.Ico 1 R, ‖exponentialSum S w (fun m => f m / R) j‖)) / R := by
  classical
  let g := fun m => f m / (R : ℝ)
  let c := (a + 1 / 2) / (R : ℝ)
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hK (m : ι) (hm : Arc R a (f m)) : (R : ℝ) / 4 ≤ fejerKernel R (g m - c) := by
    obtain ⟨k, hlo, hhi⟩ := hm
    have hleft : -(1 / (2 * (R : ℝ))) ≤ g m - c - k := by
      dsimp [g, c]
      field_simp
      linarith
    have hright : g m - c - k ≤ 1 / (2 * (R : ℝ)) := by
      dsimp [g, c]
      field_simp
      linarith
    have hk := fejerKernel_lower R hR (abs_le.mpr ⟨hleft, hright⟩)
    have he : g m - c = g m - c - k + k := by ring
    rw [he, fejerKernel_add_int]
    exact hk
  have hmass : (R : ℝ) / 4 * mass S w (fun m => Arc R a (f m)) ≤
      ∑ m ∈ S, w m * fejerKernel R (g m - c) := by
    rw [mass, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m hm
    by_cases ha : Arc R a (f m)
    · rw [if_pos ha, mul_comm ((R : ℝ) / 4)]
      exact mul_le_mul_of_nonneg_left (hK m ha) (hw m hm)
    · rw [if_neg ha]
      exact mul_nonneg (hw m hm) (fejerKernel_nonneg _ _)
  have hsum := fejerKernel_weighted_le S w (fun m => g m - c) hw R hR
  simp_rw [norm_exponentialSum_shift S w g c] at hsum
  apply (le_div_iff₀ hRp).mpr
  linarith only [hmass.trans hsum]

/-- The first-passage bound with the admissible clocks and the Fejér
constant supplied explicitly. The Fourier hypothesis is imposed on the
original sample at each admissible multiplier. -/
theorem singleStage_firstPassage_fourier_transport {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (hw : ∀ m ∈ S, 0 ≤ w m)
    (Y Tmax r : ℕ) (B : Finset (ZMod (2 ^ r))) {Xlo Xhi D : ℝ}
    (hY : 0 < Y) (hlo : 0 < Xlo) (hhi : 0 < Xhi) (hD : 0 ≤ D)
    (hsupport : ∀ m ∈ S, Xlo ≤ x m ∧ (x m : ℝ) ≤ Xhi)
    (hheight : (Tmax : ℝ) / 3 ≤ (Y : ℝ) / 4)
    (hfourier : ∀ c ∈ admissibleClocks Tmax (Y / (4 * Xhi)) (Y / Xlo),
      ∑ j ∈ Finset.Ico 1 (2 ^ r : ℕ),
        ‖exponentialSum S w (fun m => multiplier c.1 c.2 * x m / (2 ^ r : ℕ)) j‖ ≤ D) :
    mass S w (fun m => ∃ t ≤ Tmax, FirstPassage (x m) Y t ∧
      ((accelerated^[t] (x m) : ℕ) : ZMod (2 ^ r)) ∈ B) ≤
      (Tmax * (Nat.clog 3 ⌈(Y / Xlo) / (Y / (4 * Xhi))⌉₊ + 1) : ℕ) * (B.card : ℝ) *
        ((Tmax : ℝ) / 3 + 2) * (4 * ((∑ m ∈ S, w m) + 2 * D) / (2 ^ r : ℕ)) := by
  let L : ℝ := Y / (4 * Xhi)
  let U : ℝ := Y / Xlo
  let C : ℝ := 4 * ((∑ m ∈ S, w m) + 2 * D)
  have hC : 0 ≤ C := by
    have hS := Finset.sum_nonneg hw
    dsimp [C]
    positivity
  have hclock : ∀ m ∈ S, ∀ t ≤ Tmax, FirstPassage (x m) Y t →
      (t, numOdd (parityPrefix t (x m))) ∈ admissibleClocks Tmax L U := by
    intro m hm t ht hpass
    exact firstPassage_mem_admissibleClocks ht hpass hlo (hsupport m hm).1 (hsupport m hm).2 hheight
  have harc : ∀ c ∈ admissibleClocks Tmax L U, ∀ a : ℝ,
      mass S w (fun m => Arc (2 ^ r) a (multiplier c.1 c.2 * x m)) ≤ C / (2 ^ r : ℕ) := by
    intro c hc a
    refine (fejer_arc_mass_le S w _ hw (2 ^ r) (by positivity) a).trans ?_
    exact div_le_div_of_nonneg_right (by dsimp [C]; linarith only [hfourier c hc])
      (by positivity)
  refine (singleStage_firstPassage_transport S w x hw Y Tmax r B _ hC hclock harc).trans ?_
  have hcard := admissibleClocks_card_le Tmax (L := L) (U := U) (by dsimp [L]; positivity)
  gcongr

/-! ## Finite Weyl differencing -/

/-- The finite geometric-sum bound, with the distance from the ratio to
one kept explicit. -/
theorem geom_sum_bound {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ m ∈ Finset.range N, z ^ m‖ ≤ 2 / ‖z - 1‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hz]; norm_num

private lemma sum_lower_triangle (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range i, F m i =
      ∑ h ∈ Finset.Ico 1 N, ∑ m ∈ Finset.range (N - h), F m (m + h) := by
  classical
  simp only [Finset.sum_sigma']
  apply Finset.sum_bij (fun (p : Sigma (fun _ : ℕ => ℕ)) _ => ⟨p.1 - p.2, p.2⟩)
  · rintro ⟨i, m⟩ hp
    obtain ⟨hi, hm⟩ := Finset.mem_sigma.mp hp
    have hi' := Finset.mem_range.mp hi
    have hm' := Finset.mem_range.mp hm
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp at *; omega, by dsimp at *; omega⟩,
      Finset.mem_range.mpr (by dsimp at *; omega)⟩
  · rintro ⟨i, m⟩ hp ⟨j, n⟩ hq he
    have hm := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have hn := Finset.mem_range.mp (Finset.mem_sigma.mp hq).2
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun p : Sigma (fun _ : ℕ => ℕ) => p.2) he
    dsimp at hm hn h₁ h₂
    subst n
    have hij : i = j := by omega
    subst j
    rfl
  · rintro ⟨h, m⟩ hp
    obtain ⟨hh, hm⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hh₁, hhN⟩ := Finset.mem_Ico.mp hh
    have hm' := Finset.mem_range.mp hm
    exact ⟨⟨m + h, m⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by dsimp at *; omega), Finset.mem_range.mpr (by dsimp at *; omega)⟩,
      by simp⟩
  · rintro ⟨i, m⟩ hp
    have hm := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    dsimp at hm ⊢
    rw [Nat.add_sub_of_le hm.le]

/-- One Weyl differencing step for an arbitrary finite sequence. The
correlations are over exactly the overlapping index intervals. -/
theorem weyl_differencing_step (N : ℕ) (f : ℕ → ℂ) :
    ‖∑ m ∈ Finset.range N, f m‖ ^ 2 ≤
      (∑ m ∈ Finset.range N, ‖f m‖ ^ 2) +
        2 * ∑ h ∈ Finset.Ico 1 N, ‖∑ m ∈ Finset.range (N - h),
          f (m + h) * starRingEnd ℂ (f m)‖ := by
  classical
  let S := Finset.range N
  let F := fun m i => (f i * starRingEnd ℂ (f m)).re
  have hdiag (i : ℕ) : F i i = ‖f i‖ ^ 2 := by
    simp only [F, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hsym (i j : ℕ) : F i j = F j i := by
    simp [F, Complex.mul_re]
    ring
  have hK : ‖∑ m ∈ S, f m‖ ^ 2 = ∑ i ∈ S, ∑ m ∈ S, F m i := by
    let z := ∑ m ∈ S, f m
    have heq : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_re]
    rw [← heq]
    dsimp only [z, F]
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  have hfilter (i : ℕ) (hi : i ∈ S) :
      S.filter (· < i) = Finset.range i := by
    ext m
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hm => ⟨hm.trans (Finset.mem_range.mp hi), hm⟩⟩
  have hsplit (i : ℕ) (hi : i ∈ S) :
      ∑ m ∈ S, F m i = F i i + (∑ m ∈ Finset.range i, F m i) +
        ∑ m ∈ S, if i < m then F m i else 0 := by
    have hsingle : (∑ m ∈ S, if i = m then F m i else 0) = F i i := by simp [hi]
    rw [← hfilter i hi, Finset.sum_filter, ← hsingle]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rcases lt_trichotomy m i with hm | rfl | hm
    · simp [hm, hm.ne', hm.not_gt]
    · simp
    · simp [hm, hm.ne, hm.not_gt]
  have hup :
      (∑ i ∈ S, ∑ m ∈ S, if i < m then F m i else 0) =
        ∑ i ∈ S, ∑ m ∈ Finset.range i, F m i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hfilter i hi, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    rw [hsym]
  rw [hK, Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, hup, hdiag, S]
  rw [sum_lower_triangle N F]
  have hsum : (∑ h ∈ Finset.Ico 1 N, ∑ m ∈ Finset.range (N - h), F m (m + h)) ≤
      ∑ h ∈ Finset.Ico 1 N, ‖∑ m ∈ Finset.range (N - h),
        f (m + h) * starRingEnd ℂ (f m)‖ := by
    apply Finset.sum_le_sum
    intro h _
    simp only [F, ← Complex.re_sum]
    exact Complex.re_le_norm _
  linarith only [hsum]

private lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

/-- The geometric bound for a linear phase, including the resonant case. -/
noncomputable def linearPhaseBound (N : ℕ) (β : ℝ) : ℝ :=
  open Classical in
  if phase β = 1 then N else min (N : ℝ) (2 / ‖phase β - 1‖)

private lemma linear_phase_sum_le (N : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.range N, phase (m * β)‖ ≤ linearPhaseBound N β := by
  classical
  have htriv : ‖∑ m ∈ Finset.range N, phase (m * β)‖ ≤ N :=
    (norm_sum_le _ _).trans_eq (by simp [phase_norm])
  unfold linearPhaseBound
  split_ifs with h
  · exact htriv
  · exact le_min htriv (by simpa only [phase_nat_mul] using
      (geom_sum_bound (phase_norm β) h N))

/-- The finite quadratic Weyl bound with the exact linear-phase
correlations. Each correlation is capped by its own overlap length. -/
theorem weyl_ineq_quadratic (N : ℕ) (a b c : ℝ) :
    ‖∑ m ∈ Finset.range N, phase (a * (m : ℝ) ^ 2 + b * m + c)‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N, linearPhaseBound (N - h) (2 * a * h) := by
  let f := fun m : ℕ => phase (a * (m : ℝ) ^ 2 + b * m + c)
  have hf (m h : ℕ) : f (m + h) * starRingEnd ℂ (f m) =
      phase (a * (h : ℝ) ^ 2 + b * h) * phase (m * (2 * a * h)) := by
    unfold f
    rw [← phase_neg, ← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  have hcorr (h : ℕ) :
      ‖∑ m ∈ Finset.range (N - h), f (m + h) * starRingEnd ℂ (f m)‖ ≤
        linearPhaseBound (N - h) (2 * a * h) := by
    simp_rw [hf]
    rw [← Finset.mul_sum, norm_mul, phase_norm, one_mul]
    exact linear_phase_sum_le _ _
  refine (weyl_differencing_step N f).trans ?_
  rw [show (∑ m ∈ Finset.range N, ‖f m‖ ^ 2) = N by simp [f, phase_norm]]
  gcongr with h _
  exact hcorr h

/-- Each polynomial differencing step replaces the original phase by the
polynomial finite difference at the corresponding shift. -/
theorem weyl_polynomial_differencing (P : Polynomial ℤ) (N : ℕ) (α : ℝ) :
    ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N, ‖∑ m ∈ Finset.range (N - h),
        phase (α * (((P.comp (Polynomial.X + Polynomial.C (h : ℤ)) - P).eval
          (m : ℤ) : ℤ) : ℝ))‖ := by
  let f := fun m : ℕ => phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))
  have hcorr (m j : ℕ) : f (m + j) * starRingEnd ℂ (f m) =
      phase (α * (((P.comp (Polynomial.X + Polynomial.C (j : ℤ)) - P).eval
        (m : ℤ) : ℤ) : ℝ)) := by
    simp only [f, ← phase_neg, ← phase_add, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Int.cast_sub]
    congr 1
    ring
  have h := weyl_differencing_step N f
  simp_rw [hcorr] at h
  simpa only [f, phase_norm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] using h

/-- A shifted polynomial difference drops degree for every nonconstant
polynomial, even when the shift is zero. -/
theorem polynomial_difference_natDegree_lt (P : Polynomial ℤ) (h : ℤ)
    (hP : 0 < P.natDegree) :
    (P.comp (Polynomial.X + Polynomial.C h) - P).natDegree < P.natDegree := by
  let Q := P.comp (Polynomial.X + Polynomial.C h)
  have hdegree : Q.natDegree = P.natDegree := by
    dsimp only [Q]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hlead : Q.leadingCoeff = P.leadingCoeff := by
    dsimp only [Q]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  change (Q - P).natDegree < P.natDegree
  have hle : (Q - P).natDegree ≤ P.natDegree := by
    exact (Polynomial.natDegree_sub_le Q P).trans (by simp [hdegree])
  by_contra! hge
  have he := le_antisymm hle hge
  have hzero : (Q - P).leadingCoeff = 0 := by
    calc
      (Q - P).leadingCoeff = Q.leadingCoeff - P.leadingCoeff := by
        rw [Polynomial.leadingCoeff, he, Polynomial.coeff_sub]
        exact congrArg (fun a => a - P.leadingCoeff) (congrArg Q.coeff hdegree.symm)
      _ = 0 := sub_eq_zero.mpr hlead
  have hz := Polynomial.leadingCoeff_eq_zero.mp hzero
  simp [hz] at he
  omega

/-- A recursively evaluated finite Weyl bound. Depth zero uses the
geometric estimate at degree at most one and the trivial bound otherwise.
Positive depth applies differencing only when the phase is nonlinear. -/
noncomputable def polynomialWeylBound (α : ℝ) :
    ℕ → Polynomial ℤ → ℕ → ℝ
  | 0, P, N => if P.natDegree ≤ 1 then linearPhaseBound N (α * (P.coeff 1 : ℤ)) else N
  | depth + 1, P, N => if P.natDegree ≤ 1 then linearPhaseBound N (α * (P.coeff 1 : ℤ))
    else min (N : ℝ) (Real.sqrt ((N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N,
      polynomialWeylBound α depth (P.comp (Polynomial.X + Polynomial.C (h : ℤ)) - P) (N - h)))

/-- Iterated finite differencing with the exact overlap lengths, valid at
any depth and hence also at depth `P.natDegree - 1`. -/
theorem weyl_recursive_poly_bound (α : ℝ) (depth N : ℕ) (P : Polynomial ℤ) :
    ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ≤
      polynomialWeylBound α depth P N := by
  have htriv (P : Polynomial ℤ) (N : ℕ) :
      ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ≤ N :=
    (norm_sum_le _ _).trans_eq (by simp [phase_norm])
  have hlinear (P : Polynomial ℤ) (N : ℕ) (hP : P.natDegree ≤ 1) :
      ‖∑ m ∈ Finset.range N, phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ))‖ ≤
        linearPhaseBound N (α * (P.coeff 1 : ℤ)) := by
    have he (m : ℕ) :
        phase (α * ((P.eval (m : ℤ) : ℤ) : ℝ)) =
          phase (α * (P.coeff 0 : ℤ)) * phase (m * (α * (P.coeff 1 : ℤ))) := by
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, ← phase_add]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [← Finset.mul_sum, norm_mul, phase_norm, one_mul]
    exact linear_phase_sum_le _ _
  induction depth generalizing N P with
  | zero =>
      unfold polynomialWeylBound
      split_ifs with h
      · exact hlinear P N h
      · exact htriv P N
  | succ depth ih =>
      unfold polynomialWeylBound
      split_ifs with h
      · exact hlinear P N h
      · refine le_min (htriv P N) ((Real.le_sqrt (norm_nonneg _) ?_).mpr ?_)
        · have hs : 0 ≤ ∑ j ∈ Finset.Ico 1 N, polynomialWeylBound α depth
              (P.comp (Polynomial.X + Polynomial.C (j : ℤ)) - P) (N - j) := by
            apply Finset.sum_nonneg
            intro j _
            exact (norm_nonneg _).trans (ih _ _)
          positivity
        · refine (weyl_polynomial_differencing P N α).trans ?_
          gcongr with j _
          exact ih _ _

/-- The individual linear-phase bound in terms of distance to the nearest
integer, for use in reciprocal-distance sums. -/
theorem linearPhaseBound_le_reciprocal (N : ℕ) (β : ℝ)
    (hβ : 0 < |β - (round β : ℝ)|) :
    linearPhaseBound N β ≤ 1 / (2 * |β - (round β : ℝ)|) := by
  classical
  let v := β - (round β : ℝ)
  have hv : |v| ≤ 1 / 2 := abs_sub_round β
  have hperiod : phase β = phase v := by
    rw [show β = v + (round β : ℝ) by dsimp [v]; ring, phase_add, phase_int, mul_one]
  have hp : Real.pi * |v| ≤ Real.pi / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
  have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg v)) hp
  have hnorm : 4 * |v| ≤ ‖phase β - 1‖ := by
    rw [hperiod, norm_phase_sub_one, Real.abs_sin_eq_sin_abs_of_abs_le_pi
      (by rw [abs_mul, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]), abs_mul,
      abs_of_pos Real.pi_pos]
    have he : 2 / Real.pi * (Real.pi * |v|) = 2 * |v| := by field_simp [Real.pi_ne_zero]
    rw [he] at hsin
    linarith
  have hden : 0 < ‖phase β - 1‖ :=
    (show 0 < 4 * |v| from mul_pos (by norm_num) hβ).trans_le hnorm
  have hne : phase β ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hden)
  rw [linearPhaseBound, if_neg hne]
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ 2 / (4 * |v|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm
    _ = _ := by
      change 2 / (4 * |v|) = 1 / (2 * |v|)
      field_simp
      norm_num

/-- Dirichlet's pigeonhole bound for a positive moving phase. Once the
phase exceeds the zero approximant's tolerance, the reduced denominator
is bounded below by the reciprocal of the phase plus its error. -/
theorem moving_phase_dirichlet (α : ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hα : 1 / ((Q : ℝ) + 1) < α) :
    ∃ a : ℚ, 0 < a ∧ a.den ≤ Q ∧
      |α - a| ≤ 1 / (((Q : ℝ) + 1) * a.den) ∧
      1 / (α + 1 / ((Q : ℝ) + 1)) ≤ (a.den : ℝ) := by
  obtain ⟨a, ha, haQ⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hd : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have h1d : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hQ' : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have herr : |α - a| ≤ 1 / ((Q : ℝ) + 1) := ha.trans (one_div_le_one_div_of_le hQ'
    (by simpa using mul_le_mul_of_nonneg_left h1d hQ'.le))
  have hpos : (0 : ℝ) < a := by
    linarith only [herr, hα, le_abs_self (α - a)]
  have hpos' : (0 : ℚ) < a := by exact_mod_cast hpos
  have hnum : (1 : ℝ) ≤ a.num := by
    exact_mod_cast (show (1 : ℤ) ≤ a.num from Rat.num_pos.mpr hpos')
  have hcup : (a : ℝ) ≤ α + 1 / ((Q : ℝ) + 1) := by
    linarith only [herr, neg_le_abs (α - a)]
  have hsum : 0 < α + 1 / ((Q : ℝ) + 1) := hpos.trans_le hcup
  refine ⟨a, hpos', haQ, ha, (div_le_iff₀ hsum).mpr ?_⟩
  calc
    1 ≤ (a.num : ℝ) := hnum
    _ = (a.den : ℝ) * (a : ℝ) := by rw [Rat.cast_def]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcup hd.le

/-! ## Prime restriction -/

private lemma centralBinom_le_with_dyadic_primes (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  classical
  let A := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let B := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hn2 : 0 < 2 * n := by omega
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (by
    intro p hpA hpB
    have hA := Finset.mem_range.mp (Finset.mem_filter.mp hpA).1
    have hB := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB).1).1
    omega)
  have hsub : A ∪ B ⊆ Finset.range (2 * n + 1) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have hA := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_range.mpr (by omega)
    · have hB := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_range.mpr (by omega)
  have he : n.centralBinom = (∏ p ∈ A, f p) * ∏ p ∈ B, f p := by
    rw [← Finset.prod_union hdis, ← n.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset hsub
    intro p hp hp'
    by_cases hpp : p.Prime
    · have hpl : 2 * n / 3 < p := by
        by_contra! h
        exact hp' (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hpp⟩))
      have hpu : p ≤ n := by
        by_contra! h
        exact hp' (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨h, by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hp)⟩,
            hpp⟩))
      dsimp [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpu
        (by omega), pow_zero]
    · simp [f, Nat.factorization_eq_zero_of_not_prime _ hpp]
  have hA : ∏ p ∈ A, f p ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · calc
        _ ≤ ∏ _p ∈ A.filter (· ≤ Nat.sqrt (2 * n)), 2 * n :=
          Finset.prod_le_prod' (fun _ _ => Nat.pow_factorization_choose_le hn2)
        _ ≤ _ := by
          rw [Finset.prod_const]
          apply pow_right_mono₀ hn2
          have hle : A.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
            intro p hp
            obtain ⟨hpA, hps⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr
              ⟨(Finset.mem_filter.mp hpA).2.one_lt.le, hps⟩
          simpa using Finset.card_le_card hle
    · refine (Finset.prod_le_prod' (g := fun p => p) ?_).trans ?_
      · intro p hp
        obtain ⟨hpA, hps⟩ := Finset.mem_filter.mp hp
        have hp' := (Finset.mem_filter.mp hpA).2
        exact (pow_right_mono₀ hp'.one_lt.le
          (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hps)))).trans_eq
          (pow_one p)
      · exact (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)).trans
          (primorial_le_four_pow (2 * n / 3))
  have hB : ∏ p ∈ B, f p ≤ (2 * n) ^ B.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun _ _ => Nat.pow_factorization_choose_le hn2)
  exact he.le.trans (mul_le_mul' hA hB)

/-- A quantitative dyadic prime lower bound from the central binomial
coefficient. The strict lower endpoint and closed upper endpoint match
the prime counting function difference. -/
theorem dyadic_prime_count_lower (n : ℕ) (hn : 1024 ≤ n) :
    (Real.log 4 / 48) * (n : ℝ) / Real.log n ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  let B := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let x : ℝ := n
  have hx : 1024 ≤ x := by
    dsimp [x]
    exact_mod_cast hn
  have hx' : 0 < x := by linarith
  have h2x : 0 < 2 * x := by positivity
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog64 : Real.log 64 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow] at hlog64
  norm_num only [Nat.cast_ofNat] at hlog64
  have hlog2x_eq : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx'.ne'
  have hlog2x_le : Real.log (2 * x) ≤ (7 / 6) * Real.log x := by linarith
  have hlogs : Real.log x ≤ (7 / 4) * Real.log (x / 2) := by
    rw [Real.log_div hx'.ne' (by norm_num)]
    linarith
  have hsqrt : √(2 * x) ≤ (3 / 2) * √x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)
  have hsmall : Real.log (x / 2) + √x * Real.log x ≤ Real.log 4 * x / 6 := by
    have hb := Bertrand.real_main_inequality (x := x / 2) (by linarith)
    rw [show (2 : ℝ) * (x / 2) = x by ring] at hb
    have h := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hx',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4),
      Real.log_rpow (by norm_num : (0 : ℝ) < 4)] at h
    linarith
  have herr : Real.log x + √(2 * x) * Real.log (2 * x) ≤ Real.log 4 * x * (7 / 24) := by
    have hm := mul_le_mul hsqrt hlog2x_le hlog2x.le (by positivity)
    linarith only [hm, hlogs, hsmall]
  have hbin : 4 ^ n ≤ n * n.centralBinom :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).le
  have hbin' := hbin.trans (Nat.mul_le_mul_left n (centralBinom_le_with_dyadic_primes n (by omega)))
  have hcast : (4 : ℝ) ^ n ≤ x * ((2 * x) ^ Nat.sqrt (2 * n) *
      4 ^ (2 * n / 3 : ℕ) * (2 * x) ^ B.card) := by
    dsimp [x, B]
    exact_mod_cast hbin'
  have h := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow, Real.log_mul hx'.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h
  have hS : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ √(2 * x) := by
    simpa [x] using (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * x / 3 := by
    simpa [x] using (show ((2 * n / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / (3 : ℝ) from Nat.cast_div_le)
  have hmain : Real.log 4 * x / 24 ≤ (B.card : ℝ) * Real.log (2 * x) := by
    linarith only [h, herr, mul_le_mul_of_nonneg_right hS hlog2x.le,
      mul_le_mul_of_nonneg_right hdiv hlog4.le]
  apply (div_le_iff₀ hlogx).mpr
  have htwo : Real.log (2 * x) ≤ 2 * Real.log x := by linarith
  linarith only [hmain.trans (mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (B.card : ℝ)))]

/-- Restricting the original parameter interval to primes costs at most one
logarithm in the relative exceptional rate. This applies to any predicate
on the parameter, including a time-bounded descent failure for `P(m)`. -/
theorem prime_restriction_exception_fraction (n : ℕ) (hn : 1024 ≤ n) (bad : ℕ → Prop) :
    open Classical in
    let S := Finset.Ico n (2 * n)
    let P := S.filter Nat.Prime
    ((P.filter bad).card : ℝ) / P.card ≤
      (48 / Real.log 4) * ((S.filter bad).card : ℝ) * Real.log n / n := by
  classical
  let S := Finset.Ico n (2 * n)
  let P := S.filter Nat.Prime
  let Q := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hsub : Q ⊆ P := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hpI
    have hne : p ≠ 2 * n := by
      rintro rfl
      rcases Nat.prime_mul_iff.mp hpP with h | h <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo.le, lt_of_le_of_ne hhi hne⟩, hpP⟩
  have hp : (Real.log 4 / 48) * (n : ℝ) / Real.log n ≤ (P.card : ℝ) :=
    (dyadic_prime_count_lower n hn).trans (by exact_mod_cast Finset.card_le_card hsub)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb : (P.filter bad).card ≤ (S.filter bad).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  change ((P.filter bad).card : ℝ) / P.card ≤
    (48 / Real.log 4) * ((S.filter bad).card : ℝ) * Real.log n / n
  calc
    _ ≤ ((S.filter bad).card : ℝ) / P.card :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ ≤ ((S.filter bad).card : ℝ) / ((Real.log 4 / 48) * (n : ℝ) / Real.log n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    _ = _ := by field_simp

end Langlands.PassageDescentBook
