import Collatz.FlagshipActualHaarTail

/-!
# The actual first ordinary Haar clock

The literal ordinary first-meeting clock keeps infinity for an empty hitting
set. At a finite first balanced shortcut hit A=a, it is exactly
`a + oddCountP a x - 1`. Every positive completed grid has an even ordinary
predecessor. Raw prefix-counter equality at the later balanced grid propagates
backward to the first ordinary meeting. The next time is a completed grid for
both paths, so balanced minimality supplies the reverse bound.
No arbitrary-meeting counter equality is assumed, and no formula is asserted
when A is infinite. The exact ordinary survival coefficient remains separate.
-/

namespace Collatz.FlagshipActualHaarTail
noncomputable section
open Set MeasureTheory Filter Function
open Collatz.ShortcutPair
open scoped Topology Classical ENNReal BigOperators

local instance firstClockMeasurableZ2 : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance firstClockBorelZ2 : BorelSpace (PadicInt 2) := ⟨rfl⟩

def ordinaryAt (x : PadicInt 2) (u : ℕ) : Prop := ordinaryP^[u] x = ordinaryP^[u] (x + 1)

/-- Literal ordinary first meeting, not defined through balanced absorption. -/
def actualU (x : PadicInt 2) : WithTop ℕ :=
  if h : ∃ u : ℕ, ordinaryAt x u then (Nat.find h : WithTop ℕ) else ⊤

/-- Raw count of odd inputs of actual ordinary steps. -/
def ordinaryOddCount : ℕ → PadicInt 2 → ℕ
  | 0, _ => 0
  | u + 1, x => oddBitP x + ordinaryOddCount u (ordinaryP x)

theorem seed_ne_successor (x : PadicInt 2) : x ≠ x + 1 := by
  intro h
  have hzero : (0 : PadicInt 2) = 1 := add_left_cancel
    (show x + 0 = x + 1 by simpa only [add_zero] using h)
  exact zero_ne_one hzero

theorem ordinaryAt_zero_not (x : PadicInt 2) : ¬ ordinaryAt x 0 := seed_ne_successor x

theorem ordinaryAt_stable (x : PadicInt 2) {u v : ℕ}
    (hu : ordinaryAt x u) (huv : u ≤ v) : ordinaryAt x v := by
  change ordinaryP^[u] x = ordinaryP^[u] (x + 1) at hu
  change ordinaryP^[v] x = ordinaryP^[v] (x + 1)
  have hv : v = (v - u) + u := by omega
  rw [hv, Function.iterate_add_apply, Function.iterate_add_apply, hu]

theorem actualU_eq_top_iff (x : PadicInt 2) :
    actualU x = ⊤ ↔ ¬ ∃ u : ℕ, ordinaryAt x u := by
  by_cases h : ∃ u : ℕ, ordinaryAt x u <;> simp [actualU, h]

/-- Exact finite-horizon event dictionary, without balanced assumptions. -/
theorem actualU_le_iff (x : PadicInt 2) (u : ℕ) :
    actualU x ≤ (u : WithTop ℕ) ↔ ordinaryAt x u := by
  by_cases h : ∃ v : ℕ, ordinaryAt x v
  · simp only [actualU, dite_eq_left h]
    constructor
    · intro hu
      exact ordinaryAt_stable x (Nat.find_spec h) (WithTop.coe_le_coe.mp hu)
    · intro hu
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h hu)
  · simp only [actualU, dite_eq_right h]
    constructor
    · intro hu
      exact (WithTop.natCast_ne_top u (WithTop.top_le_iff.mp hu)).elim
    · intro hu
      exact (h ⟨u, hu⟩).elim

theorem mem_actualOrdinarySurvival_iff_actualU
    {t : ℝ} (ht : 0 ≤ t) (x : PadicInt 2) :
    x ∈ actualOrdinarySurvival t ↔ (Nat.floor t : WithTop ℕ) < actualU x := by
  rw [← not_le, actualU_le_iff]
  change (¬ ∃ u : ℕ, (u : ℝ) ≤ t ∧ ordinaryP^[u] x = ordinaryP^[u] (x + 1)) ↔
    ¬ ordinaryAt x (Nat.floor t)
  constructor
  · intro hx hu
    exact hx ⟨Nat.floor t, Nat.floor_le ht, hu⟩
  · intro hx
    rintro ⟨u, hu, he⟩
    exact hx (ordinaryAt_stable x he ((Nat.le_floor_iff ht).mpr hu))

theorem ordinaryOddCount_add (u v : ℕ) (x : PadicInt 2) :
    ordinaryOddCount (u + v) x =
      ordinaryOddCount u x + ordinaryOddCount v (ordinaryP^[u] x) := by
  induction u generalizing x with
  | zero => simp [ordinaryOddCount]
  | succ u ih =>
      simp only [Nat.succ_add, ordinaryOddCount, Function.iterate_succ_apply, ih]
      omega

theorem ordinaryOddCount_succ_tail (u : ℕ) (x : PadicInt 2) :
    ordinaryOddCount (u + 1) x = ordinaryOddCount u x + oddBitP (ordinaryP^[u] x) := by
  simpa [ordinaryOddCount] using ordinaryOddCount_add u 1 x

theorem ordinaryOddCount_eq_sum (u : ℕ) (x : PadicInt 2) :
    ordinaryOddCount u x = ∑ i ∈ Finset.range u, oddBitP (ordinaryP^[i] x) := by
  induction u with
  | zero => simp [ordinaryOddCount]
  | succ u ih => rw [ordinaryOddCount_succ_tail, Finset.sum_range_succ, ih]

theorem oddCountP_add (a b : ℕ) (x : PadicInt 2) :
    oddCountP (a + b) x = oddCountP a x + oddCountP b (padicShortcut^[a] x) := by
  induction a generalizing x with
  | zero => simp [oddCountP]
  | succ a ih =>
      simp only [Nat.succ_add, oddCountP, Function.iterate_succ_apply, ih]
      omega

theorem oddCountP_succ_tail (a : ℕ) (x : PadicInt 2) :
    oddCountP (a + 1) x = oddCountP a x + oddBitP (padicShortcut^[a] x) := by
  simpa [oddCountP] using oddCountP_add a 1 x

theorem oddCountP_monotone (x : PadicInt 2) : Monotone (fun a => oddCountP a x) := by
  apply monotone_nat_of_le_succ
  intro a
  rw [oddCountP_succ_tail]
  omega

theorem ordinaryOddCount_first_shortcut (x : PadicInt 2) :
    ordinaryOddCount (1 + oddBitP x) x = oddBitP x := by
  cases hx : parityP x with
  | false => simp [oddBitP, hx, ordinaryOddCount]
  | true =>
      have hy := parityP_odd_image_even hx
      simp [oddBitP, hx, ordinaryOddCount, ordinaryP, hy]

/-- Completed-grid counters are actual counters, not stipulated clocks. -/
theorem ordinaryOddCount_completed_grid (a : ℕ) (x : PadicInt 2) :
    ordinaryOddCount (a + oddCountP a x) x = oddCountP a x := by
  induction a generalizing x with
  | zero => simp [ordinaryOddCount, oddCountP]
  | succ a ih =>
      have htime : a + 1 + oddCountP (a + 1) x =
          (1 + oddBitP x) + (a + oddCountP a (padicShortcut x)) := by
        simp only [oddCountP]
        omega
      rw [htime, ordinaryOddCount_add, ← padicShortcut_eq_ordinaryP,
        ordinaryOddCount_first_shortcut, ih]
      rfl

/-- The later counter equality is indispensable for backward propagation. -/
theorem ordinaryOddCount_eq_of_meet_of_later_eq
    {x y : PadicInt 2} {u T : ℕ} (huT : u ≤ T)
    (he : ordinaryP^[u] x = ordinaryP^[u] y)
    (hT : ordinaryOddCount T x = ordinaryOddCount T y) :
    ordinaryOddCount u x = ordinaryOddCount u y := by
  have hsplit : T = u + (T - u) := by omega
  rw [hsplit, ordinaryOddCount_add, ordinaryOddCount_add, he] at hT
  omega

/-- A positive time with an even preceding input is a completed grid. -/
theorem exists_completed_grid_of_even_predecessor (t : ℕ) :
    ∀ x : PadicInt 2, 0 < t → parityP (ordinaryP^[t - 1] x) = false →
      ∃ a : ℕ, t = a + oddCountP a x := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro x ht heven
      have hbit : oddBitP x ≤ 1 := by unfold oddBitP; split <;> omega
      have hcost : 1 + oddBitP x ≤ t := by
        by_cases htone : t = 1
        · have hx : parityP x = false := by simpa [htone] using heven
          have hb : oddBitP x = 0 := by simp [oddBitP, hx]
          omega
        · omega
      by_cases hdone : t = 1 + oddBitP x
      · refine ⟨1, ?_⟩
        simpa only [oddCountP, add_zero] using hdone
      · have hspos : 0 < t - (1 + oddBitP x) := by omega
        have hslt : t - (1 + oddBitP x) < t := by omega
        have hsplit : t - 1 = (t - (1 + oddBitP x) - 1) + (1 + oddBitP x) := by omega
        have heven' :
            parityP (ordinaryP^[t - (1 + oddBitP x) - 1] (padicShortcut x)) = false := by
          rw [hsplit, Function.iterate_add_apply, ← padicShortcut_eq_ordinaryP] at heven
          exact heven
        obtain ⟨a, ha⟩ := ih (t - (1 + oddBitP x)) hslt (padicShortcut x) hspos heven'
        refine ⟨a + 1, ?_⟩
        simp only [oddCountP]
        omega

theorem completed_grid_of_even_predecessor
    (t : ℕ) (x : PadicInt 2) (ht : 0 < t)
    (heven : parityP (ordinaryP^[t - 1] x) = false) :
    ∃ a : ℕ, a = t - ordinaryOddCount t x ∧ t = a + oddCountP a x ∧
      padicShortcut^[a] x = ordinaryP^[t] x := by
  obtain ⟨a, ha⟩ := exists_completed_grid_of_even_predecessor t x ht heven
  have hcount := ordinaryOddCount_completed_grid a x
  rw [← ha] at hcount
  have hpoint := padicShortcut_iterate_eq_ordinaryP a x
  rw [← ha] at hpoint
  exact ⟨a, by omega, ha, hpoint⟩

/-- Every positive completed grid has an even ordinary predecessor. -/
theorem completed_grid_predecessor_even (a : ℕ) (x : PadicInt 2) (ha : 0 < a) :
    parityP (ordinaryP^[a + oddCountP a x - 1] x) = false := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b + 1 := ⟨a - 1, by omega⟩
  let y : PadicInt 2 := padicShortcut^[b] x
  have hcount : oddCountP (b + 1) x = oddCountP b x + oddBitP y := oddCountP_succ_tail b x
  have htime : b + 1 + oddCountP (b + 1) x - 1 = oddBitP y + (b + oddCountP b x) := by
    rw [hcount]
    omega
  rw [htime, Function.iterate_add_apply, ← padicShortcut_iterate_eq_ordinaryP]
  change parityP (ordinaryP^[oddBitP y] y) = false
  cases hy : parityP y with
  | false => simp [oddBitP, hy]
  | true => simpa [oddBitP, hy, ordinaryP] using parityP_odd_image_even hy

theorem ordinary_endpoint_succ_pred (t : ℕ) (x : PadicInt 2) (ht : 0 < t) :
    ordinaryP^[t] x = ordinaryP (ordinaryP^[t - 1] x) := by
  calc
    ordinaryP^[t] x = ordinaryP^[(t - 1) + 1] x := by congr 1; omega
    _ = ordinaryP (ordinaryP^[t - 1] x) := by rw [Function.iterate_succ_apply']

/-- Actual branch injectivity; exact halving is used only on even inputs. -/
theorem ordinaryP_injective_on_parity
    {x y : PadicInt 2} (hparity : parityP x = parityP y) (he : ordinaryP x = ordinaryP y) :
    x = y := by
  cases hx : parityP x with
  | false =>
      have hy : parityP y = false := hparity.symm.trans hx
      have hhalf : halfP x = halfP y := by
        simpa only [ordinaryP, hx, hy, Bool.false_eq_true, ite_false] using he
      have hdx : (2 : PadicInt 2) ∣ x :=
        (two_dvd_iff_parityHom x).mpr ((parityP_false_iff x).mp hx)
      have hdy : (2 : PadicInt 2) ∣ y :=
        (two_dvd_iff_parityHom y).mpr ((parityP_false_iff y).mp hy)
      calc
        x = 2 * halfP x := (two_mul_halfP hdx).symm
        _ = 2 * halfP y := congrArg (fun z : PadicInt 2 => 2 * z) hhalf
        _ = y := two_mul_halfP hdy
  | true =>
      have hy : parityP y = true := hparity.symm.trans hx
      have hodd : 3 * x + 1 = 3 * y + 1 := by
        simpa only [ordinaryP, hx, hy, ite_true] using he
      have hmul : 3 * x = 3 * y := add_right_cancel hodd
      exact mul_left_cancel₀ (by norm_num : (3 : PadicInt 2) ≠ 0) hmul

/-- First meeting inputs have opposite parities, so the common state is even. -/
theorem ordinary_first_meeting_even
    {x : PadicInt 2} {u : ℕ} (hu : ordinaryAt x u)
    (hfirst : ∀ v < u, ¬ ordinaryAt x v) : parityP (ordinaryP^[u] x) = false := by
  have hpos : 0 < u := by
    by_contra h
    have hz : u = 0 := by omega
    exact ordinaryAt_zero_not x (hz ▸ hu)
  let p : PadicInt 2 := ordinaryP^[u - 1] x
  let q : PadicInt 2 := ordinaryP^[u - 1] (x + 1)
  have hprev : p ≠ q := by
    intro he
    exact hfirst (u - 1) (by omega) he
  have hxn : ordinaryP^[u] x = ordinaryP p := ordinary_endpoint_succ_pred u x hpos
  have hyn : ordinaryP^[u] (x + 1) = ordinaryP q := ordinary_endpoint_succ_pred u (x + 1) hpos
  have hmeet : ordinaryP^[u] x = ordinaryP^[u] (x + 1) := hu
  have hstep : ordinaryP p = ordinaryP q := hxn.symm.trans (hmeet.trans hyn)
  have hparity : parityP p ≠ parityP q := by
    intro he
    exact hprev (ordinaryP_injective_on_parity he hstep)
  cases hp : parityP p with
  | false =>
      have hq : parityP q = true := by
        cases hq : parityP q with
        | false => exact False.elim (hparity (hp.trans hq.symm))
        | true => rfl
      rw [hmeet, hyn]
      simpa only [ordinaryP, hq, ite_true] using parityP_odd_image_even hq
  | true =>
      rw [hxn]
      simpa only [ordinaryP, hp, ite_true] using parityP_odd_image_even hp

theorem balancedAt_ordinary_predecessor_grid
    (x : PadicInt 2) (a : ℕ) (ha : 0 < a) (hb : balancedAt x a) :
    ordinaryAt x (a + oddCountP a x - 1) := by
  have hpoint := (balancedAt_ordinary_completed_grid x a hb).2
  have hxeven := completed_grid_predecessor_even a x ha
  have hyeven := completed_grid_predecessor_even a (x + 1) ha
  rw [← hb.2] at hyeven
  have hTpos : 0 < a + oddCountP a x := by omega
  have hstep : ordinaryP (ordinaryP^[a + oddCountP a x - 1] x) =
      ordinaryP (ordinaryP^[a + oddCountP a x - 1] (x + 1)) :=
    (ordinary_endpoint_succ_pred (a + oddCountP a x) x hTpos).symm.trans
      (hpoint.trans (ordinary_endpoint_succ_pred (a + oddCountP a x) (x + 1) hTpos))
  exact ordinaryP_injective_on_parity (hxeven.trans hyeven.symm) hstep

theorem actualA_finite_pos {x : PadicInt 2} {a : ℕ}
    (ha : actualA x = (a : WithTop ℕ)) : 0 < a := by
  have hb : balancedAt x a := (actualA_le_iff x a).mp ha.le
  by_contra h
  have hz : a = 0 := by omega
  subst a
  exact seed_ne_successor x hb.1

/-- Exact conversion only on finite actual balanced hits; raw counter
equality at earlier meetings is derived, not assumed. -/
theorem actualU_eq_of_actualA_eq {x : PadicInt 2} {a : ℕ}
    (ha : actualA x = (a : WithTop ℕ)) :
    actualU x = ((a + oddCountP a x - 1 : ℕ) : WithTop ℕ) := by
  have hb : balancedAt x a := (actualA_le_iff x a).mp ha.le
  have hapos : 0 < a := actualA_finite_pos ha
  have hfirstA : ∀ b < a, ¬ balancedAt x b := by
    intro b hba hbb
    have hle : actualA x ≤ (b : WithTop ℕ) := (actualA_le_iff x b).mpr hbb
    rw [ha] at hle
    have hab : a ≤ b := WithTop.coe_le_coe.mp hle
    omega
  let T : ℕ := a + oddCountP a x
  have hhit : ordinaryAt x (T - 1) := balancedAt_ordinary_predecessor_grid x a hapos hb
  have hOrd : ∃ u : ℕ, ordinaryAt x u := ⟨T - 1, hhit⟩
  let u : ℕ := Nat.find hOrd
  have humeet : ordinaryAt x u := Nat.find_spec hOrd
  have humeetRaw : ordinaryP^[u] x = ordinaryP^[u] (x + 1) := humeet
  have hufirst : ∀ v < u, ¬ ordinaryAt x v := by
    intro v hv
    exact Nat.find_min hOrd hv
  have hu_le : u ≤ T - 1 := Nat.find_min' hOrd hhit
  have huT : u ≤ T := by omega
  have hcountx := ordinaryOddCount_completed_grid a x
  have hcounty := ordinaryOddCount_completed_grid a (x + 1)
  rw [← hb.2] at hcounty
  have hcountT : ordinaryOddCount T x = ordinaryOddCount T (x + 1) := hcountx.trans hcounty.symm
  have hcountU : ordinaryOddCount u x = ordinaryOddCount u (x + 1) :=
    ordinaryOddCount_eq_of_meet_of_later_eq huT humeetRaw hcountT
  have hcountNext : ordinaryOddCount (u + 1) x = ordinaryOddCount (u + 1) (x + 1) := by
    rw [ordinaryOddCount_succ_tail, ordinaryOddCount_succ_tail, hcountU, humeetRaw]
  have heven : parityP (ordinaryP^[u] x) = false := ordinary_first_meeting_even humeet hufirst
  have hevenOther : parityP (ordinaryP^[u] (x + 1)) = false := by rw [← humeetRaw]; exact heven
  obtain ⟨b, hbheight, hbtime, hbpoint⟩ := completed_grid_of_even_predecessor (u + 1) x
    (by omega) (by simpa using heven)
  obtain ⟨c, hcheight, hctime, hcpoint⟩ := completed_grid_of_even_predecessor (u + 1) (x + 1)
    (by omega) (by simpa using hevenOther)
  have hbc : b = c := by rw [hbheight, hcheight, hcountNext]
  rw [← hbc] at hctime hcpoint
  have hmeetNext : ordinaryP^[u + 1] x = ordinaryP^[u + 1] (x + 1) := by
    simpa only [Function.iterate_succ_apply'] using congrArg ordinaryP humeetRaw
  have hbalanced : balancedAt x b := by
    refine ⟨hbpoint.trans (hmeetNext.trans hcpoint.symm), ?_⟩
    omega
  have hab : a ≤ b := by
    by_contra h
    exact hfirstA b (by omega) hbalanced
  have hTbound : T ≤ u + 1 := by
    calc
      T = a + oddCountP a x := rfl
      _ ≤ b + oddCountP b x := Nat.add_le_add hab (oddCountP_monotone x hab)
      _ = u + 1 := hbtime.symm
  have hu_eq : u = T - 1 := by omega
  change actualU x = ((T - 1 : ℕ) : WithTop ℕ)
  calc
    actualU x = (u : WithTop ℕ) := by simp only [actualU, dite_eq_left hOrd, u]
    _ = ((T - 1 : ℕ) : WithTop ℕ) := congrArg (fun k : ℕ => (k : WithTop ℕ)) hu_eq

/-- Finiteness is supplied by the actual Haar absorption theorem. -/
theorem actualU_first_balanced_clock_ae :
    ∀ᵐ x : PadicInt 2 ∂haar, ∃ a : ℕ, 0 < a ∧ actualA x = (a : WithTop ℕ) ∧
      actualU x = ((a + oddCountP a x - 1 : ℕ) : WithTop ℕ) := by
  filter_upwards [actualA_finite_ae] with x hx
  have hhit : ∃ a : ℕ, balancedAt x a := by
    by_contra h
    exact hx ((actualA_eq_top_iff x).mpr h)
  let a : ℕ := Nat.find hhit
  have ha : actualA x = (a : WithTop ℕ) := by simp only [actualA, dite_eq_left hhit, a]
  exact ⟨a, actualA_finite_pos ha, ha, actualU_eq_of_actualA_eq ha⟩

end
end Collatz.FlagshipActualHaarTail
