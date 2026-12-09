import Collatz.ShortcutPairKernel
import Collatz.ShortcutPairHaar
import Mathlib.Topology.Piecewise

/-! The actual shortcut map on the 2-adic integers. Division by two below is
exact division of an even numerator in the ring, never inversion of two. -/

namespace Collatz.ShortcutPair

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Topology

abbrev parityHom : PadicInt 2 →+* ZMod 2 := PadicInt.toZMod

def parityP (x : PadicInt 2) : Bool := decide (parityHom x = 1)

lemma parityHom_cases (x : PadicInt 2) : parityHom x = 0 ∨ parityHom x = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h _

lemma two_dvd_iff_parityHom (x : PadicInt 2) :
    (2 : PadicInt 2) ∣ x ↔ parityHom x = 0 := by
  change (2 : PadicInt 2) ∣ x ↔ x ∈ RingHom.ker (PadicInt.toZMod (p := 2))
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  simp only [Nat.cast_ofNat]

/-- Exact division by two on its principal ideal; zero elsewhere. -/
def halfP (x : PadicInt 2) : PadicInt 2 := by
  classical
  exact if h : (2 : PadicInt 2) ∣ x then Classical.choose h else 0

lemma two_mul_halfP {x : PadicInt 2} (hx : (2 : PadicInt 2) ∣ x) :
    2 * halfP x = x := by
  simp only [halfP, dite_eq_left hx]
  exact (Classical.choose_spec hx).symm

lemma halfP_two_mul (x : PadicInt 2) : halfP (2 * x) = x := by
  apply mul_left_cancel₀ (by norm_num : (2 : PadicInt 2) ≠ 0)
  exact two_mul_halfP (dvd_mul_right 2 x)

/-- The actual continuous shortcut map, defined by its two arithmetic branches. -/
def padicShortcut (x : PadicInt 2) : PadicInt 2 :=
  if parityP x then halfP (3 * x + 1) else halfP x

lemma parityP_false_iff (x : PadicInt 2) :
    parityP x = false ↔ parityHom x = 0 := by
  rcases parityHom_cases x with h | h <;> simp [parityP, h]

lemma parityP_true_iff (x : PadicInt 2) :
    parityP x = true ↔ parityHom x = 1 := by simp [parityP]

lemma two_mul_padicShortcut_even {x : PadicInt 2} (hx : parityP x = false) :
    2 * padicShortcut x = x := by
  simp only [padicShortcut, hx, Bool.false_eq_true, ite_false]
  exact two_mul_halfP ((two_dvd_iff_parityHom x).mpr ((parityP_false_iff x).mp hx))

lemma two_mul_padicShortcut_odd {x : PadicInt 2} (hx : parityP x = true) :
    2 * padicShortcut x = 3 * x + 1 := by
  simp only [padicShortcut, hx, ite_true]
  apply two_mul_halfP
  rw [two_dvd_iff_parityHom, map_add, map_mul, (parityP_true_iff x).mp hx]
  rw [map_ofNat, map_one]
  decide

@[simp] lemma parityHom_intCast (x : ℤ) : parityHom (x : PadicInt 2) = (x : ZMod 2) :=
  map_intCast _ _

@[simp] lemma parityP_intCast (x : ℤ) : parityP (x : PadicInt 2) = parityZ x := by
  simp only [parityP, parityZ, parityHom_intCast]
  congr 1
  rw [← ZMod.intCast_mod x 2]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

@[simp] lemma padicShortcut_intCast (x : ℤ) :
    padicShortcut (x : PadicInt 2) = (shortcutZ x : PadicInt 2) := by
  apply mul_left_cancel₀ (by norm_num : (2 : PadicInt 2) ≠ 0)
  by_cases hx : x % 2 = 0
  · rw [two_mul_padicShortcut_even (by simpa using parityZ_eq_false hx)]
    exact_mod_cast (two_mul_shortcutZ_even hx).symm
  · rw [two_mul_padicShortcut_odd (by simpa using parityZ_eq_true hx)]
    exact_mod_cast (two_mul_shortcutZ_odd hx).symm

/-- The oriented base after one physical pair step. -/
def nextBaseP (p : State) (x : PadicInt 2) : PadicInt 2 :=
  if swaps p (parityP x) then padicShortcut ((3 : PadicInt 2)^p.level * x + p.offset)
  else padicShortcut x

def nextOtherP (p : State) (x : PadicInt 2) : PadicInt 2 :=
  if swaps p (parityP x) then padicShortcut x
  else padicShortcut ((3 : PadicInt 2)^p.level * x + p.offset)

@[simp] lemma nextBaseP_intCast (p : State) (x : ℤ) :
    nextBaseP p (x : PadicInt 2) = (nextBaseZ p x : PadicInt 2) := by
  have hc : (3 : PadicInt 2)^p.level * (x : PadicInt 2) + p.offset =
      (((3 : ℤ)^p.level * x + p.offset : ℤ) : PadicInt 2) := by push_cast; rfl
  by_cases h : swaps p (parityZ x) = true
  · simp only [nextBaseP, nextBaseZ, parityP_intCast, h, ite_true]
    rw [hc, padicShortcut_intCast]
  · simp only [nextBaseP, nextBaseZ, parityP_intCast, h, Bool.false_eq_true, ite_false,
      padicShortcut_intCast]

@[simp] lemma nextOtherP_intCast (p : State) (x : ℤ) :
    nextOtherP p (x : PadicInt 2) = (nextOtherZ p x : PadicInt 2) := by
  have hc : (3 : PadicInt 2)^p.level * (x : PadicInt 2) + p.offset =
      (((3 : ℤ)^p.level * x + p.offset : ℤ) : PadicInt 2) := by push_cast; rfl
  by_cases h : swaps p (parityZ x) = true
  · simp only [nextOtherP, nextOtherZ, parityP_intCast, h, ite_true, padicShortcut_intCast]
  · simp only [nextOtherP, nextOtherZ, parityP_intCast, h, Bool.false_eq_true, ite_false]
    rw [hc, padicShortcut_intCast]

theorem continuous_parityHom : Continuous parityHom := by
  have heq : PadicInt.toZModPow (p := 2) 1 = parityHom := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [PadicInt.ker_toZModPow, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    simp
  rw [← heq]
  exact continuous_toZModPow 1

theorem continuous_parityP : Continuous parityP :=
  (continuous_of_discreteTopology : Continuous (fun a : ZMod 2 => decide (a = 1))).comp
    continuous_parityHom

theorem clopen_parityP (b : Bool) : IsClopen {x : PadicInt 2 | parityP x = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage continuous_parityP

/-- Any two continuous branches can be selected by actual 2-adic parity. -/
theorem continuous_parity_if {Y : Type*} [TopologicalSpace Y]
    {f g : PadicInt 2 → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => if parityP x then f x else g x) := by
  apply Continuous.if _ hf hg
  intro x hx
  rw [(clopen_parityP true).frontier_eq] at hx
  exact False.elim hx

theorem coe_padicShortcut (x : PadicInt 2) :
    ((padicShortcut x : PadicInt 2) : Padic 2) =
      if parityP x then (3 * (x : Padic 2) + 1) / 2 else (x : Padic 2) / 2 := by
  have h2 : ((2 : PadicInt 2) : Padic 2) = 2 := map_ofNat PadicInt.Coe.ringHom 2
  have h3 : ((3 : PadicInt 2) : Padic 2) = 3 := map_ofNat PadicInt.Coe.ringHom 3
  cases hx : parityP x
  · simp only [Bool.false_eq_true, ite_false]
    have h := congrArg (fun z : PadicInt 2 => (z : Padic 2))
      (two_mul_padicShortcut_even hx)
    push_cast at h
    apply (eq_div_iff (by norm_num : (2 : Padic 2) ≠ 0)).mpr
    simpa only [h2, mul_comm] using h
  · simp only [ite_true]
    have h := congrArg (fun z : PadicInt 2 => (z : Padic 2))
      (two_mul_padicShortcut_odd hx)
    push_cast at h
    apply (eq_div_iff (by norm_num : (2 : Padic 2) ≠ 0)).mpr
    simpa only [h2, h3, mul_comm] using h

theorem continuous_padicShortcut : Continuous padicShortcut := by
  apply PadicInt.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
  change Continuous (fun x : PadicInt 2 => (padicShortcut x : Padic 2))
  simp_rw [coe_padicShortcut]
  apply continuous_parity_if
  · exact ((continuous_const.mul PadicInt.isOpenEmbedding_coe.continuous).add
      continuous_const).div_const 2
  · exact PadicInt.isOpenEmbedding_coe.continuous.div_const 2

theorem continuous_nextBaseP (p : State) : Continuous (nextBaseP p) := by
  have hbase : Continuous (fun x : PadicInt 2 => padicShortcut x) := continuous_padicShortcut
  have hother : Continuous (fun x : PadicInt 2 =>
      padicShortcut ((3 : PadicInt 2)^p.level * x + p.offset)) :=
    continuous_padicShortcut.comp ((continuous_const.mul continuous_id).add continuous_const)
  have heq : nextBaseP p = fun x : PadicInt 2 =>
      if parityP x then
        (if swaps p true then padicShortcut ((3 : PadicInt 2)^p.level*x+p.offset)
          else padicShortcut x)
      else padicShortcut x := by
    funext x
    cases hx : parityP x <;> simp [nextBaseP, hx, swaps]
  rw [heq]
  exact continuous_parity_if (hother.if_const _ hbase) hbase

theorem continuous_nextOtherP (p : State) : Continuous (nextOtherP p) := by
  have hbase : Continuous (fun x : PadicInt 2 => padicShortcut x) := continuous_padicShortcut
  have hother : Continuous (fun x : PadicInt 2 =>
      padicShortcut ((3 : PadicInt 2)^p.level * x + p.offset)) :=
    continuous_padicShortcut.comp ((continuous_const.mul continuous_id).add continuous_const)
  have heq : nextOtherP p = fun x : PadicInt 2 =>
      if parityP x then
        (if swaps p true then padicShortcut x
          else padicShortcut ((3 : PadicInt 2)^p.level*x+p.offset))
      else padicShortcut ((3 : PadicInt 2)^p.level*x+p.offset) := by
    funext x
    cases hx : parityP x <;> simp [nextOtherP, hx, swaps]
  rw [heq]
  exact continuous_parity_if (hbase.if_const _ hother) hother

/-- All six rows also realize the actual continuous 2-adic map. -/
theorem advance_realizesP (p : State) (x : PadicInt 2) :
    nextOtherP p x = (3 : PadicInt 2)^(advance p (parityP x)).level * nextBaseP p x +
      (advance p (parityP x)).offset := by
  have hr : Continuous (fun x : PadicInt 2 =>
      (3 : PadicInt 2)^(advance p (parityP x)).level * nextBaseP p x +
        (advance p (parityP x)).offset) := by
    have heq : (fun x : PadicInt 2 =>
        (3 : PadicInt 2)^(advance p (parityP x)).level * nextBaseP p x +
          (advance p (parityP x)).offset) =
        (fun x => if parityP x then
          (3 : PadicInt 2)^(advance p true).level * nextBaseP p x + (advance p true).offset
        else (3 : PadicInt 2)^(advance p false).level * nextBaseP p x +
          (advance p false).offset) := by
      funext x
      cases parityP x <;> rfl
    rw [heq]
    apply continuous_parity_if <;>
      exact (continuous_const.mul (continuous_nextBaseP p)).add continuous_const
  have heq := Continuous.ext_on PadicInt.denseRange_intCast
    (continuous_nextOtherP p) hr (by
      rintro y ⟨z, rfl⟩
      simpa only [nextOtherP_intCast, nextBaseP_intCast, parityP_intCast,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
        congrArg (fun k : ℤ => (k : PadicInt 2)) (advance_realizes p z))
  exact congrFun heq x

end
end Collatz.ShortcutPair
