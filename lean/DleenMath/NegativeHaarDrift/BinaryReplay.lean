import DleenMath.NegativeHaarDrift.Binary
import DleenMath.NegativeHaarDrift.Dynamics

/-! # A kernel-checked replay of the cubic ladder's initial return

The list map is proved to be the actual polynomial map `V`. The closed
224-step replay is evaluated by the Lean kernel, including every degree floor.
-/
namespace DleenMath.NegativeHaarDrift.BinaryReplay
open Polynomial

noncomputable def ofList : List (ZMod 2) → (ZMod 2)[X]
  | [] => 0
  | c :: l => C c + X * ofList l

def addL : List (ZMod 2) → List (ZMod 2) → List (ZMod 2)
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

def cubicL (l : List (ZMod 2)) : List (ZMod 2) :=
  addL (addL l (0 :: l)) (addL (0 :: 0 :: l) (0 :: 0 :: 0 :: l))

def stepL (l : List (ZMod 2)) : List (ZMod 2) :=
  if l.headD 0 = 1 then (cubicL l).drop 2 else l.drop 2

def oddCountL : ℕ → List (ZMod 2) → ℕ
  | 0, _ => 0
  | n + 1, l => (if l.headD 0 = 1 then 1 else 0) + oddCountL n (stepL l)

def validTrace : ℕ → List (ZMod 2) → Bool
  | 0, l => decide (78 ≤ l.length) && decide (l.getLast? = some 1)
  | n + 1, l => (decide (78 ≤ l.length) && decide (l.getLast? = some 1)) && validTrace n (stepL l)

theorem ofList_addL : ∀ l m : List (ZMod 2), ofList (addL l m) = ofList l + ofList m
  | [], _ => by simp [addL, ofList]
  | _ :: _, [] => by simp [addL, ofList]
  | a :: l, b :: m => by simp only [addL, ofList, ofList_addL l m, C_add]; ring

@[simp] theorem coeff_zero_ofList : ∀ l : List (ZMod 2), (ofList l).coeff 0 = l.headD 0
  | [] => by simp [ofList]
  | _ :: _ => by simp [ofList, mul_coeff_zero]

@[simp] theorem divX_ofList : ∀ l : List (ZMod 2), divX (ofList l) = ofList l.tail
  | [] => by simp [ofList]
  | c :: l => by simp [ofList, divX_add]

theorem ofList_cubicL (l : List (ZMod 2)) : ofList (cubicL l) = Binary.cubic * ofList l := by
  simp only [cubicL, ofList_addL, ofList, C_0, zero_add]
  unfold Binary.cubic
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (-(X + X ^ 2) * ofList l) * h2

theorem ofList_drop_two (l : List (ZMod 2)) : ofList (l.drop 2) = divX (divX (ofList l)) := by
  cases l with
  | nil => simp [ofList]
  | cons c l => cases l <;> simp [ofList, divX_add]

/-- The executable list map is the actual cubic polynomial map. -/
theorem V_ofList (l : List (ZMod 2)) : Binary.V (ofList l) = ofList (stepL l) := by
  simp only [Binary.V, coeff_zero_ofList, stepL]
  split_ifs
  · rw [← ofList_cubicL, ofList_drop_two]
  · rw [one_mul, ofList_drop_two]

theorem V_iterate_ofList (n : ℕ) (l : List (ZMod 2)) :
    Binary.V^[n] (ofList l) = ofList (stepL^[n] l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, V_ofList, ih, Function.iterate_succ_apply]

theorem coeff_ofList_last (l : List (ZMod 2)) :
    (ofList l).coeff (l.length - 1) = l.getLast?.getD 0 := by
  induction l with
  | nil => simp [ofList]
  | cons a l ih =>
    cases l with
    | nil => simp [ofList]
    | cons b l => simpa [ofList, coeff_add, coeff_C, coeff_X_mul] using ih

theorem degree_floor_of_trace (n : ℕ) (l : List (ZMod 2)) (h : validTrace n l = true) :
    ∀ i ≤ n, 77 ≤ (Binary.V^[i] (ofList l)).natDegree := by
  have hs : ∀ i ≤ n, 78 ≤ (stepL^[i] l).length ∧ (stepL^[i] l).getLast? = some 1 := by
    induction n generalizing l with
    | zero =>
      intro i hi
      have he : i = 0 := by omega
      subst i
      simpa [validTrace] using h
    | succ n ih =>
      simp only [validTrace, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih (stepL l) h.2 i (by omega)
  intro i hi
  rw [V_iterate_ofList]
  obtain ⟨hlen, hlast⟩ := hs i hi
  have hc := coeff_ofList_last (stepL^[i] l)
  rw [hlast, Option.getD_some] at hc
  have hh := le_natDegree_of_ne_zero (show (ofList (stepL^[i] l)).coeff _ ≠ 0 by rw [hc]; decide)
  omega

def seed16 : List (ZMod 2) := [1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1]

def seed32 : List (ZMod 2) := [1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay_return : stepL^[224] seed16 = seed32 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay_odd_count : oddCountL 224 seed16 = 176 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem replay_degree_floor : validTrace 224 seed16 = true := by decide

/-- The actual 224-step polynomial return, in its coefficient-list realization. -/
theorem V_initial_return : Binary.V^[224] (ofList seed16) = ofList seed32 := by
  rw [V_iterate_ofList, replay_return]

theorem V_initial_degree_floor : ∀ i ≤ 224, 77 ≤ (Binary.V^[i] (ofList seed16)).natDegree :=
  degree_floor_of_trace 224 seed16 replay_degree_floor


def QmulL (l : List (ZMod 2)) : List (ZMod 2) := addL l (addL (0 :: l) (0 :: 0 :: 0 :: l))

theorem ofList_QmulL (l : List (ZMod 2)) : ofList (QmulL l) = Binary.Q * ofList l := by
  simp only [QmulL, ofList_addL, ofList, C_0, zero_add, Binary.Q]
  ring

theorem ofList_zeros_append (n : ℕ) (l : List (ZMod 2)) :
    ofList (List.replicate n 0 ++ l) = X ^ n * ofList l := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ofList, C_0, zero_add, ih]; ring

theorem ofList_sparse (M : ℕ) (hM : 0 < M) :
    ofList (List.replicate (4 * M) 0 ++ (1 :: List.replicate (M - 1) 0 ++ [1])) =
      X ^ (4 * M) * (1 + X ^ M) := by
  rw [ofList_zeros_append]
  simp only [List.cons_append, ofList, C_1, mul_zero, add_zero]
  rw [ofList_zeros_append]
  simp only [ofList, C_1, mul_zero, add_zero, mul_one]
  rw [← pow_succ', Nat.sub_add_cancel hM]

theorem seed_Q_identity (M : ℕ) (hM : 0 < M) (l : List (ZMod 2))
    (hpow : (1 + X : (ZMod 2)[X]) ^ M = 1 + X ^ M)
    (hcheck : addL [1] (QmulL l) = List.replicate (4 * M) 0 ++ (1 :: List.replicate (M - 1) 0 ++ [1])) :
    ofList l = Binary.start M := by
  have he := ofList_addL [1] (QmulL l)
  rw [hcheck, ofList_QmulL, ofList_sparse M hM] at he
  simp only [ofList, C_1, mul_zero, add_zero] at he
  apply mul_left_cancel₀ Binary.Q_monic.ne_zero
  rw [Binary.Q_mul_start, Binary.returnState, hpow]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination -he - h2

set_option maxRecDepth 100000 in
theorem seed16_is_start : ofList seed16 = Binary.start 16 := by
  apply seed_Q_identity 16 (by decide) seed16
  · have hh := add_pow_char_pow (1 : (ZMod 2)[X]) X 2 4
    simpa using hh
  · decide

set_option maxRecDepth 100000 in
theorem seed32_is_start : ofList seed32 = Binary.start 32 := by
  apply seed_Q_identity 32 (by decide) seed32
  · have hh := add_pow_char_pow (1 : (ZMod 2)[X]) X 2 5
    simpa using hh
  · decide

/-- The manuscript's initial return, for the actual quotient polynomials. -/
theorem V_start_sixteen_return : Binary.V^[224] (Binary.start 16) = Binary.start 32 := by
  rw [← seed16_is_start, V_initial_return, seed32_is_start]

theorem V_start_sixteen_floor : ∀ i ≤ 224, 77 ≤ (Binary.V^[i] (Binary.start 16)).natDegree := by
  rw [← seed16_is_start]
  exact V_initial_degree_floor


noncomputable def oddCount : ℕ → (ZMod 2)[X] → ℕ
  | 0, _ => 0
  | n + 1, f => (if f.coeff 0 = 1 then 1 else 0) + oddCount n (Binary.V f)

theorem oddCount_ofList (n : ℕ) (l : List (ZMod 2)) : oddCount n (ofList l) = oddCountL n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [oddCount, coeff_zero_ofList, V_ofList, oddCountL, ih]

/-- The actual orbit, rather than only its list encoding, has 176 odd steps. -/
theorem V_start_sixteen_odd_count : oddCount 224 (Binary.start 16) = 176 := by
  rw [← seed16_is_start, oddCount_ofList, replay_odd_count]

end DleenMath.NegativeHaarDrift.BinaryReplay
