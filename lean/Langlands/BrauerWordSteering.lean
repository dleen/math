import Collatz.FirstReturn
import Collatz.BRForward
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Ring

/-!
# Prescribing residues at marked times of a single parity word

The two words 10 and 01 have the same linear part and their endpoints
differ by 1/4. All steps are invertible modulo a modulus prime to 6.
On the finite residue set a positive power replaces the inverse word.
Four repetitions give translation by one. This lets us specify any finite
list of residues at actual 110 marks before choosing an integer realizing
the parity word. The final theorem checks the word evaluator against the
actual ordinary shortcut itinerary; choosing its terminating lift is separate.
-/

namespace Langlands.BrauerWordSteering

variable {m : ℕ}

/-- The half used by both parity branches. -/
def half (m : ℕ) : ZMod m := (2 : ZMod m)⁻¹

def branch (m : ℕ) (bit : Bool) (x : ZMod m) : ZMod m :=
  if bit then half m * (3*x+1) else half m * x

def run (m : ℕ) : List Bool → ZMod m → ZMod m
  | [], x => x
  | b :: w, x => run m w (branch m b x)

theorem run_append (u v : List Bool) (x : ZMod m) :
    run m (u ++ v) x = run m v (run m u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem double_half (h : Nat.Coprime 2 m) : (2 : ZMod m) * half m = 1 := by
  simpa [half] using ZMod.coe_mul_inv_eq_one 2 h

theorem branch_injective (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m) (b : Bool) :
    Function.Injective (branch m b) := by
  intro x y hxy
  have h' := congrArg ((2 : ZMod m) * ·) hxy
  cases b
  · simpa only [branch, Bool.false_eq_true, ↓reduceIte, ← mul_assoc, double_half h₂,
      one_mul] using h'
  · have e : 3*x = 3*y := add_right_cancel (b := (1 : ZMod m))
          (by simpa only [branch, ↓reduceIte, ← mul_assoc, double_half h₂, one_mul] using h')
    have hi := ZMod.coe_mul_inv_eq_one 3 h₃
    norm_num only [Nat.cast_ofNat] at hi
    simpa only [mul_assoc, mul_left_comm (3 : ZMod m)⁻¹, ← mul_assoc,
      mul_comm ((3 : ZMod m)⁻¹) 3, hi, one_mul] using
      congrArg ((3 : ZMod m)⁻¹ * ·) e

private theorem run_injective (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m) (w : List Bool) :
    Function.Injective (run m w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons b _ ih => exact ih.comp (branch_injective h₂ h₃ b)

/-- A finite orbit under a permutation can run its inverse with forward steps. -/
private theorem undo_word [NeZero m] (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m)
    (w : List Bool) (x : ZMod m) : ∃ v, run m w (run m v x) = x := by
  obtain ⟨k, hk, h⟩ := (run_injective h₂ h₃ w).mem_periodicPts x
  have iterate_word (n : ℕ) : ∃ v, ∀ z : ZMod m, run m v z = (run m w)^[n] z := by
    induction n with
    | zero => exact ⟨[], fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨w ++ v, fun z => by rw [run_append, hv, Function.iterate_succ_apply]⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨v, hv⟩ := iterate_word k
    exact ⟨v, by rw [hv, ← Function.iterate_succ_apply' (run m w) k x]; exact h⟩

/-- The endpoint difference of the exchanged pair is independent of the starting state. -/
theorem swap_endpoint (h₂ : Nat.Coprime 2 m) (x : ZMod m) :
    run m [false,true] x = run m [true,false] x + half m^2 := by
  have z : 2 * half m^2 = half m := by
    rw [pow_two, ← mul_assoc, double_half h₂, one_mul]
  simp only [run, branch, ↓reduceIte, Bool.false_eq_true]
  linear_combination (norm := ring) -(z)

theorem exists_word_to [NeZero m] (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m)
    (x y : ZMod m) : ∃ w : List Bool, run m w x = y := by
  have step (z : ZMod m) : ∃ w, run m w z = z + half m^2 := by
    obtain ⟨v, hv⟩ := undo_word h₂ h₃ [true,false] z
    exact ⟨v ++ [false,true], by rw [run_append, swap_endpoint h₂, hv]⟩
  have many (k : ℕ) : ∃ w, run m w x = x + (k : ZMod m) * half m^2 := by
    induction k with
    | zero => exact ⟨[], by simp [run]⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := step (run m u x)
      exact ⟨u++v, by rw [run_append, hv, hu, Nat.cast_succ]; ring⟩
  obtain ⟨w, hw⟩ := many ((4 : ZMod m) * (y-x)).val
  have hi : (4 : ZMod m) * half m^2 = 1 := by
    calc _ = (2 * half m)^2 := by ring
         _ = 1 := by rw [double_half h₂]; simp
  refine ⟨w, ?_⟩
  rw [hw, ZMod.natCast_zmod_val]
  calc _ = x + (y-x) * (4 * half m^2) := by ring
       _ = y := by rw [hi]; ring

/-- A list of gaps; each is followed by the genuine three-letter marker. -/
def markedWord : List (List Bool) → List Bool
  | [] => []
  | w::ws => w ++ [true,true,false] ++ markedWord ws

def markedMiddles (m : ℕ) : List (List Bool) → ZMod m → List (ZMod m)
  | [], _ => []
  | w::ws, z =>
    let u := run m w z
    branch m true u :: markedMiddles m ws (run m [true,true,false] u)

/-- Any prescribed list of residues at the middle of successive selected 110 blocks.
The deterministic gap words can contain additional, unselected seams. -/
theorem prescribe_marked_middles [NeZero m] (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m)
    (targets : List (ZMod m)) (z : ZMod m) :
    ∃ gaps, markedMiddles m gaps z = targets := by
  induction targets generalizing z with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp (branch_injective h₂ h₃ true)) x
    obtain ⟨w, hw⟩ := exists_word_to h₂ h₃ z u
    obtain ⟨ws, hws⟩ := ih (run m [true,true,false] u)
    exact ⟨w::ws, by simp only [markedMiddles, hw, hu, hws]⟩


/-- The offset is the middle, one departure after the beginning of its marker. -/
def markOffsets : List (List Bool) → List ℕ
  | [] => []
  | w::ws => (w.length+1) :: (markOffsets ws).map (fun j => w.length+3+j)

theorem branch_actual (h₂ : Nat.Coprime 2 m) (n : ℕ) :
    branch m (decide (Odd n)) (n : ZMod m) = (Collatz.shortcutStep n : ZMod m) := by
  have d := double_half h₂
  by_cases h : Odd n
  · have hn : 2 * Collatz.shortcutStep n = 3*n+1 := by
      rw [Collatz.shortcutStep_of_odd h]; obtain ⟨k,hk⟩ := h; omega
    have hn' : 2*(Collatz.shortcutStep n : ZMod m) = 3*(n : ZMod m)+1 := by simpa using congrArg (Nat.cast : ℕ → ZMod m) hn
    simp only [decide_eq_true h, branch, ↓reduceIte, ← hn']
    rw [←mul_assoc, mul_comm (half m) 2, d, one_mul]
  · have he := Nat.not_odd_iff_even.mp h
    have hn : 2 * Collatz.shortcutStep n = n := by
      rw [Collatz.shortcutStep_of_even he]; obtain ⟨k,hk⟩ := he; omega
    have hn' : 2*(Collatz.shortcutStep n : ZMod m) = (n : ZMod m) := by simpa using congrArg (Nat.cast : ℕ → ZMod m) hn
    simp only [decide_eq_false h, branch, Bool.false_eq_true, ↓reduceIte, ← hn']
    rw [←mul_assoc, mul_comm (half m) 2, d, one_mul]

theorem run_actual (h₂ : Nat.Coprime 2 m) (n k : ℕ) :
    run m (Collatz.FirstReturn.parityWord n k) (n : ZMod m) =
        ((Collatz.shortcutStep^[k] n : ℕ) : ZMod m) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Collatz.FirstReturn.parityWord_succ, run, branch_actual h₂, ih,
      Function.iterate_succ_apply]

/-- Reading marked residues consists exactly of evaluating the corresponding prefixes. -/
theorem markedMiddles_take (gaps : List (List Bool)) (z : ZMod m) :
    markedMiddles m gaps z =
      (markOffsets gaps).map (fun j => run m ((markedWord gaps).take j) z) := by
  induction gaps generalizing z with
  | nil => rfl
  | cons w ws ih =>
    simp only [markedMiddles, markOffsets, markedWord, List.map_cons, List.map_map]
    congr 1
    · rw [List.append_assoc, List.take_length_add_append, run_append]
      rfl
    · rw [ih]
      apply List.map_congr_left
      intro j _
      change _ = run m (((w ++ [true,true,false]) ++ markedWord ws).take (w.length+3+j)) z
      have hw : w.length+3+j = (w ++ [true,true,false]).length+j := by simp
      rw [hw, List.take_length_add_append, run_append, run_append]

theorem offset_le (gaps : List (List Bool)) {j : ℕ} (hj : j ∈ markOffsets gaps) :
    j ≤ (markedWord gaps).length := by
  induction gaps generalizing j with
  | nil => cases hj
  | cons w ws ih =>
    simp only [markOffsets, List.mem_cons, List.mem_map] at hj
    simp only [markedWord, List.length_append, List.length_cons, List.length_nil]
    rcases hj with rfl | ⟨k,hk,rfl⟩
    · omega
    · have := ih hk; omega

theorem markedMiddles_eq_actual (h₂ : Nat.Coprime 2 m) (gaps : List (List Bool)) (n : ℕ)
    (hw : Collatz.FirstReturn.parityWord n (markedWord gaps).length = markedWord gaps) :
    markedMiddles m gaps (n : ZMod m) = (markOffsets gaps).map
        (fun j => ((Collatz.shortcutStep^[j] n : ℕ) : ZMod m)) := by
  rw [markedMiddles_take]
  apply List.map_congr_left
  intro j hj
  have hle := offset_le gaps hj
  rw [← hw, Collatz.FirstReturn.parityWord_take, Nat.min_eq_left hle, run_actual h₂]

end Langlands.BrauerWordSteering
