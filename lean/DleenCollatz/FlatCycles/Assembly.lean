import DleenCollatz.FlatCycles.Descent
import DleenCollatz.FlatCycles.Size
import DleenCollatz.FlatCycles.SmallStateBound

/-! # Paper 20: actual-cycle assembly of the finite descent certificates -/

namespace Collatz.FlatCycles

namespace Descent

/-- Induction on the initial state assembles the first-descent certificates. -/
theorem reaches_one : ∀ n : ℕ, 0 < n → n ≤ 399327 → ∃ k, fastStep^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hnmax
    by_cases hone : n = 1
    · exact ⟨0, hone⟩
    obtain ⟨k, _, hp, hs⟩ := first_descent (by omega) hnmax
    obtain ⟨l, hl⟩ := ih _ hs hp (by omega)
    exact ⟨l+k, by rw [Function.iterate_add_apply]; exact hl⟩

/-- The finite certificate applies to the repository's actual shortcut map. -/
theorem shortcut_reaches_one {n : ℕ} (hn : 0 < n) (hnmax : n ≤ 399327) :
    ∃ k, Collatz.shortcutStep^[k] n = 1 := by
  obtain ⟨k, hk⟩ := reaches_one n hn hnmax
  have hfun : fastStep = Collatz.shortcutStep := funext fastStep_eq
  rw [hfun] at hk
  exact ⟨k, hk⟩

/-- Every positive shortcut periodic point through the checked range is trivial. -/
theorem periodic_small_trivial {n K : ℕ} (hn : 0 < n) (hnmax : n ≤ 399327)
    (hK : 0 < K) (hperiod : Collatz.shortcutStep^[K] n = n) : n ≤ 2 :=
  periodic_of_reaches_one hK hperiod (shortcut_reaches_one hn hnmax)

end Descent

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- Every origin reaches every other origin along the actual shortcut orbit. -/
theorem reaches_state (C : OddCycle R) (i j : ZMod R) :
    ∃ t, Collatz.shortcutStep^[t] (C.state i) = C.state j := by
  refine ⟨C.clock i (j-i).val, ?_⟩
  have hh := C.clock_iterate i (j-i).val
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using hh

/-- A checked small state excludes the entire primitive odd cycle. -/
theorem small_state_trivial (C : OddCycle R) (i : ZMod R) (hi : C.state i ≤ 399327) : R = 1 := by
  have hr := Descent.shortcut_reaches_one (C.positive i) hi
  have hall (j : ZMod R) : C.state j = 1 := by
    obtain ⟨t, ht⟩ := C.reaches_state j i
    obtain ⟨l, hl⟩ := hr
    have hreach : ∃ k, Collatz.shortcutStep^[k] (C.state j) = 1 :=
      ⟨l+t, by rw [Function.iterate_add_apply, ht]; exact hl⟩
    obtain ⟨K, hK, hper⟩ := C.periodic_state j
    have hb := periodic_of_reaches_one hK hper hreach
    have hp := C.positive j
    obtain ⟨a, ha⟩ := C.odd j
    omega
  have hsub : Subsingleton (ZMod R) := ⟨fun a b => C.distinct ((hall a).trans (hall b).symm)⟩
  have hc : Fintype.card (ZMod R) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  rw [ZMod.card] at hc
  have hp := NeZero.pos R
  omega

/-- The finite table closes any small odd cycle satisfying the height-one size estimate. -/
theorem small_period_of_size (C : OddCycle R) (hRmax : R ≤ 306) (i : ZMod R)
    (hsize : 3*(2^(C.clock i R)-3^R)*C.state i < 4*R*2^(C.clock i R)) : R = 1 := by
  apply C.small_state_trivial i
  exact SmallStateBound.state_le (NeZero.pos R) hRmax (C.clock_denominator_pos i) hsize

/-- The manuscript's normalized height-one clock, with periodic defect bits. -/
def HeightOneProfile (C : OddCycle R) (i : ZMod R) : Prop :=
  ∃ d : ZMod R → ℕ, d 0 = 0 ∧ (∀ j, d j ≤ 1) ∧
    ∀ j < R, C.clock i j+d j = j*C.clock i R/R

/-- The complete small-period height-one exclusion used by both global theorems. -/
theorem small_height_one_trivial (C : OddCycle R) (hRmax : R ≤ 306)
    (i : ZMod R) (hprofile : C.HeightOneProfile i) : R = 1 := by
  obtain ⟨d, hd0, hd, hform⟩ := hprofile
  apply C.small_period_of_size hRmax i
  apply C.floor_profile_size i 0 (fun j => d j) (by simpa using hd (0 : ZMod R))
  intro j hj
  simpa only [zero_mul, Nat.zero_div, Nat.add_zero, Nat.zero_add, Nat.cast_zero, hd0]
    using hform j hj

end OddCycle
end Collatz.FlatCycles
