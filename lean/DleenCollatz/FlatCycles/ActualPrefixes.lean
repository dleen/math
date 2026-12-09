import DleenCollatz.FlatCycles.Clocks
import DleenCollatz.FlatCycles.PhaseBreaks
import DleenCollatz.FlatCycles.Spacing

/-! # Paper 20: parity factors of actual cycles and the counting contradiction -/

namespace Collatz.FlatCycles

open Function
open scoped BigOperators

/-- A partial run of exact halvings. -/
theorem shortcut_partial_halving {g k : ℕ} (hkg : k ≤ g) (y : ℕ) :
    Collatz.shortcutStep^[k] (2^g*y) = 2^(g-k)*y := by
  have he : 2^g*y = 2^k*(2^(g-k)*y) := by
    calc
      2^g*y = 2^(k+(g-k))*y := by congr 2; omega
      _ = _ := by rw [pow_add]; ring
  rw [he, shortcut_halve_pow]

/-- Before its next odd endpoint, an odd gap has exactly the prescribed even states. -/
theorem gap_intermediate {x y g k : ℕ} (hx : Odd x) (hg : 0 < g)
    (he : 2^g*y = 3*x+1) (hk0 : 0 < k) (hkg : k < g) :
    Even (Collatz.shortcutStep^[k] x) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have hstep : Collatz.shortcutStep x = 2^(g-1)*y := by
    rw [Collatz.shortcutStep_of_odd hx, ← he]
    have hh : 2^g*y = 2*(2^(g-1)*y) := by
      calc
        2^g*y = 2^((g-1)+1)*y := by congr 2; omega
        _ = _ := by rw [pow_succ]; ring
    rw [hh, Nat.mul_div_cancel_left _ (by decide)]
  rw [iterate_succ_apply, hstep, shortcut_partial_halving (show l ≤ g-1 by omega)]
  have hp : 0 < g-1-l := by omega
  obtain ⟨q, hq⟩ : ∃ q, g-1-l = q+1 := ⟨g-1-l-1, by omega⟩
  refine ⟨2^q*y, ?_⟩
  rw [hq, pow_succ]
  ring

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- The chronological shortcut parity word of an actual odd origin. -/
def parityWord (C : OddCycle R) (i : ZMod R) (t : ℕ) : Bool :=
  Collatz.Terras.parityBit (Collatz.shortcutStep^[t] (C.state i))

/-- Every shortcut time lies in one of the odd-gap intervals. -/
theorem clock_interval (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    ∃ s, C.clock i s ≤ t ∧ t < C.clock i (s+1) := by
  let s := Nat.findGreatest (fun s => C.clock i s ≤ t) t
  have hs : C.clock i s ≤ t := Nat.findGreatest_spec (P := fun s => C.clock i s ≤ t) (Nat.zero_le t) (by change 0 ≤ t; omega)
  refine ⟨s, hs, ?_⟩
  by_contra h
  have hnext : C.clock i (s+1) ≤ t := by omega
  have hle : s+1 ≤ t := by
    have hh := (C.clock_strictMono i).id_le (s+1)
    exact hh.trans hnext
  have hmax := Nat.findGreatest_is_greatest (P := fun s => C.clock i s ≤ t)
    (show s < s+1 by omega) hle
  exact hmax hnext

/-- The ones of the actual parity word are exactly the cumulative odd clocks. -/
theorem parityWord_ones (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    C.parityWord i t = true ↔ ∃ s, C.clock i s = t := by
  constructor
  · intro ht
    obtain ⟨s, hs, hnext⟩ := C.clock_interval i t
    by_cases he : C.clock i s = t
    · exact ⟨s, he⟩
    · have hk : 0 < t-C.clock i s := by omega
      have hkg : t-C.clock i s < C.gap (i+s) := by rw [clock] at hnext; omega
      have heven := gap_intermediate (C.odd (i+s)) (C.gap_pos (i+s)) (C.equation (i+s)) hk hkg
      have horbit : Collatz.shortcutStep^[t-C.clock i s] (C.state (i+s)) =
          Collatz.shortcutStep^[t] (C.state i) := by
        rw [← C.clock_iterate i s, ← iterate_add_apply, Nat.sub_add_cancel hs]
      rw [horbit] at heven
      have hn : ¬ Even (Collatz.shortcutStep^[t] (C.state i)) :=
        (Collatz.Terras.parityBit_eq_true_iff_not_even _).mp ht
      exact False.elim (hn heven)
  · rintro ⟨s, rfl⟩
    unfold parityWord
    rw [C.clock_iterate]
    exact (Collatz.Terras.parityBit_eq_true_iff_not_even _).mpr
      (Nat.not_even_iff_odd.mpr (C.odd _))

/-- A parity factor read at an odd clock is the actual forward prefix at that state. -/
theorem equal_prefix_of_factor_eq (C : OddCycle R) (i : ZMod R) {a b n : ℕ}
    (hf : PrefixCount.fac (C.parityWord i) (C.clock i a) n =
      PrefixCount.fac (C.parityWord i) (C.clock i b) n) :
    Collatz.Terras.parityPrefix n (C.state (i+a)) =
      Collatz.Terras.parityPrefix n (C.state (i+b)) := by
  have hfun : Collatz.Terras.accelerated = Collatz.shortcutStep := rfl
  funext j
  have hh := PrefixCount.fac_eq_iff.mp hf j.val j.isLt
  unfold parityWord at hh
  rw [Nat.add_comm (C.clock i a) j.val, Nat.add_comm (C.clock i b) j.val,
    iterate_add_apply, iterate_add_apply, C.clock_iterate, C.clock_iterate] at hh
  simpa only [Collatz.Terras.parityPrefix, hfun, iterate_add_apply] using hh

/-- `R` distinct odd states need `R` distinct forward factors below the diameter threshold. -/
theorem actual_factor_card (C : OddCycle R) (i : ZMod R) {lo hi n : ℕ}
    (hmem : ∀ j, C.state j ∈ Set.Icc lo hi) (hspan : hi-lo < 2^n) :
    ((Finset.range R).image fun s => PrefixCount.fac (C.parityWord i) (C.clock i s) n).card = R := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hf
  have hp := C.equal_prefix_of_factor_eq i hf
  have hs := Prefix.injective_on_interval hspan (hmem (i+a)) (hmem (i+b)) hp
  have he : (a : ZMod R) = (b : ZMod R) := add_left_cancel (C.distinct hs)
  have hv := congrArg ZMod.val he
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
    Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using hv

/-- Actual-cycle assembly of the weighted phase-restricted prefix bound. -/
theorem phase_prefix_bound (C : OddCycle R) (i : ZMod R)
    {d : ℕ → ℕ} {n M S lo hi : ℕ}
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, C.clock i s+d s = s*C.period/R)
    (hphase : ∀ s, d s = 1 → s*C.period%R < S)
    (hM : (n+1)*R ≤ M*C.period)
    (hmem : ∀ j, C.state j ∈ Set.Icc lo hi) (hspan : hi-lo < 2^n) :
    R ≤ PhaseEncoding.budget C.period R M S := by
  have hh := PhaseEncoding.factor_count (c₀ := 0) (NeZero.pos R) hd
    (fun s => by simpa only [Nat.add_zero] using hp s) (C.clock_strictMono i)
    (C.parityWord_ones i) hM hphase (Finset.range R)
  rwa [C.actual_factor_card i hmem hspan] at hh

/-- Actual-cycle assembly of the uncompressed separated-support bound. -/
theorem separated_prefix_bound (C : OddCycle R) (i : ZMod R)
    {d : ℕ → ℕ} {n M G lo hi : ℕ}
    (hd : ∀ s, d s ≤ 1) (hp : ∀ s, C.clock i s+d s = s*C.period/R)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    (hM : (n+1)*R ≤ M*C.period)
    (hmem : ∀ j, C.state j ∈ Set.Icc lo hi) (hspan : hi-lo < 2^n) :
    R ≤ M*Spacing.fG G M := by
  have hh := Spacing.separated_prefix_count (c₀ := 0) (NeZero.pos R) hd hsep
    (fun s => by simpa only [Nat.add_zero] using hp s) (C.clock_strictMono i)
    (C.parityWord_ones i) hM (Finset.range R)
  rwa [C.actual_factor_card i hmem hspan] at hh

end OddCycle
end Collatz.FlatCycles
