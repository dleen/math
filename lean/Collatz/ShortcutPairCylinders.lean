import Collatz.ShortcutPairRealization
import Collatz.ShortcutPairBinary

/-!
# Exact finite integer cylinders for the canonical pair kernel

For every fixed initial state, chronological current-base labels are in
bijection with integer residues modulo `2^n`. The orientation swap is part of
the actual transition: on that branch the next base is `(x + D)/2`, whose
odd multiplier is one. These are deterministic finite residue statements.
No stochastic premise, recurrence assertion, or absorption theorem is used.
-/

namespace Collatz.ShortcutPair

/-- Linear numerator coefficient of the next oriented base on a fixed branch. -/
def baseMultiplier (p : State) (b : Bool) : ℤ :=
  if b then if swaps p b then 1 else 3 else 1

/-- Constant numerator coefficient of the next oriented base on a fixed branch. -/
def baseAddend (p : State) (b : Bool) : ℤ :=
  if b then if swaps p b then p.offset else 1 else 0

/-- Every next-base branch has odd multiplier, either one or three. -/
theorem baseMultiplier_eq_one_or_three (p : State) (b : Bool) :
    baseMultiplier p b = 1 ∨ baseMultiplier p b = 3 := by
  cases b <;> simp [baseMultiplier]

@[simp] theorem baseMultiplier_mod_two (p : State) (b : Bool) :
    baseMultiplier p b % 2 = 1 := by
  rcases baseMultiplier_eq_one_or_three p b with h | h <;> simp [h]

/-- The exact affine numerator of the actual next base, including the swap. -/
theorem two_mul_nextBaseZ (p : State) (x : ℤ) :
    2 * nextBaseZ p x = baseMultiplier p (parityZ x) * x + baseAddend p (parityZ x) := by
  by_cases hx : x % 2 = 0
  · simpa [nextBaseZ, baseMultiplier, baseAddend, parityZ_eq_false hx, swaps] using
      two_mul_shortcutZ_even hx
  · have hb : parityZ x = true := parityZ_eq_true hx
    cases hs : swaps p true with
    | false =>
      simpa [nextBaseZ, baseMultiplier, baseAddend, hb, hs] using
        two_mul_shortcutZ_odd hx
    | true =>
      have hswap : p.level = 0 ∧ p.offset % 2 ≠ 0 := by simpa [swaps] using hs
      have hy : ((3 : ℤ)^p.level*x+p.offset) % 2 = 0 := by
        rw [affine_parity, Int.add_emod]
        omega
      have he := two_mul_shortcutZ_even hy
      simpa [nextBaseZ, baseMultiplier, baseAddend, hb, hs, hswap.1] using he

/-- Label-explicit form of the next-base identity. -/
theorem two_mul_nextBaseZ_of_parity (p : State) (b : Bool) (x : ℤ)
    (hb : parityZ x = b) :
    2 * nextBaseZ p x = baseMultiplier p b * x + baseAddend p b := by
  simpa [hb] using two_mul_nextBaseZ p x

/-- All branch multipliers are coprime to every power-of-two modulus. -/
theorem baseMultiplier_coprime (n : ℕ) (p : State) (b : Bool) :
    Int.gcd ((2 : ℤ)^n) (baseMultiplier p b) = 1 := by
  rcases baseMultiplier_eq_one_or_three p b with h | h
  · simp [h]
  · rw [h]
    have hg : Int.gcd (((2 : ℕ)^n : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact Nat.Coprime.pow_left n (by decide)
    simpa using hg

/-- Equal actual parity is exactly congruence modulo two, also on negative inputs. -/
theorem parityZ_eq_iff_modEq (x y : ℤ) :
    parityZ x = parityZ y ↔ Int.ModEq 2 x y := by
  simp only [parityZ, decide_eq_decide, Int.ModEq]
  omega

/-- Equal branch labels give a common affine difference identity. -/
theorem two_mul_nextBaseZ_sub (p : State) (x y : ℤ) (h : parityZ x = parityZ y) :
    2 * (nextBaseZ p y - nextBaseZ p x) = baseMultiplier p (parityZ x) * (y-x) := by
  calc
    2 * (nextBaseZ p y - nextBaseZ p x) =
        2 * nextBaseZ p y - 2 * nextBaseZ p x := by ring
    _ = baseMultiplier p (parityZ x) * (y-x) := by
      rw [two_mul_nextBaseZ, two_mul_nextBaseZ, ← h]
      ring

/-- One equal-parity transition removes exactly one bit of residue precision. -/
theorem nextBaseZ_modEq_iff (n : ℕ) (p : State) (x y : ℤ)
    (h : parityZ x = parityZ y) :
    Int.ModEq ((2 : ℤ)^n) (nextBaseZ p x) (nextBaseZ p y) ↔
      Int.ModEq ((2 : ℤ)^(n+1)) x y := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hd := two_mul_nextBaseZ_sub p x y h
  constructor
  · intro hdiv
    have hh : (2 : ℤ)^(n+1) ∣ 2 * (nextBaseZ p y - nextBaseZ p x) := by
      simpa [pow_succ, mul_comm] using Int.mul_dvd_mul_left 2 hdiv
    rw [hd] at hh
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hh (baseMultiplier_coprime (n+1) p _)
  · intro hdiv
    have hh : (2 : ℤ)^(n+1) ∣ baseMultiplier p (parityZ x) * (y-x) :=
      dvd_mul_of_dvd_right hdiv _
    rw [← hd] at hh
    have hh' : 2 * (2 : ℤ)^n ∣ 2 * (nextBaseZ p y - nextBaseZ p x) := by
      simpa [pow_succ, mul_comm] using hh
    exact Int.dvd_of_mul_dvd_mul_left (by decide) hh'

/-- The reversible one-bit decomposition of an actual integer pair trajectory. -/
theorem modEq_succ_iff_parity_nextBaseZ (n : ℕ) (p : State) (x y : ℤ) :
    Int.ModEq ((2 : ℤ)^(n+1)) x y ↔ parityZ x = parityZ y ∧
      Int.ModEq ((2 : ℤ)^n) (nextBaseZ p x) (nextBaseZ p y) := by
  constructor
  · intro h
    have htwo : (2 : ℤ) ∣ (2 : ℤ)^(n+1) := by
      exact ⟨(2 : ℤ)^n, by rw [pow_succ]; ring⟩
    have hp : parityZ x = parityZ y := (parityZ_eq_iff_modEq x y).mpr (h.of_dvd htwo)
    exact ⟨hp, (nextBaseZ_modEq_iff n p x y hp).mpr h⟩
  · rintro ⟨hp, hn⟩
    exact (nextBaseZ_modEq_iff n p x y hp).mp hn

/-- Actual length-`n` pair labels agree exactly on one residue modulo `2^n`. -/
theorem actualLabels_eq_iff_modEq (n : ℕ) (p : State) (x y : ℤ) :
    actualLabels n p x = actualLabels n p y ↔ Int.ModEq ((2 : ℤ)^n) x y := by
  induction n generalizing p x y with
  | zero => simp [actualLabels, Int.ModEq]
  | succ n ih =>
    rw [modEq_succ_iff_parity_nextBaseZ]
    constructor
    · intro hw
      have hc := List.cons.inj hw
      refine ⟨hc.1, ?_⟩
      apply (ih (advance p (parityZ x)) (nextBaseZ p x) (nextBaseZ p y)).mp
      simpa only [← hc.1] using hc.2
    · rintro ⟨hp, hn⟩
      simp only [actualLabels, hp]
      congr 1
      exact (ih _ _ _).mpr hn

/-- Equivalent finite-ring rendering of the exact integer cylinder criterion. -/
theorem actualLabels_eq_iff_cast_eq (n : ℕ) (p : State) (x y : ℤ) :
    actualLabels n p x = actualLabels n p y ↔
      (x : ZMod (2^n)) = (y : ZMod (2^n)) := by
  rw [actualLabels_eq_iff_modEq, ZMod.intCast_eq_intCast_iff]
  simp

/-- The actual label word of the canonical representative of a residue. -/
def residueLabels (n : ℕ) (p : State) (a : ZMod (2^n)) : List.Vector Bool n :=
  ⟨actualLabels n p (a.val : ℤ), actualLabels_length n p (a.val : ℤ)⟩

/-- Distinct residues have distinct chronological pair-label words. -/
theorem residueLabels_injective (n : ℕ) (p : State) : Function.Injective (residueLabels n p) := by
  intro a b h
  have hw : actualLabels n p (a.val : ℤ) = actualLabels n p (b.val : ℤ) :=
    congrArg Subtype.val h
  have hc := (actualLabels_eq_iff_cast_eq n p _ _).mp hw
  simpa using hc

/-- Every Boolean word of the prescribed length is an actual pair-label word. -/
theorem residueLabels_surjective (n : ℕ) (p : State) : Function.Surjective (residueLabels n p) := by
  have hc : Fintype.card (ZMod (2^n)) = Fintype.card (List.Vector Bool n) := by simp
  exact ((Fintype.bijective_iff_injective_and_card (residueLabels n p)).mpr
    ⟨residueLabels_injective n p, hc⟩).2

theorem residueLabels_bijective (n : ℕ) (p : State) : Function.Bijective (residueLabels n p) :=
  ⟨residueLabels_injective n p, residueLabels_surjective n p⟩

/-- Exact finite correspondence between seed residues and chronological label words. -/
noncomputable def residueLabelsEquiv (n : ℕ) (p : State) :
    ZMod (2^n) ≃ List.Vector Bool n :=
  Equiv.ofBijective (residueLabels n p) (residueLabels_bijective n p)

/-- Reindex any finite word statistic by its unique seed residue. -/
theorem sum_residueLabels {R : Type*} [AddCommMonoid R] (n : ℕ) (p : State)
    (f : List.Vector Bool n → R) :
    (∑ a : ZMod (2^n), f (residueLabels n p a)) = ∑ w : List.Vector Bool n, f w :=
  (residueLabels_bijective n p).sum_comp f

/-- A collection of words has exactly as many seed residues as words. -/
theorem card_residueLabels_preimage (n : ℕ) (p : State) (W : Finset (List.Vector Bool n)) :
    ((Finset.univ : Finset (ZMod (2^n))).filter (fun a => residueLabels n p a ∈ W)).card = W.card := by
  apply Finset.card_bijective (residueLabels n p) (residueLabels_bijective n p)
  intro a
  simp

/-- The exact finite count of absorbing residues equals the count of absorbing words. -/
theorem card_absorbing_residues (n : ℕ) (p : State) :
    ((Finset.univ : Finset (ZMod (2^n))).filter
      (fun a => run p (actualLabels n p (a.val : ℤ)) = absorbed)).card =
    ((Finset.univ : Finset (List.Vector Bool n)).filter
      (fun w => run p w.val = absorbed)).card := by
  apply Finset.card_bijective (residueLabels n p) (residueLabels_bijective n p)
  intro a
  constructor
  · intro ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · intro ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩

/-- Each word occurs on exactly a single, nonempty signed-integer residue class. -/
theorem exists_residue_for_word (p : State) (w : List Bool) :
    ∃ a : ZMod (2^w.length), ∀ x : ℤ,
      actualLabels w.length p x = w ↔ (x : ZMod (2^w.length)) = a := by
  obtain ⟨a, ha⟩ := residueLabels_surjective w.length p (⟨w, rfl⟩ : List.Vector Bool w.length)
  have hw : actualLabels w.length p (a.val : ℤ) = w := congrArg Subtype.val ha
  refine ⟨a, ?_⟩
  intro x
  constructor
  · intro hx
    have hc := (actualLabels_eq_iff_cast_eq w.length p x (a.val : ℤ)).mp (hx.trans hw.symm)
    simpa using hc
  · intro hx
    have hc : (x : ZMod (2^w.length)) = ((a.val : ℤ) : ZMod (2^w.length)) := by
      simpa using hx
    exact ((actualLabels_eq_iff_cast_eq w.length p x (a.val : ℤ)).mpr hc).trans hw

/-- The residue associated to a word is unique, including the length-zero case. -/
theorem existsUnique_residue_for_word (p : State) (w : List Bool) :
    ∃! a : ZMod (2^w.length), ∀ x : ℤ,
      actualLabels w.length p x = w ↔ (x : ZMod (2^w.length)) = a := by
  obtain ⟨a, ha⟩ := exists_residue_for_word p w
  refine ⟨a, ha, ?_⟩
  intro b hb
  have hx : actualLabels w.length p (b.val : ℤ) = w := (hb _).mpr (by simp)
  simpa using (ha _).mp hx

/-- Splitting a chronological word into its first bit and remaining word. -/
def wordConsEquiv (n : ℕ) : Bool × List.Vector Bool n ≃ List.Vector Bool (n+1) where
  toFun bw := List.Vector.cons bw.1 bw.2
  invFun w := (w.head, w.tail)
  left_inv := by rintro ⟨b, w⟩; simp
  right_inv := List.Vector.cons_head_tail

@[simp] theorem wordConsEquiv_val (n : ℕ) (b : Bool) (w : List.Vector Bool n) :
    (wordConsEquiv n (b, w)).val = b :: w.val := by
  cases w
  rfl

/-- Finite word sums satisfy the same chronological binary recursion as the kernel. -/
theorem sum_run_words_succ {R : Type*} [AddCommMonoid R] (n : ℕ) (p : State) (f : State → R) :
    (∑ w : List.Vector Bool (n+1), f (run p w.val)) =
      (∑ w : List.Vector Bool n, f (run (advance p false) w.val)) +
      ∑ w : List.Vector Bool n, f (run (advance p true) w.val) := by
  rw [← (wordConsEquiv n).sum_comp (fun w => f (run p w.val)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [wordConsEquiv_val, run_cons]
  exact add_comm _ _

/-- The binary expectation is exactly the average over chronological words. -/
theorem expect_eq_word_average (n : ℕ) (f : State → ℝ) (p : State) :
    Binary.expect advance n f p =
      (∑ w : List.Vector Bool n, f (run p w.val)) / (2 : ℝ)^n := by
  induction n generalizing p with
  | zero =>
    have hz : ∀ w : List.Vector Bool 0, run p w.val = p := by
      intro w
      rw [List.eq_nil_of_length_eq_zero w.property]
      rfl
    simp [Binary.expect, hz]
  | succ n ih =>
    rw [Binary.expect_succ, Binary.avg, ih, ih, sum_run_words_succ, pow_succ]
    simp only [add_div, div_div]

/-- Exact finite-residue average of an arbitrary real statistic of the actual integer state. -/
theorem expect_eq_residue_average (n : ℕ) (f : State → ℝ) (p : State) :
    Binary.expect advance n f p =
      (∑ r : ZMod (2^n), f (integerStateAt p.level p.offset (r.val : ℤ) n)) / (2 : ℝ)^n := by
  rw [expect_eq_word_average, ← sum_residueLabels n p (fun w => f (run p w.val))]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [integerStateAt_eq_run]
  rfl

#print axioms actualLabels_eq_iff_modEq
#print axioms existsUnique_residue_for_word
#print axioms expect_eq_residue_average

end Collatz.ShortcutPair
