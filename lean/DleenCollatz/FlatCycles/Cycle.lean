import Collatz.Terras.Parity.Residue
import Collatz.Corridor

/-!
# Paper 20: actual odd-cycle equations and parity-prefix separation

`OddCycle` contains positive odd integer states and the accelerated gap
equations, with the successor in their cyclic order. It does not contain
amplitude, entropy, size, or exclusion conclusions as fields.
-/

namespace Collatz.FlatCycles

open scoped BigOperators

/-- Finite positive odd-cycle data, with a primitive list of odd states. -/
structure OddCycle (R : ℕ) [NeZero R] where
  state : ZMod R → ℕ
  positive : ∀ i, 0 < state i
  odd : ∀ i, Odd (state i)
  distinct : Function.Injective state
  gap : ZMod R → ℕ
  gap_pos : ∀ i, 0 < gap i
  equation : ∀ i, 2^(gap i) * state (i+1) = 3*state i+1

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- Total number of shortcut steps (halvings). -/
def period (C : OddCycle R) : ℕ := ∑ i, C.gap i

/-- The exact product identity before taking logarithms (`eq:product`). -/
theorem product_identity (C : OddCycle R) :
    2^C.period * (∏ i, C.state i) = ∏ i, (3*C.state i+1) := by
  calc
    _ = (∏ i, 2^(C.gap i)) * (∏ i, C.state (i+1)) := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      exact (Fintype.prod_equiv (Equiv.addRight (1 : ZMod R))
        (fun i => C.state (i+1)) C.state (fun _ => rfl)).symm
    _ = ∏ i, (2^(C.gap i)*C.state (i+1)) := (Finset.prod_mul_distrib).symm
    _ = _ := by simp_rw [C.equation]

/-- The cycle denominator is strictly positive. -/
theorem three_pow_lt_two_pow (C : OddCycle R) : 3^R < 2^C.period := by
  have hp : (0 : ℕ) < ∏ i, C.state i := Finset.prod_pos (fun i _ => C.positive i)
  have hlt : (∏ i, 3*C.state i) < ∏ i, (3*C.state i+1) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => Nat.mul_pos (by decide) (C.positive i)) (fun _ _ => by omega) (by simp)
  have he : (∏ i, 3*C.state i) = 3^R*(∏ i, C.state i) := by
    rw [Finset.prod_mul_distrib]
    simp
  rw [he, ← C.product_identity] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Odd states in a positive cycle cannot be divisible by three. -/
theorem not_three_dvd (C : OddCycle R) (i : ZMod R) : ¬ 3 ∣ C.state i := by
  have he := C.equation (i-1)
  have hnext : i-1+1 = i := by abel
  rw [hnext] at he
  intro hd
  have hmul : 3 ∣ 2^C.gap (i-1)*C.state i := dvd_mul_of_dvd_right hd _
  rw [he] at hmul
  omega

/-- The two allowed residue classes used by Lemma `lem:packing`. -/
theorem residue_six (C : OddCycle R) (i : ZMod R) :
    C.state i % 6 = 1 ∨ C.state i % 6 = 5 := by
  have ho := C.odd i
  have ht := C.not_three_dvd i
  obtain ⟨k, hk⟩ := ho
  omega

/-- Exact logarithmic gap relation for each odd transition. -/
theorem log_gap (C : OddCycle R) (i : ZMod R) :
    (C.gap i : ℝ)*Real.log 2 + Real.log (C.state (i+1)) =
      Real.log 3 + Real.log (C.state i) + Real.log (1+1/(3*(C.state i : ℝ))) := by
  have hx : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
  have hy : (0 : ℝ) < C.state (i+1) := Nat.cast_pos.mpr (C.positive _)
  have he : (2 : ℝ)^C.gap i * C.state (i+1) =
      3*(C.state i : ℝ)*(1+1/(3*(C.state i : ℝ))) := by
    have hh : (2 : ℝ)^C.gap i * C.state (i+1) = 3*(C.state i : ℝ)+1 := by
      exact_mod_cast C.equation i
    rw [hh]
    field_simp
  have hl := congrArg Real.log he
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne'] at hl
  exact hl

/-- Paper 20 `eq:product`: the positive defect is the sum of the local corrections. -/
theorem log_product (C : OddCycle R) :
    (C.period : ℝ)*Real.log 2 - R*Real.log 3 =
      ∑ i, Real.log (1+1/(3*(C.state i : ℝ))) := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => C.log_gap i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hreindex : (∑ i, Real.log (C.state (i+1))) = ∑ i, Real.log (C.state i) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod R)) _ _ (fun _ => rfl)
  rw [hreindex] at hsum
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hperiod : (∑ i, (C.gap i : ℝ)) = C.period := by simp [period]
  rw [hperiod] at hsum
  linarith

/-- Positivity of the logarithmic defect, without an irrationality input. -/
theorem defect_pos (C : OddCycle R) :
    0 < (C.period : ℝ)*Real.log 2 - R*Real.log 3 := by
  rw [C.log_product]
  apply Finset.sum_pos
  · intro i _
    apply Real.log_pos
    have hx : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
    have : 0 < 1/(3*(C.state i : ℝ)) := by positivity
    linarith
  · simp

/-- The elementary bound used by the packing and weighted-packing estimates. -/
theorem defect_lt_reciprocal_sum (C : OddCycle R) :
    (C.period : ℝ)*Real.log 2 - R*Real.log 3 <
      ∑ i, 1/(3*(C.state i : ℝ)) := by
  rw [C.log_product]
  apply Finset.sum_lt_sum_of_nonempty (by simp)
  intro i _
  have hx : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
  have hp : (0 : ℝ) < 1/(3*(C.state i : ℝ)) := by positivity
  have hh := Real.log_lt_sub_one_of_pos (show 0 < 1+1/(3*(C.state i : ℝ)) by positivity)
    (show 1+1/(3*(C.state i : ℝ)) ≠ 1 by linarith)
  linarith

end OddCycle

namespace Prefix

open Collatz.Terras

/-- Equal forward prefixes determine their starting state modulo `2^n`
(Lemma `lem:phase`, Terras/Everett part). -/
theorem congruent_of_equal {n x y : ℕ}
    (h : parityPrefix n x = parityPrefix n y) : Nat.ModEq (2^n) x y :=
  modEq_twoPow_of_parityPrefix_eq h

/-- On an interval shorter than `2^n`, forward parity prefixes are injective. -/
theorem injective_on_interval {n lo hi : ℕ} (hspan : hi-lo < 2^n) :
    Set.InjOn (parityPrefix n) (Set.Icc lo hi) := by
  intro x hx y hy hxy
  have hm := congruent_of_equal hxy
  have hxl : lo ≤ x := hx.1
  have hyl : lo ≤ y := hy.1
  have hxh : x ≤ hi := hx.2
  have hyh : y ≤ hi := hy.2
  have hxu : x-lo < 2^n := by omega
  have hyu : y-lo < 2^n := by omega
  have he : Nat.ModEq (2^n) (x-lo) (y-lo) :=
    Nat.ModEq.sub hxl hyl hm (Nat.ModEq.refl lo)
  have hdiff : x-lo = y-lo := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hxu, Nat.mod_eq_of_lt hyu] using he
  omega

/-- Actual finite families of states must have at least as many distinct prefixes. -/
theorem cardinal_bound {ι : Type*} [Fintype ι] {n lo hi : ℕ}
    (x : ι → ℕ) (hx : Function.Injective x) (hmem : ∀ i, x i ∈ Set.Icc lo hi)
    (hspan : hi-lo < 2^n) (L : Finset (ParityWord n))
    (hL : ∀ i, parityPrefix n (x i) ∈ L) : Fintype.card ι ≤ L.card := by
  classical
  let f : ι → ↥L := fun i => ⟨parityPrefix n (x i), hL i⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hx
    exact injective_on_interval hspan (hmem i) (hmem j) (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective f hf

end Prefix
end Collatz.FlatCycles
