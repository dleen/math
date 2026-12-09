import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Mod-8 structure of the canonical Haar shortcut-pair kernel (N04, unit n04-mix-1004).

State `(s, D)`, pair `Y = 3^s X + D`. From odd `D` at level `s ≥ 1` the landings are
`(3D+1)/2` at `s+1` and `(D - 3^(s-1))/2` at `s-1`; from even `D` the holding branches are
`D/2` and `(3D+1-3^s)/2` at the same level.

* `lemmaP_core` / `lemmaP_odd_level`: Lemma P of finding 39a5ea44 (even-landing structure
  at odd levels, driven by `D mod 8`).
* `fresh_parity_*`: which kernel transitions inject the fresh base bit into the parity of the
  next offset (odd-level holding and even-level direction steps) and which are deterministic
  (even-level holding and odd-level direction steps). -/

namespace Collatz
namespace PairEvenLandingMod8

theorem nine_pow_mod_eight (j : ℕ) : (9 : ℤ) ^ j % 8 = 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

theorem three_pow_even_mod_eight (j : ℕ) : (3 : ℤ) ^ (2 * j) % 8 = 1 := by
  have h : (3 : ℤ) ^ (2 * j) = 9 ^ j := by
    rw [pow_mul]
    norm_num
  rw [h]
  exact nine_pow_mod_eight j

theorem three_pow_odd_mod_eight (j : ℕ) : (3 : ℤ) ^ (2 * j + 1) % 8 = 3 := by
  rw [pow_succ]
  have h := three_pow_even_mod_eight j
  omega

/-- Lemma P, abstract form: `P` stands for `3^(s-1)` with `s` odd, so `P ≡ 1 (mod 8)`. -/
theorem lemmaP_core (D P : ℤ) (hP : P % 8 = 1) :
    (D % 2 = 1 → 2 * ((3 * D + 1) / 2) = 3 * D + 1 ∧ 2 * ((D - P) / 2) = D - P) ∧
    (D % 4 = 3 → (3 * D + 1) / 2 % 2 = 1 ∧ (D - P) / 2 % 2 = 1) ∧
    (D % 8 = 1 → (3 * D + 1) / 2 % 4 = 2 ∧ (D - P) / 2 % 4 = 0) ∧
    (D % 8 = 5 → (D - P) / 2 % 4 = 2 ∧ (3 * D + 1) / 2 % 4 = 0) := by
  omega

/-- Lemma P at odd level `s = 2j+1`: `3^(s-1) = 3^(2j)`. -/
theorem lemmaP_odd_level (j : ℕ) (D : ℤ) :
    (D % 4 = 3 →
      (3 * D + 1) / 2 % 2 = 1 ∧ (D - (3 : ℤ) ^ (2 * j)) / 2 % 2 = 1) ∧
    (D % 8 = 1 →
      (3 * D + 1) / 2 % 4 = 2 ∧ (D - (3 : ℤ) ^ (2 * j)) / 2 % 4 = 0) ∧
    (D % 8 = 5 →
      (D - (3 : ℤ) ^ (2 * j)) / 2 % 4 = 2 ∧ (3 * D + 1) / 2 % 4 = 0) :=
  (lemmaP_core D _ (three_pow_even_mod_eight j)).2

/-- Odd-level holding injects the fresh bit: at `s = 2j+1` and even `D`, the two holding
branches `D/2` and `(3D+1-3^s)/2` have opposite parity. -/
theorem fresh_parity_odd_level_holding (j : ℕ) (D : ℤ) (hD : D % 2 = 0) :
    ((3 * D + 1 - (3 : ℤ) ^ (2 * j + 1)) / 2 + D / 2) % 2 = 1 := by
  have h := three_pow_odd_mod_eight j
  omega

/-- Even-level holding is deterministic in parity: at `s = 2j+2` and even `D`, both holding
branches have the same parity. -/
theorem fixed_parity_even_level_holding (j : ℕ) (D : ℤ) (hD : D % 2 = 0) :
    ((3 * D + 1 - (3 : ℤ) ^ (2 * j + 2)) / 2 + D / 2) % 2 = 0 := by
  have h : (3 : ℤ) ^ (2 * j + 2) % 8 = 1 := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring]
    exact three_pow_even_mod_eight (j + 1)
  omega

/-- Even-level direction steps inject the fresh bit: at `s = 2j+2` and odd `D`, the landings
`(3D+1)/2` and `(D - 3^(s-1))/2` have opposite parity. -/
theorem fresh_parity_even_level_direction (j : ℕ) (D : ℤ) (hD : D % 2 = 1) :
    ((3 * D + 1) / 2 + (D - (3 : ℤ) ^ (2 * j + 1)) / 2) % 2 = 1 := by
  have h := three_pow_odd_mod_eight j
  omega

/-- Odd-level direction steps are deterministic in parity: at `s = 2j+1` and odd `D`, both
landings have the same parity, odd iff `D ≡ 3 (mod 4)`. -/
theorem fixed_parity_odd_level_direction (j : ℕ) (D : ℤ) (hD : D % 2 = 1) :
    ((3 * D + 1) / 2 + (D - (3 : ℤ) ^ (2 * j)) / 2) % 2 = 0 ∧
    ((3 * D + 1) / 2 % 2 = 1 ↔ D % 4 = 3) := by
  have h := three_pow_even_mod_eight j
  omega

end PairEvenLandingMod8
end Collatz

#print axioms Collatz.PairEvenLandingMod8.lemmaP_odd_level
#print axioms Collatz.PairEvenLandingMod8.fresh_parity_odd_level_holding
#print axioms Collatz.PairEvenLandingMod8.fixed_parity_even_level_holding
#print axioms Collatz.PairEvenLandingMod8.fresh_parity_even_level_direction
#print axioms Collatz.PairEvenLandingMod8.fixed_parity_odd_level_direction
