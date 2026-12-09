import Langlands.SwarCert
import Langlands.ComponentDensity85Data
import Langlands.DyadicCutDensity

/-!
# Unconditional All-Scale `0.85` Component Density, Level-11 `0.842` Impossibility Dual,
# and Exact Worst-Lift Limit Characterization

This module upgrades `Langlands.CartierComponentZeta`, `Langlands.NegCollatzZeta`, and
`Langlands.DyadicCutDensity` unconditionally — with **zero external imports, zero axioms,
zero `sorry`, and zero `native_decide`** — using our pure-kernel GMP-SWAR verifier
(`Langlands.SwarCert`) on the tables in `Langlands.ComponentDensity85Data`:

1. **Unconditional `2s = 17/20 = 0.85` All-Scale Density & Zeta Divergence on `3x + 1`:**
   Verifying all `354,294` unit residues modulo `3^12 = 531,441` at `s = 17/40` (`2s = 17/20 = 0.85`,
   surpassing the classical Krasikov–Lagarias `0.84` threshold inside Lean's kernel) proves for
   **every positive integer `n`**:
   - `collatz_component_zeta_diverges_85`: `ζ_{C(n)}(17/20) = ∞`,
   - `collatz_dyadic_shell_harmonic_bound_85`: `∑_{j ∈ J} 2^{(17/20) j} / |C(n) ∩ (2^j, 2^{j+1}]| ≤ C₀`,
   - `collatz_all_scale_density_85`: `|C(n) ∩ (2^j, 2^{j+1}]| / 2^{(17/20) j} → +∞` and
     `|C(n) ∩ [1, x]| / x^{17/20} → +∞`.
2. **Sign-Blind Mirror Transport to `3x - 1` (`NegCollatzZeta`):**
   Reusing `cert531441` via `c ↦ (531441 - c % 531441) % 531441` with zero new lookup tables
   and high-root cutoff `10000` proves `negCollatz_component_zeta_diverges_85`,
   `negCollatz_all_scale_density_85`, and `negCollatz_five_all_scale_density_85` (on the non-unit
   cycle component `C⁻(5)` disjoint from `C⁻(1)`).
3. **Exact Level-11 Impossibility Dual at `2s = 421/500 = 0.842` (`no_level11_subeigenfunction_at_842`):**
   Verifying all `118,098` unit residues modulo `3^11 = 177,147` proves that NO strictly positive
   mod-`3^11` linear sub-eigenfunction exists at `2s = 421/500 = 0.842`, even with `λ = 1`.
4. **Exact Worst-Lift Limit Equivalence & Endpoint Mean Ceiling:**
   - `level_certificate_iff_uniform_expansion`: a finite-level mod-`3^k` strictly positive
     sub-eigenfunction with `λ > 1` exists iff some finite iterate of the worst-lift operator on
     `1` has uniform minimum `> 1`.
   - `subeigenfunction_eigenvalue_le_mean`: every strictly positive mod-`3^k` (`k ≥ 2`)
     sub-eigenfunction at exponent `p` satisfies `λ ≤ 2^(-p) + (1/3) * (3/2)^p` (which equals `1`
     at `p = 1`, isolating the exact obstruction to `δ_C = 1`).
-/

namespace Langlands.ComponentDensity85

open Finset Filter Real
open Langlands.SwarCert Langlands.ComponentDensity85Data
open Langlands.CartierComponentZeta Langlands.NegCollatzZeta Langlands.DyadicCutDensity

/-! ## Section 1: Circular-window SWAR evaluators and `pick3_27` selector soundness -/

/-- Masked 19-bit → 44-bit unpack (guaranteed `< 2 ^ (44 * 81)`). -/
def unpack19_81 (x : ℕ) : ℕ := Nat.land (unpack19 x) mask81

/-- Masked 21-bit → 44-bit unpack (guaranteed `< 2 ^ (44 * 81)`). -/
def unpack21_81 (x : ℕ) : ℕ := Nat.land (unpack21 x) mask81

private lemma and_two_pow_sub_one_lt (x n : ℕ) : x &&& (2 ^ n - 1) < 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

lemma unpack19_81_lt (x : ℕ) : unpack19_81 x < 2 ^ (44 * 81) := by
  have h : unpack19_81 x = unpack19 x &&& (2 ^ (44 * 81) - 1) := by
    change unpack19 x &&& mask81 = _
    rw [mask81_eq, show (3564 : ℕ) = 44 * 81 by decide]
  rw [h]; exact and_two_pow_sub_one_lt _ _

lemma unpack21_81_lt (x : ℕ) : unpack21_81 x < 2 ^ (44 * 81) := by
  have h : unpack21_81 x = unpack21 x &&& (2 ^ (44 * 81) - 1) := by
    change unpack21 x &&& mask81 = _
    rw [mask81_eq, show (3564 : ℕ) = 44 * 81 by decide]
  rw [h]; exact and_two_pow_sub_one_lt _ _

lemma lane_unpack19_81 (x i : ℕ) (hi : i < 81) :
    lane 44 (unpack19_81 x) i = lane 19 x i := by
  dsimp [unpack19_81]
  rw [mask81_eq, show (3564 : ℕ) = 44 * 81 by decide,
    lane_mod_two_pow_lanes 44 81 _ i hi, lane_unpack19 x i (by omega)]

lemma lane_unpack21_81 (x i : ℕ) (hi : i < 81) :
    lane 44 (unpack21_81 x) i = lane 21 x i := by
  dsimp [unpack21_81]
  rw [mask81_eq, show (3564 : ℕ) = 44 * 81 by decide,
    lane_mod_two_pow_lanes 44 81 _ i hi, lane_unpack21 x i (by omega)]

/-- Direct evaluation of a `19`-bit-packed `ChunkTree` at index `t`. -/
def evalTree19 (tbl : ChunkTree) (t : ℕ) : ℕ :=
  lane 19 (tbl.get (t / 81)) (t % 81)

/-- Direct evaluation of a `21`-bit-packed `ChunkTree` at index `t`. -/
def evalTree21 (tbl : ChunkTree) (t : ℕ) : ℕ :=
  lane 21 (tbl.get (t / 81)) (t % 81)

lemma evalTree19_lt (tbl : ChunkTree) (t : ℕ) : evalTree19 tbl t < 2 ^ 19 :=
  lane_lt 19 _ _

lemma evalTree21_lt (tbl : ChunkTree) (t : ℕ) : evalTree21 tbl t < 2 ^ 21 :=
  lane_lt 21 _ _

/-- Circular stride-2 window extractor (81 lanes) on a `19`-bit `ChunkTree` with `P` chunks
shifted by chunk offset `base`. -/
def evenWin19 (tbl : ChunkTree) (P base start : ℕ) : ℕ :=
  let q := Nat.div start 81
  let off := Nat.mod start 81
  let c0 := unpack19_81 (tbl.get (Nat.add base (Nat.mod q P)))
  let c1 := unpack19_81 (tbl.get (Nat.add base (Nat.mod (Nat.add q 1) P)))
  let c2 := unpack19_81 (tbl.get (Nat.add base (Nat.mod (Nat.add q 2) P)))
  let win := Nat.add c0 (Nat.add (Nat.mul c1 sh81) (Nat.mul c2 sh162))
  even81 (Nat.shiftRight win (Nat.mul 44 off))

/-- Circular stride-2 window extractor (81 lanes) on a `21`-bit `ChunkTree` with `P` chunks
shifted by chunk offset `base`. -/
def evenWin21 (tbl : ChunkTree) (P base start : ℕ) : ℕ :=
  let q := Nat.div start 81
  let off := Nat.mod start 81
  let c0 := unpack21_81 (tbl.get (Nat.add base (Nat.mod q P)))
  let c1 := unpack21_81 (tbl.get (Nat.add base (Nat.mod (Nat.add q 1) P)))
  let c2 := unpack21_81 (tbl.get (Nat.add base (Nat.mod (Nat.add q 2) P)))
  let win := Nat.add c0 (Nat.add (Nat.mul c1 sh81) (Nat.mul c2 sh162))
  even81 (Nat.shiftRight win (Nat.mul 44 off))

private lemma lane_three_concat (c0 c1 c2 idx : ℕ)
    (h0 : c0 < 2 ^ (44 * 81)) (h1 : c1 < 2 ^ (44 * 81)) (hidx : idx < 243) :
    lane 44 (c0 + (c1 * 2 ^ (44 * 81) + c2 * 2 ^ (44 * 162))) idx =
      if idx < 81 then lane 44 c0 idx
      else if idx < 162 then lane 44 c1 (idx - 81)
      else lane 44 c2 (idx - 162) := by
  have h12 : c1 * 2 ^ (44 * 81) + c2 * 2 ^ (44 * 162) =
      (c1 + c2 * 2 ^ (44 * 81)) * 2 ^ (44 * 81) := by
    rw [Nat.add_mul, Nat.mul_assoc, ← pow_add]
  rw [h12, lane_concat 44 81 c0 _ idx h0]
  by_cases hlt1 : idx < 81
  · rw [if_pos hlt1, if_pos hlt1]
  · rw [if_neg hlt1, if_neg hlt1, lane_concat 44 81 c1 c2 (idx - 81) h1]
    by_cases hlt2 : idx < 162
    · rw [if_pos (by omega), if_pos hlt2]
    · rw [if_neg (by omega), if_neg hlt2, Nat.sub_sub]

lemma lane_evenWin19 (tbl : ChunkTree) (P base start i : ℕ) (hP : 0 < P) (hi : i < 81) :
    lane 44 (evenWin19 tbl P base start) i =
      evalTree19 tbl (base * 81 + (start + 2 * i) % (81 * P)) := by
  dsimp [evenWin19]
  rw [lane_even81 _ i hi]
  change lane 44 ((unpack19_81 (tbl.get (base + start / 81 % P)) +
      (unpack19_81 (tbl.get (base + (start / 81 + 1) % P)) * sh81 +
       unpack19_81 (tbl.get (base + (start / 81 + 2) % P)) * sh162)) >>> (44 * (start % 81))) (2 * i) = _
  rw [lane_shiftRight_lanes, sh81_eq, sh162_eq,
    show (3564 : ℕ) = 44 * 81 by decide, show (7128 : ℕ) = 44 * 162 by decide]
  have hidx_lt : start % 81 + 2 * i < 243 := by have := Nat.mod_lt start (by decide : 0 < 81); omega
  rw [lane_three_concat _ _ _ _ (unpack19_81_lt _) (unpack19_81_lt _) hidx_lt]
  have hstart : start = 81 * (start / 81) + start % 81 := (Nat.div_add_mod start 81).symm
  have hdiv81 : (start + 2 * i) % (81 * P) / 81 =
      (start / 81 + (start % 81 + 2 * i) / 81) % P := by
    have h1 : start + 2 * i = 81 * (start / 81 + (start % 81 + 2 * i) / 81) +
        (start % 81 + 2 * i) % 81 := by
      have := Nat.div_add_mod (start % 81 + 2 * i) 81; omega
    have hmod_r : (start % 81 + 2 * i) % 81 < 81 := Nat.mod_lt _ (by decide)
    set Q := start / 81 + (start % 81 + 2 * i) / 81
    have h2 : (81 * Q + (start % 81 + 2 * i) % 81) % (81 * P) =
        81 * (Q % P) + (start % 81 + 2 * i) % 81 := by
      have hQ := Nat.div_add_mod Q P
      have hQlt : Q % P < P := Nat.mod_lt Q hP
      have heq : 81 * Q + (start % 81 + 2 * i) % 81 =
          (81 * P) * (Q / P) + (81 * (Q % P) + (start % 81 + 2 * i) % 81) := by nlinarith
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by nlinarith)]
    rw [h1, h2, Nat.mul_add_div (by decide : 0 < 81), Nat.div_eq_of_lt hmod_r, add_zero]
  have hmod81 : (start + 2 * i) % (81 * P) % 81 = (start % 81 + 2 * i) % 81 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 81 P)]
    have h1 : start + 2 * i = 81 * (start / 81) + (start % 81 + 2 * i) := by omega
    rw [h1, Nat.mul_add_mod]
  have hbase_div : (base * 81 + (start + 2 * i) % (81 * P)) / 81 =
      base + (start + 2 * i) % (81 * P) / 81 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 81), Nat.add_comm]
  have hbase_mod : (base * 81 + (start + 2 * i) % (81 * P)) % 81 =
      (start + 2 * i) % (81 * P) % 81 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  dsimp [evalTree19]
  rw [hbase_div, hbase_mod, hdiv81, hmod81]
  by_cases h1 : start % 81 + 2 * i < 81
  · rw [if_pos h1, lane_unpack19_81 _ _ h1, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, add_zero]
  · by_cases h2 : start % 81 + 2 * i < 162
    · rw [if_neg h1, if_pos h2, lane_unpack19_81 _ _ (by omega)]
      have hd : (start % 81 + 2 * i) / 81 = 1 := by omega
      have hm : (start % 81 + 2 * i) % 81 = start % 81 + 2 * i - 81 := by omega
      rw [hd, hm]
    · rw [if_neg h1, if_neg h2, lane_unpack19_81 _ _ (by omega)]
      have hd : (start % 81 + 2 * i) / 81 = 2 := by omega
      have hm : (start % 81 + 2 * i) % 81 = start % 81 + 2 * i - 162 := by omega
      rw [hd, hm]

lemma lane_evenWin21 (tbl : ChunkTree) (P base start i : ℕ) (hP : 0 < P) (hi : i < 81) :
    lane 44 (evenWin21 tbl P base start) i =
      evalTree21 tbl (base * 81 + (start + 2 * i) % (81 * P)) := by
  dsimp [evenWin21]
  rw [lane_even81 _ i hi]
  change lane 44 ((unpack21_81 (tbl.get (base + start / 81 % P)) +
      (unpack21_81 (tbl.get (base + (start / 81 + 1) % P)) * sh81 +
       unpack21_81 (tbl.get (base + (start / 81 + 2) % P)) * sh162)) >>> (44 * (start % 81))) (2 * i) = _
  rw [lane_shiftRight_lanes, sh81_eq, sh162_eq,
    show (3564 : ℕ) = 44 * 81 by decide, show (7128 : ℕ) = 44 * 162 by decide]
  have hidx_lt : start % 81 + 2 * i < 243 := by have := Nat.mod_lt start (by decide : 0 < 81); omega
  rw [lane_three_concat _ _ _ _ (unpack21_81_lt _) (unpack21_81_lt _) hidx_lt]
  have hstart : start = 81 * (start / 81) + start % 81 := (Nat.div_add_mod start 81).symm
  have hdiv81 : (start + 2 * i) % (81 * P) / 81 =
      (start / 81 + (start % 81 + 2 * i) / 81) % P := by
    have h1 : start + 2 * i = 81 * (start / 81 + (start % 81 + 2 * i) / 81) +
        (start % 81 + 2 * i) % 81 := by
      have := Nat.div_add_mod (start % 81 + 2 * i) 81; omega
    have hmod_r : (start % 81 + 2 * i) % 81 < 81 := Nat.mod_lt _ (by decide)
    set Q := start / 81 + (start % 81 + 2 * i) / 81
    have h2 : (81 * Q + (start % 81 + 2 * i) % 81) % (81 * P) =
        81 * (Q % P) + (start % 81 + 2 * i) % 81 := by
      have hQ := Nat.div_add_mod Q P
      have hQlt : Q % P < P := Nat.mod_lt Q hP
      have heq : 81 * Q + (start % 81 + 2 * i) % 81 =
          (81 * P) * (Q / P) + (81 * (Q % P) + (start % 81 + 2 * i) % 81) := by nlinarith
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by nlinarith)]
    rw [h1, h2, Nat.mul_add_div (by decide : 0 < 81), Nat.div_eq_of_lt hmod_r, add_zero]
  have hmod81 : (start + 2 * i) % (81 * P) % 81 = (start % 81 + 2 * i) % 81 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 81 P)]
    have h1 : start + 2 * i = 81 * (start / 81) + (start % 81 + 2 * i) := by omega
    rw [h1, Nat.mul_add_mod]
  have hbase_div : (base * 81 + (start + 2 * i) % (81 * P)) / 81 =
      base + (start + 2 * i) % (81 * P) / 81 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 81), Nat.add_comm]
  have hbase_mod : (base * 81 + (start + 2 * i) % (81 * P)) % 81 =
      (start + 2 * i) % (81 * P) % 81 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  dsimp [evalTree21]
  rw [hbase_div, hbase_mod, hdiv81, hmod81]
  by_cases h1 : start % 81 + 2 * i < 81
  · rw [if_pos h1, lane_unpack21_81 _ _ h1, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, add_zero]
  · by_cases h2 : start % 81 + 2 * i < 162
    · rw [if_neg h1, if_pos h2, lane_unpack21_81 _ _ (by omega)]
      have hd : (start % 81 + 2 * i) / 81 = 1 := by omega
      have hm : (start % 81 + 2 * i) % 81 = start % 81 + 2 * i - 81 := by omega
      rw [hd, hm]
    · rw [if_neg h1, if_neg h2, lane_unpack21_81 _ _ (by omega)]
      have hd : (start % 81 + 2 * i) / 81 = 2 := by omega
      have hm : (start % 81 + 2 * i) % 81 = start % 81 + 2 * i - 162 := by omega
      rw [hd, hm]

/-- 3-way lane multiplexer on 27 lanes using 0/1 indicator vectors `b0, b1, b2` with `b0 + b1 + b2 = ones27`. -/
def pick3_27 (b0 b1 b2 h0 h1 h2 : ℕ) : ℕ :=
  let all44 := 17592186044415  -- 2^44 - 1
  Nat.lor (Nat.lor (Nat.land (Nat.mul b0 all44) h0) (Nat.land (Nat.mul b1 all44) h1))
    (Nat.land (Nat.mul b2 all44) h2)

lemma lane_pick3_27 {b0 b1 b2 h0 h1 h2 : ℕ}
    (hb0 : ∀ m < 27, lane 44 b0 m ≤ 1) (hb1 : ∀ m < 27, lane 44 b1 m ≤ 1)
    (hb2 : ∀ m < 27, lane 44 b2 m ≤ 1)
    (hsum : Nat.add (Nat.add b0 b1) b2 = ones27) :
    ∀ m < 27, ∃ j < 3,
      lane 44 (pick3_27 b0 b1 b2 h0 h1 h2) m =
        lane 44 (match j with | 0 => h0 | 1 => h1 | _ => h2) m := by
  intro m hm
  have hsum_m : lane 44 b0 m + lane 44 b1 m + lane 44 b2 m = 1 := by
    have hno1 : ∀ k < 27, lane 44 b0 k + lane 44 b1 k < 2 ^ 44 := fun k hk => by
      have := hb0 k hk; have := hb1 k hk; omega
    have hno2 : ∀ k < 27, lane 44 (b0 + b1) k + lane 44 b2 k < 2 ^ 44 := fun k hk => by
      rw [lane_add_of_no_carry 44 27 b0 b1 hno1 k hk]
      have := hb0 k hk; have := hb1 k hk; have := hb2 k hk; omega
    have h1 := lane_add_of_no_carry 44 27 (b0 + b1) b2 hno2 m hm
    rw [lane_add_of_no_carry 44 27 b0 b1 hno1 m hm] at h1
    change lane 44 (b0 + b1 + b2) m = _ at h1
    rw [show b0 + b1 + b2 = ones27 from hsum, ones27_eq,
      lane_mkMask_ones 44 27 m (by decide) hm] at h1
    exact h1.symm
  have hall44 : (17592186044415 : ℕ) = 2 ^ 44 - 1 := by decide
  have hmul_lane : ∀ (b : ℕ), (∀ k < 27, lane 44 b k ≤ 1) →
      lane 44 (b * (2 ^ 44 - 1)) m = lane 44 b m * (2 ^ 44 - 1) := fun b hb => by
    rw [Nat.mul_comm]
    have hno : ∀ k < 27, (2 ^ 44 - 1) * lane 44 b k < 2 ^ 44 := fun k hk => by
      have := hb k hk; nlinarith [show 0 < 2 ^ 44 by decide]
    rw [lane_mul_const_of_no_carry 44 (2 ^ 44 - 1) 27 b hno m hm, Nat.mul_comm]
  have hbit_pick : ∀ bit, (lane 44 (pick3_27 b0 b1 b2 h0 h1 h2) m).testBit bit =
      (((lane 44 b0 m * (2 ^ 44 - 1)) &&& lane 44 h0 m) |||
       ((lane 44 b1 m * (2 ^ 44 - 1)) &&& lane 44 h1 m) |||
       ((lane 44 b2 m * (2 ^ 44 - 1)) &&& lane 44 h2 m)).testBit bit := by
    intro bit
    simp only [pick3_27, testBit_lane, Nat.testBit_or, Nat.testBit_and]
    change (decide (bit < 44) &&
      (((b0 * 17592186044415 &&& h0) ||| (b1 * 17592186044415 &&& h1)) |||
       (b2 * 17592186044415 &&& h2)).testBit (44 * m + bit)) = _
    rw [hall44]
    simp only [Nat.testBit_or, Nat.testBit_and]
    rw [← hmul_lane b0 hb0, ← hmul_lane b1 hb1, ← hmul_lane b2 hb2]
    simp only [testBit_lane]
    by_cases h44 : bit < 44 <;> simp [h44]
  have hpick_eq : lane 44 (pick3_27 b0 b1 b2 h0 h1 h2) m =
      (((lane 44 b0 m * (2 ^ 44 - 1)) &&& lane 44 h0 m) |||
       ((lane 44 b1 m * (2 ^ 44 - 1)) &&& lane 44 h1 m) |||
       ((lane 44 b2 m * (2 ^ 44 - 1)) &&& lane 44 h2 m)) :=
    Nat.eq_of_testBit_eq hbit_pick
  rw [hpick_eq]
  have hcases : (lane 44 b0 m = 1 ∧ lane 44 b1 m = 0 ∧ lane 44 b2 m = 0) ∨
      (lane 44 b0 m = 0 ∧ lane 44 b1 m = 1 ∧ lane 44 b2 m = 0) ∨
      (lane 44 b0 m = 0 ∧ lane 44 b1 m = 0 ∧ lane 44 b2 m = 1) := by omega
  rcases hcases with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · refine ⟨0, by decide, ?_⟩
    rw [c0, c1, c2, one_mul, zero_mul, Nat.zero_and, Nat.zero_and, Nat.or_zero, Nat.or_zero,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt 44 h0 m)]; rfl
  · refine ⟨1, by decide, ?_⟩
    rw [c0, c1, c2, one_mul, zero_mul, Nat.zero_and, Nat.zero_and, Nat.zero_or, Nat.or_zero,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt 44 h1 m)]; rfl
  · refine ⟨2, by decide, ?_⟩
    rw [c0, c1, c2, one_mul, zero_mul, Nat.zero_and, Nat.zero_and, Nat.zero_or, Nat.zero_or,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt 44 h2 m)]; rfl

/-! ## Section 2: Exact `k = 12` (`M = 531,441`) Certificate for `2s = 17/20 = 0.85` -/

/-- Exact `354,294`-state mod-`531,441` integer sub-eigenfunction for `s = 17/40` (`2s = 0.85`). -/
def cert531441 (x : ℕ) : ℕ :=
  let c := x % 531441
  let t := c / 9
  match c % 9 with
  | 1 => evalTree19 tbl12_1 t
  | 2 => evalTree19 tbl12_2 t
  | 4 => evalTree19 tbl12_4 t
  | 5 => evalTree19 tbl12_5 t
  | 7 => evalTree19 tbl12_7 t
  | 8 => evalTree19 tbl12_8 t
  | _ => 0

lemma cert531441_mod (x : ℕ) : cert531441 (x % 531441) = cert531441 x := by
  simp [cert531441]

private def checkPos12Chunk (tbl : ChunkTree) (p : ℕ) : Bool :=
  swarLe81 ones81 (unpack19_81 (tbl.get p))

private def checkNonSplit12Chunk (tblSrc tblDst : ChunkTree) (dr p : ℕ) : Bool :=
  let lhs := Nat.mul 1000200 (unpack19_81 (tblSrc.get p))
  let ev := evenWin19 tblDst 729 0 (Nat.mod (Nat.add (Nat.mul 162 p) dr) 59049)
  let rhs := Nat.mul 554784 ev
  swarLe81 lhs rhs

private def checkSplit12Chunk (tblSrc tblEv tblO0 tblO1 tblO2 : ChunkTree)
    (dr d0 d1 d2 p : ℕ) : Bool :=
  let src := unpack19_81 (tblSrc.get p)
  let ev := evenWin19 tblEv 729 0 (Nat.mod (Nat.add (Nat.mul 162 p) dr) 59049)
  let lhs0 := Nat.mul 1000200 (mod3_27 src)
  let lhs1 := Nat.mul 1000200 (mod3_27 (Nat.shiftRight src 44))
  let lhs2 := Nat.mul 1000200 (mod3_27 (Nat.shiftRight src 88))
  let ev0 := Nat.mul 554784 (mod3_27 ev)
  let ev1 := Nat.mul 554784 (mod3_27 (Nat.shiftRight ev 44))
  let ev2 := Nat.mul 554784 (mod3_27 (Nat.shiftRight ev 88))
  let s0 := Nat.mod (Nat.add (Nat.mul 54 p) d0) 19683
  let s1 := Nat.mod (Nat.add (Nat.mul 54 p) d1) 19683
  let s2 := Nat.mod (Nat.add (Nat.mul 54 p) d2) 19683
  let ok0 :=
    swarLe27 lhs0 (Nat.add ev0 (Nat.mul 1411489 (evenWin19 tblO0 243 0 s0))) &&
    swarLe27 lhs0 (Nat.add ev0 (Nat.mul 1411489 (evenWin19 tblO0 243 243 s0))) &&
    swarLe27 lhs0 (Nat.add ev0 (Nat.mul 1411489 (evenWin19 tblO0 243 486 s0)))
  let ok1 :=
    swarLe27 lhs1 (Nat.add ev1 (Nat.mul 1411489 (evenWin19 tblO1 243 0 s1))) &&
    swarLe27 lhs1 (Nat.add ev1 (Nat.mul 1411489 (evenWin19 tblO1 243 243 s1))) &&
    swarLe27 lhs1 (Nat.add ev1 (Nat.mul 1411489 (evenWin19 tblO1 243 486 s1)))
  let ok2 :=
    swarLe27 lhs2 (Nat.add ev2 (Nat.mul 1411489 (evenWin19 tblO2 243 0 s2))) &&
    swarLe27 lhs2 (Nat.add ev2 (Nat.mul 1411489 (evenWin19 tblO2 243 243 s2))) &&
    swarLe27 lhs2 (Nat.add ev2 (Nat.mul 1411489 (evenWin19 tblO2 243 486 s2)))
  ok0 && ok1 && ok2

/-- Verify a Boolean predicate for all `p < 729` via balanced binary ranges
(`729 = 256 + 256 + 128 + 64 + 16 + 8 + 1`, depth ≤ 8). -/
private theorem check729_sound (P : ℕ → Bool)
    (h0 : checkBin P 8 0 = true)
    (h1 : checkBin P 8 256 = true)
    (h2 : checkBin P 7 512 = true)
    (h3 : checkBin P 6 640 = true)
    (h4 : checkBin P 4 704 = true)
    (h5 : checkBin P 3 720 = true)
    (h6 : P 728 = true) :
    ∀ p < 729, P p = true := by
  intro p hp
  by_cases c0 : p < 256
  · exact checkBin_sound P 8 0 h0 p (Nat.zero_le _) c0
  · by_cases c1 : p < 512
    · exact checkBin_sound P 8 256 h1 p (by omega) c1
    · by_cases c2 : p < 640
      · exact checkBin_sound P 7 512 h2 p (by omega) c2
      · by_cases c3 : p < 704
        · exact checkBin_sound P 6 640 h3 p (by omega) c3
        · by_cases c4 : p < 720
          · exact checkBin_sound P 4 704 h4 p (by omega) c4
          · by_cases c5 : p < 728
            · exact checkBin_sound P 3 720 h5 p (by omega) c5
            · have : p = 728 := by omega
              subst this; exact h6

-- Pure-kernel `rfl` positivity checks for all 6 residue classes (354,294 entries)!
private lemma pos12_1 : ∀ p < 729, checkPos12Chunk tbl12_1 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma pos12_2 : ∀ p < 729, checkPos12Chunk tbl12_2 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma pos12_4 : ∀ p < 729, checkPos12Chunk tbl12_4 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma pos12_5 : ∀ p < 729, checkPos12Chunk tbl12_5 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma pos12_7 : ∀ p < 729, checkPos12Chunk tbl12_7 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma pos12_8 : ∀ p < 729, checkPos12Chunk tbl12_8 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl

-- Pure-kernel `rfl` non-split checks (`r ∈ {1, 4, 5, 7}`, 236,196 entries)!
private lemma nonsplit12_1 : ∀ p < 729, checkNonSplit12Chunk tbl12_1 tbl12_2 0 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma nonsplit12_4 : ∀ p < 729, checkNonSplit12Chunk tbl12_4 tbl12_8 0 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma nonsplit12_5 : ∀ p < 729, checkNonSplit12Chunk tbl12_5 tbl12_1 1 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl
private lemma nonsplit12_7 : ∀ p < 729, checkNonSplit12Chunk tbl12_7 tbl12_5 1 p = true :=
  check729_sound _ rfl rfl rfl rfl rfl rfl rfl

-- Pure-kernel `rfl` split checks (`r ∈ {2, 8}`, all 3 odd lifts, 354,294 inequalities)!
private lemma split12_2_a : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 7 0 = true := rfl
private lemma split12_2_b : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 7 128 = true := rfl
private lemma split12_2_c : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 7 256 = true := rfl
private lemma split12_2_d : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 7 384 = true := rfl
private lemma split12_2_e : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 7 512 = true := rfl
private lemma split12_2_f : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 6 640 = true := rfl
private lemma split12_2_g : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 4 704 = true := rfl
private lemma split12_2_h : checkBin (checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1) 3 720 = true := rfl
private lemma split12_2_i : checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1 728 = true := rfl

private lemma split12_2 :
    ∀ p < 729, checkSplit12Chunk tbl12_2 tbl12_4 tbl12_1 tbl12_7 tbl12_4 0 0 0 1 p = true := by
  intro p hp
  by_cases c0 : p < 128; · exact checkBin_sound _ 7 0 split12_2_a p (Nat.zero_le _) c0
  by_cases c1 : p < 256; · exact checkBin_sound _ 7 128 split12_2_b p (by omega) c1
  by_cases c2 : p < 384; · exact checkBin_sound _ 7 256 split12_2_c p (by omega) c2
  by_cases c3 : p < 512; · exact checkBin_sound _ 7 384 split12_2_d p (by omega) c3
  by_cases c4 : p < 640; · exact checkBin_sound _ 7 512 split12_2_e p (by omega) c4
  by_cases c5 : p < 704; · exact checkBin_sound _ 6 640 split12_2_f p (by omega) c5
  by_cases c6 : p < 720; · exact checkBin_sound _ 4 704 split12_2_g p (by omega) c6
  by_cases c7 : p < 728; · exact checkBin_sound _ 3 720 split12_2_h p (by omega) c7
  have hp728 : p = 728 := by omega
  subst hp728; exact split12_2_i

private lemma split12_8_a : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 7 0 = true := rfl
private lemma split12_8_b : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 7 128 = true := rfl
private lemma split12_8_c : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 7 256 = true := rfl
private lemma split12_8_d : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 7 384 = true := rfl
private lemma split12_8_e : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 7 512 = true := rfl
private lemma split12_8_f : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 6 640 = true := rfl
private lemma split12_8_g : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 4 704 = true := rfl
private lemma split12_8_h : checkBin (checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1) 3 720 = true := rfl
private lemma split12_8_i : checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1 728 = true := rfl

private lemma split12_8 :
    ∀ p < 729, checkSplit12Chunk tbl12_8 tbl12_7 tbl12_5 tbl12_2 tbl12_8 1 0 1 1 p = true := by
  intro p hp
  by_cases c0 : p < 128; · exact checkBin_sound _ 7 0 split12_8_a p (Nat.zero_le _) c0
  by_cases c1 : p < 256; · exact checkBin_sound _ 7 128 split12_8_b p (by omega) c1
  by_cases c2 : p < 384; · exact checkBin_sound _ 7 256 split12_8_c p (by omega) c2
  by_cases c3 : p < 512; · exact checkBin_sound _ 7 384 split12_8_d p (by omega) c3
  by_cases c4 : p < 640; · exact checkBin_sound _ 7 512 split12_8_e p (by omega) c4
  by_cases c5 : p < 704; · exact checkBin_sound _ 6 640 split12_8_f p (by omega) c5
  by_cases c6 : p < 720; · exact checkBin_sound _ 4 704 split12_8_g p (by omega) c6
  by_cases c7 : p < 728; · exact checkBin_sound _ 3 720 split12_8_h p (by omega) c7
  have hp728 : p = 728 := by omega
  subst hp728; exact split12_8_i

private lemma evalTree19_pos_of_check {tbl : ChunkTree} {P : ℕ}
    (hchk : ∀ p < P, checkPos12Chunk tbl p = true) {t : ℕ} (ht : t < 81 * P) :
    0 < evalTree19 tbl t := by
  have hp : t / 81 < P := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using ht)
  have hi : t % 81 < 81 := Nat.mod_lt t (by decide)
  have h1 := swarLe81_sound
    (fun k hk => by rw [ones81_eq, lane_mkMask_ones 44 81 k (by decide) hk]; decide)
    (fun k hk => by
      rw [lane_unpack19_81 _ k hk]
      exact (lane_lt 19 _ _).trans (by decide))
    (hchk (t / 81) hp) (t % 81) hi
  rw [ones81_eq, lane_mkMask_ones 44 81 _ (by decide) hi, lane_unpack19_81 _ _ hi] at h1
  exact h1

theorem cert531441_pos {c : ℕ} (hc : c < 531441) (h3 : c % 3 ≠ 0) : 0 < cert531441 c := by
  have ht : c / 9 < 81 * 729 := by omega
  have hmod : c % 531441 = c := Nat.mod_eq_of_lt hc
  have hr : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
  dsimp only [cert531441]
  rw [hmod]
  rcases hr with h | h | h | h | h | h <;> rw [h]
  · exact evalTree19_pos_of_check pos12_1 ht
  · exact evalTree19_pos_of_check pos12_2 ht
  · exact evalTree19_pos_of_check pos12_4 ht
  · exact evalTree19_pos_of_check pos12_5 ht
  · exact evalTree19_pos_of_check pos12_7 ht
  · exact evalTree19_pos_of_check pos12_8 ht

private lemma nonsplit12_decode {tblSrc tblDst : ChunkTree} {dr : ℕ}
    (hchk : ∀ p < 729, checkNonSplit12Chunk tblSrc tblDst dr p = true)
    {t : ℕ} (ht : t < 59049) :
    1000200 * evalTree19 tblSrc t ≤ 554784 * evalTree19 tblDst ((2 * t + dr) % 59049) := by
  set p := t / 81
  set i := t % 81
  have hp : p < 729 := by dsimp [p]; omega
  have hi : i < 81 := Nat.mod_lt t (by decide)
  have ht_eq : t = 81 * p + i := (Nat.div_add_mod t 81).symm
  let src := unpack19_81 (tblSrc.get p)
  let ev := evenWin19 tblDst 729 0 ((162 * p + dr) % 59049)
  have hsrc_lt : ∀ k < 81, 1000200 * lane 44 src k < 2 ^ 43 := fun k hk => by
    rw [lane_unpack19_81 _ k hk]
    have := lane_lt 19 (tblSrc.get p) k; omega
  have hev_lt : ∀ k < 81, 554784 * lane 44 ev k < 2 ^ 43 := fun k hk => by
    rw [lane_evenWin19 tblDst 729 0 _ k (by decide) hk]
    exact (Nat.mul_lt_mul_of_pos_left (evalTree19_lt tblDst _) (by decide)).trans (by decide)
  have hswar := swarLe81_sound
    (fun k hk => by
      change lane 44 (1000200 * src) k < 2 ^ 43
      rw [lane_mul_const_of_no_carry 44 1000200 81 src (fun j hj => (hsrc_lt j hj).trans (by decide)) k hk]
      exact hsrc_lt k hk)
    (fun k hk => by
      change lane 44 (554784 * ev) k < 2 ^ 43
      rw [lane_mul_const_of_no_carry 44 554784 81 ev (fun j hj => (hev_lt j hj).trans (by decide)) k hk]
      exact hev_lt k hk)
    (hchk p hp) i hi
  change lane 44 (1000200 * src) i ≤ lane 44 (554784 * ev) i at hswar
  rw [lane_mul_const_of_no_carry 44 1000200 81 src (fun j hj => (hsrc_lt j hj).trans (by decide)) i hi,
    lane_mul_const_of_no_carry 44 554784 81 ev (fun j hj => (hev_lt j hj).trans (by decide)) i hi,
    lane_unpack19_81 _ i hi, lane_evenWin19 tblDst 729 0 _ i (by decide) hi] at hswar
  have hidx : 0 * 81 + ((162 * p + dr) % 59049 + 2 * i) % (81 * 729) = (2 * t + dr) % 59049 := by
    rw [zero_mul, zero_add, show 81 * 729 = 59049 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [hidx] at hswar
  exact hswar

private lemma split12_decode {tblSrc tblEv tblO0 tblO1 tblO2 : ChunkTree} {dr d0 d1 d2 : ℕ}
    (hchk : ∀ p < 729, checkSplit12Chunk tblSrc tblEv tblO0 tblO1 tblO2 dr d0 d1 d2 p = true)
    {t : ℕ} (ht : t < 59049) {j : ℕ} (hj : j < 3) :
    1000200 * evalTree19 tblSrc t ≤
      554784 * evalTree19 tblEv ((2 * t + dr) % 59049) +
      1411489 * (match t % 3 with
        | 0 => evalTree19 tblO0 (j * 19683 + (2 * (t / 3) + d0) % 19683)
        | 1 => evalTree19 tblO1 (j * 19683 + (2 * (t / 3) + d1) % 19683)
        | _ => evalTree19 tblO2 (j * 19683 + (2 * (t / 3) + d2) % 19683)) := by
  set p := t / 81
  set i := t % 81
  set m := i / 3
  set u := i % 3
  have hp : p < 729 := by dsimp [p]; omega
  have hi : i < 81 := Nat.mod_lt t (by decide)
  have hm : m < 27 := by dsimp [m]; omega
  have hu : u < 3 := Nat.mod_lt i (by decide)
  have ht_eq : t = 81 * p + (3 * m + u) := by
    have h1 := Nat.div_add_mod t 81; have h2 := Nat.div_add_mod i 3; omega
  have ht_mod3 : t % 3 = u := by omega
  have ht_div3 : t / 3 = 27 * p + m := by omega
  have hspec := hchk p hp
  dsimp only [checkSplit12Chunk] at hspec
  simp only [Bool.and_eq_true] at hspec
  let src := unpack19_81 (tblSrc.get p)
  let ev := evenWin19 tblEv 729 0 ((162 * p + dr) % 59049)
  -- Helper decoding a single `swarLe27` check at offset `u` and lift `j`!
  have decode_one : ∀ (tblO : ChunkTree) (du : ℕ),
      swarLe27
        (Nat.mul 1000200 (mod3_27 (Nat.shiftRight src (44 * u))))
        (Nat.add (Nat.mul 554784 (mod3_27 (Nat.shiftRight ev (44 * u))))
          (Nat.mul 1411489 (evenWin19 tblO 243 (j * 243) ((54 * p + du) % 19683)))) = true →
      1000200 * evalTree19 tblSrc t ≤
        554784 * evalTree19 tblEv ((2 * t + dr) % 59049) +
        1411489 * evalTree19 tblO (j * 19683 + (2 * (t / 3) + du) % 19683) := by
    intro tblO du hle
    let lhs_v := mod3_27 (Nat.shiftRight src (44 * u))
    let ev_v := mod3_27 (Nat.shiftRight ev (44 * u))
    let odd_v := evenWin19 tblO 243 (j * 243) ((54 * p + du) % 19683)
    have h_lhs_lane : ∀ k < 27, lane 44 lhs_v k = evalTree19 tblSrc (81 * p + (3 * k + u)) := by
      intro k hk
      dsimp [lhs_v, src, evalTree19]
      rw [lane_mod3_27 _ k hk]
      rw [lane_shiftRight_lanes, lane_unpack19_81 _ _ (by omega)]
      have hd : (81 * p + (3 * k + u)) / 81 = p := by
        rw [Nat.mul_add_div (by decide : 0 < 81), Nat.div_eq_of_lt (by omega), add_zero]
      have hmo : (81 * p + (3 * k + u)) % 81 = 3 * k + u := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hd, hmo, Nat.add_comm u (3 * k)]
    have h_ev_lane : ∀ k < 27,
        lane 44 ev_v k = evalTree19 tblEv ((2 * (81 * p + (3 * k + u)) + dr) % 59049) := by
      intro k hk
      dsimp [ev_v, ev]
      rw [lane_mod3_27 _ k hk]
      rw [lane_shiftRight_lanes, lane_evenWin19 tblEv 729 0 _ _ (by decide) (by omega)]
      congr 1
      rw [zero_mul, zero_add, show 81 * 729 = 59049 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have h_odd_lane : ∀ k < 27,
        lane 44 odd_v k = evalTree19 tblO (j * 19683 + (2 * (27 * p + k) + du) % 19683) := by
      intro k hk
      dsimp [odd_v]
      rw [lane_evenWin19 tblO 243 (j * 243) _ k (by decide) (by omega)]
      congr 1
      rw [show j * 243 * 81 = j * 19683 by ring, show 81 * 243 = 19683 by decide,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; congr 1; omega
    have hL_lt : ∀ k < 27, 1000200 * lane 44 lhs_v k < 2 ^ 43 := fun k hk => by
      rw [h_lhs_lane k hk]
      exact (Nat.mul_lt_mul_of_pos_left (evalTree19_lt tblSrc _) (by decide)).trans (by decide)
    have hE_lt : ∀ k < 27, 554784 * lane 44 ev_v k < 2 ^ 42 := fun k hk => by
      rw [h_ev_lane k hk]
      exact (Nat.mul_lt_mul_of_pos_left (evalTree19_lt tblEv _) (by decide)).trans (by decide)
    have hO_lt : ∀ k < 27, 1411489 * lane 44 odd_v k < 2 ^ 42 := fun k hk => by
      rw [h_odd_lane k hk]
      exact (Nat.mul_lt_mul_of_pos_left (evalTree19_lt tblO _) (by decide)).trans (by decide)
    have hR_add : ∀ k < 27,
        lane 44 (554784 * ev_v) k + lane 44 (1411489 * odd_v) k < 2 ^ 43 := fun k hk => by
      rw [lane_mul_const_of_no_carry 44 554784 27 ev_v (fun r hr => (hE_lt r hr).trans (by decide)) k hk,
        lane_mul_const_of_no_carry 44 1411489 27 odd_v (fun r hr => (hO_lt r hr).trans (by decide)) k hk]
      have := hE_lt k hk; have := hO_lt k hk; omega
    have hswar := swarLe27_sound
      (fun k hk => by
        rw [show Nat.mul 1000200 lhs_v = 1000200 * lhs_v from rfl,
          lane_mul_const_of_no_carry 44 1000200 27 lhs_v (fun r hr => (hL_lt r hr).trans (by decide)) k hk]
        exact hL_lt k hk)
      (fun k hk => by
        change lane 44 (554784 * ev_v + 1411489 * odd_v) k < 2 ^ 43
        rw [lane_add_of_no_carry 44 27 _ _ (fun r hr => (hR_add r hr).trans (by decide)) k hk]
        exact hR_add k hk)
      hle m hm
    change lane 44 (1000200 * lhs_v) m ≤ lane 44 (554784 * ev_v + 1411489 * odd_v) m at hswar
    rw [lane_mul_const_of_no_carry 44 1000200 27 lhs_v (fun r hr => (hL_lt r hr).trans (by decide)) m hm,
      lane_add_of_no_carry 44 27 _ _ (fun r hr => (hR_add r hr).trans (by decide)) m hm,
      lane_mul_const_of_no_carry 44 554784 27 ev_v (fun r hr => (hE_lt r hr).trans (by decide)) m hm,
      lane_mul_const_of_no_carry 44 1411489 27 odd_v (fun r hr => (hO_lt r hr).trans (by decide)) m hm,
      h_lhs_lane m hm, h_ev_lane m hm, h_odd_lane m hm, ← ht_eq, ← ht_div3] at hswar
    exact hswar
  rw [ht_mod3]
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with hu0 | hu1 | hu2
  · rw [hu0] at decode_one ⊢
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact decode_one tblO0 d0 hspec.1.1.1.1
    · exact decode_one tblO0 d0 hspec.1.1.1.2
    · exact decode_one tblO0 d0 hspec.1.1.2
  · rw [hu1] at decode_one ⊢
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact decode_one tblO1 d1 hspec.1.2.1.1
    · exact decode_one tblO1 d1 hspec.1.2.1.2
    · exact decode_one tblO1 d1 hspec.1.2.2
  · rw [hu2] at decode_one ⊢
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact decode_one tblO2 d2 hspec.2.1.1
    · exact decode_one tblO2 d2 hspec.2.1.2
    · exact decode_one tblO2 d2 hspec.2.2

private lemma two_mul_decomp {c r : ℕ} (_hc : c < 531441) (hr : c % 9 = r) :
    (2 * c) % 531441 = 9 * ((2 * (c / 9) + (2 * r) / 9) % 59049) + (2 * r) % 9 := by
  have h1 : c = 9 * (c / 9) + r := by omega
  omega

theorem cert531441_nonsplit_ineq {c : ℕ} (hc : c < 531441) (h3 : c % 3 ≠ 0)
    (hs : isSplit c = false) :
    1000200 * cert531441 c ≤ 554784 * cert531441 (2 * c) := by
  have hnot : c % 9 ≠ 2 ∧ c % 9 ≠ 8 := by
    constructor <;> intro h <;>
      (have : isSplit c = true := by rw [isSplit_iff]; omega) <;> rw [this] at hs <;> cases hs
  have hr : c % 9 = 1 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 := by omega
  have ht : c / 9 < 59049 := by omega
  rcases hr with h | h | h | h
  · have h2 := two_mul_decomp hc h
    have hgc : cert531441 c = evalTree19 tbl12_1 (c / 9) := by
      dsimp only [cert531441]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert531441 (2 * c) = evalTree19 tbl12_2 ((2 * (c / 9) + 0) % 59049) := by
      dsimp only [cert531441]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit12_decode nonsplit12_1 ht
  · have h2 := two_mul_decomp hc h
    have hgc : cert531441 c = evalTree19 tbl12_4 (c / 9) := by
      dsimp only [cert531441]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert531441 (2 * c) = evalTree19 tbl12_8 ((2 * (c / 9) + 0) % 59049) := by
      dsimp only [cert531441]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit12_decode nonsplit12_4 ht
  · have h2 := two_mul_decomp hc h
    have hgc : cert531441 c = evalTree19 tbl12_5 (c / 9) := by
      dsimp only [cert531441]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert531441 (2 * c) = evalTree19 tbl12_1 ((2 * (c / 9) + 1) % 59049) := by
      dsimp only [cert531441]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit12_decode nonsplit12_5 ht
  · have h2 := two_mul_decomp hc h
    have hgc : cert531441 c = evalTree19 tbl12_7 (c / 9) := by
      dsimp only [cert531441]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert531441 (2 * c) = evalTree19 tbl12_5 ((2 * (c / 9) + 1) % 59049) := by
      dsimp only [cert531441]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit12_decode nonsplit12_7 ht

theorem cert531441_split_ineq {c : ℕ} (hc : c < 531441) (hs : isSplit c = true) {j : ℕ} (hj : j < 3) :
    1000200 * cert531441 c ≤
      554784 * cert531441 (2 * c) +
      1411489 * cert531441 (((2 * c - 1) / 3) % 177147 + j * 177147) := by
  rw [isSplit_iff] at hs
  have ht : c / 9 < 59049 := by omega
  have hlift_lt : ((2 * c - 1) / 3) % 177147 + j * 177147 < 531441 := by omega
  rcases hs with h | h
  · have h2 := two_mul_decomp hc h
    have hgc : cert531441 c = evalTree19 tbl12_2 (c / 9) := by
      dsimp only [cert531441]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert531441 (2 * c) = evalTree19 tbl12_4 ((2 * (c / 9) + 0) % 59049) := by
      dsimp only [cert531441]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    have hdec := split12_decode split12_2 ht hj
    rw [hgc, hg2]
    have hgo : cert531441 (((2 * c - 1) / 3) % 177147 + j * 177147) =
        match (c / 9) % 3 with
        | 0 => evalTree19 tbl12_1 (j * 19683 + (2 * ((c / 9) / 3) + 0) % 19683)
        | 1 => evalTree19 tbl12_7 (j * 19683 + (2 * ((c / 9) / 3) + 0) % 19683)
        | _ => evalTree19 tbl12_4 (j * 19683 + (2 * ((c / 9) / 3) + 1) % 19683) := by
      dsimp only [cert531441]
      rw [Nat.mod_eq_of_lt hlift_lt]
      rcases (show (c / 9) % 3 = 0 ∨ (c / 9) % 3 = 1 ∨ (c / 9) % 3 = 2 by omega) with hu | hu | hu
      · have hval : ((2 * c - 1) / 3) % 177147 + j * 177147 =
            9 * (j * 19683 + (2 * ((c / 9) / 3) + 0) % 19683) + 1 := by omega
        rw [hu, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      · have hval : ((2 * c - 1) / 3) % 177147 + j * 177147 =
            9 * (j * 19683 + (2 * ((c / 9) / 3) + 0) % 19683) + 7 := by omega
        rw [hu, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      · have hval : ((2 * c - 1) / 3) % 177147 + j * 177147 =
            9 * (j * 19683 + (2 * ((c / 9) / 3) + 1) % 19683) + 4 := by omega
        rw [hu, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgo]; exact hdec
  · have h2 := two_mul_decomp hc h
    have hgc : cert531441 c = evalTree19 tbl12_8 (c / 9) := by
      dsimp only [cert531441]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert531441 (2 * c) = evalTree19 tbl12_7 ((2 * (c / 9) + 1) % 59049) := by
      dsimp only [cert531441]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    have hdec := split12_decode split12_8 ht hj
    rw [hgc, hg2]
    have hgo : cert531441 (((2 * c - 1) / 3) % 177147 + j * 177147) =
        match (c / 9) % 3 with
        | 0 => evalTree19 tbl12_5 (j * 19683 + (2 * ((c / 9) / 3) + 0) % 19683)
        | 1 => evalTree19 tbl12_2 (j * 19683 + (2 * ((c / 9) / 3) + 1) % 19683)
        | _ => evalTree19 tbl12_8 (j * 19683 + (2 * ((c / 9) / 3) + 1) % 19683) := by
      dsimp only [cert531441]
      rw [Nat.mod_eq_of_lt hlift_lt]
      rcases (show (c / 9) % 3 = 0 ∨ (c / 9) % 3 = 1 ∨ (c / 9) % 3 = 2 by omega) with hu | hu | hu
      · have hval : ((2 * c - 1) / 3) % 177147 + j * 177147 =
            9 * (j * 19683 + (2 * ((c / 9) / 3) + 0) % 19683) + 5 := by omega
        rw [hu, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      · have hval : ((2 * c - 1) / 3) % 177147 + j * 177147 =
            9 * (j * 19683 + (2 * ((c / 9) / 3) + 1) % 19683) + 2 := by omega
        rw [hu, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      · have hval : ((2 * c - 1) / 3) % 177147 + j * 177147 =
            9 * (j * 19683 + (2 * ((c / 9) / 3) + 1) % 19683) + 8 := by omega
        rw [hu, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgo]; exact hdec

/-! ## Section 3: Unconditional `2s = 17/20 = 0.85` All-Scale Density on `3x + 1` and `3x - 1` -/

private lemma ae_85_le : (554784 : ℝ) / 1000000 ≤ (2 : ℝ) ^ (-(2 * ((17 : ℝ) / 40))) := by
  have h20 : ((554784 : ℝ) / 1000000) ^ (20 : ℕ) ≤
      ((2 : ℝ) ^ (-(2 * ((17 : ℝ) / 40)))) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(2 * ((17 : ℝ) / 40)) * (20 : ℕ) = -((17 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * ((17 : ℝ) / 40))) := by positivity
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt hpos (by norm_num : 20 ≠ 0)
  linarith

private lemma ao_85_le : (1411489 : ℝ) / 1000000 ≤ ((3 : ℝ) / 2) ^ (2 * ((17 : ℝ) / 40)) := by
  have h20 : ((1411489 : ℝ) / 1000000) ^ (20 : ℕ) ≤
      (((3 : ℝ) / 2) ^ (2 * ((17 : ℝ) / 40))) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ _) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hexp : 2 * ((17 : ℝ) / 40) * (20 : ℕ) = ((17 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have hpos : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ (2 * ((17 : ℝ) / 40)) := by positivity
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt hpos (by norm_num : 20 ≠ 0)
  linarith

theorem wiredResistance_17_40_uniform :
    ∃ C_max : ℝ, 0 < C_max ∧
      ∀ (m N : ℕ), 0 < m → m % 3 ≠ 0 →
        wiredResistance (17 / 40) m N ≤ C_max * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
  refine wiredResistance_le_of_linear_subeigenfunction (M := 531441) (by decide) (by decide)
    (s := 17 / 40) (ae := 554784 / 1000000) (ao := 1411489 / 1000000) (lam := 1000200 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa [neg_mul] using ae_85_le) ao_85_le
    (fun x => (cert531441 x : ℝ))
    (fun x => by simp [cert531441_mod])
    (fun c hc h3 => by exact_mod_cast cert531441_pos hc h3)
    (fun c hc hs j hj => ?_) (fun c hc h3 hs => ?_)
  · have hnat := cert531441_split_ineq hc hs hj
    have hR : (1000200 : ℝ) * (cert531441 c : ℝ) ≤
        (554784 : ℝ) * (cert531441 (2 * c) : ℝ) +
        (1411489 : ℝ) * (cert531441 (((2 * c - 1) / 3) % 177147 + j * 177147) : ℝ) := by
      exact_mod_cast hnat
    have hdiv : (531441 : ℕ) / 3 = 177147 := by decide
    rw [hdiv]
    linarith
  · have hnat := cert531441_nonsplit_ineq hc h3 hs
    have hR : (1000200 : ℝ) * (cert531441 c : ℝ) ≤ (554784 : ℝ) * (cert531441 (2 * c) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- **Unconditional `ζ_{C(n)}(17/20) = ∞` on literal `Collatz.step` (`0.85 > 0.84` Krasikov–Lagarias):**
For EVERY positive integer `n`, the component zeta series at `2s = 17/20 = 0.85` diverges. -/
theorem collatz_component_zeta_diverges_85 {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun m : CollatzComponent n => (m.1 : ℝ) ^ (-(17 : ℝ) / 20)) := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc⟩ := exists_acyclic_threeFree_root hn
  obtain ⟨C_max, hC_pos, hR⟩ := wiredResistance_17_40_uniform
  have hdiv := not_summable_of_uniform_resistance_bound (s := 17 / 40) hrpos hr3 hrC hacyc
    (C₀ := C_max * (r₀ : ℝ) ^ (2 * ((17 : ℝ) / 40))) (by positivity) (fun N => hR r₀ N hrpos hr3)
  simpa [show -(2 * ((17 : ℝ) / 40)) = -(17 : ℝ) / 20 by ring] using hdiv.2

private theorem treeHyp_pos85 : TreeHyp Collatz.shortcutStep isSplit oddChild where
  two_step := fun m => by rw [Collatz.shortcutStep_of_even ⟨m, by omega⟩]; omega
  odd_pos := fun hs => (oddChild_spec hs).1
  odd_odd := fun hs => (oddChild_spec hs).2.1
  odd_mod3 := fun hs => (oddChild_spec hs).2.2.1
  odd_step := fun hs => (oddChild_spec hs).2.2.2.1
  odd_le_two := fun hs => by unfold oddChild; omega

private theorem wiredRes_eq_wiredResistance85 (s : ℝ) (m N : ℕ) :
    wiredRes isSplit oddChild s m N = wiredResistance s m N := by
  induction N generalizing m with
  | zero => rfl
  | succ N ih => unfold wiredRes wiredResistance; rw [ih (2 * m), ih (oddChild m)]

open Classical in
/-- **Unconditional All-Scale Dyadic-Shell Harmonic Bound at `2s = 17/20 = 0.85` on `3x + 1`:**
For EVERY `n > 0`, `∑_{j ∈ J} 2^{(17/20) j} / |CollatzComponent n ∩ (2^j, 2^{j+1}]| ≤ C₀`. -/
theorem collatz_dyadic_shell_harmonic_bound_85 {n : ℕ} (hn : 0 < n) :
    ∃ (r₀ : ℕ) (C₀ : ℝ), 0 < r₀ ∧ 0 < C₀ ∧
      (∀ j : ℕ, r₀ ≤ 2 ^ j →
        0 < ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ CollatzComponent n)).card) ∧
      (∀ J : Finset ℕ, (∀ j ∈ J, r₀ ≤ 2 ^ j) →
        ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ ((17 : ℝ) / 20) /
          (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ CollatzComponent n)).card : ℝ) ≤ C₀) := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc⟩ := exists_acyclic_threeFree_root hn
  obtain ⟨C_max, hC_pos, hR⟩ := wiredResistance_17_40_uniform
  let C₀ : ℝ := C_max * (r₀ : ℝ) ^ (2 * ((17 : ℝ) / 40))
  have hC₀ : 0 < C₀ := by positivity
  have hR_bound : ∀ N : ℕ, wiredRes isSplit oddChild (17 / 40) r₀ N ≤ C₀ := fun N => by
    rw [wiredRes_eq_wiredResistance85]
    exact hR r₀ N hrpos hr3
  have hComp : ∀ v d : ℕ, 0 < v → Collatz.shortcutStep^[d] v = r₀ → v ∈ CollatzComponent n :=
    fun v d hvp hTd => mem_collatzComponent_of_shortcutStep_iter hvp (hTd.symm ▸ hrC)
  refine ⟨r₀, C₀, hrpos, hC₀, ?_, ?_⟩
  · intro j hj
    let N : ℕ := 2 ^ (j + 1)
    have hXN : 2 ^ j < N := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)
    have hexit := allPathsExit_of_lt treeHyp_pos85 hrpos hacyc hXN
    have hflow1 := sum_optFlow_firstCross_eq_one treeHyp_pos85 (17 / 40) hrpos hr3 hacyc hexit
    have hF_ne : (firstCross isSplit oddChild (2 ^ j) r₀ N).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hflow1
      norm_num at hflow1
    obtain ⟨v, hv⟩ := hF_ne
    have hv_tree := firstCross_subset_treeNodes (split := isSplit) (oddC := oddChild) (2 ^ j) r₀ N hv
    obtain ⟨hvp, _, d, _, hTd⟩ := treeNodes_mem_spec treeHyp_pos85 hrpos hr3 hv_tree
    obtain ⟨hgt, hle⟩ := firstCross_mem_dyadic treeHyp_pos85 hj hv
    refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, ?_⟩, hComp v d hvp hTd⟩⟩
    rwa [pow_succ']
  · intro J hJ
    have hmain := dyadic_cut_harmonic_sum_le treeHyp_pos85 (Comp := CollatzComponent n)
      (s := 17 / 40) (C₀ := C₀) hrpos hr3 (by norm_num) hacyc hComp hR_bound J hJ
    simpa [show 2 * ((17 : ℝ) / 40) = (17 : ℝ) / 20 by ring] using hmain

open Classical in
/-- **Unconditional All-Scale Dyadic Shell & Counting Growth (`|C(n) ∩ [1, x]| / x^{17/20} → +∞`):**
For EVERY positive integer `n`, BOTH its dyadic shells `(2^j, 2^{j+1}]` AND its cumulative count
`[1, x]` grow strictly faster than `2^{(17/20) j}` and `x^{17/20}` (`0.85`) at ALL scales! -/
theorem collatz_all_scale_density_85 {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j : ℕ =>
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ CollatzComponent n)).card : ℝ) /
          ((2 ^ j : ℕ) : ℝ) ^ ((17 : ℝ) / 20)) atTop atTop ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ CollatzComponent n)).card : ℝ) /
          x ^ ((17 : ℝ) / 20)) atTop atTop := by
  obtain ⟨r₀, C₀, hrpos, _, hpos, hsum⟩ := collatz_dyadic_shell_harmonic_bound_85 hn
  let j₀ : ℕ := Nat.log 2 r₀ + 1
  have hj₀ : ∀ j : ℕ, j₀ ≤ j → r₀ ≤ 2 ^ j := by
    intro j hj
    have h1 : r₀ < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r₀
    have h2 : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  exact shell_and_count_tendsto_atTop (Comp := CollatzComponent n) (β := 17 / 20) (C₀ := C₀) (j₀ := j₀)
    (by norm_num) (fun J hJ => hsum J (fun j hj => hj₀ j (hJ j hj)))
    (fun j hj => hpos j (hj₀ j hj))

/-! ### Algebraic mirror transport of `cert531441` to `3x - 1` (`NegCollatzZeta`) -/

/-- Mirrored mod-`531,441` sub-eigenfunction `g⁻(x) = cert531441((-x) mod 531441)`. -/
def cert531441Neg (x : ℕ) : ℕ :=
  cert531441 ((531441 - x % 531441) % 531441)

lemma cert531441Neg_mod (x : ℕ) : cert531441Neg (x % 531441) = cert531441Neg x := by
  simp [cert531441Neg]

lemma cert531441Neg_pos {c : ℕ} (hc : c < 531441) (h3 : c % 3 ≠ 0) : 0 < cert531441Neg c := by
  unfold cert531441Neg
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  exact cert531441_pos (by omega) (by omega)

lemma oddChildNeg_mod_lift_531441 {m : ℕ} (hs : isSplitNeg m = true) :
    ∃ j < 3, oddChildNeg m % 531441 = ((2 * (m % 531441) + 1) / 3) % 177147 + j * 177147 := by
  rw [isSplitNeg_iff] at hs
  have hdiv : 3 * oddChildNeg m = 2 * m + 1 := by unfold oddChildNeg; omega
  have hdivc : 3 * ((2 * (m % 531441) + 1) / 3) = 2 * (m % 531441) + 1 := by omega
  have hq : m = 531441 * (m / 531441) + m % 531441 := (Nat.div_add_mod m 531441).symm
  have hdiff : oddChildNeg m = 354294 * (m / 531441) + (2 * (m % 531441) + 1) / 3 := by omega
  have hmod : oddChildNeg m % 177147 = ((2 * (m % 531441) + 1) / 3) % 177147 := by
    rw [hdiff, show 354294 * (m / 531441) = 177147 * (2 * (m / 531441)) by omega, Nat.mul_add_mod]
  refine ⟨(oddChildNeg m % 531441) / 177147, by omega, ?_⟩
  have h1 : oddChildNeg m % 531441 =
      (oddChildNeg m % 531441) % 177147 + ((oddChildNeg m % 531441) / 177147) * 177147 := by omega
  have h2 : (oddChildNeg m % 531441) % 177147 = oddChildNeg m % 177147 :=
    Nat.mod_mod_of_dvd _ (by decide)
  conv_lhs => rw [h1, h2, hmod]

lemma cert531441Neg_split_ineq {c : ℕ} (hc : c < 531441) (hs : isSplitNeg c = true)
    {j : ℕ} (hj : j < 3) :
    1000100 * cert531441Neg c ≤
      554784 * cert531441Neg (2 * c) +
      1411348 * cert531441Neg (((2 * c + 1) / 3) % 177147 + j * 177147) := by
  rw [isSplitNeg_iff] at hs
  let c' : ℕ := 531441 - c
  have hc'_lt : c' < 531441 := by omega
  have hs' : isSplit c' = true := by rw [isSplit_iff]; omega
  have h_gc : cert531441Neg c = cert531441 c' := by
    unfold cert531441Neg; rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'_lt]
  have h_g2c : cert531441Neg (2 * c) = cert531441 (2 * c') := by
    unfold cert531441Neg; rw [← cert531441_mod (2 * c')]; congr 1; omega
  have hlift_map : ∃ j' < 3,
      (531441 - (((2 * c + 1) / 3) % 177147 + j * 177147) % 531441) % 531441 =
        ((2 * c' - 1) / 3) % 177147 + j' * 177147 := by
    have hlt : ((2 * c + 1) / 3) % 177147 + j * 177147 < 531441 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hnz : ((2 * c + 1) / 3) % 177147 ≠ 0 := by
      have : ((2 * c + 1) / 3) % 3 ≠ 0 := by omega
      omega
    have hpair : ((2 * c + 1) / 3) % 177147 + ((2 * c' - 1) / 3) % 177147 = 177147 := by omega
    refine ⟨2 - j, by omega, ?_⟩; omega
  obtain ⟨j', hj', hmap⟩ := hlift_map
  have h_go : cert531441Neg (((2 * c + 1) / 3) % 177147 + j * 177147) =
      cert531441 (((2 * c' - 1) / 3) % 177147 + j' * 177147) := by
    unfold cert531441Neg; rw [hmap]
  have hpos := cert531441_split_ineq hc'_lt hs' hj'
  rw [h_gc, h_g2c, h_go]
  -- 1411489 * 1000100 = 1,411,630,148,900 ≤ 1,411,630,269,600 = 1411348 * 1000200
  omega

lemma cert531441Neg_nonsplit_ineq {c : ℕ} (hc : c < 531441) (h3 : c % 3 ≠ 0)
    (hs : isSplitNeg c = false) :
    1000100 * cert531441Neg c ≤ 554784 * cert531441Neg (2 * c) := by
  let c' : ℕ := 531441 - c
  have hc'_lt : c' < 531441 := by omega
  have h3' : c' % 3 ≠ 0 := by omega
  have hs' : isSplit c' = false := by
    cases h : isSplit c' with
    | false => rfl
    | true =>
      rw [isSplit_iff] at h
      have : isSplitNeg c = true := by rw [isSplitNeg_iff]; omega
      rw [this] at hs; cases hs
  have h_gc : cert531441Neg c = cert531441 c' := by
    unfold cert531441Neg; rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'_lt]
  have h_g2c : cert531441Neg (2 * c) = cert531441 (2 * c') := by
    unfold cert531441Neg; rw [← cert531441_mod (2 * c')]; congr 1; omega
  have hpos := cert531441_nonsplit_ineq hc'_lt h3' hs'
  rw [h_gc, h_g2c]; omega

private lemma ao_neg_85_le : (1411348 : ℝ) / 1000000 ≤ ((30000 : ℝ) / 20001) ^ ((17 : ℝ) / 20) := by
  have h20 : ((1411348 : ℝ) / 1000000) ^ (20 : ℕ) ≤
      (((30000 : ℝ) / 20001) ^ ((17 : ℝ) / 20)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast (((30000 : ℝ) / 20001) ^ _) 20,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 30000 / 20001)]
    have hexp : ((17 : ℝ) / 20) * (20 : ℕ) = ((17 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have hpos : (0 : ℝ) ≤ ((30000 : ℝ) / 20001) ^ ((17 : ℝ) / 20) := by positivity
  by_contra hlt; push Not at hlt
  have := pow_lt_pow_left₀ hlt hpos (by norm_num : 20 ≠ 0)
  linarith

theorem wiredResistanceNeg_17_40_of_high_backward {r₀ : ℕ}
    (hr : 0 < r₀) (h3 : r₀ % 3 ≠ 0)
    (hhigh : ∀ v k : ℕ, shortcutNeg^[k] v = r₀ → 10000 ≤ v) :
    ∃ C_max : ℝ, 0 < C_max ∧
      ∀ N : ℕ, wiredResistanceNeg (17 / 40) r₀ N ≤ C_max * (r₀ : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
  let g : ℕ → ℝ := fun x => (cert531441Neg x : ℝ)
  let ae : ℝ := 554784 / 1000000
  let ao : ℝ := 1411348 / 1000000
  let lam : ℝ := 1000100 / 1000000
  have hae_pos : 0 < ae := by norm_num [ae]
  have hao_pos : 0 < ao := by norm_num [ao]
  have hlam : 1 < lam := by norm_num [lam]
  have hg_pos_all : ∀ x : ℕ, x % 3 ≠ 0 → 0 < g x := fun x hx => by
    dsimp only [g]; rw [← cert531441Neg_mod]
    have hlt : x % 531441 < 531441 := Nat.mod_lt x (by decide)
    have hx3 : (x % 531441) % 3 ≠ 0 := by
      have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 531441); omega
    exact_mod_cast cert531441Neg_pos hlt hx3
  let active : Finset ℕ := (Finset.range 531441).filter (fun c => c % 3 ≠ 0)
  have hactive_ne : active.Nonempty := ⟨1, by simp [active]⟩
  obtain ⟨c_min, hc_min_mem, hc_min⟩ := active.exists_min_image g hactive_ne
  obtain ⟨c_max, hc_max_mem, hc_max⟩ := active.exists_max_image g hactive_ne
  let g_min : ℝ := g c_min
  let g_max : ℝ := g c_max
  have hg_min_pos : 0 < g_min := hg_pos_all c_min (Finset.mem_filter.mp hc_min_mem).2
  have hg_max_pos : 0 < g_max := hg_pos_all c_max (Finset.mem_filter.mp hc_max_mem).2
  have hg_min_le : ∀ x : ℕ, x % 3 ≠ 0 → g_min ≤ g x := fun x hx => by
    have hmem : x % 531441 ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt x (by decide), by have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 531441); omega⟩
    have h1 : g_min ≤ g (x % 531441) := hc_min (x % 531441) hmem
    simpa only [g, cert531441Neg_mod] using h1
  have hg_le_max : ∀ x : ℕ, x % 3 ≠ 0 → g x ≤ g_max := fun x hx => by
    have hmem : x % 531441 ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt x (by decide), by have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 531441); omega⟩
    have h1 : g (x % 531441) ≤ g_max := hc_max (x % 531441) hmem
    simpa only [g, cert531441Neg_mod] using h1
  let ε : ℝ := min ((lam - 1) / (lam * g_max)) (1 / g_max)
  have hε_pos : 0 < ε := lt_min (div_pos (by linarith) (mul_pos (by linarith) hg_max_pos))
    (div_pos one_pos hg_max_pos)
  have hε_le1 : ε * g_max ≤ 1 := by
    have h1 : ε ≤ 1 / g_max := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 hg_max_pos.le
    rwa [one_div_mul_cancel hg_max_pos.ne'] at this
  have hε_le2 : 1 + lam * (ε * g_max) ≤ lam := by
    have h1 : ε ≤ (lam - 1) / (lam * g_max) := min_le_left _ _
    have hlam_pos : 0 < lam := by linarith
    have h2 : lam * g_max * ε ≤ lam - 1 := by
      have := mul_le_mul_of_nonneg_left h1 (mul_pos hlam_pos hg_max_pos).le
      rwa [mul_div_cancel₀ _ (mul_pos hlam_pos hg_max_pos).ne'] at this
    linarith
  let U (m : ℕ) : ℝ := (ε * g m)⁻¹
  have hU_pos : ∀ m, m % 3 ≠ 0 → 0 < U m := fun m hm => inv_pos.mpr (mul_pos hε_pos (hg_pos_all m hm))
  have hmain : ∀ (N m : ℕ), 0 < m → m % 3 ≠ 0 → (∃ k : ℕ, shortcutNeg^[k] m = r₀) →
      wiredResistanceNeg (17 / 40) m N ≤ U m * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
    intro N
    induction N with
    | zero =>
      intro m hm h3m _
      simp only [wiredResistanceNeg]
      have h1 : (1 : ℝ) ≤ U m := by
        rw [one_le_inv₀ (mul_pos hε_pos (hg_pos_all m h3m))]
        exact (mul_le_mul_of_nonneg_left (hg_le_max m h3m) hε_pos.le).trans hε_le1
      have hmp : (0 : ℝ) ≤ (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by positivity
      simpa using mul_le_mul_of_nonneg_right h1 hmp
    | succ N ih =>
      intro m hm h3m ⟨k, hmk⟩
      have hm10000 : 10000 ≤ m := hhigh m k hmk
      have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by positivity
      have h2m_reach : ∃ k', shortcutNeg^[k'] (2 * m) = r₀ := ⟨k + 1, by
        rw [Function.iterate_succ_apply, shortcutNeg_two_mul]; exact hmk⟩
      have h2m_le : wiredResistanceNeg (17 / 40) (2 * m) N ≤
          ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
        have h1 := ih (2 * m) (by omega) (by omega) h2m_reach
        have hscale : ((2 * m : ℕ) : ℝ) ^ (2 * ((17 : ℝ) / 40)) =
            (2 : ℝ) ^ (2 * ((17 : ℝ) / 40)) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
        have hae_inv : (2 : ℝ) ^ (2 * ((17 : ℝ) / 40)) ≤ ae⁻¹ := by
          rw [le_inv_comm₀ (by positivity) hae_pos]
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact ae_85_le
        calc wiredResistanceNeg (17 / 40) (2 * m) N
            ≤ U (2 * m) * ((2 * m : ℕ) : ℝ) ^ (2 * ((17 : ℝ) / 40)) := h1
          _ = (2 : ℝ) ^ (2 * ((17 : ℝ) / 40)) * (U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40))) := by
              rw [hscale]; ring
          _ ≤ ae⁻¹ * (U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40))) :=
              mul_le_mul_of_nonneg_right hae_inv (mul_pos (hU_pos (2 * m) (by omega)) hmp).le
          _ = ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by ring
      have hm_lt : m % 531441 < 531441 := Nat.mod_lt m (by decide)
      have hm3 : (m % 531441) % 3 ≠ 0 := by
        have := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 531441); omega
      simp only [wiredResistanceNeg]
      by_cases hs : isSplitNeg m = true
      · rw [if_pos hs]
        have hs_mod : isSplitNeg (m % 531441) = true := by
          rw [isSplitNeg_iff] at hs ⊢
          have := Nat.mod_mod_of_dvd m (by decide : 9 ∣ 531441); omega
        obtain ⟨hodd_pos, _, hodd3, hodd_step, _⟩ := oddChildNeg_spec hs
        have hodd_reach : ∃ k', shortcutNeg^[k'] (oddChildNeg m) = r₀ := ⟨k + 1, by
          rw [Function.iterate_succ_apply, hodd_step]; exact hmk⟩
        have hodd_le : wiredResistanceNeg (17 / 40) (oddChildNeg m) N ≤
            ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
          have h1 := ih (oddChildNeg m) hodd_pos hodd3 hodd_reach
          have hratio : (oddChildNeg m : ℝ) ≤ (20001 / 30000 : ℝ) * (m : ℝ) := by
            have h3o : 3 * oddChildNeg m = 2 * m + 1 := by
              rw [isSplitNeg_iff] at hs; unfold oddChildNeg; omega
            have h3oR : (3 : ℝ) * (oddChildNeg m : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast h3o
            have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10000
            linarith
          have hrpow : (oddChildNeg m : ℝ) ^ (2 * ((17 : ℝ) / 40)) ≤
              ((20001 / 30000 : ℝ) * (m : ℝ)) ^ (2 * ((17 : ℝ) / 40)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hratio (by norm_num)
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at hrpow
          have hao_inv : ((20001 / 30000 : ℝ)) ^ (2 * ((17 : ℝ) / 40)) ≤ ao⁻¹ := by
            rw [le_inv_comm₀ (by positivity) hao_pos]
            have hinv : ((20001 / 30000 : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹ =
                ((30000 : ℝ) / 20001) ^ ((17 : ℝ) / 20) := by
              rw [← Real.inv_rpow (by norm_num), show ((20001 : ℝ) / 30000)⁻¹ = 30000 / 20001 by norm_num,
                show 2 * ((17 : ℝ) / 40) = 17 / 20 by ring]
            rw [hinv]; exact ao_neg_85_le
          calc wiredResistanceNeg (17 / 40) (oddChildNeg m) N
              ≤ U (oddChildNeg m) * (oddChildNeg m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := h1
            _ ≤ U (oddChildNeg m) * (((20001 / 30000 : ℝ)) ^ (2 * ((17 : ℝ) / 40)) *
                  (m : ℝ) ^ (2 * ((17 : ℝ) / 40))) :=
                mul_le_mul_of_nonneg_left hrpow (hU_pos _ hodd3).le
            _ = ((20001 / 30000 : ℝ)) ^ (2 * ((17 : ℝ) / 40)) *
                  (U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40))) := by ring
            _ ≤ ao⁻¹ * (U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40))) :=
                mul_le_mul_of_nonneg_right hao_inv (mul_pos (hU_pos _ hodd3) hmp).le
            _ = ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by ring
        obtain ⟨j, hj, hlift⟩ := oddChildNeg_mod_lift_531441 hs
        have hnat := cert531441Neg_split_ineq hm_lt hs_mod hj
        have heig : lam * g m ≤ ae * g (2 * m) + ao * g (oddChildNeg m) := by
          have hR : (1000100 : ℝ) * g (m % 531441) ≤
              (554784 : ℝ) * g (2 * (m % 531441)) +
              (1411348 : ℝ) * g (((2 * (m % 531441) + 1) / 3) % 177147 + j * 177147) := by
            dsimp only [g]; exact_mod_cast hnat
          have hg1 : g (m % 531441) = g m := by simp [g, cert531441Neg_mod]
          have hg2 : g (2 * (m % 531441)) = g (2 * m) := by
            dsimp only [g]; rw [← cert531441Neg_mod (2 * (m % 531441)), ← cert531441Neg_mod (2 * m)]
            congr 1; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hg3 : g (((2 * (m % 531441) + 1) / 3) % 177147 + j * 177147) = g (oddChildNeg m) := by
            dsimp only [g]; rw [← hlift, cert531441Neg_mod]
          rw [hg1, hg2, hg3] at hR; dsimp only [lam, ae, ao]; linarith
        have hU_step : 1 + ((ae⁻¹ * U (2 * m))⁻¹ + (ao⁻¹ * U (oddChildNeg m))⁻¹)⁻¹ ≤ U m := by
          have h1 : (ae⁻¹ * U (2 * m))⁻¹ + (ao⁻¹ * U (oddChildNeg m))⁻¹ =
              ε * (ae * g (2 * m) + ao * g (oddChildNeg m)) := by
            dsimp only [U]; rw [mul_inv, inv_inv, inv_inv, mul_inv, inv_inv, inv_inv]; ring
          rw [h1]
          have hpar_le : (ε * (ae * g (2 * m) + ao * g (oddChildNeg m)))⁻¹ ≤ (lam * (ε * g m))⁻¹ := by
            apply inv_anti₀ (mul_pos (by linarith) (mul_pos hε_pos (hg_pos_all m h3m)))
            nlinarith
          have hlam_inv : 1 + (lam * (ε * g m))⁻¹ ≤ U m := by
            dsimp only [U]
            have hgm_pos : 0 < ε * g m := mul_pos hε_pos (hg_pos_all m h3m)
            have hle_gm : 1 + lam * (ε * g m) ≤ lam := by
              have := mul_le_mul_of_nonneg_left (hg_le_max m h3m) hε_pos.le
              nlinarith
            have hmul : (1 + (lam * (ε * g m))⁻¹) * (lam * (ε * g m)) ≤
                (ε * g m)⁻¹ * (lam * (ε * g m)) := by
              have hne1 : lam * (ε * g m) ≠ 0 := (mul_pos (by linarith) hgm_pos).ne'
              have hne2 : ε * g m ≠ 0 := hgm_pos.ne'
              have hL : (1 + (lam * (ε * g m))⁻¹) * (lam * (ε * g m)) = lam * (ε * g m) + 1 := by
                rw [add_mul, one_mul, inv_mul_cancel₀ hne1]
              have hR : (ε * g m)⁻¹ * (lam * (ε * g m)) = lam := by
                rw [mul_comm lam, ← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
              rw [hL, hR]; linarith
            exact le_of_mul_le_mul_right hmul (mul_pos (by linarith) hgm_pos)
          linarith
        have hpar_mono :
            ((wiredResistanceNeg (17 / 40) (2 * m) N)⁻¹ +
              (wiredResistanceNeg (17 / 40) (oddChildNeg m) N)⁻¹)⁻¹ ≤
            ((ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹ +
              (ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹)⁻¹ := by
          have hA : 0 < wiredResistanceNeg (17 / 40) (2 * m) N :=
            wiredResistanceNeg_pos (17 / 40) (by omega) (by omega) N
          have hB : 0 < wiredResistanceNeg (17 / 40) (oddChildNeg m) N :=
            wiredResistanceNeg_pos (17 / 40) hodd_pos hodd3 N
          have hA' : 0 < ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) :=
            mul_pos (mul_pos (inv_pos.mpr hae_pos) (hU_pos (2 * m) (by omega))) hmp
          have hB' : 0 < ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) :=
            mul_pos (mul_pos (inv_pos.mpr hao_pos) (hU_pos (oddChildNeg m) hodd3)) hmp
          exact inv_anti₀ (add_pos (inv_pos.mpr hA') (inv_pos.mpr hB'))
            (add_le_add (inv_anti₀ hA h2m_le) (inv_anti₀ hB hodd_le))
        have hpar_scale :
            ((ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹ +
              (ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹)⁻¹ =
            ((ae⁻¹ * U (2 * m))⁻¹ + (ao⁻¹ * U (oddChildNeg m))⁻¹)⁻¹ *
              (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by
          rw [mul_inv (ae⁻¹ * U (2 * m)), mul_inv (ao⁻¹ * U (oddChildNeg m)), ← add_mul, mul_inv, inv_inv]
        calc (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) +
              ((wiredResistanceNeg (17 / 40) (2 * m) N)⁻¹ +
                (wiredResistanceNeg (17 / 40) (oddChildNeg m) N)⁻¹)⁻¹
            ≤ (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) +
              ((ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹ +
                (ao⁻¹ * U (oddChildNeg m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)))⁻¹)⁻¹ := by linarith
          _ = (1 + ((ae⁻¹ * U (2 * m))⁻¹ + (ao⁻¹ * U (oddChildNeg m))⁻¹)⁻¹) *
              (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by rw [hpar_scale]; ring
          _ ≤ U m * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := mul_le_mul_of_nonneg_right hU_step hmp.le
      · rw [if_neg hs]
        have hs_mod : isSplitNeg (m % 531441) = false := by
          cases h : isSplitNeg (m % 531441) with
          | false => rfl
          | true =>
            rw [isSplitNeg_iff] at h
            have : isSplitNeg m = true := by
              rw [isSplitNeg_iff]
              have := Nat.mod_mod_of_dvd m (by decide : 9 ∣ 531441); omega
            exact (hs this).elim
        have hnat := cert531441Neg_nonsplit_ineq hm_lt hm3 hs_mod
        have heig : lam * g m ≤ ae * g (2 * m) := by
          have hR : (1000100 : ℝ) * g (m % 531441) ≤ (554784 : ℝ) * g (2 * (m % 531441)) := by
            dsimp only [g]; exact_mod_cast hnat
          have hg1 : g (m % 531441) = g m := by simp [g, cert531441Neg_mod]
          have hg2 : g (2 * (m % 531441)) = g (2 * m) := by
            dsimp only [g]; rw [← cert531441Neg_mod (2 * (m % 531441)), ← cert531441Neg_mod (2 * m)]
            congr 1; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [hg1, hg2] at hR; dsimp only [lam, ae]; linarith
        have hU_step : 1 + ae⁻¹ * U (2 * m) ≤ U m := by
          have h1 : ae⁻¹ * U (2 * m) = (ε * (ae * g (2 * m)))⁻¹ := by
            dsimp only [U]; rw [mul_inv, mul_inv, mul_inv]; ring
          rw [h1]
          have h2 : (ε * (ae * g (2 * m)))⁻¹ ≤ (lam * (ε * g m))⁻¹ := by
            apply inv_anti₀ (mul_pos (by linarith) (mul_pos hε_pos (hg_pos_all m h3m)))
            nlinarith
          have hlam_inv : 1 + (lam * (ε * g m))⁻¹ ≤ U m := by
            dsimp only [U]
            have hgm_pos : 0 < ε * g m := mul_pos hε_pos (hg_pos_all m h3m)
            have hle_gm : 1 + lam * (ε * g m) ≤ lam := by
              have := mul_le_mul_of_nonneg_left (hg_le_max m h3m) hε_pos.le
              nlinarith
            have hmul : (1 + (lam * (ε * g m))⁻¹) * (lam * (ε * g m)) ≤
                (ε * g m)⁻¹ * (lam * (ε * g m)) := by
              have hne1 : lam * (ε * g m) ≠ 0 := (mul_pos (by linarith) hgm_pos).ne'
              have hne2 : ε * g m ≠ 0 := hgm_pos.ne'
              have hL : (1 + (lam * (ε * g m))⁻¹) * (lam * (ε * g m)) = lam * (ε * g m) + 1 := by
                rw [add_mul, one_mul, inv_mul_cancel₀ hne1]
              have hR : (ε * g m)⁻¹ * (lam * (ε * g m)) = lam := by
                rw [mul_comm lam, ← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
              rw [hL, hR]; linarith
            exact le_of_mul_le_mul_right hmul (mul_pos (by linarith) hgm_pos)
          linarith
        calc (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) + wiredResistanceNeg (17 / 40) (2 * m) N
            ≤ (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) +
              ae⁻¹ * U (2 * m) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by linarith
          _ = (1 + ae⁻¹ * U (2 * m)) * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := by ring
          _ ≤ U m * (m : ℝ) ^ (2 * ((17 : ℝ) / 40)) := mul_le_mul_of_nonneg_right hU_step hmp.le
  refine ⟨U r₀, hU_pos r₀ h3, fun N => hmain N r₀ hr h3 ⟨0, rfl⟩⟩

private theorem treeHyp_neg85 : TreeHyp shortcutNeg isSplitNeg oddChildNeg where
  two_step := shortcutNeg_two_mul
  odd_pos := fun hs => (oddChildNeg_spec hs).1
  odd_odd := fun hs => (oddChildNeg_spec hs).2.1
  odd_mod3 := fun hs => (oddChildNeg_spec hs).2.2.1
  odd_step := fun hs => (oddChildNeg_spec hs).2.2.2.1
  odd_le_two := fun hs => by have := (oddChildNeg_spec hs).2.2.2.2; omega

private theorem wiredRes_eq_wiredResistanceNeg85 (s : ℝ) (m N : ℕ) :
    wiredRes isSplitNeg oddChildNeg s m N = wiredResistanceNeg s m N := by
  induction N generalizing m with
  | zero => rfl
  | succ N ih => unfold wiredRes wiredResistanceNeg; rw [ih (2 * m), ih (oddChildNeg m)]

/-- **Sign-blind mirror divergence (`3x - 1` at `2s = 17/20 = 0.85`):**
For EVERY positive integer `n`, the `3x - 1` component zeta diverges at `0.85`. -/
theorem negCollatz_component_zeta_diverges_85 {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun m : NegCollatzComponent n => (m.1 : ℝ) ^ (-(17 : ℝ) / 20)) := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc, hhigh⟩ := exists_high_acyclic_threeFree_root_neg hn 10000
  obtain ⟨C_max, hC_pos, hR⟩ := wiredResistanceNeg_17_40_of_high_backward hrpos hr3 hhigh
  have hdiv := not_summable_neg_of_uniform_resistance_bound (s := 17 / 40) hrpos hr3 hrC hacyc
    (C₀ := C_max * (r₀ : ℝ) ^ (2 * ((17 : ℝ) / 40))) (by positivity) hR
  simpa [show -(2 * ((17 : ℝ) / 40)) = -(17 : ℝ) / 20 by ring] using hdiv.2

open Classical in
/-- **Unconditional All-Scale `0.85` Density on `3x - 1` (including non-unit cycle components):**
For EVERY positive integer `n`, BOTH dyadic shells and cumulative counts of `NegCollatzComponent n`
grow strictly faster than `2^{(17/20) j}` and `x^{17/20}` at all scales. -/
theorem negCollatz_all_scale_density_85 {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j : ℕ =>
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ NegCollatzComponent n)).card : ℝ) /
          ((2 ^ j : ℕ) : ℝ) ^ ((17 : ℝ) / 20)) atTop atTop ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ NegCollatzComponent n)).card : ℝ) /
          x ^ ((17 : ℝ) / 20)) atTop atTop := by
  obtain ⟨r₀, hrpos, hr3, hrC, hacyc, hhigh⟩ := exists_high_acyclic_threeFree_root_neg hn 10000
  obtain ⟨C_max, hC_pos, hR⟩ := wiredResistanceNeg_17_40_of_high_backward hrpos hr3 hhigh
  let C₀ : ℝ := C_max * (r₀ : ℝ) ^ (2 * ((17 : ℝ) / 40))
  have hR_bound : ∀ N : ℕ, wiredRes isSplitNeg oddChildNeg (17 / 40) r₀ N ≤ C₀ := fun N => by
    rw [wiredRes_eq_wiredResistanceNeg85]
    exact hR N
  have hComp : ∀ v d : ℕ, 0 < v → shortcutNeg^[d] v = r₀ → v ∈ NegCollatzComponent n :=
    fun v d hvp hTd => mem_negCollatzComponent_of_shortcutNeg_iter hvp hrC hTd
  have hpos : ∀ j : ℕ, r₀ ≤ 2 ^ j →
      0 < ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ NegCollatzComponent n)).card := by
    intro j hj
    let N : ℕ := 2 ^ (j + 1)
    have hXN : 2 ^ j < N := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)
    have hexit := allPathsExit_of_lt treeHyp_neg85 hrpos hacyc hXN
    have hflow1 := sum_optFlow_firstCross_eq_one treeHyp_neg85 (17 / 40) hrpos hr3 hacyc hexit
    have hF_ne : (firstCross isSplitNeg oddChildNeg (2 ^ j) r₀ N).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hflow1
      norm_num at hflow1
    obtain ⟨v, hv⟩ := hF_ne
    have hv_tree := firstCross_subset_treeNodes (split := isSplitNeg) (oddC := oddChildNeg) (2 ^ j) r₀ N hv
    obtain ⟨hvp, _, d, _, hTd⟩ := treeNodes_mem_spec treeHyp_neg85 hrpos hr3 hv_tree
    obtain ⟨hgt, hle⟩ := firstCross_mem_dyadic treeHyp_neg85 hj hv
    refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, ?_⟩, hComp v d hvp hTd⟩⟩
    rwa [pow_succ']
  have hsum : ∀ J : Finset ℕ, (∀ j ∈ J, r₀ ≤ 2 ^ j) →
      ∑ j ∈ J, ((2 ^ j : ℕ) : ℝ) ^ ((17 : ℝ) / 20) /
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ NegCollatzComponent n)).card : ℝ) ≤ C₀ := by
    intro J hJ
    have hmain := dyadic_cut_harmonic_sum_le treeHyp_neg85 (Comp := NegCollatzComponent n)
      (s := 17 / 40) (C₀ := C₀) hrpos hr3 (by norm_num) hacyc hComp hR_bound J hJ
    simpa [show 2 * ((17 : ℝ) / 40) = (17 : ℝ) / 20 by ring] using hmain
  let j₀ : ℕ := Nat.log 2 r₀ + 1
  have hj₀ : ∀ j : ℕ, j₀ ≤ j → r₀ ≤ 2 ^ j := by
    intro j hj
    have h1 : r₀ < 2 ^ j₀ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r₀
    have h2 : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    omega
  exact shell_and_count_tendsto_atTop (Comp := NegCollatzComponent n) (β := 17 / 20) (C₀ := C₀) (j₀ := j₀)
    (by norm_num) (fun J hJ => hsum J (fun j hj => hj₀ j (hJ j hj)))
    (fun j hj => hpos j (hj₀ j hj))

open Classical in
/-- Explicit sign-blindness control at `0.85`: `C⁻(5)` is disjoint from `C⁻(1)` yet obeys
all-scale `0.85` shell and cumulative density growth. -/
theorem negCollatz_five_all_scale_density_85 :
    5 ∉ NegCollatzComponent 1 ∧
    Tendsto (fun x : ℝ =>
        (((Finset.Icc 1 (Nat.floor x)).filter (· ∈ NegCollatzComponent 5)).card : ℝ) /
          x ^ ((17 : ℝ) / 20)) atTop atTop :=
  ⟨negCollatz_five_not_in_one_component, (negCollatz_all_scale_density_85 (by decide)).2⟩

/-! ## Section 4: Exact Level-11 Impossibility Dual at `2s = 421/500 = 0.842` -/

/-- Exact `118,098`-state mod-`177,147` dual super-eigenfunction `h` proving impossibility at
level `k = 11` and `2s = 421/500 = 0.842`. -/
def cert177147Dual (x : ℕ) : ℕ :=
  let c := x % 177147
  let t := c / 9
  match c % 9 with
  | 1 => evalTree21 tbl11_1 t
  | 2 => evalTree21 tbl11_2 t
  | 4 => evalTree21 tbl11_4 t
  | 5 => evalTree21 tbl11_5 t
  | 7 => evalTree21 tbl11_7 t
  | 8 => evalTree21 tbl11_8 t
  | _ => 0

lemma cert177147Dual_mod (x : ℕ) : cert177147Dual (x % 177147) = cert177147Dual x := by
  simp [cert177147Dual]

private def checkPos11Chunk (tbl : ChunkTree) (p : ℕ) : Bool :=
  swarLe81 ones81 (unpack21_81 (tbl.get p))

private def checkNonSplit11Dual (tblSrc tblDst : ChunkTree) (dr p : ℕ) : Bool :=
  let lhs := Nat.add (Nat.mul 557870 (evenWin21 tblDst 243 0 (Nat.mod (Nat.add (Nat.mul 162 p) dr) 19683))) ones81
  let rhs := Nat.mul 1000000 (unpack21_81 (tblSrc.get p))
  swarLe81 lhs rhs

private def checkSplit11DualOne (src ev : ℕ) (tblO s0 s1 s2 : ChunkTree)
    (u du p : ℕ) : Bool :=
  let b0 := unpack19_81 (s0.get p)
  let b1 := unpack19_81 (s1.get p)
  let b2 := unpack19_81 (s2.get p)
  let hsum := Nat.beq (Nat.add (Nat.add b0 b1) b2) ones27
  let st := Nat.mod (Nat.add (Nat.mul 54 p) du) 6561
  let h0 := evenWin21 tblO 81 0 st
  let h1 := evenWin21 tblO 81 81 st
  let h2 := evenWin21 tblO 81 162 st
  let hp := pick3_27 b0 b1 b2 h0 h1 h2
  let lhs := Nat.add (Nat.add
    (Nat.mul 557870 (mod3_27 (Nat.shiftRight ev (Nat.mul 44 u))))
    (Nat.mul 1406919 hp)) ones27
  let rhs := Nat.mul 1000000 (mod3_27 (Nat.shiftRight src (Nat.mul 44 u)))
  hsum && swarLe27 lhs rhs

private def checkSplit11Dual (tblSrc tblEv tblO0 tblO1 tblO2
    s00 s01 s02 s10 s11 s12 s20 s21 s22 : ChunkTree)
    (dr d0 d1 d2 p : ℕ) : Bool :=
  let src := unpack21_81 (tblSrc.get p)
  let ev := evenWin21 tblEv 243 0 (Nat.mod (Nat.add (Nat.mul 162 p) dr) 19683)
  checkSplit11DualOne src ev tblO0 s00 s01 s02 0 d0 p &&
  checkSplit11DualOne src ev tblO1 s10 s11 s12 1 d1 p &&
  checkSplit11DualOne src ev tblO2 s20 s21 s22 2 d2 p

/-- Verify a Boolean predicate for all `p < 243` (`243 = 128 + 64 + 32 + 16 + 2 + 1`). -/
private theorem check243_sound (P : ℕ → Bool)
    (h0 : checkBin P 7 0 = true)
    (h1 : checkBin P 6 128 = true)
    (h2 : checkBin P 5 192 = true)
    (h3 : checkBin P 4 224 = true)
    (h4 : checkBin P 1 240 = true)
    (h5 : P 242 = true) :
    ∀ p < 243, P p = true := by
  intro p hp
  by_cases c0 : p < 128; · exact checkBin_sound P 7 0 h0 p (Nat.zero_le _) c0
  by_cases c1 : p < 192; · exact checkBin_sound P 6 128 h1 p (by omega) c1
  by_cases c2 : p < 224; · exact checkBin_sound P 5 192 h2 p (by omega) c2
  by_cases c3 : p < 240; · exact checkBin_sound P 4 224 h3 p (by omega) c3
  by_cases c4 : p < 242; · exact checkBin_sound P 1 240 h4 p (by omega) c4
  have hp242 : p = 242 := by omega
  subst hp242; exact h5

private lemma pos11_1 : ∀ p < 243, checkPos11Chunk tbl11_1 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma pos11_2 : ∀ p < 243, checkPos11Chunk tbl11_2 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma pos11_4 : ∀ p < 243, checkPos11Chunk tbl11_4 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma pos11_5 : ∀ p < 243, checkPos11Chunk tbl11_5 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma pos11_7 : ∀ p < 243, checkPos11Chunk tbl11_7 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma pos11_8 : ∀ p < 243, checkPos11Chunk tbl11_8 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl

private lemma nonsplit11_1 : ∀ p < 243, checkNonSplit11Dual tbl11_1 tbl11_2 0 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma nonsplit11_4 : ∀ p < 243, checkNonSplit11Dual tbl11_4 tbl11_8 0 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma nonsplit11_5 : ∀ p < 243, checkNonSplit11Dual tbl11_5 tbl11_1 1 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl
private lemma nonsplit11_7 : ∀ p < 243, checkNonSplit11Dual tbl11_7 tbl11_5 1 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl

private lemma split11_2 :
    ∀ p < 243, checkSplit11Dual tbl11_2 tbl11_4 tbl11_1 tbl11_7 tbl11_4
      sel11_2_0_0 sel11_2_0_1 sel11_2_0_2
      sel11_2_1_0 sel11_2_1_1 sel11_2_1_2
      sel11_2_2_0 sel11_2_2_1 sel11_2_2_2 0 0 0 1 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl

private lemma split11_8 :
    ∀ p < 243, checkSplit11Dual tbl11_8 tbl11_7 tbl11_5 tbl11_2 tbl11_8
      sel11_8_0_0 sel11_8_0_1 sel11_8_0_2
      sel11_8_1_0 sel11_8_1_1 sel11_8_1_2
      sel11_8_2_0 sel11_8_2_1 sel11_8_2_2 1 0 1 1 p = true :=
  check243_sound _ rfl rfl rfl rfl rfl rfl

private lemma evalTree21_pos_of_check {tbl : ChunkTree}
    (hchk : ∀ p < 243, checkPos11Chunk tbl p = true) {t : ℕ} (ht : t < 81 * 243) :
    0 < evalTree21 tbl t := by
  have hp : t / 81 < 243 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using ht)
  have hi : t % 81 < 81 := Nat.mod_lt t (by decide)
  have h1 := swarLe81_sound
    (fun k hk => by rw [ones81_eq, lane_mkMask_ones 44 81 k (by decide) hk]; decide)
    (fun k hk => by rw [lane_unpack21_81 _ k hk]; exact (lane_lt 21 _ _).trans (by decide))
    (hchk (t / 81) hp) (t % 81) hi
  rw [ones81_eq, lane_mkMask_ones 44 81 _ (by decide) hi, lane_unpack21_81 _ _ hi] at h1
  exact h1

theorem cert177147Dual_pos {c : ℕ} (hc : c < 177147) (h3 : c % 3 ≠ 0) : 0 < cert177147Dual c := by
  have ht : c / 9 < 81 * 243 := by omega
  have hr : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
  dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc]
  rcases hr with h | h | h | h | h | h <;> rw [h]
  · exact evalTree21_pos_of_check pos11_1 ht
  · exact evalTree21_pos_of_check pos11_2 ht
  · exact evalTree21_pos_of_check pos11_4 ht
  · exact evalTree21_pos_of_check pos11_5 ht
  · exact evalTree21_pos_of_check pos11_7 ht
  · exact evalTree21_pos_of_check pos11_8 ht

private lemma nonsplit11_decode {tblSrc tblDst : ChunkTree} {dr : ℕ}
    (hchk : ∀ p < 243, checkNonSplit11Dual tblSrc tblDst dr p = true)
    {t : ℕ} (ht : t < 19683) :
    557870 * evalTree21 tblDst ((2 * t + dr) % 19683) < 1000000 * evalTree21 tblSrc t := by
  set p := t / 81
  set i := t % 81
  have hp : p < 243 := by dsimp [p]; omega
  have hi : i < 81 := Nat.mod_lt t (by decide)
  have ht_eq : t = 81 * p + i := (Nat.div_add_mod t 81).symm
  let src := unpack21_81 (tblSrc.get p)
  let ev := evenWin21 tblDst 243 0 ((162 * p + dr) % 19683)
  have hev_lt : ∀ k < 81, 557870 * lane 44 ev k + 1 < 2 ^ 43 := fun k hk => by
    rw [lane_evenWin21 tblDst 243 0 _ k (by decide) hk]
    have hlt := evalTree21_lt tblDst (0 * 81 + ((162 * p + dr) % 19683 + 2 * k) % (81 * 243))
    omega
  have hsrc_lt : ∀ k < 81, 1000000 * lane 44 src k < 2 ^ 43 := fun k hk => by
    rw [lane_unpack21_81 _ k hk]; have := lane_lt 21 (tblSrc.get p) k; omega
  have hL_no : ∀ k < 81, lane 44 (557870 * ev) k + lane 44 ones81 k < 2 ^ 43 := fun k hk => by
    rw [lane_mul_const_of_no_carry 44 557870 81 ev (fun r hr => by have := hev_lt r hr; omega) k hk,
      ones81_eq, lane_mkMask_ones 44 81 k (by decide) hk]
    exact hev_lt k hk
  have hswar := swarLe81_sound
    (fun k hk => by
      change lane 44 (557870 * ev + ones81) k < 2 ^ 43
      rw [lane_add_of_no_carry 44 81 _ _ (fun r hr => (hL_no r hr).trans (by decide)) k hk]
      exact hL_no k hk)
    (fun k hk => by
      change lane 44 (1000000 * src) k < 2 ^ 43
      rw [lane_mul_const_of_no_carry 44 1000000 81 src (fun r hr => (hsrc_lt r hr).trans (by decide)) k hk]
      exact hsrc_lt k hk)
    (hchk p hp) i hi
  change lane 44 (557870 * ev + ones81) i ≤ lane 44 (1000000 * src) i at hswar
  rw [lane_add_of_no_carry 44 81 _ _ (fun r hr => (hL_no r hr).trans (by decide)) i hi,
    lane_mul_const_of_no_carry 44 557870 81 ev (fun r hr => by have := hev_lt r hr; omega) i hi,
    ones81_eq, lane_mkMask_ones 44 81 i (by decide) hi,
    lane_mul_const_of_no_carry 44 1000000 81 src (fun r hr => (hsrc_lt r hr).trans (by decide)) i hi,
    lane_unpack21_81 _ i hi, lane_evenWin21 tblDst 243 0 _ i (by decide) hi] at hswar
  have hidx : 0 * 81 + ((162 * p + dr) % 19683 + 2 * i) % (81 * 243) = (2 * t + dr) % 19683 := by
    rw [zero_mul, zero_add, show 81 * 243 = 19683 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [hidx] at hswar
  have hsrc_eq : lane 21 (tblSrc.get p) i = evalTree21 tblSrc t := rfl
  rw [hsrc_eq] at hswar
  omega

private lemma split11_decode_one {tblSrc tblEv tblO s0 s1 s2 : ChunkTree} {dr du u : ℕ}
    (hu : u < 3)
    (hchk : ∀ p < 243, checkSplit11DualOne (unpack21_81 (tblSrc.get p))
      (evenWin21 tblEv 243 0 (Nat.mod (Nat.add (Nat.mul 162 p) dr) 19683))
      tblO s0 s1 s2 u du p = true)
    {t : ℕ} (ht : t < 19683) (htu : t % 3 = u) :
    ∃ j < 3,
      557870 * evalTree21 tblEv ((2 * t + dr) % 19683) +
      1406919 * evalTree21 tblO (j * 6561 + (2 * (t / 3) + du) % 6561) <
      1000000 * evalTree21 tblSrc t := by
  set p := t / 81
  set i := t % 81
  set m := i / 3
  have hp : p < 243 := by dsimp [p]; omega
  have hi : i < 81 := Nat.mod_lt t (by decide)
  have hm : m < 27 := by dsimp [m]; omega
  have hi_mod3 : i % 3 = u := by omega
  have ht_eq : t = 81 * p + (3 * m + u) := by
    have h1 := Nat.div_add_mod t 81; have h2 := Nat.div_add_mod i 3; omega
  have ht_div3 : t / 3 = 27 * p + m := by omega
  have hspec := hchk p hp
  dsimp only [checkSplit11DualOne] at hspec
  rw [Bool.and_eq_true] at hspec
  obtain ⟨hsum_beq, hswar_b⟩ := hspec
  have hsum : Nat.add (Nat.add (unpack19_81 (s0.get p)) (unpack19_81 (s1.get p)))
      (unpack19_81 (s2.get p)) = ones27 := Nat.eq_of_beq_eq_true hsum_beq
  let b0 := unpack19_81 (s0.get p)
  let b1 := unpack19_81 (s1.get p)
  let b2 := unpack19_81 (s2.get p)
  have hb_le : ∀ k < 27, lane 44 b0 k ≤ 1 ∧ lane 44 b1 k ≤ 1 ∧ lane 44 b2 k ≤ 1 := by
    intro k hk
    have hno1 : ∀ r < 27, lane 44 b0 r + lane 44 b1 r < 2 ^ 44 := fun r hr => by
      dsimp [b0, b1]; rw [lane_unpack19_81 _ r (by omega), lane_unpack19_81 _ r (by omega)]
      have := lane_lt 19 (s0.get p) r; have := lane_lt 19 (s1.get p) r; omega
    have hno2 : ∀ r < 27, lane 44 (b0 + b1) r + lane 44 b2 r < 2 ^ 44 := fun r hr => by
      rw [lane_add_of_no_carry 44 27 b0 b1 hno1 r hr]
      dsimp [b0, b1, b2]
      rw [lane_unpack19_81 _ r (by omega), lane_unpack19_81 _ r (by omega), lane_unpack19_81 _ r (by omega)]
      have := lane_lt 19 (s0.get p) r; have := lane_lt 19 (s1.get p) r; have := lane_lt 19 (s2.get p) r; omega
    have h1 := lane_add_of_no_carry 44 27 (b0 + b1) b2 hno2 k hk
    rw [lane_add_of_no_carry 44 27 b0 b1 hno1 k hk] at h1
    change lane 44 (Nat.add (Nat.add b0 b1) b2) k = _ at h1
    rw [hsum, ones27_eq, lane_mkMask_ones 44 27 k (by decide) hk] at h1
    omega
  let src := unpack21_81 (tblSrc.get p)
  let ev := evenWin21 tblEv 243 0 ((162 * p + dr) % 19683)
  let st := (54 * p + du) % 6561
  let h0 := evenWin21 tblO 81 0 st
  let h1 := evenWin21 tblO 81 81 st
  let h2 := evenWin21 tblO 81 162 st
  let hp_v := pick3_27 b0 b1 b2 h0 h1 h2
  have hpick_all := lane_pick3_27 (b0 := b0) (b1 := b1) (b2 := b2) (h0 := h0) (h1 := h1) (h2 := h2)
    (fun k hk => (hb_le k hk).1) (fun k hk => (hb_le k hk).2.1) (fun k hk => (hb_le k hk).2.2) hsum
  let ev_v := mod3_27 (Nat.shiftRight ev (44 * u))
  let src_v := mod3_27 (Nat.shiftRight src (44 * u))
  have h_src_lane : ∀ k < 27, lane 44 src_v k = evalTree21 tblSrc (81 * p + (3 * k + u)) := by
    intro k hk
    dsimp [src_v, src, evalTree21]
    rw [lane_mod3_27 _ k hk]
    rw [lane_shiftRight_lanes, lane_unpack21_81 _ _ (by omega)]
    have hd : (81 * p + (3 * k + u)) / 81 = p := by
      rw [Nat.mul_add_div (by decide : 0 < 81), Nat.div_eq_of_lt (by omega), add_zero]
    have hmo : (81 * p + (3 * k + u)) % 81 = 3 * k + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hd, hmo, Nat.add_comm u (3 * k)]
  have h_ev_lane : ∀ k < 27,
      lane 44 ev_v k = evalTree21 tblEv ((2 * (81 * p + (3 * k + u)) + dr) % 19683) := by
    intro k hk
    dsimp [ev_v, ev]
    rw [lane_mod3_27 _ k hk]
    rw [lane_shiftRight_lanes, lane_evenWin21 tblEv 243 0 _ _ (by decide) (by omega)]
    congr 1
    rw [zero_mul, zero_add, show 81 * 243 = 19683 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have h_hj_lane : ∀ (j : ℕ), j < 3 → ∀ (k : ℕ), k < 27 →
      lane 44 (match j with | 0 => h0 | 1 => h1 | _ => h2) k =
        evalTree21 tblO (j * 6561 + (2 * (27 * p + k) + du) % 6561) := by
    intro j hj k hk
    have hm0 : ∀ a b c : ℕ, (match (0 : ℕ) with | 0 => a | 1 => b | _ => c) = a := fun _ _ _ => rfl
    have hm1 : ∀ a b c : ℕ, (match (1 : ℕ) with | 0 => a | 1 => b | _ => c) = b := fun _ _ _ => rfl
    have hm2 : ∀ a b c : ℕ, (match (2 : ℕ) with | 0 => a | 1 => b | _ => c) = c := fun _ _ _ => rfl
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hm0]
      rw [lane_evenWin21 tblO 81 0 st k (by decide) (by omega)]
      congr 1; dsimp only [st]
      rw [show 81 * 81 = 6561 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    · rw [hm1]
      rw [lane_evenWin21 tblO 81 81 st k (by decide) (by omega)]
      congr 1; dsimp only [st]
      rw [show 81 * 81 = 6561 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    · rw [hm2]
      rw [lane_evenWin21 tblO 81 162 st k (by decide) (by omega)]
      congr 1; dsimp only [st]
      rw [show 81 * 81 = 6561 by decide, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  have h_hp_lt : ∀ k < 27, lane 44 hp_v k < 2 ^ 21 := fun k hk => by
    obtain ⟨j, hj, heq⟩ := hpick_all k hk
    rw [heq, h_hj_lane j hj k hk]; exact evalTree21_lt tblO _
  have hE_lt : ∀ k < 27, 557870 * lane 44 ev_v k < 2 ^ 41 := fun k hk => by
    rw [h_ev_lane k hk]
    exact (Nat.mul_lt_mul_of_pos_left (evalTree21_lt tblEv _) (by decide)).trans (by decide)
  have hO_lt : ∀ k < 27, 1406919 * lane 44 hp_v k < 2 ^ 42 := fun k hk => by
    have := h_hp_lt k hk; omega
  have hS_lt : ∀ k < 27, 1000000 * lane 44 src_v k < 2 ^ 43 := fun k hk => by
    rw [h_src_lane k hk]
    exact (Nat.mul_lt_mul_of_pos_left (evalTree21_lt tblSrc _) (by decide)).trans (by decide)
  have hL1_no : ∀ k < 27, lane 44 (557870 * ev_v) k + lane 44 (1406919 * hp_v) k < 2 ^ 43 - 1 := fun k hk => by
    rw [lane_mul_const_of_no_carry 44 557870 27 ev_v (fun r hr => (hE_lt r hr).trans (by decide)) k hk,
      lane_mul_const_of_no_carry 44 1406919 27 hp_v (fun r hr => (hO_lt r hr).trans (by decide)) k hk]
    have := hE_lt k hk; have := hO_lt k hk; omega
  have hL2_no : ∀ k < 27, lane 44 (557870 * ev_v + 1406919 * hp_v) k + lane 44 ones27 k < 2 ^ 43 := fun k hk => by
    rw [lane_add_of_no_carry 44 27 _ _ (fun r hr => (hL1_no r hr).trans (by decide)) k hk,
      ones27_eq, lane_mkMask_ones 44 27 k (by decide) hk]
    have := hL1_no k hk; omega
  have hswar := swarLe27_sound
    (fun k hk => by
      change lane 44 ((557870 * ev_v + 1406919 * hp_v) + ones27) k < 2 ^ 43
      rw [lane_add_of_no_carry 44 27 _ _ (fun r hr => (hL2_no r hr).trans (by decide)) k hk]
      exact hL2_no k hk)
    (fun k hk => by
      change lane 44 (1000000 * src_v) k < 2 ^ 43
      rw [lane_mul_const_of_no_carry 44 1000000 27 src_v (fun r hr => (hS_lt r hr).trans (by decide)) k hk]
      exact hS_lt k hk)
    hswar_b m hm
  change lane 44 ((557870 * ev_v + 1406919 * hp_v) + ones27) m ≤ lane 44 (1000000 * src_v) m at hswar
  rw [lane_add_of_no_carry 44 27 _ _ (fun r hr => (hL2_no r hr).trans (by decide)) m hm,
    lane_add_of_no_carry 44 27 _ _ (fun r hr => (hL1_no r hr).trans (by decide)) m hm,
    lane_mul_const_of_no_carry 44 557870 27 ev_v (fun r hr => (hE_lt r hr).trans (by decide)) m hm,
    lane_mul_const_of_no_carry 44 1406919 27 hp_v (fun r hr => (hO_lt r hr).trans (by decide)) m hm,
    ones27_eq, lane_mkMask_ones 44 27 m (by decide) hm,
    lane_mul_const_of_no_carry 44 1000000 27 src_v (fun r hr => (hS_lt r hr).trans (by decide)) m hm,
    h_src_lane m hm, h_ev_lane m hm, ← ht_eq] at hswar
  obtain ⟨j, hj, hpick_m⟩ := hpick_all m hm
  rw [hpick_m, h_hj_lane j hj m hm, ← ht_div3] at hswar
  exact ⟨j, hj, by omega⟩

private lemma two_mul_decomp11 {c r : ℕ} (_hc : c < 177147) (hr : c % 9 = r) :
    (2 * c) % 177147 = 9 * ((2 * (c / 9) + (2 * r) / 9) % 19683) + (2 * r) % 9 := by
  omega

theorem cert177147Dual_nonsplit_ineq {c : ℕ} (hc : c < 177147) (h3 : c % 3 ≠ 0)
    (hs : isSplit c = false) :
    557870 * cert177147Dual (2 * c) < 1000000 * cert177147Dual c := by
  have hnot : c % 9 ≠ 2 ∧ c % 9 ≠ 8 := by
    constructor <;> intro h <;>
      (have : isSplit c = true := by rw [isSplit_iff]; omega) <;> rw [this] at hs <;> cases hs
  have hr : c % 9 = 1 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 := by omega
  have ht : c / 9 < 19683 := by omega
  rcases hr with h | h | h | h
  · have h2 := two_mul_decomp11 hc h
    have hgc : cert177147Dual c = evalTree21 tbl11_1 (c / 9) := by dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert177147Dual (2 * c) = evalTree21 tbl11_2 ((2 * (c / 9) + 0) % 19683) := by dsimp only [cert177147Dual]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit11_decode nonsplit11_1 ht
  · have h2 := two_mul_decomp11 hc h
    have hgc : cert177147Dual c = evalTree21 tbl11_4 (c / 9) := by dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert177147Dual (2 * c) = evalTree21 tbl11_8 ((2 * (c / 9) + 0) % 19683) := by dsimp only [cert177147Dual]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit11_decode nonsplit11_4 ht
  · have h2 := two_mul_decomp11 hc h
    have hgc : cert177147Dual c = evalTree21 tbl11_5 (c / 9) := by dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert177147Dual (2 * c) = evalTree21 tbl11_1 ((2 * (c / 9) + 1) % 19683) := by dsimp only [cert177147Dual]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit11_decode nonsplit11_5 ht
  · have h2 := two_mul_decomp11 hc h
    have hgc : cert177147Dual c = evalTree21 tbl11_7 (c / 9) := by dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert177147Dual (2 * c) = evalTree21 tbl11_5 ((2 * (c / 9) + 1) % 19683) := by dsimp only [cert177147Dual]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rw [hgc, hg2]; exact nonsplit11_decode nonsplit11_7 ht

theorem cert177147Dual_split_ineq {c : ℕ} (hc : c < 177147) (hs : isSplit c = true) :
    ∃ j < 3,
      557870 * cert177147Dual (2 * c) +
      1406919 * cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) <
      1000000 * cert177147Dual c := by
  rw [isSplit_iff] at hs
  have ht : c / 9 < 19683 := by omega
  rcases hs with h | h
  · have h2 := two_mul_decomp11 hc h
    have hgc : cert177147Dual c = evalTree21 tbl11_2 (c / 9) := by dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert177147Dual (2 * c) = evalTree21 tbl11_4 ((2 * (c / 9) + 0) % 19683) := by dsimp only [cert177147Dual]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rcases (show (c / 9) % 3 = 0 ∨ (c / 9) % 3 = 1 ∨ (c / 9) % 3 = 2 by omega) with hu | hu | hu
    · obtain ⟨j, hj, hlt⟩ := split11_decode_one (by decide)
        (fun p hp => by have s := split11_2 p hp; dsimp only [checkSplit11Dual] at s; simp only [Bool.and_eq_true] at s; exact s.1.1) ht hu
      refine ⟨j, hj, ?_⟩
      have hlift_lt : ((2 * c - 1) / 3) % 59049 + j * 59049 < 177147 := by omega
      have hval : ((2 * c - 1) / 3) % 59049 + j * 59049 =
          9 * (j * 6561 + (2 * ((c / 9) / 3) + 0) % 6561) + 1 := by omega
      have hgo : cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) =
          evalTree21 tbl11_1 (j * 6561 + (2 * ((c / 9) / 3) + 0) % 6561) := by
        dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hlift_lt, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      rw [hgc, hg2, hgo]; exact hlt
    · obtain ⟨j, hj, hlt⟩ := split11_decode_one (by decide)
        (fun p hp => by have s := split11_2 p hp; dsimp only [checkSplit11Dual] at s; simp only [Bool.and_eq_true] at s; exact s.1.2) ht hu
      refine ⟨j, hj, ?_⟩
      have hlift_lt : ((2 * c - 1) / 3) % 59049 + j * 59049 < 177147 := by omega
      have hval : ((2 * c - 1) / 3) % 59049 + j * 59049 =
          9 * (j * 6561 + (2 * ((c / 9) / 3) + 0) % 6561) + 7 := by omega
      have hgo : cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) =
          evalTree21 tbl11_7 (j * 6561 + (2 * ((c / 9) / 3) + 0) % 6561) := by
        dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hlift_lt, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      rw [hgc, hg2, hgo]; exact hlt
    · obtain ⟨j, hj, hlt⟩ := split11_decode_one (by decide)
        (fun p hp => by have s := split11_2 p hp; dsimp only [checkSplit11Dual] at s; simp only [Bool.and_eq_true] at s; exact s.2) ht hu
      refine ⟨j, hj, ?_⟩
      have hlift_lt : ((2 * c - 1) / 3) % 59049 + j * 59049 < 177147 := by omega
      have hval : ((2 * c - 1) / 3) % 59049 + j * 59049 =
          9 * (j * 6561 + (2 * ((c / 9) / 3) + 1) % 6561) + 4 := by omega
      have hgo : cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) =
          evalTree21 tbl11_4 (j * 6561 + (2 * ((c / 9) / 3) + 1) % 6561) := by
        dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hlift_lt, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      rw [hgc, hg2, hgo]; exact hlt
  · have h2 := two_mul_decomp11 hc h
    have hgc : cert177147Dual c = evalTree21 tbl11_8 (c / 9) := by dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hc, h]; rfl
    have hg2 : cert177147Dual (2 * c) = evalTree21 tbl11_7 ((2 * (c / 9) + 1) % 19683) := by dsimp only [cert177147Dual]; rw [h2]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
    rcases (show (c / 9) % 3 = 0 ∨ (c / 9) % 3 = 1 ∨ (c / 9) % 3 = 2 by omega) with hu | hu | hu
    · obtain ⟨j, hj, hlt⟩ := split11_decode_one (by decide)
        (fun p hp => by have s := split11_8 p hp; dsimp only [checkSplit11Dual] at s; simp only [Bool.and_eq_true] at s; exact s.1.1) ht hu
      refine ⟨j, hj, ?_⟩
      have hlift_lt : ((2 * c - 1) / 3) % 59049 + j * 59049 < 177147 := by omega
      have hval : ((2 * c - 1) / 3) % 59049 + j * 59049 =
          9 * (j * 6561 + (2 * ((c / 9) / 3) + 0) % 6561) + 5 := by omega
      have hgo : cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) =
          evalTree21 tbl11_5 (j * 6561 + (2 * ((c / 9) / 3) + 0) % 6561) := by
        dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hlift_lt, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      rw [hgc, hg2, hgo]; exact hlt
    · obtain ⟨j, hj, hlt⟩ := split11_decode_one (by decide)
        (fun p hp => by have s := split11_8 p hp; dsimp only [checkSplit11Dual] at s; simp only [Bool.and_eq_true] at s; exact s.1.2) ht hu
      refine ⟨j, hj, ?_⟩
      have hlift_lt : ((2 * c - 1) / 3) % 59049 + j * 59049 < 177147 := by omega
      have hval : ((2 * c - 1) / 3) % 59049 + j * 59049 =
          9 * (j * 6561 + (2 * ((c / 9) / 3) + 1) % 6561) + 2 := by omega
      have hgo : cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) =
          evalTree21 tbl11_2 (j * 6561 + (2 * ((c / 9) / 3) + 1) % 6561) := by
        dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hlift_lt, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      rw [hgc, hg2, hgo]; exact hlt
    · obtain ⟨j, hj, hlt⟩ := split11_decode_one (by decide)
        (fun p hp => by have s := split11_8 p hp; dsimp only [checkSplit11Dual] at s; simp only [Bool.and_eq_true] at s; exact s.2) ht hu
      refine ⟨j, hj, ?_⟩
      have hlift_lt : ((2 * c - 1) / 3) % 59049 + j * 59049 < 177147 := by omega
      have hval : ((2 * c - 1) / 3) % 59049 + j * 59049 =
          9 * (j * 6561 + (2 * ((c / 9) / 3) + 1) % 6561) + 8 := by omega
      have hgo : cert177147Dual (((2 * c - 1) / 3) % 59049 + j * 59049) =
          evalTree21 tbl11_8 (j * 6561 + (2 * ((c / 9) / 3) + 1) % 6561) := by
        dsimp only [cert177147Dual]; rw [Nat.mod_eq_of_lt hlift_lt, hval]; simp only [Nat.mul_add_div (by decide : 0 < 9), Nat.mul_add_mod]; norm_num
      rw [hgc, hg2, hgo]; exact hlt

/-- Fast repeated-squaring `b ^ e` in `ℕ` (evaluates `557870 ^ 500` by `rfl` with zero threshold issues). -/
private def natPowFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d + 1, b, e =>
      match Nat.beq e 0 with
      | true => 1
      | false =>
          let h := natPowFuel d b (Nat.div e 2)
          match Nat.beq (Nat.mod e 2) 0 with
          | true => Nat.mul h h
          | false => Nat.mul b (Nat.mul h h)

private lemma natPowFuel_eq : ∀ (d b e : ℕ), e < 2 ^ d → natPowFuel d b e = b ^ e := by
  intro d
  induction d with
  | zero =>
    intro b e he
    have he0 : e = 0 := by omega
    subst he0; rfl
  | succ d ih =>
    intro b e he
    simp only [natPowFuel]
    cases h0 : Nat.beq e 0 with
    | true =>
      have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
      subst he0; simp
    | false =>
      dsimp only
      have hne : e ≠ 0 := Nat.ne_of_beq_eq_false h0
      have hhalf : e / 2 < 2 ^ d := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [pow_succ'] at he; omega
      change (match Nat.beq (Nat.mod e 2) 0 with
        | true => Nat.mul (natPowFuel d b (e / 2)) (natPowFuel d b (e / 2))
        | false => Nat.mul b (Nat.mul (natPowFuel d b (e / 2)) (natPowFuel d b (e / 2)))) = b ^ e
      rw [ih b (e / 2) hhalf]
      cases hm : Nat.beq (Nat.mod e 2) 0 with
      | true =>
        have hmod : e % 2 = 0 := Nat.eq_of_beq_eq_true hm
        change b ^ (e / 2) * b ^ (e / 2) = b ^ e
        rw [← pow_add, show e / 2 + e / 2 = e by omega]
      | false =>
        have hmod : e % 2 ≠ 0 := Nat.ne_of_beq_eq_false hm
        change b * (b ^ (e / 2) * b ^ (e / 2)) = b ^ e
        rw [← pow_add, ← pow_succ', show e / 2 + e / 2 + 1 = e by omega]

set_option maxRecDepth 4096 in
private lemma ae_842_ge : (2 : ℝ) ^ (-((421 : ℝ) / 500)) ≤ (557870 : ℝ) / 1000000 := by
  have hnat : 1000000 ^ 500 ≤ 557870 ^ 500 * 2 ^ 421 := by
    rw [← natPowFuel_eq 10 1000000 500 (by decide),
      ← natPowFuel_eq 10 557870 500 (by decide),
      ← natPowFuel_eq 10 2 421 (by decide)]
    exact Nat.le_of_ble_eq_true rfl
  have h500 : ((2 : ℝ) ^ (-((421 : ℝ) / 500))) ^ (500 : ℕ) ≤
      ((557870 : ℝ) / 1000000) ^ (500 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 500, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -((421 : ℝ) / 500) * (500 : ℕ) = -((421 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_pow,
      inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hR : ((1000000 : ℕ) : ℝ) ^ 500 ≤ ((557870 : ℕ) : ℝ) ^ 500 * ((2 : ℕ) : ℝ) ^ 421 := by
      exact_mod_cast hnat
    simpa [one_mul, mul_comm] using hR
  by_contra hlt; push Not at hlt
  have hpow : ∀ k : ℕ, k ≠ 0 → ((557870 : ℝ) / 1000000) ^ k < ((2 : ℝ) ^ (-((421 : ℝ) / 500))) ^ k :=
    fun k hk => pow_lt_pow_left₀ hlt (by norm_num) hk
  exact not_lt.mpr h500 (hpow 500 (by decide))

set_option maxRecDepth 4096 in
private lemma ao_842_ge : ((3 : ℝ) / 2) ^ ((421 : ℝ) / 500) ≤ (1406919 : ℝ) / 1000000 := by
  have hnat : 3 ^ 421 * 1000000 ^ 500 ≤ 1406919 ^ 500 * 2 ^ 421 := by
    rw [← natPowFuel_eq 10 3 421 (by decide),
      ← natPowFuel_eq 10 1000000 500 (by decide),
      ← natPowFuel_eq 10 1406919 500 (by decide),
      ← natPowFuel_eq 10 2 421 (by decide)]
    exact Nat.le_of_ble_eq_true rfl
  have h500 : (((3 : ℝ) / 2) ^ ((421 : ℝ) / 500)) ^ (500 : ℕ) ≤
      ((1406919 : ℝ) / 1000000) ^ (500 : ℕ) := by
    rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ _) 500, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hexp : ((421 : ℝ) / 500) * (500 : ℕ) = ((421 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hR : ((3 : ℕ) : ℝ) ^ 421 * ((1000000 : ℕ) : ℝ) ^ 500 ≤
        ((1406919 : ℕ) : ℝ) ^ 500 * ((2 : ℕ) : ℝ) ^ 421 := by exact_mod_cast hnat
    simpa using hR
  by_contra hlt; push Not at hlt
  have hpow : ∀ k : ℕ, k ≠ 0 → ((1406919 : ℝ) / 1000000) ^ k < (((3 : ℝ) / 2) ^ ((421 : ℝ) / 500)) ^ k :=
    fun k hk => pow_lt_pow_left₀ hlt (by norm_num) hk
  exact not_lt.mpr h500 (hpow 500 (by decide))

/-- **Exact Level-11 Impossibility Theorem at `2s = 421/500 = 0.842`:**
NO strictly positive mod-`3^11` (`177,147`) function `g` satisfies the `λ = 1` worst-lift
sub-eigenfunction inequalities at exponent `p = 421/500 = 0.842`. -/
theorem no_level11_subeigenfunction_at_842 (g : ℕ → ℝ)
    (hg_mod : ∀ x, g (x % 177147) = g x)
    (hg_pos : ∀ c < 177147, c % 3 ≠ 0 → 0 < g c)
    (hg_split : ∀ c < 177147, isSplit c = true → ∀ j < 3,
      g c ≤ (2 : ℝ) ^ (-((421 : ℝ) / 500)) * g (2 * c) +
        ((3 : ℝ) / 2) ^ ((421 : ℝ) / 500) * g (((2 * c - 1) / 3) % 59049 + j * 59049))
    (hg_even : ∀ c < 177147, c % 3 ≠ 0 → isSplit c = false →
      g c ≤ (2 : ℝ) ^ (-((421 : ℝ) / 500)) * g (2 * c)) :
    False := by
  let h : ℕ → ℝ := fun x => (cert177147Dual x : ℝ)
  have hh_mod : ∀ x, h (x % 177147) = h x := fun x => by simp [h, cert177147Dual_mod]
  have hh_pos : ∀ c < 177147, c % 3 ≠ 0 → 0 < h c := fun c hc h3 =>
    Nat.cast_pos.mpr (cert177147Dual_pos hc h3)
  let active : Finset ℕ := (Finset.range 177147).filter (fun c => c % 3 ≠ 0)
  have hne : active.Nonempty := ⟨1, by simp [active]⟩
  obtain ⟨c, hc_mem, hc_max⟩ := active.exists_max_image (fun x => g x / h x) hne
  have hc_lt : c < 177147 := (Finset.mem_filter.mp hc_mem).1 |> Finset.mem_range.mp
  have hc3 : c % 3 ≠ 0 := (Finset.mem_filter.mp hc_mem).2
  set t : ℝ := g c / h c
  have ht_pos : 0 < t := div_pos (hg_pos c hc_lt hc3) (hh_pos c hc_lt hc3)
  have hg_le_th : ∀ x : ℕ, x % 3 ≠ 0 → g x ≤ t * h x := by
    intro x hx
    have hx_mem : x % 177147 ∈ active := by
      simp only [active, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt x (by decide), by have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 177147); omega⟩
    have hle := hc_max (x % 177147) hx_mem
    rw [hg_mod, hh_mod] at hle
    have hhx : 0 < h x := by
      rw [← hh_mod]
      exact hh_pos (x % 177147) (Nat.mod_lt x (by decide))
        (by have := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 177147); omega)
    exact (div_le_iff₀ hhx).mp hle
  have hgc_eq : g c = t * h c := (div_mul_cancel₀ (g c) (hh_pos c hc_lt hc3).ne').symm
  cases hs : isSplit c with
  | false =>
    have hg1 := hg_even c hc_lt hc3 hs
    have hdual_nat := cert177147Dual_nonsplit_ineq hc_lt hc3 hs
    have hdual : ((557870 : ℝ) / 1000000) * h (2 * c) < h c := by
      have hR : (557870 : ℝ) * h (2 * c) < (1000000 : ℝ) * h c := by dsimp [h]; exact_mod_cast hdual_nat
      linarith
    have hg2 : g (2 * c) ≤ t * h (2 * c) := hg_le_th (2 * c) (by omega)
    have h2pos : 0 < h (2 * c) := by
      rw [← hh_mod]; exact hh_pos ((2 * c) % 177147) (Nat.mod_lt _ (by decide))
        (by have := Nat.mod_mod_of_dvd (2 * c) (by decide : 3 ∣ 177147); omega)
    have hstep : g c ≤ t * (((557870 : ℝ) / 1000000) * h (2 * c)) := by
      calc g c ≤ (2 : ℝ) ^ (-((421 : ℝ) / 500)) * g (2 * c) := hg1
        _ ≤ (2 : ℝ) ^ (-((421 : ℝ) / 500)) * (t * h (2 * c)) :=
            mul_le_mul_of_nonneg_left hg2 (by positivity)
        _ = t * ((2 : ℝ) ^ (-((421 : ℝ) / 500)) * h (2 * c)) := by ring
        _ ≤ t * (((557870 : ℝ) / 1000000) * h (2 * c)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ae_842_ge h2pos.le) ht_pos.le
    have hstrict : t * (((557870 : ℝ) / 1000000) * h (2 * c)) < t * h c :=
      mul_lt_mul_of_pos_left hdual ht_pos
    linarith
  | true =>
    obtain ⟨j, hj, hdual_nat⟩ := cert177147Dual_split_ineq hc_lt hs
    let o := ((2 * c - 1) / 3) % 59049 + j * 59049
    have ho3 : o % 3 ≠ 0 := by rw [isSplit_iff] at hs; dsimp [o]; omega
    have hg1 := hg_split c hc_lt hs j hj
    have hdual : ((557870 : ℝ) / 1000000) * h (2 * c) +
        ((1406919 : ℝ) / 1000000) * h o < h c := by
      have hR : (557870 : ℝ) * h (2 * c) + (1406919 : ℝ) * h o < (1000000 : ℝ) * h c := by
        dsimp [h, o]; exact_mod_cast hdual_nat
      linarith
    have hg2 : g (2 * c) ≤ t * h (2 * c) := hg_le_th (2 * c) (by omega)
    have hgo : g o ≤ t * h o := hg_le_th o ho3
    have h2pos : 0 < h (2 * c) := by
      rw [← hh_mod]; exact hh_pos ((2 * c) % 177147) (Nat.mod_lt _ (by decide))
        (by have := Nat.mod_mod_of_dvd (2 * c) (by decide : 3 ∣ 177147); omega)
    have hopos : 0 < h o := hh_pos o (by dsimp [o]; omega) ho3
    have hstep : g c ≤ t * (((557870 : ℝ) / 1000000) * h (2 * c) +
        ((1406919 : ℝ) / 1000000) * h o) := by
      calc g c ≤ (2 : ℝ) ^ (-((421 : ℝ) / 500)) * g (2 * c) +
              ((3 : ℝ) / 2) ^ ((421 : ℝ) / 500) * g o := hg1
        _ ≤ (2 : ℝ) ^ (-((421 : ℝ) / 500)) * (t * h (2 * c)) +
              ((3 : ℝ) / 2) ^ ((421 : ℝ) / 500) * (t * h o) :=
            add_le_add (mul_le_mul_of_nonneg_left hg2 (by positivity))
              (mul_le_mul_of_nonneg_left hgo (by positivity))
        _ = t * ((2 : ℝ) ^ (-((421 : ℝ) / 500)) * h (2 * c) +
              ((3 : ℝ) / 2) ^ ((421 : ℝ) / 500) * h o) := by ring
        _ ≤ t * (((557870 : ℝ) / 1000000) * h (2 * c) + ((1406919 : ℝ) / 1000000) * h o) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right ae_842_ge h2pos.le)
                (mul_le_mul_of_nonneg_right ao_842_ge hopos.le)) ht_pos.le
    have hstrict : t * (((557870 : ℝ) / 1000000) * h (2 * c) +
        ((1406919 : ℝ) / 1000000) * h o) < t * h c :=
      mul_lt_mul_of_pos_left hdual ht_pos
    linarith

/-! ## Section 5: Exact Worst-Lift Limit Equivalence & Endpoint Mean Ceiling -/

/-- Exact level-`k` worst-lift nonlinear operator `R_{k,p}` on functions `ℕ → ℝ`:
`(R_{k,p} f)(c) = 2^{-p} f(2c mod 3^k) + 1_{isSplit c} (3/2)^p min_{j < 3} f(oddLift_j(c))`. -/
noncomputable def worstLiftOp (k : ℕ) (p : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  let M := 3 ^ k
  let B := 3 ^ (k - 1)
  let c := x % M
  if c % 3 = 0 then 0
  else
    (2 : ℝ) ^ (-p) * f ((2 * c) % M) +
      if isSplit c then
        ((3 : ℝ) / 2) ^ p *
          min (f (((2 * c - 1) / 3) % B))
            (min (f (((2 * c - 1) / 3) % B + B)) (f (((2 * c - 1) / 3) % B + 2 * B)))
      else 0

lemma worstLiftOp_mod (k : ℕ) (p : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    worstLiftOp k p f (x % 3 ^ k) = worstLiftOp k p f x := by
  simp [worstLiftOp]

lemma worstLiftOp_mono (k : ℕ) (p : ℝ) {f g : ℕ → ℝ}
    (hfg : ∀ c < 3 ^ k, c % 3 ≠ 0 → f c ≤ g c) (hk : 2 ≤ k) :
    ∀ c < 3 ^ k, c % 3 ≠ 0 → worstLiftOp k p f c ≤ worstLiftOp k p g c := by
  intro c hc h3
  have hM : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h3d : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have h2c_lt : (2 * c) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (pow_pos (by decide) k)
  have h2c_3 : (2 * c) % 3 ^ k % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ h3d]; omega
  dsimp only [worstLiftOp]
  rw [Nat.mod_eq_of_lt hc, if_neg h3, if_neg h3]
  refine add_le_add (mul_le_mul_of_nonneg_left (hfg _ h2c_lt h2c_3) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) ?_
  split_ifs with hs
  · rw [isSplit_iff] at hs
    have hBpos : 0 < 3 ^ (k - 1) := pow_pos (by decide) _
    have h3B : 3 ∣ 3 ^ (k - 1) := dvd_pow_self 3 (by omega)
    have hlift_ok : ∀ j < 3, (((2 * c - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1)) < 3 ^ k ∧
        (((2 * c - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1)) % 3 ≠ 0 := fun j hj => by
      refine ⟨by have := Nat.mod_lt ((2 * c - 1) / 3) hBpos; nlinarith, ?_⟩
      have h1 : (((2 * c - 1) / 3) % 3 ^ (k - 1) + j * 3 ^ (k - 1)) % 3 =
          ((2 * c - 1) / 3) % 3 := by
        rcases h3B with ⟨q, hq⟩
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨q, hq⟩, hq,
          show j * (3 * q) = 3 * (j * q) by ring, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      rw [h1]; omega
    have h0 := hfg _ (hlift_ok 0 (by decide)).1 (hlift_ok 0 (by decide)).2
    have h1 := hfg _ (hlift_ok 1 (by decide)).1 (hlift_ok 1 (by decide)).2
    have h2 := hfg _ (hlift_ok 2 (by decide)).1 (hlift_ok 2 (by decide)).2
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    exact mul_le_mul_of_nonneg_left (min_le_min h0 (min_le_min h1 h2)) (by positivity)
  · exact le_rfl

lemma worstLiftOp_smul (k : ℕ) (p : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : ℕ → ℝ) (x : ℕ) :
    worstLiftOp k p (fun y => a * f y) x = a * worstLiftOp k p f x := by
  dsimp only [worstLiftOp]
  split_ifs with h3 hs
  · ring
  · rw [← mul_min_of_nonneg _ _ ha, ← mul_min_of_nonneg _ _ ha]; ring
  · ring

lemma worstLiftOp_add_le (k : ℕ) (p : ℝ) (f g : ℕ → ℝ) (x : ℕ) :
    worstLiftOp k p f x + worstLiftOp k p g x ≤ worstLiftOp k p (fun y => f y + g y) x := by
  dsimp only [worstLiftOp]
  split_ifs with h3 hs
  · linarith
  · have hmin : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ,
        min a₁ (min a₂ a₃) + min b₁ (min b₂ b₃) ≤ min (a₁ + b₁) (min (a₂ + b₂) (a₃ + b₃)) := by
      intro a₁ a₂ a₃ b₁ b₂ b₃
      refine le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
        (le_min (add_le_add ((min_le_right _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_left _ _)))
          (add_le_add ((min_le_right _ _).trans (min_le_right _ _))
            ((min_le_right _ _).trans (min_le_right _ _))))
    let c := x % 3 ^ k
    let B := 3 ^ (k - 1)
    let r := ((2 * c - 1) / 3) % B
    have hmul := mul_le_mul_of_nonneg_left
      (hmin (f r) (f (r + B)) (f (r + 2 * B)) (g r) (g (r + B)) (g (r + 2 * B)))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) p)
    dsimp only [c, B, r] at hmul
    linarith
  · linarith

/-- **Exact Level-`k` Certificate Equivalence (`level_certificate_iff_uniform_expansion`):**
At any fixed level `k ≥ 2` and exponent `p : ℝ`, a strictly positive mod-`3^k` sub-eigenfunction
`g` with `λ > 1` exists **if and only if** some finite iterate `(worstLiftOp k p)^[n] 1` has
strictly `> 1` value on every unit residue mod `3^k`. -/
theorem level_certificate_iff_uniform_expansion {k : ℕ} (hk : 2 ≤ k) (p : ℝ) :
    (∃ (lam : ℝ) (g : ℕ → ℝ), 1 < lam ∧
      (∀ x, g (x % 3 ^ k) = g x) ∧
      (∀ c < 3 ^ k, c % 3 ≠ 0 → 0 < g c) ∧
      (∀ c < 3 ^ k, c % 3 ≠ 0 → lam * g c ≤ worstLiftOp k p g c)) ↔
    (∃ n : ℕ, 1 ≤ n ∧ ∀ c < 3 ^ k, c % 3 ≠ 0 → 1 < (worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c) := by
  let active : Finset ℕ := (Finset.range (3 ^ k)).filter (fun c => c % 3 ≠ 0)
  have h1_mem : 1 ∈ active := by
    simp only [active, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le (by decide : 1 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hk), by decide⟩
  constructor
  · rintro ⟨lam, g, hlam, hg_mod, hg_pos, hg_eig⟩
    obtain ⟨c_min, hc_min_mem, hc_min⟩ := active.exists_min_image g ⟨1, h1_mem⟩
    obtain ⟨c_max, hc_max_mem, hc_max⟩ := active.exists_max_image g ⟨1, h1_mem⟩
    have hg_min_pos : 0 < g c_min :=
      hg_pos c_min (Finset.mem_range.mp (Finset.mem_filter.mp hc_min_mem).1) (Finset.mem_filter.mp hc_min_mem).2
    have hg_max_pos : 0 < g c_max :=
      hg_pos c_max (Finset.mem_range.mp (Finset.mem_filter.mp hc_max_mem).1) (Finset.mem_filter.mp hc_max_mem).2
    have hpow : ∀ n c, c < 3 ^ k → c % 3 ≠ 0 →
        lam ^ n * g c ≤ (worstLiftOp k p)^[n] g c := by
      intro n
      induction n with
      | zero => intro c _ _; simp
      | succ n ih =>
        intro c hc h3
        rw [Function.iterate_succ_apply', pow_succ']
        calc lam * lam ^ n * g c = lam ^ n * (lam * g c) := by ring
          _ ≤ lam ^ n * worstLiftOp k p g c :=
              mul_le_mul_of_nonneg_left (hg_eig c hc h3) (pow_nonneg (by linarith) n)
          _ = worstLiftOp k p (fun y => lam ^ n * g y) c :=
              (worstLiftOp_smul k p (pow_nonneg (by linarith) n) g c).symm
          _ ≤ worstLiftOp k p ((worstLiftOp k p)^[n] g) c :=
              worstLiftOp_mono k p (fun d hd h3d => ih d hd h3d) hk c hc h3
    have hiter_le : ∀ n c, c < 3 ^ k → c % 3 ≠ 0 →
        (worstLiftOp k p)^[n] g c ≤ g c_max * (worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c := by
      intro n
      induction n with
      | zero =>
        intro c hc h3
        simp only [Function.iterate_zero_apply, mul_one]
        exact hc_max c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, h3⟩)
      | succ n ih =>
        intro c hc h3
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← worstLiftOp_smul k p hg_max_pos.le]
        exact worstLiftOp_mono k p (fun d hd h3d => ih d hd h3d) hk c hc h3
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hlam).eventually (Filter.eventually_gt_atTop (g c_max / g c_min))).exists
    refine ⟨max n 1, le_max_right n 1, fun c hc h3 => ?_⟩
    have hge : g c_min ≤ g c := hc_min c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, h3⟩)
    have hpow_ge : g c_max / g c_min < lam ^ max n 1 :=
      lt_of_lt_of_le hn (pow_le_pow_right₀ hlam.le (le_max_left n 1))
    have h1 : g c_max < lam ^ max n 1 * g c := by
      have := (div_lt_iff₀ hg_min_pos).mp hpow_ge
      nlinarith [pow_pos (by linarith : 0 < lam) (max n 1)]
    have h2 := (hpow (max n 1) c hc h3).trans (hiter_le (max n 1) c hc h3)
    have h3' : g c_max * 1 < g c_max * (worstLiftOp k p)^[max n 1] (fun _ => (1 : ℝ)) c := by linarith
    exact lt_of_mul_lt_mul_left h3' hg_max_pos.le
  · rintro ⟨n, hn, hexp⟩
    let G : ℕ → ℝ := fun x => ∑ i ∈ Finset.range n, (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) (x % 3 ^ k)
    have hG_mod : ∀ x, G (x % 3 ^ k) = G x := fun x => by simp [G]
    have hiter_nn : ∀ i c, c < 3 ^ k → c % 3 ≠ 0 →
        0 ≤ (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) c := by
      intro i
      induction i with
      | zero => intro _ _ _; norm_num
      | succ i ih =>
        intro c hc h3
        rw [Function.iterate_succ_apply']
        have h0 : worstLiftOp k p (fun _ => (0 : ℝ)) c = 0 := by simp [worstLiftOp]
        rw [← h0]
        exact worstLiftOp_mono k p (fun d hd h3d => ih d hd h3d) hk c hc h3
    have hG_pos : ∀ c < 3 ^ k, c % 3 ≠ 0 → 1 ≤ G c := fun c hc h3 => by
      dsimp only [G]
      rw [Nat.mod_eq_of_lt hc]
      have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i => (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) c)
        (fun i _ => hiter_nn i c hc h3) h0mem
      simpa using hle
    have hG_step : ∀ c < 3 ^ k, c % 3 ≠ 0 →
        G c + ((worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c - 1) ≤ worstLiftOp k p G c := by
      intro c hc h3
      have hsum_le : ∀ m : ℕ, ∀ c < 3 ^ k, c % 3 ≠ 0 →
          ∑ i ∈ Finset.range m, (worstLiftOp k p)^[i + 1] (fun _ => (1 : ℝ)) c ≤
            worstLiftOp k p (fun x => ∑ i ∈ Finset.range m,
              (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) (x % 3 ^ k)) c := by
        intro m
        induction m with
        | zero => intro c _ _; simp [worstLiftOp]
        | succ m ihm =>
          intro c hc h3
          rw [Finset.sum_range_succ]
          have h1 : worstLiftOp k p (fun x => ∑ i ∈ Finset.range m,
              (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) (x % 3 ^ k)) c +
              worstLiftOp k p (fun x => (worstLiftOp k p)^[m] (fun _ => (1 : ℝ)) (x % 3 ^ k)) c ≤
              worstLiftOp k p (fun x => ∑ i ∈ Finset.range (m + 1),
                (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) (x % 3 ^ k)) c := by
            have hfn : (fun x => ∑ i ∈ Finset.range (m + 1),
                (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) (x % 3 ^ k)) =
                fun x => (∑ i ∈ Finset.range m, (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) (x % 3 ^ k)) +
                  (worstLiftOp k p)^[m] (fun _ => (1 : ℝ)) (x % 3 ^ k) := by
              ext x; exact Finset.sum_range_succ _ m
            rw [hfn]; exact worstLiftOp_add_le k p _ _ c
          have h2 : (worstLiftOp k p)^[m + 1] (fun _ => (1 : ℝ)) c =
              worstLiftOp k p (fun x => (worstLiftOp k p)^[m] (fun _ => (1 : ℝ)) (x % 3 ^ k)) c := by
            rw [Function.iterate_succ_apply']
            apply le_antisymm
            · exact worstLiftOp_mono k p (fun d hd _ => by rw [Nat.mod_eq_of_lt hd]) hk c hc h3
            · exact worstLiftOp_mono k p (fun d hd _ => by rw [Nat.mod_eq_of_lt hd]) hk c hc h3
          linarith [ihm c hc h3]
      have htel : G c + ((worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c - 1) =
          ∑ i ∈ Finset.range n, (worstLiftOp k p)^[i + 1] (fun _ => (1 : ℝ)) c := by
        dsimp only [G]
        rw [Nat.mod_eq_of_lt hc]
        have h1 := Finset.sum_range_succ (fun i => (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) c) n
        have h2 := Finset.sum_range_succ' (fun i => (worstLiftOp k p)^[i] (fun _ => (1 : ℝ)) c) n
        simp only [Function.iterate_zero_apply] at h2
        linarith
      rw [htel]; exact hsum_le n c hc h3
    obtain ⟨c_d, hc_d_mem, hc_d_min⟩ := active.exists_min_image
      (fun c => ((worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c - 1) / G c) ⟨1, h1_mem⟩
    have hc_d_lt : c_d < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hc_d_mem).1
    have hc_d_3 : c_d % 3 ≠ 0 := (Finset.mem_filter.mp hc_d_mem).2
    let δ : ℝ := ((worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c_d - 1) / G c_d
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr (hexp c_d hc_d_lt hc_d_3))
      (lt_of_lt_of_le one_pos (hG_pos c_d hc_d_lt hc_d_3))
    refine ⟨1 + δ, G, by linarith, hG_mod, fun c hc h3 => lt_of_lt_of_le one_pos (hG_pos c hc h3),
      fun c hc h3 => ?_⟩
    have hle := hc_d_min c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, h3⟩)
    have hGc : 0 < G c := lt_of_lt_of_le one_pos (hG_pos c hc h3)
    have hmul : δ * G c ≤ (worstLiftOp k p)^[n] (fun _ => (1 : ℝ)) c - 1 :=
      (le_div_iff₀ hGc).mp hle
    linarith [hG_step c hc h3]

/-- **Exact Endpoint Mean Ceiling (`subeigenfunction_eigenvalue_le_mean`):**
For every level `k ≥ 2`, exponent `p : ℝ`, and strictly positive mod-`3^k` sub-eigenfunction `g`
with eigenvalue `lam`, summing over all `2 · 3^{k-1}` unit residues mod `3^k` forces
`lam ≤ 2^(-p) + (1/3) * (3/2)^p` (which equals `1` at `p = 1`). -/
theorem subeigenfunction_eigenvalue_le_mean {k : ℕ} (hk : 2 ≤ k) {p lam : ℝ}
    (g : ℕ → ℝ) (_hg_mod : ∀ x, g (x % 3 ^ k) = g x)
    (hg_pos : ∀ c < 3 ^ k, c % 3 ≠ 0 → 0 < g c)
    (hg_eig : ∀ c < 3 ^ k, c % 3 ≠ 0 → lam * g c ≤ worstLiftOp k p g c) :
    lam ≤ (2 : ℝ) ^ (-p) + (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p := by
  let M := 3 ^ k
  let B := 3 ^ (k - 1)
  have hM : M = 3 * B := by dsimp [M, B]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hMpos : 0 < M := pow_pos (by decide) k
  have hBpos : 0 < B := pow_pos (by decide) (k - 1)
  have h3M : 3 ∣ M := dvd_pow_self 3 (by omega)
  have h9M : 9 ∣ M := by
    have : 3 ^ 2 ∣ 3 ^ k := pow_dvd_pow 3 hk
    simpa using this
  let U : Finset ℕ := (Finset.range M).filter (fun c => c % 3 ≠ 0)
  have hU_ne : U.Nonempty := ⟨1, by
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le (by decide : 1 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hk), by decide⟩⟩
  have hS_pos : 0 < ∑ c ∈ U, g c := Finset.sum_pos (fun c hc =>
    hg_pos c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2) hU_ne
  -- Step 1: `c ↦ (2 * c) % M` permutes `U`, so `∑_{c ∈ U} g((2*c) % M) = ∑_{c ∈ U} g c`.
  have hperm_even : ∑ c ∈ U, g ((2 * c) % M) = ∑ c ∈ U, g c := by
    refine Finset.sum_bij (fun c _ => (2 * c) % M) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro c hc
      simp only [U, Finset.mem_filter, Finset.mem_range] at hc ⊢
      exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M]; omega⟩
    · intro a ha b hb hab
      simp only [U, Finset.mem_filter, Finset.mem_range] at ha hb
      have hcop : Nat.Coprime 2 M := Nat.Coprime.pow_right k (by decide)
      have hmod : 2 * a ≡ 2 * b [MOD M] := hab
      have heq := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at heq
    · intro d hd
      simp only [U, Finset.mem_filter, Finset.mem_range] at hd
      -- Since `M` is odd, `c = if d % 2 = 0 then d / 2 else (d + M) / 2` satisfies `(2 * c) % M = d`!
      have hModd : M % 2 = 1 := by
        dsimp [M]; rw [Nat.pow_mod]; simp
      let c := if d % 2 = 0 then d / 2 else (d + M) / 2
      refine ⟨c, ?_, ?_⟩
      · simp only [U, Finset.mem_filter, Finset.mem_range]
        dsimp [c]; split_ifs with h2
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by have := h3M; omega⟩
      · dsimp [c]; split_ifs with h2
        · rw [show 2 * (d / 2) = d by omega, Nat.mod_eq_of_lt hd.1]
        · rw [show 2 * ((d + M) / 2) = d + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd.1]
  -- Step 2: Averaging the 3 odd lifts over split `c ∈ U` visits every `y ∈ U` exactly once!
  have hodd_avg : ∑ c ∈ U, (if isSplit c then
      ((3 : ℝ) / 2) ^ p * min (g (((2 * c - 1) / 3) % B))
        (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B)))
      else 0) ≤ (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p * ∑ y ∈ U, g y := by
    have hmin_le_avg : ∀ c ∈ U, (if isSplit c then
        ((3 : ℝ) / 2) ^ p * min (g (((2 * c - 1) / 3) % B))
          (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B)))
        else 0) ≤
        if isSplit c then
          (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p *
            (g (((2 * c - 1) / 3) % B) + g (((2 * c - 1) / 3) % B + B) +
              g (((2 * c - 1) / 3) % B + 2 * B))
        else 0 := by
      intro c _
      split_ifs
      · have havg : ∀ a b d : ℝ, min a (min b d) ≤ (1 / 3 : ℝ) * (a + b + d) := fun a b d => by
          have h1 : min a (min b d) ≤ a := min_le_left _ _
          have h2 : min a (min b d) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
          have h3 : min a (min b d) ≤ d := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hmul := mul_le_mul_of_nonneg_left
          (havg (g (((2 * c - 1) / 3) % B)) (g (((2 * c - 1) / 3) % B + B))
            (g (((2 * c - 1) / 3) % B + 2 * B)))
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) p)
        linarith
      · exact le_rfl
    refine (Finset.sum_le_sum hmin_le_avg).trans_eq ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    -- Bijection `(c ∈ U.filter isSplit, j ∈ Fin 3) ↦ ((2*c - 1)/3) % B + j * B ∈ U`!
    let S := U.filter (fun c => isSplit c = true)
    have hsum3 : ∑ c ∈ S, (g (((2 * c - 1) / 3) % B) + g (((2 * c - 1) / 3) % B + B) +
          g (((2 * c - 1) / 3) % B + 2 * B)) =
        ∑ p ∈ S ×ˢ Finset.range 3, g (((2 * p.1 - 1) / 3) % B + p.2 * B) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [Finset.sum_range_succ, add_assoc]
    rw [hsum3]
    refine Finset.sum_bij (fun p _ => ((2 * p.1 - 1) / 3) % B + p.2 * B) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨c, j⟩ hp
      simp only [S, U, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp ⊢
      obtain ⟨⟨⟨hcM, _⟩, hs⟩, hj⟩ := hp
      rw [isSplit_iff] at hs
      have hlt : ((2 * c - 1) / 3) % B + j * B < M := by
        have := Nat.mod_lt ((2 * c - 1) / 3) hBpos; nlinarith
      have h3B : 3 ∣ B := dvd_pow_self 3 (by omega)
      have hmod3 : (((2 * c - 1) / 3) % B + j * B) % 3 = ((2 * c - 1) / 3) % 3 := by
        rcases h3B with ⟨q, hq⟩
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨q, hq⟩, hq,
          show j * (3 * q) = 3 * (j * q) by ring, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      exact ⟨hlt, by rw [hmod3]; omega⟩
    · intro ⟨c₁, j₁⟩ hp₁ ⟨c₂, j₂⟩ hp₂ heq
      simp only [S, U, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
      obtain ⟨⟨⟨hc1, _⟩, hs1⟩, hj1⟩ := hp₁
      obtain ⟨⟨⟨hc2, _⟩, hs2⟩, hj2⟩ := hp₂
      have hrem1 : ((2 * c₁ - 1) / 3) % B < B := Nat.mod_lt _ hBpos
      have hrem2 : ((2 * c₂ - 1) / 3) % B < B := Nat.mod_lt _ hBpos
      have hj_eq : j₁ = j₂ := by
        have h1 := congrArg (· / B) heq
        rw [Nat.add_mul_div_right _ _ hBpos, Nat.add_mul_div_right _ _ hBpos,
          Nat.div_eq_of_lt hrem1, Nat.div_eq_of_lt hrem2, zero_add, zero_add] at h1
        exact h1
      subst hj_eq
      have hmodB : ((2 * c₁ - 1) / 3) % B = ((2 * c₂ - 1) / 3) % B := by dsimp only at heq; omega
      rw [isSplit_iff] at hs1 hs2
      have h3eq1 : 3 * ((2 * c₁ - 1) / 3) = 2 * c₁ - 1 := by omega
      have h3eq2 : 3 * ((2 * c₂ - 1) / 3) = 2 * c₂ - 1 := by omega
      -- Multiply `hmodB` by `3`: `(2*c₁ - 1) ≡ (2*c₂ - 1) [MOD 3*B = M]`!
      have hmodM : (2 * c₁ - 1) % M = (2 * c₂ - 1) % M := by
        rw [hM, ← h3eq1, ← h3eq2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmodB]
      have h2eq : 2 * c₁ ≡ 2 * c₂ [MOD M] := by
        have h1 : (2 * c₁ - 1) + 1 = 2 * c₁ := by omega
        have h2 : (2 * c₂ - 1) + 1 = 2 * c₂ := by omega
        rw [← h1, ← h2]
        exact Nat.ModEq.add_right 1 hmodM
      have hcop : Nat.Coprime 2 M := Nat.Coprime.pow_right k (by decide)
      have hc_eq := Nat.ModEq.cancel_left_of_coprime hcop.symm h2eq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hc_eq
      exact Prod.ext hc_eq rfl
    · intro y hy
      simp only [U, Finset.mem_filter, Finset.mem_range] at hy
      -- Preimage: `j = y / B`, and `2 * c ≡ 3 * (y % B) + 1 [MOD M]`!
      have hModd : M % 2 = 1 := by
        dsimp [M]; rw [Nat.pow_mod]; simp
      let w := 3 * (y % B) + 1
      have hw_lt : w < M := by have := Nat.mod_lt y hBpos; omega
      let c := if w % 2 = 0 then w / 2 else (w + M) / 2
      have hc_lt : c < M := by dsimp [c]; split_ifs <;> omega
      have h2c : (2 * c) % M = w := by
        dsimp [c]; split_ifs with h2
        · rw [show 2 * (w / 2) = w by omega, Nat.mod_eq_of_lt hw_lt]
        · rw [show 2 * ((w + M) / 2) = w + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]
      have h3B : 3 ∣ B := dvd_pow_self 3 (by omega)
      have hy3 : (y % B) % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd y h3B]; exact hy.2
      have h2c_mod9 : (2 * c) % 9 = w % 9 := by
        rw [← Nat.mod_mod_of_dvd (2 * c) h9M, h2c]
      have hw_mod9 : w % 9 = 4 ∨ w % 9 = 7 := by dsimp [w]; omega
      have hs : isSplit c = true := by rw [isSplit_iff]; omega
      refine ⟨(c, y / B), ?_, ?_⟩
      · simp only [S, U, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨⟨hc_lt, by rw [isSplit_iff] at hs; omega⟩, hs⟩,
          Nat.div_lt_of_lt_mul (by have := hy.1; omega)⟩
      · have h2c_sub : (2 * c - 1) % M = 3 * (y % B) := by
          have h1 : 2 * c = M * (2 * c / M) + w := by rw [← h2c]; exact (Nat.div_add_mod (2 * c) M).symm
          have h2 : 2 * c - 1 = M * (2 * c / M) + 3 * (y % B) := by dsimp [w] at h1; omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt y hBpos; omega)]
        have h3div : ((2 * c - 1) / 3) % B = y % B := by
          have h3eq : 3 * ((2 * c - 1) / 3) = 2 * c - 1 := by rw [isSplit_iff] at hs; omega
          have hmul : 3 * (((2 * c - 1) / 3) % B) = 3 * (y % B) := by
            rw [← Nat.mul_mod_mul_left, ← hM, h3eq, h2c_sub]
          omega
        rw [h3div, Nat.mul_comm (y / B) B, Nat.add_comm]
        exact Nat.div_add_mod y B
  -- Step 3: Combine `lam * ∑ g ≤ ∑ worstLiftOp g ≤ (2^(-p) + 1/3 * (3/2)^p) * ∑ g`!
  have hsum_eig : lam * ∑ c ∈ U, g c ≤
      ((2 : ℝ) ^ (-p) + (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p) * ∑ c ∈ U, g c := by
    rw [Finset.mul_sum]
    calc ∑ c ∈ U, lam * g c
        ≤ ∑ c ∈ U, worstLiftOp k p g c := Finset.sum_le_sum fun c hc =>
            hg_eig c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2
      _ = ∑ c ∈ U, ((2 : ℝ) ^ (-p) * g ((2 * c) % M) +
            if isSplit c then
              ((3 : ℝ) / 2) ^ p * min (g (((2 * c - 1) / 3) % B))
                (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B)))
            else 0) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          dsimp only [worstLiftOp]
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hc).1),
            if_neg (Finset.mem_filter.mp hc).2]
      _ = (2 : ℝ) ^ (-p) * ∑ c ∈ U, g ((2 * c) % M) +
            ∑ c ∈ U, (if isSplit c then
              ((3 : ℝ) / 2) ^ p * min (g (((2 * c - 1) / 3) % B))
                (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B)))
            else 0) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (-p) * ∑ c ∈ U, g c + (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p * ∑ c ∈ U, g c := by
          rw [hperm_even]; exact add_le_add le_rfl hodd_avg
      _ = ((2 : ℝ) ^ (-p) + (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ p) * ∑ c ∈ U, g c := by ring
  exact le_of_mul_le_mul_right hsum_eig hS_pos

end Langlands.ComponentDensity85
