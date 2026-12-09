import Collatz.Corridor

/-!
# Pointwise exclusion of the periodic `110` tail

For the standard shortcut Collatz map, one `110` block sends `8m - 5` to
`9m - 5`.  After translating by the negative fixed point `-5`, every block
therefore multiplies by `9 / 8`.  Exact integrality at every block would make a
fixed positive integer divisible by arbitrarily high powers of eight.

This excludes only the infinite periodic tail `(110)∞`.  It does not exclude
mixed or aperiodic ballot-compatible tails in the `s = 3` orientation class.
-/

namespace Collatz

/-- A positive natural realizes one `110` block exactly when it has the form
`8m - 5`, with `m > 0`. -/
def At110Boundary (x : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ x = 8 * m - 5

/-- Every three-step block boundary of the shortcut orbit realizes `110`. -/
def Realizes110Tail (x : ℕ) : Prop :=
  ∀ q : ℕ, At110Boundary ((shortcutStep^[3 * q]) x)

/-- The first `blocks` three-step blocks of the shortcut orbit all realize
`110`. -/
def Realizes110Blocks (x blocks : ℕ) : Prop :=
  ∀ q < blocks, At110Boundary ((shortcutStep^[3 * q]) x)

/-- The exact standard-`+1` block equation for the `s = 3` residue class. -/
theorem shortcutStep_three_s3 (m : ℕ) (hm : 0 < m) :
    (shortcutStep^[3]) (8 * m - 5) = 9 * m - 5 := by
  have hodd₀ : Odd (8 * m - 5) := by
    rw [show 8 * m - 5 = 2 * (4 * m - 3) + 1 by omega]
    exact odd_two_mul_add_one (4 * m - 3)
  have hstep₀ : shortcutStep (8 * m - 5) = 12 * m - 7 := by
    rw [shortcutStep_of_odd hodd₀]
    have hnum : 3 * (8 * m - 5) + 1 = 2 * (12 * m - 7) := by omega
    rw [hnum]
    rw [Nat.mul_comm 2 (12 * m - 7)]
    exact Nat.mul_div_left (12 * m - 7) (n := 2) (by decide)
  have hodd₁ : Odd (12 * m - 7) := by
    rw [show 12 * m - 7 = 2 * (6 * m - 4) + 1 by omega]
    exact odd_two_mul_add_one (6 * m - 4)
  have hstep₁ : shortcutStep (12 * m - 7) = 18 * m - 10 := by
    rw [shortcutStep_of_odd hodd₁]
    have hnum : 3 * (12 * m - 7) + 1 = 2 * (18 * m - 10) := by omega
    rw [hnum]
    rw [Nat.mul_comm 2 (18 * m - 10)]
    exact Nat.mul_div_left (18 * m - 10) (n := 2) (by decide)
  have heven₂ : Even (18 * m - 10) := by
    exact ⟨9 * m - 5, by omega⟩
  change shortcutStep (shortcutStep (shortcutStep (8 * m - 5))) = 9 * m - 5
  rw [hstep₀, hstep₁, shortcutStep_of_even heven₂]
  have hnum : 18 * m - 10 = 2 * (9 * m - 5) := by omega
  rw [hnum]
  rw [Nat.mul_comm 2 (9 * m - 5)]
  exact Nat.mul_div_left (9 * m - 5) (n := 2) (by decide)

/-- Two exact odd shortcut equations followed by one exact even equation give
the translated `9/8` recurrence.  This algebraic bridge is valid over all
integers, including the negative cycle. -/
theorem integer_110_block_equation
    (x₀ x₁ x₂ x₃ : ℤ)
    (h₁ : 2 * x₁ = 3 * x₀ + 1)
    (h₂ : 2 * x₂ = 3 * x₁ + 1)
    (h₃ : 2 * x₃ = x₂) :
    8 * (x₃ + 5) = 9 * (x₀ + 5) := by
  nlinarith

/-- Any integer-valued sequence satisfying every exact `110` block recurrence
starts at the negative fixed point `-5`.  Positivity is not needed for this
arithmetic classification. -/
theorem integer_periodic110_tail_eq_neg_five
    (x : ℕ → ℤ)
    (hrec : ∀ q, 8 * (x (q + 1) + 5) = 9 * (x q + 5)) :
    x 0 = -5 := by
  have hform : ∀ q, (8 : ℤ) ^ q * (x q + 5) = 9 ^ q * (x 0 + 5) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        calc
          (8 : ℤ) ^ (q + 1) * (x (q + 1) + 5) =
              (8 : ℤ) ^ q * (8 * (x (q + 1) + 5)) := by ring
          _ = (8 : ℤ) ^ q * (9 * (x q + 5)) := by rw [hrec q]
          _ = 9 * ((8 : ℤ) ^ q * (x q + 5)) := by ring
          _ = 9 * ((9 : ℤ) ^ q * (x 0 + 5)) := by rw [ih]
          _ = (9 : ℤ) ^ (q + 1) * (x 0 + 5) := by ring
  by_contra hne
  let y : ℤ := x 0 + 5
  have hy : y ≠ 0 := by
    dsimp [y]
    omega
  let bound : ℕ := y.natAbs + 1
  have hdvd : (8 : ℤ) ^ bound ∣ y := by
    have hmul : (8 : ℤ) ^ bound ∣ (9 : ℤ) ^ bound * y := by
      rw [← hform bound]
      exact dvd_mul_right _ _
    have hcop : IsCoprime ((8 : ℤ) ^ bound) ((9 : ℤ) ^ bound) := by
      exact (by norm_num : IsCoprime (8 : ℤ) 9).pow
    exact hcop.dvd_of_dvd_mul_left hmul
  have hdvdNat : 8 ^ bound ∣ y.natAbs := by
    exact Int.natAbs_dvd_natAbs.mpr (by simpa using hdvd)
  have hle : 8 ^ bound ≤ y.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hy) hdvdNat
  have hpow : y.natAbs < 8 ^ bound := by
    dsimp [bound]
    have hstrong :=
      Nat.lt_pow_self (n := y.natAbs + 1) (a := 8) (by norm_num)
    omega
  omega

/-- Iterating `8 y(q+1) = 9 y(q)` gives the exact power identity. -/
theorem geometric_recurrence_closed_form
    (y : ℕ → ℕ)
    (hrec : ∀ q, 8 * y (q + 1) = 9 * y q) :
    ∀ q, 8 ^ q * y q = 9 ^ q * y 0 := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        8 ^ (q + 1) * y (q + 1) = 8 ^ q * (8 * y (q + 1)) := by
          rw [pow_succ]
          ring
        _ = 8 ^ q * (9 * y q) := by rw [hrec]
        _ = 9 * (8 ^ q * y q) := by ring
        _ = 9 * (9 ^ q * y 0) := by rw [ih]
        _ = 9 ^ (q + 1) * y 0 := by rw [pow_succ]; ring

/-- The same closed form needs the recurrence only through the requested
finite block horizon. -/
theorem finite_geometric_recurrence_closed_form
    (y : ℕ → ℕ) (blocks : ℕ)
    (hrec : ∀ q < blocks, 8 * y (q + 1) = 9 * y q) :
    8 ^ blocks * y blocks = 9 ^ blocks * y 0 := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
      have ih' : 8 ^ blocks * y blocks = 9 ^ blocks * y 0 :=
        ih (fun q hq ↦ hrec q (Nat.lt_trans hq (Nat.lt_succ_self blocks)))
      calc
        8 ^ (blocks + 1) * y (blocks + 1) =
            8 ^ blocks * (8 * y (blocks + 1)) := by rw [pow_succ]; ring
        _ = 8 ^ blocks * (9 * y blocks) := by
          rw [hrec blocks (Nat.lt_succ_self blocks)]
        _ = 9 * (8 ^ blocks * y blocks) := by ring
        _ = 9 * (9 ^ blocks * y 0) := by rw [ih']
        _ = 9 ^ (blocks + 1) * y 0 := by rw [pow_succ]; ring

/-- Exact integrality forces every power `8^q` to divide the initial value. -/
theorem eight_pow_dvd_initial
    (y : ℕ → ℕ)
    (hrec : ∀ q, 8 * y (q + 1) = 9 * y q) :
    ∀ q, 8 ^ q ∣ y 0 := by
  intro q
  have hclosed := geometric_recurrence_closed_form y hrec q
  have hdvd : 8 ^ q ∣ 9 ^ q * y 0 := by
    use y q
    omega
  exact (Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 8 9)) hdvd)

/-- Finite exact recurrence through `blocks` already forces the corresponding
power of eight to divide the initial translated value. -/
theorem eight_pow_dvd_initial_of_finite_recurrence
    (y : ℕ → ℕ) (blocks : ℕ)
    (hrec : ∀ q < blocks, 8 * y (q + 1) = 9 * y q) :
    8 ^ blocks ∣ y 0 := by
  have hclosed := finite_geometric_recurrence_closed_form y blocks hrec
  have hdvd : 8 ^ blocks ∣ 9 ^ blocks * y 0 := by
    use y blocks
    omega
  exact (Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 8 9)) hdvd)

/-- A fixed natural state realizing `blocks` consecutive `110` blocks lies in
the exact `-5` residue class modulo `8^blocks`. -/
theorem eight_pow_dvd_add_five_of_realizes110Blocks
    (x blocks : ℕ) (hblocks : Realizes110Blocks x blocks) :
    8 ^ blocks ∣ x + 5 := by
  let y : ℕ → ℕ := fun q ↦ (shortcutStep^[3 * q]) x + 5
  have hrec : ∀ q < blocks, 8 * y (q + 1) = 9 * y q := by
    intro q hq
    obtain ⟨m, hm, hstate⟩ := hblocks q hq
    have hnext : (shortcutStep^[3 * (q + 1)]) x = 9 * m - 5 := by
      rw [show 3 * (q + 1) = 3 + 3 * q by ring]
      rw [Function.iterate_add_apply]
      rw [hstate]
      exact shortcutStep_three_s3 m hm
    dsimp [y]
    rw [hstate, hnext]
    omega
  simpa [y] using eight_pow_dvd_initial_of_finite_recurrence y blocks hrec

/-- Computable pointwise coast bound: `blocks` exact `110` blocks from fixed
anchor `x` require `8^blocks ≤ x+5`. -/
theorem eight_pow_le_add_five_of_realizes110Blocks
    (x blocks : ℕ) (hblocks : Realizes110Blocks x blocks) :
    8 ^ blocks ≤ x + 5 := by
  exact Nat.le_of_dvd (by omega)
    (eight_pow_dvd_add_five_of_realizes110Blocks x blocks hblocks)

/-- Uniformization over a fixed positive anchor bound is permitted only after
the pointwise divisibility theorem: if `x ≤ B`, then every exact `110` coast
obeys `8^blocks ≤ B+5`. -/
theorem eight_pow_le_bound_add_five_of_realizes110Blocks
    {x blocks bound : ℕ} (hx : x ≤ bound)
    (hblocks : Realizes110Blocks x blocks) :
    8 ^ blocks ≤ bound + 5 := by
  exact (eight_pow_le_add_five_of_realizes110Blocks x blocks hblocks).trans
    (Nat.add_le_add_right hx 5)

/-- The explicit computable block-count form of the bounded-anchor coast
bound. -/
theorem blocks_le_log_eight_bound_add_five_of_realizes110Blocks
    {x blocks bound : ℕ} (hx : x ≤ bound)
    (hblocks : Realizes110Blocks x blocks) :
    blocks ≤ Nat.log 8 (bound + 5) := by
  exact Nat.le_log_of_pow_le (by norm_num)
    (eight_pow_le_bound_add_five_of_realizes110Blocks hx hblocks)

/-- No nonzero natural-valued sequence can satisfy the exact `9/8` recurrence
forever. -/
theorem geometric_recurrence_initial_eq_zero
    (y : ℕ → ℕ)
    (hrec : ∀ q, 8 * y (q + 1) = 9 * y q) :
    y 0 = 0 := by
  by_contra hne
  have hpos : 0 < y 0 := Nat.pos_of_ne_zero hne
  have hdvd := eight_pow_dvd_initial y hrec (y 0)
  have hle : 8 ^ y 0 ≤ y 0 := Nat.le_of_dvd hpos hdvd
  have hlt : y 0 < 8 ^ y 0 := Nat.lt_pow_self (by norm_num)
  omega

/-- There is no fixed natural-number state whose standard shortcut orbit has
the infinite periodic parity tail `(110)∞`. -/
theorem not_realizes110Tail (x : ℕ) : ¬ Realizes110Tail x := by
  intro htail
  let y : ℕ → ℕ := fun q ↦ (shortcutStep^[3 * q]) x + 5
  have hrec : ∀ q, 8 * y (q + 1) = 9 * y q := by
    intro q
    obtain ⟨m, hm, hstate⟩ := htail q
    have hnext : (shortcutStep^[3 * (q + 1)]) x = 9 * m - 5 := by
      rw [show 3 * (q + 1) = 3 + 3 * q by ring]
      rw [Function.iterate_add_apply]
      rw [hstate]
      exact shortcutStep_three_s3 m hm
    dsimp [y]
    rw [hstate, hnext]
    omega
  have hyzero := geometric_recurrence_initial_eq_zero y hrec
  simp [y] at hyzero

/-- No positive-or-natural shortcut orbit can enter an eventually periodic
`(110)∞` tail at any later time. -/
theorem not_eventually_realizes110Tail (x : ℕ) :
    ¬ ∃ k : ℕ, Realizes110Tail ((shortcutStep^[k]) x) := by
  rintro ⟨k, htail⟩
  exact not_realizes110Tail ((shortcutStep^[k]) x) htail

end Collatz
