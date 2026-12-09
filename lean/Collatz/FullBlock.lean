import Collatz.HercherCycleData
import Collatz.TargetPredecessorSeed

/-!
# A complete odd run followed by its complete even descent

The block map below is defined on natural numbers. On odd inputs, its two
valuation clocks give the exact parity runs of the actual shortcut dynamics.
No convergence or quantitative growth estimate is assumed.
-/

namespace Collatz.FullBlock

/-- Number of consecutive odd shortcut inputs. -/
def k (x : ℕ) : ℕ := padicValNat 2 (x + 1)

/-- Odd cofactor of the initial value plus one. -/
def a (x : ℕ) : ℕ := TargetPredecessorSeed.oddPart (x + 1)

/-- First even value after the odd run. -/
def peak (x : ℕ) : ℕ := 3 ^ k x * a x - 1

/-- Number of consecutive even shortcut inputs after the odd run. -/
def ell (x : ℕ) : ℕ := padicValNat 2 (peak x)

/-- Endpoint of one complete odd run and complete even descent. -/
def step (x : ℕ) : ℕ := TargetPredecessorSeed.oddPart (peak x)

theorem input_factorization (x : ℕ) : x + 1 = 2 ^ k x * a x :=
  (TargetPredecessorSeed.oddPart_factorization (x + 1)).symm

theorem a_pos (x : ℕ) : 0 < a x :=
  TargetPredecessorSeed.oddPart_positive (Nat.succ_pos x)

theorem a_odd (x : ℕ) : Odd (a x) :=
  TargetPredecessorSeed.oddPart_odd (Nat.succ_pos x)

private theorem valuation_pos_of_pos_even {n : ℕ} (hn : 0 < n) (he : Even n) :
    1 ≤ padicValNat 2 n := by
  by_contra h
  have hz : padicValNat 2 n = 0 := by omega
  have hf := TargetPredecessorSeed.oddPart_factorization n
  simp only [hz, pow_zero, one_mul] at hf
  have ho : Odd n := hf ▸ TargetPredecessorSeed.oddPart_odd hn
  exact (Nat.not_even_iff_odd.mpr ho) he

theorem k_pos {x : ℕ} (hx : Odd x) : 1 ≤ k x := by
  apply valuation_pos_of_pos_even (Nat.succ_pos x)
  obtain ⟨r, hr⟩ := hx
  exact ⟨r + 1, by omega⟩

theorem peak_pos {x : ℕ} (hx : Odd x) : 0 < peak x := by
  have hp : 3 ^ 1 ≤ 3 ^ k x := Nat.pow_le_pow_right (by norm_num) (k_pos hx)
  have ha := a_pos x
  norm_num at hp
  have hprod : 3 ≤ 3 ^ k x * a x := by nlinarith
  dsimp [peak]
  omega

theorem peak_even (x : ℕ) : Even (peak x) := by
  have ho : Odd (3 ^ k x * a x) :=
    ((by decide : Odd (3 : ℕ)).pow).mul (a_odd x)
  obtain ⟨r, hr⟩ := ho
  exact ⟨r, by dsimp [peak]; omega⟩

theorem ell_pos {x : ℕ} (hx : Odd x) : 1 ≤ ell x :=
  valuation_pos_of_pos_even (peak_pos hx) (peak_even x)

theorem step_pos {x : ℕ} (hx : Odd x) : 0 < step x :=
  TargetPredecessorSeed.oddPart_positive (peak_pos hx)

theorem step_odd {x : ℕ} (hx : Odd x) : Odd (step x) :=
  TargetPredecessorSeed.oddPart_odd (peak_pos hx)

theorem peak_factorization (x : ℕ) : peak x = 2 ^ ell x * step x :=
  (TargetPredecessorSeed.oddPart_factorization (peak x)).symm

theorem output_factorization (x : ℕ) : 3 ^ k x * a x = 2 ^ ell x * step x + 1 := by
  have hpos : 0 < 3 ^ k x * a x := Nat.mul_pos (by positivity) (a_pos x)
  have hf := peak_factorization x
  dsimp [peak] at hf
  omega

theorem input_sub_one (x : ℕ) : x = 2 ^ k x * a x - 1 := by
  have hf := input_factorization x
  omega

/-- The odd run reaches the stated peak in exactly `k x` steps. -/
theorem iterate_odd_run (x : ℕ) : shortcutStep^[k x] x = peak x := by
  calc
    shortcutStep^[k x] x = shortcutStep^[k x] (2 ^ k x * a x - 1) :=
      congrArg (shortcutStep^[k x]) (input_sub_one x)
    _ = peak x := by
      rw [shortcutStep_iterate_two_pow_mul_sub_one _ _ _ (a_pos x) le_rfl]
      simp [peak]

theorem odd_before_peak {x j : ℕ} (hj : j < k x) : Odd (shortcutStep^[j] x) := by
  have h := odd_shortcutStep_iterate_two_pow_mul_sub_one (a_pos x) hj
  rwa [← input_sub_one x] at h

/-- Closed form throughout the complete even descent, including its endpoint. -/
theorem iterate_even_descent {x j : ℕ} (hj : j ≤ ell x) :
    shortcutStep^[j] (peak x) = 2 ^ (ell x - j) * step x := by
  have hf : peak x = 2 ^ j * (2 ^ (ell x - j) * step x) := by
    rw [peak_factorization, ← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  rw [hf]
  exact HercherCycleData.iterate_halve _ j

theorem even_before_step {x j : ℕ} (hj : j < ell x) :
    Even (shortcutStep^[j] (peak x)) := by
  rw [iterate_even_descent hj.le]
  have he : ell x - j = (ell x - j - 1) + 1 := by omega
  refine ⟨2 ^ (ell x - j - 1) * step x, ?_⟩
  conv_lhs => rw [he, pow_succ]
  ring

/-- The full block is an actual shortcut iterate, with its exact two clocks. -/
theorem iterate_full_block (x : ℕ) :
    shortcutStep^[k x + ell x] x = step x := by
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_odd_run,
    iterate_even_descent le_rfl]
  simp

/-- The exact adjacent-block identity used by two-block growth estimates. -/
theorem adjacent_identity (x : ℕ) :
    2 ^ (ell x + k (step x)) * a (step x) =
      3 ^ k x * a x + (2 ^ ell x - 1) := by
  calc
    2 ^ (ell x + k (step x)) * a (step x) =
        2 ^ ell x * (step x + 1) := by
      rw [pow_add, Nat.mul_assoc, ← input_factorization]
    _ = 3 ^ k x * a x + (2 ^ ell x - 1) := by
      have hf := output_factorization x
      have hp : 0 < 2 ^ ell x := by positivity
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- A concrete two-block control, computed by the factorization dictionary. -/
theorem two_block_control : step 31 = 121 ∧ step 121 = 91 := by
  have valuation (e t : ℕ) (ht : t ≠ 0) (ho : ¬ 2 ∣ t) :
      padicValNat 2 (2 ^ e * t) = e := by
    rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by norm_num) ht,
      multiplicity_eq_zero_of_not_dvd ho, Nat.zero_add]
  have hk31 : k 31 = 5 := by
    change padicValNat 2 32 = 5
    rw [show 32 = 2 ^ 5 * 1 by norm_num]
    exact valuation 5 1 (by norm_num) (by norm_num)
  have hk121 : k 121 = 1 := by
    change padicValNat 2 122 = 1
    rw [show 122 = 2 ^ 1 * 61 by norm_num]
    exact valuation 1 61 (by norm_num) (by norm_num)
  have ha31 : a 31 = 1 := by
    have hf := input_factorization 31
    rw [hk31] at hf
    norm_num at hf
    omega
  have ha121 : a 121 = 61 := by
    have hf := input_factorization 121
    rw [hk121] at hf
    norm_num at hf
    omega
  have hp31 : peak 31 = 242 := by norm_num [peak, hk31, ha31]
  have hp121 : peak 121 = 182 := by norm_num [peak, hk121, ha121]
  constructor
  · rw [step, hp31, show 242 = 2 ^ 1 * 121 by norm_num,
      TargetPredecessorSeed.oddPart_two_pow_mul]
    norm_num [TargetPredecessorSeed.oddPart, Nat.divMaxPow,
      Nat.maxPowDvdDiv_of_not_dvd (by decide : ¬ 2 ∣ 121)]
  · rw [step, hp121, show 182 = 2 ^ 1 * 91 by norm_num,
      TargetPredecessorSeed.oddPart_two_pow_mul]
    norm_num [TargetPredecessorSeed.oddPart, Nat.divMaxPow,
      Nat.maxPowDvdDiv_of_not_dvd (by decide : ¬ 2 ∣ 91)]

end Collatz.FullBlock
