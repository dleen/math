import DleenMath.IntervalEndpoints.MomentCertificates
import DleenMath.IntervalEndpoints.SparseWords

/-!
# All-length sixteenth-moment transfer bounds in base 5/2

The finite certificates are kernel checked. This file supplies the real
normalization producing the exact factor 2^288 in `eq:sparse-collision`.
The analytic sampling, orthogonality and Fourier assembly are separate steps.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- The carry filter stays on the manuscript's five even carry states. -/
theorem collision_carry_closed (z d : ℤ) (hz : -4 ≤ z ∧ z ≤ 4)
    (hd : -8 ≤ d ∧ d ≤ 8) (hdiv : 5 ∣ z + d) :
    -4 ≤ 2 * ((z + d) / 5) ∧ 2 * ((z + d) / 5) ≤ 4 ∧ Even (2 * ((z + d) / 5)) := by
  obtain ⟨k, hk⟩ := hdiv
  have heq : (z + d) / 5 = k := by rw [hk]; simp
  rw [heq]
  refine ⟨?_, ?_, ⟨k, by ring⟩⟩ <;> omega

/-- The finite-state transfer inequality after normalization by the number of
admissible block fillings. The assumptions on N are exactly the boundary-law
filling lower bound in the paper, and are quantified explicitly. -/
theorem collision_normalization (K b C I N : ℕ) (hK : K ≤ 2) (hb : 2 * K ≤ b)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hI : I ≤ 2 ^ 224 * C ^ b) (hN : lam ^ (b - 2 * K) ≤ (N : ℝ)) :
    (I : ℝ) / (N : ℝ) ^ 16 ≤ 2 ^ 288 * ((C : ℝ) / lam ^ 16) ^ b := by
  have hlp : 0 < lam := lt_of_lt_of_le zero_lt_one hl1
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos hlp _) hN
  have hpowN : lam ^ (16 * (b - 2 * K)) ≤ (N : ℝ) ^ 16 := by
    rw [show 16 * (b - 2 * K) = (b - 2 * K) * 16 by omega, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hlp.le _) hN 16
  have hpowK : lam ^ (32 * K) ≤ (2 : ℝ) ^ 64 := by
    calc
      _ ≤ (2 : ℝ) ^ (32 * K) := pow_le_pow_left₀ hlp.le hl2 _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : lam ^ (16 * b) ≤ (2 : ℝ) ^ 64 * (N : ℝ) ^ 16 := by
    calc
      _ = lam ^ (16 * (b - 2 * K)) * lam ^ (32 * K) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ (N : ℝ) ^ 16 * (2 : ℝ) ^ 64 := mul_le_mul hpowN hpowK (by positivity) (by positivity)
      _ = _ := by ring
  have hratio : 1 / (N : ℝ) ^ 16 ≤ (2 : ℝ) ^ 64 / lam ^ (16 * b) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa using hden
  have hIr : (I : ℝ) ≤ (2 : ℝ) ^ 224 * (C : ℝ) ^ b := by exact_mod_cast hI
  calc
    _ ≤ ((2 : ℝ) ^ 224 * (C : ℝ) ^ b) / (N : ℝ) ^ 16 :=
      div_le_div_of_nonneg_right hIr (by positivity)
    _ ≤ ((2 : ℝ) ^ 224 * (C : ℝ) ^ b) * ((2 : ℝ) ^ 64 / lam ^ (16 * b)) := by
      have h := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (2 : ℝ) ^ 224 * (C : ℝ) ^ b)
      simpa only [mul_one_div] using h
    _ = _ := by
      rw [div_pow, ← pow_mul, show (288 : ℕ) = 224 + 64 by norm_num, pow_add]
      ring

/-- `eq:sparse-collision` for K=1 at every length and every transfer state.
Here I is the exact unrestricted congruence-path count of the transfer. -/
theorem sparse_collision_bound_one (b i N : ℕ)
    (hi : i < MomentTransfer.stateCount false) (hb : 2 ≤ b)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 2) ≤ (N : ℝ)) :
    (MomentTransfer.iterate false b i : ℝ) / (N : ℝ) ^ 16 ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  exact collision_normalization 1 b 536 _ N (by omega) (by omega) lam hl1 hl2
    (MomentTransfer.collision_bound_one b i hi) hN

/-- `eq:sparse-collision` for K=2 at every length and every transfer state. -/
theorem sparse_collision_bound_two (b i N : ℕ)
    (hi : i < MomentTransfer.stateCount true) (hb : 4 ≤ b)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 4) ≤ (N : ℝ)) :
    (MomentTransfer.iterate true b i : ℝ) / (N : ℝ) ^ 16 ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  exact collision_normalization 2 b 124 _ N (by omega) (by omega) lam hl1 hl2
    (MomentTransfer.collision_bound_two b i hi) hN

/-- The K=1 normalization with the actual sparse-word filling count; the
filling lower bound is discharged by the proved characteristic-root estimate. -/
theorem collision_bound_with_sparse_fillings_one (b i : ℕ)
    (hi : i < MomentTransfer.stateCount false) (hb : 2 ≤ b)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    (MomentTransfer.iterate false b i : ℝ) / (sparseWordCount 1 (b - 2) : ℝ) ^ 16 ≤
      2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  apply sparse_collision_bound_one b i _ hi hb lam hl1 hl2
  exact (sparseWordCount_bounds 1 lam hl1 (by simpa using hroot) (b - 2)).1

/-- The K=2 normalization with the actual sparse-word filling count. -/
theorem collision_bound_with_sparse_fillings_two (b i : ℕ)
    (hi : i < MomentTransfer.stateCount true) (hb : 4 ≤ b)
    (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    (MomentTransfer.iterate true b i : ℝ) / (sparseWordCount 2 (b - 4) : ℝ) ^ 16 ≤
      2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  apply sparse_collision_bound_two b i _ hi hb lam hl1 hl2
  exact (sparseWordCount_bounds 2 lam hl1 hroot (b - 4)).1

end DleenMath.IntervalEndpoints
