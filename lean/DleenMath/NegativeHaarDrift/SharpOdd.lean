import DleenMath.NegativeHaarDrift.OddIntercept

/-! # The phase-dependent intercept `B_p` from Theorem `rate` -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Finset
open scoped Classical

noncomputable def meanClimbs (p : ℕ) [Fact p.Prime] : ℝ := (residueSum p : ℝ) / twoOrder p
noncomputable def phaseDebt (p : ℕ) [Fact p.Prime] (j : ℕ) : ℝ :=
  (∑ i ∈ range j, 2 ^ i % p : ℕ) - meanClimbs p * j
noncomputable def phaseIntercept (p : ℕ) [Fact p.Prime] (j : ℕ) : ℝ :=
  2 * phaseDebt p j + min 0 (1 - alpha p * (2 * ((p : ℝ) - ((2 ^ j % p : ℕ) : ℝ)) + 1))
noncomputable def sharpIntercept (p : ℕ) [Fact p.Prime] (hp : Odd p) : ℝ :=
  3 + ((range (twoOrder p)).image (phaseIntercept p)).min'
    ((Finset.nonempty_range_iff.mpr (twoOrder_pos p hp).ne').image _)

variable (p : ℕ) [Fact p.Prime]

theorem alpha_range (hp : Odd p) : 0 < alpha p ∧ alpha p < 1 := by
  have hd := twoOrder_pos p hp
  have hS := residueSum_lt p hp
  have hden : (0 : ℝ) < (p : ℝ) * twoOrder p := by
    exact_mod_cast Nat.mul_pos (Fact.out : Nat.Prime p).pos hd
  constructor
  · exact div_pos (by exact_mod_cast hS.1) hden
  · rw [alpha, div_lt_one hden]
    exact_mod_cast hS.2

theorem alpha_mul_prime (hp : Odd p) : alpha p * p = meanClimbs p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hd0 : (twoOrder p : ℝ) ≠ 0 := by exact_mod_cast (twoOrder_pos p hp).ne'
  unfold alpha meanClimbs
  field_simp

theorem two_residue_mod (n : ℕ) : 2 ^ n % p = 2 ^ (n % twoOrder p) % p := by
  have hZ : (2 : ZMod p) ^ (n % twoOrder p) = (2 : ZMod p) ^ n := pow_mod_orderOf _ _
  have hh : ((2 ^ (n % twoOrder p) : ℕ) : ZMod p) = ((2 ^ n : ℕ) : ZMod p) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hZ
  simpa only [ZMod.val_natCast] using (congrArg ZMod.val hh).symm

theorem sharpIntercept_le (hp : Odd p) (j : ℕ) (hj : j < twoOrder p) :
    sharpIntercept p hp ≤ 3 + phaseIntercept p j := by
  unfold sharpIntercept
  have hh := Finset.min'_le ((range (twoOrder p)).image (phaseIntercept p)) (phaseIntercept p j)
    (Finset.mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)
  linarith

/-- Exact periodic-phase accounting, discarding only the nonnegative surplus
from zero blocks. -/
theorem block_phase_surplus (hp : Odd p) (h l : ℕ) :
    alpha p * (2 * p * (h + l)) + 3 + 2 * phaseDebt p (h % twoOrder p) ≤
      ((2 * (1 + (∑ i ∈ range h, 2 ^ i % p) + p * l) + 1 : ℕ) : ℝ) := by
  have hd := twoOrder_pos p hp
  have hd0 : (twoOrder p : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmean : meanClimbs p * twoOrder p = residueSum p := div_mul_cancel₀ _ hd0
  have hα := alpha_mul_prime p hp
  have hα1 := (alpha_range p hp).2.le
  have hpR : (0 : ℝ) ≤ p := by positivity
  have hmeanle : meanClimbs p ≤ p := by nlinarith [mul_le_mul_of_nonneg_right hα1 hpR]
  have hnonneg : 0 ≤ ((p : ℝ) - meanClimbs p) * (l : ℝ) := mul_nonneg (sub_nonneg.mpr hmeanle) (by positivity)
  have hs := periodic_sum_divmod (fun i => 2 ^ i % p) (twoOrder p) hd (two_residue_periodic p) h
  have hsR := congrArg (fun n : ℕ => (n : ℝ)) hs
  have hh := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div h (twoOrder p))
  push_cast at hsR hh
  have hhMean := congrArg (fun z : ℝ => meanClimbs p * z) hh
  have hqMean := congrArg (fun z : ℝ => (h / twoOrder p : ℕ) * z) hmean
  have htime := congrArg (fun z : ℝ => 2 * z * (h + l)) hα
  change alpha p * _ + 3 + 2 * ((∑ i ∈ range (h % twoOrder p), 2 ^ i % p : ℕ) -
    meanClimbs p * ((h % twoOrder p : ℕ) : ℝ)) ≤ _
  push_cast
  dsimp [residueSum] at hmean hqMean
  push_cast at hmean hqMean
  nlinarith

variable {k : Type*} [Field k] [CharP k p]
include p

/-- The sharper all-time bound with exactly the finite minimum defining
`B_p` in equation `intercept`. -/
theorem odd_prime_sharp_bound (hp : Odd p) (a : k) {μ : k} (hμ : μ ≠ 0) (n : ℕ) :
    alpha p * n + sharpIntercept p hp ≤
      (((T a μ)^[n] (C a + (1 - X) * X ^ 2)).natDegree : ℝ) := by
  rw [normalized_T_degree a hμ]
  let j := n / (2 * p)
  let u := n % (2 * p)
  obtain ⟨h, l, b, A, hj, hb, hr, hstate, hdegree⟩ := odd_block_degree_accounting (k := k) p hp j
  let e : k[X] := (W 1)^[p * j] X
  have hepos : 0 < e.natDegree := W_iterate_positive (by simp) (by simp) _
  have hezero : e.coeff 0 = 0 := by dsimp [e]; rw [hstate]; simp [mul_coeff_zero]
  have hcount : b + 1 ≤ climbCount (1 : k) p e := by
    dsimp [e]
    rw [hstate]
    by_cases hA : A.coeff 0 = 0
    · rw [(p_step_return_zero p b A hA).2]
      have := (Fact.out : Nat.Prime p).two_le
      omega
    · rw [(p_step_return_nonzero p b hb A hA).2]
  have hu : u < 2 * p := Nat.mod_lt _ (by have := (Fact.out : Nat.Prime p).pos; omega)
  have hα := alpha_range p hp
  have hwithin := T_prefix_trough a p (b + 1) u (by have := (Fact.out : Nat.Prime p).two_le; omega)
    hu e hepos hezero hcount (alpha p) hα.1.le hα.2.le
  have hbase := block_phase_surplus p hp h l
  have hjR : (h : ℝ) + l = j := by exact_mod_cast hj
  rw [hjR, ← hdegree] at hbase
  change alpha p * (2 * p * j) + 3 + 2 * phaseDebt p (h % twoOrder p) ≤ (2 * e.natDegree + 1 : ℕ) at hbase
  have hphase := two_residue_mod p h
  have hrphase : b + 1 = 2 ^ (h % twoOrder p) % p := hr.trans hphase
  rw [hrphase] at hwithin
  have hmin := sharpIntercept_le p hp (h % twoOrder p) (Nat.mod_lt _ (twoOrder_pos p hp))
  unfold phaseIntercept at hmin
  have htime : (n : ℝ) = u + 2 * p * j := by
    have hh := Nat.mod_add_div n (2 * p)
    change u + 2 * p * j = n at hh
    exact_mod_cast hh.symm
  have htimeα := congrArg (fun z : ℝ => alpha p * z) htime
  have hseed : embed a (X : k[X]) = C a + (1 - X) * X ^ 2 := by simp [embed, center]
  have heq : (T a (1 : k))^[n] (C a + (1 - X) * X ^ 2) = (T a 1)^[u] (embed a e) := by
    rw [← hseed]
    have hn : n = u + 2 * (p * j) := by
      have hh := Nat.mod_add_div n (2 * p)
      change u + 2 * p * j = n at hh
      nlinarith
    conv_lhs => rw [hn]
    rw [Function.iterate_add_apply, T_even_embed]
  rw [heq]
  push_cast at hwithin hbase
  nlinarith

end DleenMath.NegativeHaarDrift
