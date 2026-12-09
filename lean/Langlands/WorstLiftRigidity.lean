import Langlands.ComponentDensity85
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Strict Finite-Level Worst-Lift Endpoint Rigidity at `p = 1` (Paper 09, Theorem 5(3))

For every level `k ≥ 2`, at the endpoint `p = 1` (where the mean ceiling
`2^(-p) + (1/3) * (3/2)^p` equals `1`):

1. `no_nonzero_nonneg_subeigenfunction_at_one`: there is NO nonzero nonnegative
   function `g` on `(ℤ / 3^k ℤ)ˣ` satisfying `g ≤ worstLiftOp k 1 g`.
2. `strict_endpoint_gap_at_one`: there exists `ε > 0` (depending only on `k`) such that
   every feasible multiplier `λ` for a nonzero nonnegative sub-eigenfunction `g` at `p = 1`
   obeys `λ ≤ 1 - ε < 1`, i.e., `λ_max(k, 1) < 1`.
-/

namespace Langlands.WorstLiftRigidity

open Finset Filter Real
open Langlands.SwarCert Langlands.CartierComponentZeta Langlands.ComponentDensity85

/-- Periodicity descent for a `3^m`-periodic solution `f : ℕ → ℝ` of the finite-depth
endpoint equation `f(x) = (1/2) f(2x) + 1_{x ≡ 2 (mod 3)} (3/2) f((2x - 1)/3)` for `x ≥ 1`. -/
private lemma endpoint_periodic_eq_zero : ∀ (m : ℕ) (f : ℕ → ℝ),
    (∀ x, f (x + 3 ^ m) = f x) →
    (∀ x, 1 ≤ x → f x = (1 / 2 : ℝ) * f (2 * x) +
      if x % 3 = 2 then (3 / 2 : ℝ) * f ((2 * x - 1) / 3) else 0) →
    ∀ x, f x = 0
  | 0, f, hper, heq => by
    have hconst : ∀ x, f x = f 1 := by
      have h0 : ∀ x, f x = f 0 := by
        intro x
        induction x with
        | zero => rfl
        | succ x ih => simpa [pow_zero] using (hper x).trans ih
      intro x; rw [h0 x, h0 1]
    have h1 := heq 1 (by omega)
    simp only [show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero] at h1
    rw [hconst (2 * 1)] at h1
    have hf1 : f 1 = 0 := by linarith
    intro x; rw [hconst x, hf1]
  | m + 1, f, hper, heq => by
    have hper_mul : ∀ t x, f (x + t * 3 ^ (m + 1)) = f x := by
      intro t
      induction t with
      | zero => intro x; simp
      | succ t ih =>
        intro x
        rw [show x + (t + 1) * 3 ^ (m + 1) = (x + t * 3 ^ (m + 1)) + 3 ^ (m + 1) by ring,
          hper, ih]
    -- First show `f (y + 2 * 3^m) = f y` for all `y`.
    have hstep2 : ∀ y, f (y + 2 * 3 ^ m) = f y := by
      intro y
      -- Shift `y` to an odd integer `y'` with the same `f`-values using `3^(m+1)` (which is odd).
      have h3odd : 3 ^ (m + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
      let y' := if y % 2 = 1 then y else y + 3 ^ (m + 1)
      have hy'_odd : y' % 2 = 1 := by dsimp [y']; split_ifs <;> omega
      have hy'_ge1 : 1 ≤ y' := by omega
      have hfy' : f y' = f y := by
        dsimp [y']; split_ifs
        · rfl
        · exact hper y
      have hfy'_shift : f (y' + 2 * 3 ^ m) = f (y + 2 * 3 ^ m) := by
        dsimp [y']; split_ifs
        · rfl
        · rw [show y + 3 ^ (m + 1) + 2 * 3 ^ m = (y + 2 * 3 ^ m) + 3 ^ (m + 1) by ring]
          exact hper (y + 2 * 3 ^ m)
      -- Choose `x = (3 * y' + 1) / 2 ≥ 2`, so `2 * x - 1 = 3 * y'` and `x % 3 = 2`.
      let x := (3 * y' + 1) / 2
      have h2x : 2 * x = 3 * y' + 1 := by dsimp [x]; omega
      have hx_ge1 : 1 ≤ x := by omega
      have hx_mod3 : x % 3 = 2 := by omega
      have hdiv1 : (2 * x - 1) / 3 = y' := by omega
      have hx'_mod3 : (x + 3 ^ (m + 1)) % 3 = 2 := by
        have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
        obtain ⟨q, hq⟩ := h3dvd
        omega
      have hdiv2 : (2 * (x + 3 ^ (m + 1)) - 1) / 3 = y' + 2 * 3 ^ m := by
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
        omega
      have he1 := heq x hx_ge1
      have he2 := heq (x + 3 ^ (m + 1)) (by omega)
      rw [if_pos hx_mod3, hdiv1] at he1
      rw [if_pos hx'_mod3, hdiv2] at he2
      have hfx : f (x + 3 ^ (m + 1)) = f x := hper x
      have hf2x : f (2 * (x + 3 ^ (m + 1))) = f (2 * x) := by
        rw [show 2 * (x + 3 ^ (m + 1)) = 2 * x + 2 * 3 ^ (m + 1) by ring]
        exact hper_mul 2 (2 * x)
      rw [hfx, hf2x] at he2
      rw [← hfy'_shift, ← hfy']
      linarith
    -- Now `f (y + 3^m) = f (y + 4 * 3^m) = f (y + 2 * 3^m) = f y`!
    have hper_m : ∀ x, f (x + 3 ^ m) = f x := by
      intro x
      calc f (x + 3 ^ m)
          = f ((x + 3 ^ m) + 3 ^ (m + 1)) := (hper (x + 3 ^ m)).symm
        _ = f ((x + 2 * 3 ^ m) + 2 * 3 ^ m) := by
            congr 1; rw [pow_succ']; ring
        _ = f (x + 2 * 3 ^ m) := hstep2 (x + 2 * 3 ^ m)
        _ = f x := hstep2 x
    exact endpoint_periodic_eq_zero m f hper_m heq

/-- **Paper 09, Theorem 5(3) (Part 1 — No endpoint sub-eigenfunction at `p = 1`):**
For every level `k ≥ 2`, there exists NO nonzero nonnegative function `g : ℕ → ℝ`
on the units `(ℤ / 3^k ℤ)ˣ` satisfying `g(c) ≤ (F_{k,1} g)(c)` for all units `c`. -/
theorem no_nonzero_nonneg_subeigenfunction_at_one {k : ℕ} (hk : 2 ≤ k)
    (g : ℕ → ℝ)
    (hg_nonneg : ∀ c < 3 ^ k, c % 3 ≠ 0 → 0 ≤ g c)
    (hg_nz : ∃ c < 3 ^ k, c % 3 ≠ 0 ∧ 0 < g c)
    (hg_eig : ∀ c < 3 ^ k, c % 3 ≠ 0 → g c ≤ worstLiftOp k 1 g c) :
    False := by
  let M := 3 ^ k
  let B := 3 ^ (k - 1)
  have hM : M = 3 * B := by
    dsimp [M, B]
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
  have hBpos : 0 < B := by positivity
  have hMpos : 0 < M := by positivity
  have h3M : 3 ∣ M := dvd_pow_self 3 (by omega)
  have h9M : 9 ∣ M := by
    change 3 ^ 2 ∣ 3 ^ k
    exact Nat.pow_dvd_pow 3 hk
  let U := (Finset.range M).filter (fun c => c % 3 ≠ 0)
  let S := U.filter (fun c => isSplit c = true)
  -- Step 1: `c ↦ (2 * c) % M` permutes `U`.
  have hperm_even : ∑ c ∈ U, g ((2 * c) % M) = ∑ c ∈ U, g c := by
    refine Finset.sum_bij (fun c _ => (2 * c) % M) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro c hc
      simp only [U, Finset.mem_filter, Finset.mem_range] at hc ⊢
      exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M]; omega⟩
    · intro a ha b hb hab
      simp only [U, Finset.mem_filter, Finset.mem_range] at ha hb
      have hcop : Nat.Coprime 2 M := Nat.Coprime.pow_right k (by decide)
      have heq := Nat.ModEq.cancel_left_of_coprime hcop.symm (show 2 * a ≡ 2 * b [MOD M] from hab)
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at heq
    · intro d hd
      simp only [U, Finset.mem_filter, Finset.mem_range] at hd
      have hModd : M % 2 = 1 := by dsimp [M]; rw [Nat.pow_mod]; simp
      let c := if d % 2 = 0 then d / 2 else (d + M) / 2
      refine ⟨c, ?_, ?_⟩
      · simp only [U, Finset.mem_filter, Finset.mem_range]
        dsimp [c]; split_ifs with h2
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by have := h3M; omega⟩
      · dsimp [c]; split_ifs with h2
        · rw [show 2 * (d / 2) = d by omega, Nat.mod_eq_of_lt hd.1]
        · rw [show 2 * ((d + M) / 2) = d + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hd.1]
  -- Step 2: Bijection `(c ∈ S, j < 3) ↦ ((2*c - 1)/3) % B + j * B ∈ U`.
  have hodd_bij :
      ∑ c ∈ S, (g (((2 * c - 1) / 3) % B) + g (((2 * c - 1) / 3) % B + B) +
        g (((2 * c - 1) / 3) % B + 2 * B)) = ∑ y ∈ U, g y := by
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
      have hModd : M % 2 = 1 := by dsimp [M]; rw [Nat.pow_mod]; simp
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
          have h1 : 2 * c = M * (2 * c / M) + w := by
            rw [← h2c]; exact (Nat.div_add_mod (2 * c) M).symm
          have h2 : 2 * c - 1 = M * (2 * c / M) + 3 * (y % B) := by dsimp [w] at h1; omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt y hBpos; omega)]
        have h3div : ((2 * c - 1) / 3) % B = y % B := by
          have h3eq : 3 * ((2 * c - 1) / 3) = 2 * c - 1 := by rw [isSplit_iff] at hs; omega
          have hmul : 3 * (((2 * c - 1) / 3) % B) = 3 * (y % B) := by
            rw [← Nat.mul_mod_mul_left, ← hM, h3eq, h2c_sub]
          omega
        rw [h3div, Nat.mul_comm (y / B) B, Nat.add_comm]
        exact Nat.div_add_mod y B
  -- Step 3: Evaluate `worstLiftOp k 1 g c` on `U` and squeeze the sum!
  have hw_eval : ∀ c ∈ U, worstLiftOp k 1 g c =
      (1 / 2 : ℝ) * g ((2 * c) % M) +
        if isSplit c then
          (3 / 2 : ℝ) * min (g (((2 * c - 1) / 3) % B))
            (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B)))
        else 0 := by
    intro c hc
    dsimp only [worstLiftOp]
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hc).1),
        if_neg (Finset.mem_filter.mp hc).2]
    have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    have h3 : ((3 : ℝ) / 2) ^ (1 : ℝ) = 3 / 2 := by norm_num
    rw [h2, h3]
  -- Define the averaged linear operator `avgOp c`.
  let avgOp : ℕ → ℝ := fun c =>
    (1 / 2 : ℝ) * g ((2 * c) % M) +
      if isSplit c then
        (1 / 2 : ℝ) * (g (((2 * c - 1) / 3) % B) + g (((2 * c - 1) / 3) % B + B) +
          g (((2 * c - 1) / 3) % B + 2 * B))
      else 0
  have hle_avg : ∀ c ∈ U, worstLiftOp k 1 g c ≤ avgOp c := by
    intro c hc
    rw [hw_eval c hc]
    dsimp only [avgOp]
    split_ifs
    · have h1 : min (g (((2 * c - 1) / 3) % B))
          (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B))) ≤
          g (((2 * c - 1) / 3) % B) := min_le_left _ _
      have h2 : min (g (((2 * c - 1) / 3) % B))
          (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B))) ≤
          g (((2 * c - 1) / 3) % B + B) := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : min (g (((2 * c - 1) / 3) % B))
          (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B))) ≤
          g (((2 * c - 1) / 3) % B + 2 * B) := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    · exact le_rfl
  have hsum_avg : ∑ c ∈ U, avgOp c = ∑ c ∈ U, g c := by
    dsimp only [avgOp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hperm_even, ← Finset.sum_filter,
        ← Finset.mul_sum]
    change (1 / 2 : ℝ) * ∑ c ∈ U, g c + (1 / 2 : ℝ) * ∑ c ∈ S, _ = _
    rw [hodd_bij]
    ring
  have hle_chain : ∀ c ∈ U, g c ≤ worstLiftOp k 1 g c := fun c hc =>
    hg_eig c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2
  have hsum_eq1 : ∑ c ∈ U, (worstLiftOp k 1 g c - g c) = 0 := by
    have h1 : ∑ c ∈ U, g c ≤ ∑ c ∈ U, worstLiftOp k 1 g c := Finset.sum_le_sum hle_chain
    have h2 : ∑ c ∈ U, worstLiftOp k 1 g c ≤ ∑ c ∈ U, avgOp c := Finset.sum_le_sum hle_avg
    rw [Finset.sum_sub_distrib]; linarith
  have hsum_eq2 : ∑ c ∈ U, (avgOp c - worstLiftOp k 1 g c) = 0 := by
    have h1 : ∑ c ∈ U, g c ≤ ∑ c ∈ U, worstLiftOp k 1 g c := Finset.sum_le_sum hle_chain
    have h2 : ∑ c ∈ U, worstLiftOp k 1 g c ≤ ∑ c ∈ U, avgOp c := Finset.sum_le_sum hle_avg
    rw [Finset.sum_sub_distrib]; linarith
  have hrow_eq : ∀ c ∈ U, g c = worstLiftOp k 1 g c := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c hc => sub_nonneg.mpr (hle_chain c hc))).mp hsum_eq1
    intro c hc; linarith [h0 c hc]
  have havg_eq : ∀ c ∈ U, worstLiftOp k 1 g c = avgOp c := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c hc => sub_nonneg.mpr (hle_avg c hc))).mp hsum_eq2
    intro c hc; linarith [h0 c hc]
  -- Step 4: Every split `c` has all three odd lifts equal, hence `g` is `B`-periodic on `U`.
  have hsplit_eq : ∀ c ∈ S,
      g (((2 * c - 1) / 3) % B) = g (((2 * c - 1) / 3) % B + B) ∧
      g (((2 * c - 1) / 3) % B) = g (((2 * c - 1) / 3) % B + 2 * B) := by
    intro c hc
    have hcU : c ∈ U := (Finset.mem_filter.mp hc).1
    have hcs : isSplit c = true := (Finset.mem_filter.mp hc).2
    have heq := havg_eq c hcU
    rw [hw_eval c hcU] at heq
    dsimp only [avgOp] at heq
    rw [if_pos hcs, if_pos hcs] at heq
    set a := g (((2 * c - 1) / 3) % B)
    set b := g (((2 * c - 1) / 3) % B + B)
    set d := g (((2 * c - 1) / 3) % B + 2 * B)
    set m := min a (min b d)
    have hm1 : m ≤ a := min_le_left _ _
    have hm2 : m ≤ b := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ d := (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith
  have hg_Bper : ∀ y ∈ U, g y = g (y % B) := by
    intro y hy
    simp only [U, Finset.mem_filter, Finset.mem_range] at hy
    have hModd : M % 2 = 1 := by dsimp [M]; rw [Nat.pow_mod]; simp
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
    have h2c_mod9 : (2 * c) % 9 = w % 9 := by rw [← Nat.mod_mod_of_dvd (2 * c) h9M, h2c]
    have hw_mod9 : w % 9 = 4 ∨ w % 9 = 7 := by dsimp [w]; omega
    have hs : isSplit c = true := by rw [isSplit_iff]; omega
    have hcS : c ∈ S := by
      simp only [S, U, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hc_lt, by rw [isSplit_iff] at hs; omega⟩, hs⟩
    have h2c_sub : (2 * c - 1) % M = 3 * (y % B) := by
      have h1 : 2 * c = M * (2 * c / M) + w := by
        rw [← h2c]; exact (Nat.div_add_mod (2 * c) M).symm
      have h2 : 2 * c - 1 = M * (2 * c / M) + 3 * (y % B) := by dsimp [w] at h1; omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt y hBpos; omega)]
    have h3div : ((2 * c - 1) / 3) % B = y % B := by
      have h3eq : 3 * ((2 * c - 1) / 3) = 2 * c - 1 := by rw [isSplit_iff] at hs; omega
      have hmul : 3 * (((2 * c - 1) / 3) % B) = 3 * (y % B) := by
        rw [← Nat.mul_mod_mul_left, ← hM, h3eq, h2c_sub]
      omega
    obtain ⟨heq1, heq2⟩ := hsplit_eq c hcS
    rw [h3div] at heq1 heq2
    have hq_lt : y / B < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hM]; exact hy.1)
    have hy_decomp : y = y % B + (y / B) * B := by
      rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod y B).symm
    have hq_cases : y / B = 0 ∨ y / B = 1 ∨ y / B = 2 := by
      rcases hq : y / B with _ | _ | _ | n
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    rcases hq_cases with hq0 | hq1 | hq2
    · conv_lhs => rw [hy_decomp, hq0, zero_mul, add_zero]
    · conv_lhs => rw [hy_decomp, hq1, one_mul, ← heq1]
    · conv_lhs => rw [hy_decomp, hq2, ← heq2]
  -- Step 5: Extend `g` by `0` on multiples of `3` to a `B`-periodic function `f : ℕ → ℝ`
  -- satisfying the full endpoint fixed-point equation on all `x ≥ 1`.
  let f : ℕ → ℝ := fun x => if x % 3 = 0 then 0 else g (x % M)
  have hf_Bper : ∀ x, f (x + B) = f x := by
    intro x
    have h3B : 3 ∣ B := dvd_pow_self 3 (by omega)
    have hmod3 : (x + B) % 3 = x % 3 := by
      obtain ⟨q, hq⟩ := h3B; rw [hq]; omega
    dsimp only [f]
    rw [hmod3]
    split_ifs with h0
    · rfl
    · have h1U : (x + B) % M ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M, hmod3]; exact h0⟩
      have h2U : x % M ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M]; exact h0⟩
      rw [hg_Bper _ h1U, hg_Bper _ h2U]
      have hBM : B ∣ M := ⟨3, by omega⟩
      rw [Nat.mod_mod_of_dvd _ hBM, Nat.mod_mod_of_dvd _ hBM, Nat.add_mod_right]
  have hf_eq : ∀ x, 1 ≤ x → f x = (1 / 2 : ℝ) * f (2 * x) +
      if x % 3 = 2 then (3 / 2 : ℝ) * f ((2 * x - 1) / 3) else 0 := by
    intro x hx
    by_cases h0 : x % 3 = 0
    · have h20 : (2 * x) % 3 = 0 := by omega
      have hne2 : x % 3 ≠ 2 := by omega
      dsimp only [f]
      rw [if_pos h0, if_pos h20, if_neg hne2]; ring
    · let c := x % M
      have hcU : c ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M]; exact h0⟩
      have hc3 : c % 3 = x % 3 := Nat.mod_mod_of_dvd x h3M
      have hc9 : c % 9 = x % 9 := Nat.mod_mod_of_dvd x h9M
      have hfx : f x = g c := by dsimp only [f]; rw [if_neg h0]
      have hf2x : f (2 * x) = g ((2 * c) % M) := by
        have h20 : (2 * x) % 3 ≠ 0 := by omega
        dsimp only [f]; rw [if_neg h20]
        congr 1; dsimp only [c]; rw [Nat.mul_mod_mod]
      have hrow := (hrow_eq c hcU).trans (havg_eq c hcU)
      dsimp only [avgOp] at hrow
      rw [hfx, hf2x]
      by_cases hx2 : x % 3 = 2
      · rw [if_pos hx2]
        by_cases hsp : isSplit c = true
        · rw [if_pos hsp] at hrow
          obtain ⟨heq1, heq2⟩ := hsplit_eq c (Finset.mem_filter.mpr ⟨hcU, hsp⟩)
          have hrow' : g c = (1 / 2 : ℝ) * g ((2 * c) % M) +
              (3 / 2 : ℝ) * g (((2 * c - 1) / 3) % B) := by linarith
          rw [hrow']
          congr 2
          -- Show `f ((2 * x - 1) / 3) = g (((2 * c - 1) / 3) % B)`.
          have hsp9 : c % 9 = 2 ∨ c % 9 = 8 := (isSplit_iff c).mp hsp
          have hy3 : ((2 * x - 1) / 3) % 3 ≠ 0 := by omega
          have hqM : x = M * (x / M) + c := (Nat.div_add_mod x M).symm
          have hdiv_eq : ((2 * x - 1) / 3) % B = ((2 * c - 1) / 3) % B := by
            have h2x : 2 * x = 3 * (2 * B * (x / M)) + 2 * c := by
              set q := x / M
              have hqM' : x = 3 * B * q + c := by rw [← hM]; exact hqM
              rw [hqM']; ring
            have h1 : 2 * x - 1 = 3 * (B * (2 * (x / M))) + (2 * c - 1) := by
              have h2c_ge1 : 1 ≤ 2 * c := by omega
              have : 3 * (2 * B * (x / M)) = 3 * (B * (2 * (x / M))) := by ring
              omega
            have h2 : (2 * x - 1) / 3 = B * (2 * (x / M)) + (2 * c - 1) / 3 := by
              rw [h1, Nat.mul_add_div (by norm_num : 0 < 3)]
            rw [h2, Nat.mul_add_mod]
          have hyM_U : ((2 * x - 1) / 3) % M ∈ U := by
            simp only [U, Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M]; exact hy3⟩
          dsimp only [f]
          rw [if_neg hy3, hg_Bper _ hyM_U]
          have hBM : B ∣ M := ⟨3, by omega⟩
          rw [Nat.mod_mod_of_dvd _ hBM, hdiv_eq]
        · rw [if_neg hsp, add_zero] at hrow
          have hsp_false : ¬ (c % 9 = 2 ∨ c % 9 = 8) := by
            intro h; exact hsp ((isSplit_iff c).mpr h)
          have hc5 : c % 9 = 5 := by omega
          have hy3 : ((2 * x - 1) / 3) % 3 = 0 := by omega
          have hfy0 : f ((2 * x - 1) / 3) = 0 := by dsimp only [f]; rw [if_pos hy3]
          rw [hfy0, mul_zero, add_zero]; exact hrow
      · rw [if_neg hx2, add_zero]
        have hsp : isSplit c ≠ true := by
          intro h; have := (isSplit_iff c).mp h; omega
        rw [if_neg hsp, add_zero] at hrow
        exact hrow
  -- Step 6: Periodicity descent forces `f ≡ 0`, contradicting `hg_nz`!
  have hf_zero := endpoint_periodic_eq_zero (k - 1) f hf_Bper hf_eq
  obtain ⟨c₀, hc₀M, hc₀3, hc₀pos⟩ := hg_nz
  have h0 := hf_zero c₀
  dsimp only [f] at h0
  rw [if_neg hc₀3, Nat.mod_eq_of_lt hc₀M] at h0
  linarith

/-- **Paper 09, Theorem 5(3) (Part 2 — Strict finite-level spectral gap `λ_max(k, 1) < 1`):**
For every fixed level `k ≥ 2`, there exists a strictly positive gap `ε > 0` such that
every feasible multiplier `lam` for a nonzero nonnegative sub-eigenfunction `g` of
`worstLiftOp k 1` on `(ℤ / 3^k ℤ)ˣ` satisfies `lam ≤ 1 - ε < 1`. -/
theorem strict_endpoint_gap_at_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (lam : ℝ) (g : ℕ → ℝ),
        (∀ c < 3 ^ k, c % 3 ≠ 0 → 0 ≤ g c) →
        (∃ c < 3 ^ k, c % 3 ≠ 0 ∧ 0 < g c) →
        (∀ c < 3 ^ k, c % 3 ≠ 0 → lam * g c ≤ worstLiftOp k 1 g c) →
        lam ≤ 1 - ε := by
  let M := 3 ^ k
  have hMpos : 0 < M := by positivity
  let U := (Finset.range M).filter (fun c => c % 3 ≠ 0)
  have hU_ne : U.Nonempty := ⟨1, by
    simp only [U, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le (by norm_num : 1 < 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) hk), by decide⟩⟩
  -- Embed `v : {c // c ∈ U} → ℝ` into `ℕ → ℝ` by zero extension outside `U`.
  let ext : ({c // c ∈ U} → ℝ) → (ℕ → ℝ) := fun v x =>
    if h : x ∈ U then v ⟨x, h⟩ else 0
  -- Unit simplex `Δ = {v : {c // c ∈ U} → ℝ | (∀ u, 0 ≤ v u) ∧ ∑ u, v u = 1}`.
  let Δ : Set ({c // c ∈ U} → ℝ) :=
    {v | (∀ u, 0 ≤ v u) ∧ ∑ u, v u = 1}
  have hΔ_compact : IsCompact Δ := by
    have hclosed_nn : IsClosed {v : {c // c ∈ U} → ℝ | ∀ u, 0 ≤ v u} := by
      rw [show {v : {c // c ∈ U} → ℝ | ∀ u, 0 ≤ v u} =
          ⋂ u : {c // c ∈ U}, {v | 0 ≤ v u} by ext; simp]
      exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
    have hcont_sum : Continuous (fun v : {c // c ∈ U} → ℝ => ∑ u, v u) := by
      have hgen : ∀ s : Finset {c // c ∈ U}, Continuous (fun v : {c // c ∈ U} → ℝ => ∑ u ∈ s, v u) := by
        intro s
        refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih => ?_
        simp_rw [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
      exact hgen Finset.univ
    have hclosed_sum : IsClosed {v : {c // c ∈ U} → ℝ | ∑ u, v u = 1} :=
      isClosed_eq hcont_sum continuous_const
    have hΔ_closed : IsClosed Δ := hclosed_nn.inter hclosed_sum
    have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : {c // c ∈ U} => Set.Icc (0 : ℝ) 1) := by
      intro v ⟨hnn, hsum⟩ u _
      refine ⟨hnn u, ?_⟩
      calc v u ≤ ∑ w, v w := Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ u)
        _ = 1 := hsum
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hU_ne
    refine ⟨fun u => if u = ⟨c₀, hc₀⟩ then 1 else 0, ?_, ?_⟩
    · intro u; dsimp only; split_ifs <;> norm_num
    · simp
  -- Defect functional `Ψ(v) = sup_{u} (v u - worstLiftOp k 1 (ext v) u)`.
  let Ψ : ({c // c ∈ U} → ℝ) → ℝ := fun v =>
    Finset.univ.sup' ⟨⟨hU_ne.choose, hU_ne.choose_spec⟩, Finset.mem_univ _⟩
      (fun u => v u - worstLiftOp k 1 (ext v) u.1)
  have hΨ_cont : Continuous Ψ := by
    -- Helper: `v ↦ ext v x` is continuous for every `x : ℕ`.
    have hext_cont : ∀ x : ℕ, Continuous (fun v : {c // c ∈ U} → ℝ => ext v x) := by
      intro x; dsimp only [ext]; split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have hw_cont : ∀ u : {c // c ∈ U},
        Continuous (fun v : {c // c ∈ U} → ℝ => worstLiftOp k 1 (ext v) u.1) := by
      intro u
      dsimp only [worstLiftOp]
      split_ifs
      · exact continuous_const
      · exact (continuous_const.mul (hext_cont _)).add
          (continuous_const.mul ((hext_cont _).min ((hext_cont _).min (hext_cont _))))
      · exact (continuous_const.mul (hext_cont _)).add continuous_const
    -- Finite `sup'` of continuous real-valued functions is continuous.
    have hsup_cont : ∀ (s : Finset {c // c ∈ U}) (hs : s.Nonempty)
        (F : {c // c ∈ U} → ({c // c ∈ U} → ℝ) → ℝ),
        (∀ u ∈ s, Continuous (F u)) →
        Continuous (fun v => s.sup' hs (fun u => F u v)) := by
      intro s
      refine Finset.induction_on s (fun hs _ _ => (Finset.not_nonempty_empty hs).elim) ?_
      intro a s ha ih _ F hF
      by_cases hs : s.Nonempty
      · have heq : (fun v => (insert a s).sup' (Finset.insert_nonempty a s) (fun u => F u v)) =
            (fun v => max (F a v) (s.sup' hs (fun u => F u v))) := by
          ext v; exact Finset.sup'_insert hs _
        rw [heq]
        exact (hF a (Finset.mem_insert_self a s)).max
          (ih hs F fun u hu => hF u (Finset.mem_insert_of_mem hu))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        simpa using hF a (Finset.mem_singleton_self a)
    exact hsup_cont Finset.univ _ _ fun u _ => (continuous_apply u).sub (hw_cont u)
  -- `Ψ` achieves its minimum `ε = Ψ(v₀)` on compact nonempty `Δ`.
  obtain ⟨v₀, hv₀Δ, hv₀min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hΨ_cont.continuousOn
  have hε_pos : 0 < Ψ v₀ := by
    by_contra hle
    push Not at hle
    have hv₀_nn : ∀ c < M, c % 3 ≠ 0 → 0 ≤ ext v₀ c := by
      intro c hcM hc3
      have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcM, hc3⟩
      dsimp only [ext]; rw [dif_pos hcU]; exact hv₀Δ.1 ⟨c, hcU⟩
    have hv₀_nz : ∃ c < M, c % 3 ≠ 0 ∧ 0 < ext v₀ c := by
      by_contra hall
      push Not at hall
      have hzero : ∑ u : {c // c ∈ U}, v₀ u = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have huM := Finset.mem_range.mp (Finset.mem_filter.mp u.2).1
        have hu3 := (Finset.mem_filter.mp u.2).2
        have h1 := hall u.1 huM hu3
        dsimp only [ext] at h1; rw [dif_pos u.2] at h1
        exact le_antisymm h1 (hv₀Δ.1 u)
      linarith [hv₀Δ.2]
    have hv₀_eig : ∀ c < M, c % 3 ≠ 0 → ext v₀ c ≤ worstLiftOp k 1 (ext v₀) c := by
      intro c hcM hc3
      have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcM, hc3⟩
      have hle_sup : v₀ ⟨c, hcU⟩ - worstLiftOp k 1 (ext v₀) c ≤ Ψ v₀ :=
        Finset.le_sup' (f := fun u : {c // c ∈ U} => v₀ u - worstLiftOp k 1 (ext v₀) u.1)
          (Finset.mem_univ ⟨c, hcU⟩)
      dsimp only [ext]; rw [dif_pos hcU]; linarith
    exact no_nonzero_nonneg_subeigenfunction_at_one hk (ext v₀) hv₀_nn hv₀_nz hv₀_eig
  -- Every feasible `(lam, g)` normalizes into `Δ`, yielding `lam ≤ 1 - Ψ v₀`!
  refine ⟨Ψ v₀, hε_pos, ?_⟩
  intro lam g hg_nn hg_nz hg_eig
  let S : ℝ := ∑ c ∈ U, g c
  have hS_pos : 0 < S := by
    obtain ⟨c₀, hc₀M, hc₀3, hc₀pos⟩ := hg_nz
    have hc₀U : c₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc₀M, hc₀3⟩
    exact lt_of_lt_of_le hc₀pos
      (Finset.single_le_sum (fun c hc => hg_nn c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
        (Finset.mem_filter.mp hc).2) hc₀U)
  let v : {c // c ∈ U} → ℝ := fun u => g u.1 / S
  have hvΔ : v ∈ Δ := by
    refine ⟨fun u => div_nonneg (hg_nn u.1 (Finset.mem_range.mp (Finset.mem_filter.mp u.2).1)
      (Finset.mem_filter.mp u.2).2) hS_pos.le, ?_⟩
    dsimp only [v]
    rw [← Finset.sum_div, Finset.sum_coe_sort U g]
    exact div_self hS_pos.ne'
  -- `worstLiftOp k 1 (ext v) c = worstLiftOp k 1 g c / S` for `c ∈ U`!
  have hw_scale : ∀ c ∈ U, worstLiftOp k 1 (ext v) c = worstLiftOp k 1 g c / S := by
    intro c hc
    have hcM := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hc3 := (Finset.mem_filter.mp hc).2
    have h2cU : (2 * c) % M ∈ U := by
      have h3M : 3 ∣ M := dvd_pow_self 3 (by omega)
      simp only [U, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ hMpos, by rw [Nat.mod_mod_of_dvd _ h3M]; omega⟩
    dsimp only [worstLiftOp]
    rw [Nat.mod_eq_of_lt hcM, if_neg hc3]
    have hext_eq : ∀ y ∈ U, ext v y = g y / S := fun y hy => by
      dsimp only [ext]; rw [dif_pos hy]
    rw [hext_eq _ h2cU]
    split_ifs with hsp
    · let B := 3 ^ (k - 1)
      have hBpos : 0 < B := by positivity
      have h3B : 3 ∣ B := dvd_pow_self 3 (by omega)
      have hM : M = 3 * B := by
        dsimp [M, B]
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ']
      have hliftU : ∀ j < 3, ((2 * c - 1) / 3) % B + j * B ∈ U := by
        intro j hj
        rw [isSplit_iff] at hsp
        simp only [U, Finset.mem_filter, Finset.mem_range]
        have hlt : ((2 * c - 1) / 3) % B + j * B < M := by
          have := Nat.mod_lt ((2 * c - 1) / 3) hBpos; nlinarith
        have hmod3 : (((2 * c - 1) / 3) % B + j * B) % 3 = ((2 * c - 1) / 3) % 3 := by
          rcases h3B with ⟨q, hq⟩
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ ⟨q, hq⟩, hq,
            show j * (3 * q) = 3 * (j * q) by ring, Nat.mul_mod_right, add_zero, Nat.mod_mod]
        exact ⟨hlt, by rw [hmod3]; omega⟩
      have h0U : ((2 * c - 1) / 3) % B ∈ U := by simpa using hliftU 0 (by omega)
      have h1U : ((2 * c - 1) / 3) % B + B ∈ U := by simpa using hliftU 1 (by omega)
      have h2U : ((2 * c - 1) / 3) % B + 2 * B ∈ U := by simpa using hliftU 2 (by omega)
      rw [hext_eq _ h0U, hext_eq _ h1U, hext_eq _ h2U,
          min_div_div_right hS_pos.le, min_div_div_right hS_pos.le]
      change (2 : ℝ) ^ (-1 : ℝ) * (g ((2 * c) % M) / S) +
          ((3 : ℝ) / 2) ^ (1 : ℝ) *
            (min (g (((2 * c - 1) / 3) % B))
              (min (g (((2 * c - 1) / 3) % B + B)) (g (((2 * c - 1) / 3) % B + 2 * B))) / S) = _
      ring
    · ring
  have hΨ_ge : Ψ v₀ ≤ Ψ v := hv₀min hvΔ
  -- Extract the witness `u₀` attaining the finite maximum `Ψ v`.
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨hU_ne.choose, hU_ne.choose_spec⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset {c // c ∈ U}).Nonempty)
    (fun u : {c // c ∈ U} => v u - worstLiftOp k 1 (ext v) u.1)
  have hgap_u₀ : Ψ v₀ ≤ v u₀ - worstLiftOp k 1 (ext v) u₀.1 := by
    have : Ψ v = v u₀ - worstLiftOp k 1 (ext v) u₀.1 := hu₀
    linarith
  have heig_u₀ : lam * v u₀ ≤ worstLiftOp k 1 (ext v) u₀.1 := by
    rw [hw_scale u₀.1 u₀.2]
    dsimp only [v]
    have hle := hg_eig u₀.1 (Finset.mem_range.mp (Finset.mem_filter.mp u₀.2).1)
      (Finset.mem_filter.mp u₀.2).2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle hS_pos.le
  have hvu₀_nn : 0 ≤ v u₀ := hvΔ.1 u₀
  have hvu₀_le1 : v u₀ ≤ 1 := by
    calc v u₀ ≤ ∑ u, v u := Finset.single_le_sum (fun u _ => hvΔ.1 u) (Finset.mem_univ u₀)
      _ = 1 := hvΔ.2
  have h1 : Ψ v₀ ≤ (1 - lam) * v u₀ := by linarith
  have h1mlam_pos : 0 < 1 - lam := by
    by_contra hle; push Not at hle
    have : (1 - lam) * v u₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hvu₀_nn
    linarith
  have h2 : (1 - lam) * v u₀ ≤ 1 - lam := by nlinarith
  linarith

end Langlands.WorstLiftRigidity
