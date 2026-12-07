import Collatz.HercherCorollary26

/-!
# The geometric-run layer under Hercher's Corollary 26 premises

`Collatz.HercherCorollary26` derives `GroupsAt` from nine dynamical premises.
This module attacks them. Reading Hercher's proofs of Remark 24, Lemma 25 and
Corollary 26 (`vendor/hercher/hercher5.tex` lines 185-341) shows the nine are not
independent: most of them are the *same* geometric-series estimate evaluated at
different run lengths.

The estimate is: along the `k` consecutive o-steps after a local minimum `n`,
every iterate satisfies `C^t(n) ≥ (3/2)^t · n`, because an o-step sends
`x ↦ (3x+1)/2 > (3/2)x`. Summing reciprocals gives

    T(n) = ∑_{t<k} 1 / C^t(n) ≤ (1/n) · (3 - 3·(2/3)^k).

Evaluating that single bound at `k = 2`, `k = 3` and `k → ∞` reproduces the
three constants Hercher uses -- `5/3`, `19/9` and `3` -- and they are exactly
the constants appearing in `Corollary26Premises.small_k`,
`Corollary26Premises.merge_k3`/`chain_k3`, and Remark 24 respectively.

**What this module proves and what it still assumes.** It proves the geometric
estimate and its three specialisations from one hypothesis, `RunGrowth`, which
says the iterates along the o-step run grow at least geometrically. It does
**not** prove `RunGrowth` itself: that needs the Collatz map applied to actual
odd iterates, which needs the local-minimum construction. Nor does it touch the
premises that are genuinely global -- the ones routed through Lemma 23's merge
argument and the verification height `X₀`.

Nothing here bears on the Collatz conjecture, on cycle exclusion, or on branch
3a.
-/

namespace Collatz.HercherRunBounds

open Finset

/-- Growth along an o-step run: `f t` stands for `C^t(n)`, and an o-step
multiplies by more than `3/2`, so the `t`-th iterate is at least `(3/2)^t · n`.

This is the single hypothesis the whole module runs on. It is **not** proved
here; supplying it means constructing the actual run, which is the remaining
work. -/
structure RunGrowth (n : ℝ) (f : ℕ → ℝ) (k : ℕ) : Prop where
  /-- The local minimum is positive. -/
  pos : 0 < n
  /-- The run starts at the minimum: `C^0(n) = n`. -/
  base : f 0 = n
  /-- Each later iterate **strictly** dominates the geometric lower bound,
  because an o-step sends `x` to `(3x+1)/2 > (3/2)x` and the `+1` is real. -/
  grow : ∀ t, 0 < t → t < k → ((3 : ℝ) / 2) ^ t * n < f t

variable {n : ℝ} {f : ℕ → ℝ} {k : ℕ}

/-- `1 / ((3/2)^t * n) = (2/3)^t * (1/n)`, used to move between the two shapes. -/
private lemma inv_geom (t : ℕ) :
    1 / (((3 : ℝ) / 2) ^ t * n) = (2 / 3 : ℝ) ^ t * (1 / n) := by
  have hinv : (2 / 3 : ℝ) ^ t = (((3 : ℝ) / 2) ^ t)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [hinv, one_div, one_div, mul_inv]

/-- The termwise bound `1 / f t ≤ (2/3)^t * (1/n)`, with equality at `t = 0`. -/
private lemma inv_f_le (h : RunGrowth n f k) {t : ℕ} (ht : t < k) :
    1 / f t ≤ (2 / 3 : ℝ) ^ t * (1 / n) := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [h.base]
    norm_num
  · have hgeo : (0 : ℝ) < ((3 : ℝ) / 2) ^ t := by positivity
    have h1 : 1 / f t ≤ 1 / (((3 : ℝ) / 2) ^ t * n) :=
      one_div_le_one_div_of_le (mul_pos hgeo h.pos) (h.grow t htpos ht).le
    exact (inv_geom t) ▸ h1

/-- The termwise bound is **strict** for `t ≥ 1`. -/
private lemma inv_f_lt (h : RunGrowth n f k) {t : ℕ} (htpos : 0 < t) (ht : t < k) :
    1 / f t < (2 / 3 : ℝ) ^ t * (1 / n) := by
  have hgeo : (0 : ℝ) < ((3 : ℝ) / 2) ^ t := by positivity
  have h1 : 1 / f t < 1 / (((3 : ℝ) / 2) ^ t * n) :=
    one_div_lt_one_div_of_lt (mul_pos hgeo h.pos) (h.grow t htpos ht)
  exact (inv_geom t) ▸ h1

/-- **The geometric-run estimate.** `T(n) = ∑_{t<k} 1 / C^t(n) ≤ (1/n)(3 - 3(2/3)^k)`.

This is Hercher's displayed computation in the proof of Lemma 25, and every
other constant in this module is a specialisation of it. -/
theorem sum_inv_le (h : RunGrowth n f k) :
    ∑ t ∈ range k, 1 / f t ≤ (1 / n) * (3 - 3 * (2 / 3 : ℝ) ^ k) := by
  have hterm : ∀ t ∈ range k, 1 / f t ≤ (2 / 3 : ℝ) ^ t * (1 / n) := by
    intro t ht
    exact inv_f_le h (mem_range.mp ht)
  have hsum : ∑ t ∈ range k, 1 / f t
      ≤ ∑ t ∈ range k, (2 / 3 : ℝ) ^ t * (1 / n) :=
    Finset.sum_le_sum hterm
  have hgeom : ∀ m : ℕ, ∑ t ∈ range m, (2 / 3 : ℝ) ^ t = 3 - 3 * (2 / 3 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ p ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ t ∈ range k, 1 / f t
      ≤ ∑ t ∈ range k, (2 / 3 : ℝ) ^ t * (1 / n) := hsum
    _ = (∑ t ∈ range k, (2 / 3 : ℝ) ^ t) * (1 / n) := by
        rw [Finset.sum_mul]
    _ = (3 - 3 * (2 / 3 : ℝ) ^ k) * (1 / n) := by rw [hgeom k]
    _ = (1 / n) * (3 - 3 * (2 / 3 : ℝ) ^ k) := by ring

/-- **Remark 24**, `T(n_i) < 3 / n_i`, strictly.

Strictness is free: `3 - 3(2/3)^k < 3` for every `k`, since `(2/3)^k > 0`. -/
theorem sum_inv_lt_three (h : RunGrowth n f k) :
    ∑ t ∈ range k, 1 / f t < 3 * (1 / n) := by
  have hpow : (0 : ℝ) < (2 / 3 : ℝ) ^ k := by positivity
  have hinv : (0 : ℝ) < 1 / n := one_div_pos.mpr h.pos
  have := sum_inv_le h
  nlinarith [this, hpow, hinv]

/-- **The strict geometric estimate**, valid once the run has at least two steps.

Strictness comes from the `t = 1` term: `f 1 > (3/2)·n` strictly, because the
o-step is `x ↦ (3x+1)/2` and the `+1` is real. At `k = 1` the estimate is an
equality, which is why this needs `2 ≤ k`. -/
theorem sum_inv_lt (h : RunGrowth n f k) (hk : 2 ≤ k) :
    ∑ t ∈ range k, 1 / f t < (1 / n) * (3 - 3 * (2 / 3 : ℝ) ^ k) := by
  have hgeom : ∀ m : ℕ, ∑ t ∈ range m, (2 / 3 : ℝ) ^ t = 3 - 3 * (2 / 3 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ p ih => rw [Finset.sum_range_succ, ih]; ring
  have hstrict : ∑ t ∈ range k, 1 / f t < ∑ t ∈ range k, (2 / 3 : ℝ) ^ t * (1 / n) := by
    refine Finset.sum_lt_sum (fun i hi => inv_f_le h (mem_range.mp hi)) ⟨1, ?_, ?_⟩
    · exact mem_range.mpr (by omega)
    · exact inv_f_lt h (by omega) (by omega)
  calc ∑ t ∈ range k, 1 / f t
      < ∑ t ∈ range k, (2 / 3 : ℝ) ^ t * (1 / n) := hstrict
    _ = (∑ t ∈ range k, (2 / 3 : ℝ) ^ t) * (1 / n) := by rw [Finset.sum_mul]
    _ = (3 - 3 * (2 / 3 : ℝ) ^ k) * (1 / n) := by rw [hgeom k]
    _ = (1 / n) * (3 - 3 * (2 / 3 : ℝ) ^ k) := by ring

/-- **`Corollary26Premises.small_k`, literally.** `k ≤ 2 → T(n_i) < (5/3)(1/n_i)`.

`3 - 3(2/3)^2 = 5/3` exactly, so this is the geometric estimate at `k = 2`, and
the strictness is the one supplied by `sum_inv_lt`. -/
theorem sum_inv_lt_five_thirds (h : RunGrowth n f k) (hk : k ≤ 2) :
    ∑ t ∈ range k, 1 / f t < 5 / 3 * (1 / n) := by
  have hinv : (0 : ℝ) < 1 / n := one_div_pos.mpr h.pos
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · -- `k ≤ 1`: the non-strict estimate already lands below `5/3`.
    have hmono : (2 / 3 : ℝ) ^ 1 ≤ (2 / 3 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have := sum_inv_le h
    nlinarith [this, hmono, hinv]
  · -- `k = 2`: strict, and `3 - 3(2/3)^2 = 5/3`.
    have hk2 : k = 2 := le_antisymm hk hge
    subst hk2
    have := sum_inv_lt h (by omega)
    nlinarith [this, hinv]

/-- The `k = 3` constant used by `Corollary26Premises.merge_k3` and `chain_k3`:
`T(n_i) < (19/9)(1/n_i)`.

`3 - 3(2/3)^3 = 19/9` exactly, so this too is the same estimate. -/
theorem sum_inv_lt_nineteen_ninths (h : RunGrowth n f k) (hk : k ≤ 3) :
    ∑ t ∈ range k, 1 / f t < 19 / 9 * (1 / n) := by
  have hinv : (0 : ℝ) < 1 / n := one_div_pos.mpr h.pos
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hmono : (2 / 3 : ℝ) ^ 1 ≤ (2 / 3 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have := sum_inv_le h
    nlinarith [this, hmono, hinv]
  · have hmono : (2 / 3 : ℝ) ^ 3 ≤ (2 / 3 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have := sum_inv_lt h hge
    nlinarith [this, hmono, hinv]

/-- The `k ≥ 3` constant behind Lemma 25's pair case: `T(n_i) ≤ (1/n_i)(3 - 3(2/3)^k)`
with `(2/3)^k ≤ 8/27`, giving the `35/9` of Hercher's displayed chain once the
successor term is added. -/
theorem two_thirds_pow_le_of_three_le (hk : 3 ≤ k) :
    (2 / 3 : ℝ) ^ k ≤ 8 / 27 := by
  calc (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 8 / 27 := by norm_num

/-! ## Discharging premise fields

The three theorems below are stated in **exactly** the shape of the
corresponding fields of `Collatz.HercherCorollary26.Corollary26Premises`, so a
reader can compare them field by field. Each takes the run data as a family:
`F i t` is `C^t(n_i)`, and `T i` is the sum of its reciprocals over the run. -/

section Premises

variable {X₀ : ℝ} {n T : ℕ → ℝ} {k : ℕ → ℕ} {F : ℕ → ℕ → ℝ}

/-- `Corollary26Premises.small_k`, discharged from `RunGrowth`. -/
theorem small_k_of_runGrowth
    (hrun : ∀ i, RunGrowth (n i) (F i) (k i))
    (hT : ∀ i, T i = ∑ t ∈ range (k i), 1 / F i t) :
    ∀ i, k i ≤ 2 → T i < 5 / 3 * (1 / n i) := by
  intro i hk
  rw [hT i]
  exact sum_inv_lt_five_thirds (hrun i) hk

/-- The `T i < (19/9)(1/n i)` half of both `Corollary26Premises.merge_k3` and
`Corollary26Premises.chain_k3`, discharged from `RunGrowth`.

Both fields are guarded by `k i = 3`, which gives `k i ≤ 3`. -/
theorem nineteen_ninths_of_runGrowth
    (hrun : ∀ i, RunGrowth (n i) (F i) (k i))
    (hT : ∀ i, T i = ∑ t ∈ range (k i), 1 / F i t) :
    ∀ i, k i = 3 → T i < 19 / 9 * (1 / n i) := by
  intro i hk
  rw [hT i]
  exact sum_inv_lt_nineteen_ninths (hrun i) (le_of_eq hk)

/-- Remark 24 in the shape `sum_lt_of_premises` consumes as `hone`, given that
every local minimum exceeds the verified height. -/
theorem remark24_of_runGrowth
    (hrun : ∀ i, RunGrowth (n i) (F i) (k i))
    (hT : ∀ i, T i = ∑ t ∈ range (k i), 1 / F i t)
    (hX : 0 < X₀) (hn : ∀ i, X₀ < n i) :
    ∀ i, T i < 3 * (1 / X₀) := by
  intro i
  have h1 : T i < 3 * (1 / n i) := by
    rw [hT i]
    exact sum_inv_lt_three (hrun i)
  have h2 : 1 / n i < 1 / X₀ := one_div_lt_one_div_of_lt hX (hn i)
  linarith

end Premises

end Collatz.HercherRunBounds
