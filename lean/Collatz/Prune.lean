import Mathlib

/-!
# The shared prune knife of the fixed-run closures

The five-run cross-verification record [2199e6e9-d9fb-4b0d-b4f3-23ea01b9c290]
found that the two published five-run closures cut their finite domains with
*the same* inequality family, restated per `m` in `m`-specific coordinates,
and asked for the general prune to be "published once, as a single named
lemma with a proof, in a durable module".  This module is that module.

Setting (the record's §2, in the frame rotated so the failing run is run `0`):
an `m`-run first-return word decomposes the orbit into runs; entering one-run
`j` the state is `x_j = 2^{r_j}·t_j − 1`, and one run (`r_j` odd steps then
`s_j` even steps) advances the cofactor by the exact identity

  `2^{s_j + r_{j+1}}·t_{j+1} = 3^{r_j}·t_j + (2^{s_j} − 1)`,

while the closing run wraps with the endpoint shift `h` folded into
`G = 1 + (h−1)·2^{s_{m−1}}`:

  `2^{s_{m−1} + r_0}·t_m = 3^{r_{m−1}}·t_{m−1} − G`,   `t_m = t_0`.

A failure has `h ≥ 1`, hence `G ≥ 1`.  This module proves, over exact
integers, with the run identities as explicit hypotheses:

* `chain_composition` — the linear unrolling of any affine chain
  `2^{a_j}·t_{j+1} = 3^{r_j}·t_j + δ_j`;
* `cycle_cofactor_identity` — the record's (9): closing the chain gives
  `(2^K − 3^R)·t_0 = Σ_j 2^{A_j}·3^{R−O_j}·δ_j`;
* `prune_knife` — the knife itself: a single negative `δ_{j₀}` can be
  dropped, giving the strict bound `(2^K − 3^R)·t_0 < Σ_{j≠j₀} …` with **no**
  sign conditions on `D` or the `t_j`;
* `prune_knife_runs` — the knife specialised to the run data above
  (`δ_j = 2^{s_j} − 1`, wrap `−G`, `G ≥ 1`), the record's display `(*)`,
  with `K = Σ(r_j + s_j)` and `R = Σ r_j` in their honest forms;
* `prune_bracket_first` — the `i = 1` instance of the published prune family
  `(2)`: adding proper-prefix strictness `2^{K_j} < 3^{R_j}` and `t_0 ≥ 1`,
  `D ≥ 0` collapses the envelope to `D·2^{r_0} < (m−1)·3^R`, which
  specialises to the published `D·2^a < P, 2P, 3P, 4P` at `m = 2, 3, 4, 5`.

The word-level bridge (that a failing first-return word yields such run data)
stays in the records/Python layer; these lemmas are the arithmetic they and
any future `m` cite.  No `sorry`, no new axioms.
-/

namespace Collatz

namespace Prune

open Finset

/-- **Chain composition.**  Unrolling an affine chain
`2^{a_j}·t_{j+1} = 3^{r_j}·t_j + δ_j` (for `j < m`) gives
`2^{Σa}·t_m = 3^{Σr}·t_0 + Σ_j 2^{A_j}·3^{ρ_j}·δ_j`, where
`A_j = Σ_{k<j} a_k` and `ρ_j = Σ_{j<k<m} r_k`. -/
theorem chain_composition (a r : ℕ → ℕ) (δ t : ℕ → ℤ) (m : ℕ)
    (h : ∀ j, j < m → 2 ^ a j * t (j + 1) = 3 ^ r j * t j + δ j) :
    2 ^ (∑ j ∈ range m, a j) * t m
      = 3 ^ (∑ j ∈ range m, r j) * t 0
        + ∑ j ∈ range m,
            2 ^ (∑ k ∈ range j, a k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) * δ j := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep := h m (Nat.lt_succ_self m)
      have hrest : ∀ j, j < m → 2 ^ a j * t (j + 1) = 3 ^ r j * t j + δ j :=
        fun j hj => h j (by omega)
      have hkey : (2 : ℤ) ^ (∑ j ∈ range (m + 1), a j) * t (m + 1)
          = 3 ^ r m * (2 ^ (∑ j ∈ range m, a j) * t m)
            + 2 ^ (∑ j ∈ range m, a j) * δ m := by
        rw [sum_range_succ, pow_add]
        linear_combination (2 : ℤ) ^ (∑ j ∈ range m, a j) * hstep
      rw [hkey, ih hrest]
      have hcoef : ∀ j ∈ range m,
          (3 : ℤ) ^ r m
              * (2 ^ (∑ k ∈ range j, a k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) * δ j)
            = 2 ^ (∑ k ∈ range j, a k) * 3 ^ (∑ k ∈ Ico (j + 1) (m + 1), r k) * δ j := by
        intro j hj
        have hjm : j + 1 ≤ m := mem_range.mp hj
        rw [sum_Ico_succ_top hjm, pow_add]
        ring
      rw [sum_range_succ
        (f := fun j => (2 : ℤ) ^ (∑ k ∈ range j, a k)
          * 3 ^ (∑ k ∈ Ico (j + 1) (m + 1), r k) * δ j)]
      rw [sum_range_succ (f := r), pow_add]
      rw [show (∑ k ∈ Ico (m + 1) (m + 1), r k) = 0 by simp]
      rw [mul_add, mul_sum, sum_congr rfl hcoef]
      ring

/-- **The cyclic cofactor identity** (the record's (9)): closing the chain,
`t_m = t_0`, turns the unrolled composition into
`(2^K − 3^R)·t_0 = Σ_j 2^{A_j}·3^{ρ_j}·δ_j`. -/
theorem cycle_cofactor_identity (a r : ℕ → ℕ) (δ t : ℕ → ℤ) (m : ℕ)
    (h : ∀ j, j < m → 2 ^ a j * t (j + 1) = 3 ^ r j * t j + δ j)
    (htm : t m = t 0) :
    (2 ^ (∑ j ∈ range m, a j) - 3 ^ (∑ j ∈ range m, r j)) * t 0
      = ∑ j ∈ range m,
          2 ^ (∑ k ∈ range j, a k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) * δ j := by
  have hc := chain_composition a r δ t m h
  rw [htm] at hc
  linear_combination hc

/-- **The prune knife.**  If exactly one summand of the cyclic identity is
negative (`δ_{j₀} < 0`; for a failure `δ_{j₀} = −G` with `G ≥ 1`), dropping it
gives the strict inequality the records' prunes all rest on.  No sign
condition on `D = 2^K − 3^R` or on the cofactors `t_j` is needed: the dropped
term's coefficient `2^{A_{j₀}}·3^{ρ_{j₀}}` is positive outright. -/
theorem prune_knife (a r : ℕ → ℕ) (δ t : ℕ → ℤ) (m : ℕ)
    (h : ∀ j, j < m → 2 ^ a j * t (j + 1) = 3 ^ r j * t j + δ j)
    (htm : t m = t 0) {j₀ : ℕ} (hj₀ : j₀ < m) (hneg : δ j₀ < 0) :
    (2 ^ (∑ j ∈ range m, a j) - 3 ^ (∑ j ∈ range m, r j)) * t 0
      < ∑ j ∈ (range m).erase j₀,
          2 ^ (∑ k ∈ range j, a k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) * δ j := by
  have hcyc := cycle_cofactor_identity a r δ t m h htm
  rw [← sum_erase_add (range m)
    (fun j => (2 : ℤ) ^ (∑ k ∈ range j, a k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) * δ j)
    (mem_range.mpr hj₀)] at hcyc
  have hcpos : (0 : ℤ) < 2 ^ (∑ k ∈ range j₀, a k) * 3 ^ (∑ k ∈ Ico (j₀ + 1) m, r k) := by
    positivity
  have hdrop : 2 ^ (∑ k ∈ range j₀, a k) * 3 ^ (∑ k ∈ Ico (j₀ + 1) m, r k) * δ j₀ < 0 :=
    mul_neg_of_pos_of_neg hcpos hneg
  linarith

/-- **The run-data knife**, the record's display `(*)`.  With the exact run
identities as hypotheses — `δ_j = B_j = 2^{s_j} − 1` for `j < m − 1` and the
wrap `−G`, `G ≥ 1` (`h ≥ 1` folded in) — the knife reads
`(2^K − 3^R)·t_0 < Σ_{j<m−1} 2^{A_j}·3^{ρ_j}·(2^{s_j} − 1)` with the honest
`K = Σ_{j<m}(r_j + s_j)`, `R = Σ_{j<m} r_j`, `A_j = Σ_{k<j}(s_k + r_{k+1})`,
`ρ_j = Σ_{j<k<m} r_k`.  The frame is rotated so the failing run starts the
chain; the general-`i` statements of the records are this statement applied to
the rotated run data. -/
theorem prune_knife_runs (r s : ℕ → ℕ) (t : ℕ → ℤ) (G : ℤ) (m : ℕ) (hm : 0 < m)
    (hstep : ∀ j, j + 1 < m →
      2 ^ (s j + r (j + 1)) * t (j + 1) = 3 ^ r j * t j + (2 ^ s j - 1))
    (hwrap : 2 ^ (s (m - 1) + r 0) * t m = 3 ^ r (m - 1) * t (m - 1) - G)
    (htm : t m = t 0) (hG : 1 ≤ G) :
    (2 ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) * t 0
      < ∑ j ∈ range (m - 1),
          2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
            * (2 ^ s j - 1) := by
  -- instantiate the abstract knife
  set a : ℕ → ℕ := fun j => s j + r ((j + 1) % m) with ha
  set δ : ℕ → ℤ := fun j => if j = m - 1 then -G else 2 ^ s j - 1 with hδ
  have hchain : ∀ j, j < m → 2 ^ a j * t (j + 1) = 3 ^ r j * t j + δ j := by
    intro j hj
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hlast | hmid
    · -- j = m − 1: the wrap
      have hj' : j = m - 1 := by omega
      subst hj'
      have hmod : (m - 1 + 1) % m = 0 := by
        rw [Nat.sub_add_cancel hm, Nat.mod_self]
      simp only [ha, hδ, hmod, ite_eq_left rfl]
      rw [Nat.sub_add_cancel hm]
      linarith [hwrap]
    · -- j < m − 1: an interior run
      have hj' : j + 1 < m := hmid
      have hmod : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj'
      have hne : j ≠ m - 1 := by omega
      simp only [ha, hδ, hmod, ite_eq_right hne]
      exact hstep j hj'
  have hneg : δ (m - 1) < 0 := by
    simp only [hδ, ite_eq_left rfl]
    linarith
  have hknife := prune_knife a r δ t m hchain htm (Nat.sub_lt hm one_pos) hneg
  -- rewrite the exponent of 2: Σ a_j = Σ (r_j + s_j)
  have hsum_a : (∑ j ∈ range m, a j) = ∑ j ∈ range m, (r j + s j) := by
    have h1 : (∑ j ∈ range m, a j)
        = (∑ j ∈ range m, s j) + ∑ j ∈ range m, r ((j + 1) % m) := by
      simp only [ha]
      rw [← sum_add_distrib]
    have h2 : (∑ j ∈ range m, r ((j + 1) % m)) = ∑ j ∈ range m, r j := by
      -- split the last term, reduce the mod, and reassemble by the shifted sum
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [sum_range_succ (f := fun j => r ((j + 1) % (m' + 1)))]
      have hmod : (m' + 1) % (m' + 1) = 0 := Nat.mod_self _
      rw [hmod]
      have hcong : ∀ j ∈ range m', r ((j + 1) % (m' + 1)) = r (j + 1) := by
        intro j hj
        have : j + 1 < m' + 1 := by simpa using mem_range.mp hj
        rw [Nat.mod_eq_of_lt this]
      rw [sum_congr rfl hcong, ← sum_range_succ' (fun j => r j) m']
    rw [h1, h2, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.add_comm _ _
  -- rewrite the index set: erasing the last index of `range m` leaves `range (m−1)`
  have herase : (range m).erase (m - 1) = range (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Finset.range_add_one, Finset.erase_insert (by simp)]
  rw [hsum_a, herase] at hknife
  -- rewrite the summand: on `range (m−1)` the mod is trivial and δ is the border
  refine lt_of_lt_of_le hknife (le_of_eq (sum_congr rfl ?_))
  intro j hj
  have hjm : j < m - 1 := mem_range.mp hj
  have hne : j ≠ m - 1 := by omega
  have hδj : δ j = 2 ^ s j - 1 := by simp only [hδ, ite_eq_right hne]
  have haj : (∑ k ∈ range j, a k) = ∑ k ∈ range j, (s k + r (k + 1)) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' : k + 1 < m := by
      have := mem_range.mp hk
      omega
    simp only [ha, Nat.mod_eq_of_lt hk']
  rw [hδj, haj]

/-- **The first-index bracket** — the `i = 1` instance of the published prune
family `(2)`: under proper-prefix strictness `2^{K_j} < 3^{R_j}` for
`j < m − 1` (with `K_j = Σ_{k≤j}(r_k + s_k)`, `R_j = Σ_{k≤j} r_k`), `t_0 ≥ 1`
and `D ≥ 0`, the knife's envelope collapses to

  `D·2^{r_0} < (m − 1)·3^R`.

At `m = 2, 3, 4, 5` this is the published `D·2^a < P`, `2P`, `3P`, `4P`. -/
theorem prune_bracket_first (r s : ℕ → ℕ) (t : ℕ → ℤ) (G : ℤ) (m : ℕ) (hm : 0 < m)
    (hstep : ∀ j, j + 1 < m →
      2 ^ (s j + r (j + 1)) * t (j + 1) = 3 ^ r j * t j + (2 ^ s j - 1))
    (hwrap : 2 ^ (s (m - 1) + r 0) * t m = 3 ^ r (m - 1) * t (m - 1) - G)
    (htm : t m = t 0) (hG : 1 ≤ G)
    (hstrict : ∀ j, j + 1 < m →
      (2 : ℤ) ^ (∑ k ∈ range (j + 1), (r k + s k)) < 3 ^ (∑ k ∈ range (j + 1), r k))
    (ht0 : 1 ≤ t 0)
    (hD : (0 : ℤ) ≤ 2 ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) :
    (2 ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j)) * 2 ^ r 0
      < ((m : ℤ) - 1) * 3 ^ (∑ j ∈ range m, r j) := by
  set D : ℤ := 2 ^ (∑ j ∈ range m, (r j + s j)) - 3 ^ (∑ j ∈ range m, r j) with hDdef
  set R : ℕ := ∑ j ∈ range m, r j with hRdef
  have hknife := prune_knife_runs r s t G m hm hstep hwrap htm hG
  -- multiply the knife through by the positive `2^{r_0}`
  have h2r0 : (0 : ℤ) < 2 ^ r 0 := by positivity
  have hmul : D * t 0 * 2 ^ r 0
      < (∑ j ∈ range (m - 1),
          2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
            * (2 ^ s j - 1)) * 2 ^ r 0 :=
    mul_lt_mul_of_pos_right hknife h2r0
  -- bound each scaled summand strictly by `3^R`
  have hterm : ∀ j ∈ range (m - 1),
      2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
          * (2 ^ s j - 1) * 2 ^ r 0
        ≤ (3 : ℤ) ^ R - 1 := by
    intro j hj
    have hjm : j + 1 < m := by
      have := mem_range.mp hj
      omega
    -- exponent bookkeeping: r_0 + A_j + s_j = K_j
    have hexp : r 0 + (∑ k ∈ range j, (s k + r (k + 1))) + s j
        = ∑ k ∈ range (j + 1), (r k + s k) := by
      have h1 : (∑ k ∈ range (j + 1), (r k + s k))
          = (∑ k ∈ range (j + 1), r k) + ∑ k ∈ range (j + 1), s k := by
        rw [← sum_add_distrib]
      have h2 : (∑ k ∈ range (j + 1), r k) = (∑ k ∈ range j, r (k + 1)) + r 0 :=
        sum_range_succ' r j
      have h3 : (∑ k ∈ range (j + 1), s k) = (∑ k ∈ range j, s k) + s j :=
        sum_range_succ s j
      have h4 : (∑ k ∈ range j, (s k + r (k + 1)))
          = (∑ k ∈ range j, s k) + ∑ k ∈ range j, r (k + 1) := by
        rw [← sum_add_distrib]
      omega
    -- split `R` at `j + 1`
    have hsplit : (∑ k ∈ range (j + 1), r k) + (∑ k ∈ Ico (j + 1) m, r k) = R := by
      rw [hRdef, range_eq_Ico, range_eq_Ico]
      exact sum_Ico_consecutive r (Nat.zero_le _) (by omega)
    have hstr := hstrict j hjm
    -- assemble: the scaled term is `2^{K_j − s_j − A_j… }` re-associated
    have hassoc : 2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
          * (2 ^ s j - 1) * 2 ^ r 0
        = (2 : ℤ) ^ (r 0 + (∑ k ∈ range j, (s k + r (k + 1))) + s j)
            * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
          - 2 ^ (r 0 + ∑ k ∈ range j, (s k + r (k + 1)))
            * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) := by
      simp only [pow_add]
      ring
    rw [hassoc, hexp]
    have hpow1 : (2 : ℤ) ^ (∑ k ∈ range (j + 1), (r k + s k))
          * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
        < 3 ^ (∑ k ∈ range (j + 1), r k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) := by
      have h3pos : (0 : ℤ) < 3 ^ (∑ k ∈ Ico (j + 1) m, r k) := by positivity
      exact mul_lt_mul_of_pos_right hstr h3pos
    have hpow2 : (3 : ℤ) ^ (∑ k ∈ range (j + 1), r k) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
        = 3 ^ R := by
      rw [← pow_add, hsplit]
    have hpos2 : (0 : ℤ) < 2 ^ (r 0 + ∑ k ∈ range j, (s k + r (k + 1)))
        * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) := by positivity
    -- strict `<` between integers is `≤` of the predecessor
    have : (2 : ℤ) ^ (∑ k ∈ range (j + 1), (r k + s k)) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
        ≤ 3 ^ R - 1 + 2 ^ (r 0 + ∑ k ∈ range j, (s k + r (k + 1)))
            * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) := by
      have hlt : (2 : ℤ) ^ (∑ k ∈ range (j + 1), (r k + s k))
            * 3 ^ (∑ k ∈ Ico (j + 1) m, r k) < 3 ^ R := hpow2 ▸ hpow1
      omega
    linarith
  -- sum the termwise bounds
  have hsum : (∑ j ∈ range (m - 1),
        2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
          * (2 ^ s j - 1)) * 2 ^ r 0
      ≤ ((m : ℤ) - 1) * (3 ^ R - 1) := by
    rw [sum_mul]
    calc (∑ j ∈ range (m - 1),
            2 ^ (∑ k ∈ range j, (s k + r (k + 1))) * 3 ^ (∑ k ∈ Ico (j + 1) m, r k)
              * (2 ^ s j - 1) * 2 ^ r 0)
        ≤ ∑ _j ∈ range (m - 1), ((3 : ℤ) ^ R - 1) := sum_le_sum hterm
      _ = ((m : ℤ) - 1) * (3 ^ R - 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          rw [this]
  -- chain: `D·2^{r_0} ≤ D·t_0·2^{r_0} < Σ·2^{r_0} ≤ (m−1)(3^R − 1) < (m−1)·3^R`
  have hDl : D * 2 ^ r 0 ≤ D * t 0 * 2 ^ r 0 := by
    have h1 : D * 1 ≤ D * t 0 := mul_le_mul_of_nonneg_left ht0 hD
    have h2 : D ≤ D * t 0 := by linarith
    exact mul_le_mul_of_nonneg_right h2 h2r0.le
  have hm1 : (0 : ℤ) ≤ (m : ℤ) - 1 := by
    have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    linarith
  linarith

/-! ## Worked examples

The knife needs no positivity of the cofactors: the data below
(`m = 2`, `r = s = (1,1)`, `t = (−3, −2, −3)`, `G = 6`) satisfies every run
identity exactly — `4·(−2) = 3·(−3) + 1` and `4·(−3) = 3·(−2) − 6` — and the
knife correctly reports `(2^4 − 3^2)·(−3) = −21 < 3`. -/

example :
    ((2 : ℤ) ^ (∑ j ∈ range 2, ((fun _ => 1) j + (fun _ => 1) j))
        - 3 ^ (∑ j ∈ range 2, (fun _ => 1) j)) * (fun j => if j = 1 then (-2 : ℤ) else -3) 0
      < ∑ j ∈ range (2 - 1),
          2 ^ (∑ k ∈ range j, ((fun _ => 1) k + (fun _ => 1) (k + 1)))
            * 3 ^ (∑ k ∈ Ico (j + 1) 2, (fun _ => 1) k)
            * (2 ^ (fun _ => 1) j - 1) := by
  refine prune_knife_runs (fun _ => 1) (fun _ => 1)
    (fun j => if j = 1 then (-2 : ℤ) else -3) 6 2 (by norm_num) ?_ ?_ ?_ (by norm_num)
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    norm_num
  · norm_num
  · norm_num

-- The same data, checked numerically end to end: `D = 7`, `t_0 = −3`,
-- and the knife's right side is the single border term `2^0·3^1·(2^1 − 1) = 3`.
example : ((2 : ℤ) ^ 4 - 3 ^ 2) * (-3) < 2 ^ 0 * 3 ^ 1 * (2 ^ 1 - 1) := by norm_num

/-- The cyclic cofactor identity on the trivial cycle `x = 1` (word `10`,
one run, `r = s = 1`, `t_0 = t_1 = 1`, shift `h = 0` so `G = −1`):
`(2^2 − 3)·1 = 2^0·3^0·1`. -/
example :
    ((2 : ℤ) ^ (∑ j ∈ range 1, (fun _ => 2) j) - 3 ^ (∑ j ∈ range 1, (fun _ => 1) j))
        * (fun _ => (1 : ℤ)) 0
      = ∑ j ∈ range 1,
          2 ^ (∑ k ∈ range j, (fun _ => 2) k) * 3 ^ (∑ k ∈ Ico (j + 1) 1, (fun _ => 1) k)
            * (fun _ => (1 : ℤ)) j := by
  refine cycle_cofactor_identity (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => (1 : ℤ)) 1 ?_ rfl
  intro j hj
  interval_cases j
  norm_num

end Prune

end Collatz
