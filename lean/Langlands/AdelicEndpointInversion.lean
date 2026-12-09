import Langlands.SyracuseClockExcess

/-!
# Exact 3-adic endpoint inversion and positive-window emptiness

In the diagonal `Aff(ℤ[1/6])` / Tao `3`-adic transfer formulation of the Syracuse map,
a finite clock word `w = [e₀, ..., e_{k-1}]` (`eᵢ ≥ 1`) with clock sum `S = ∑ eᵢ`,
excess `t = S - k`, `v₂ ≥ 2` count `r = #{i : eᵢ ≥ 2} ≤ t`, and carry
`C_w = ∑_{j < k} 3^(k - 1 - j) * 2^(S_j)` defines the `3`-adic cylinder congruence
`2^S * v ≡ C_w [MOD 3^k]` for endpoints `v`.

This file proves, with zero external imports beyond `Langlands.SyracuseClockExcess`:

1. **Exact `3`-adic endpoint inversion** (`adelic_endpoint_inversion`): for every positive
   odd `v` satisfying `2^S * v ≡ C_w [MOD 3^k]`, we automatically have `C_w < 2^S * v`,
   and `y = (2^S * v - C_w) / 3^k` is a positive odd integer whose first `k` Syracuse
   clocks are literally `w`, with `syracuseStep^[k] y = v` and `syracuseGeTwoCount y k = r`.
2. **Positive-window endpoint lower bound** (`positive_window_endpoint_lower_bound`):
   combining `adelic_endpoint_inversion` with `syracuse_clock_excess_geom` and the carry
   floor `C_w ≥ 3^k - 2^k` (`wordCarry_lower_bound`) yields
   `(3/2)^k * 2^((k + 1) / G_r) - 1 ≤ 2^t * v`, where `α = log₂ 3` and
   `G_r = (α^(r + 1) - 1) / (α - 1)`.
3. **Positive-window emptiness** (`positive_window_emptiness`): any odd endpoint
   `v ≤ M * (3/2)^k` realized by word `w` satisfies
   `k + 1 ≤ G_r * log₂(M * 2^t + 1) ≤ G_t * log₂(M * 2^t + 1)`, forcing
   `t ≥ (1 - o(1)) log_α k` on every positive window `[1, M * (3/2)^k]`.
4. **Sharpness & `3x - 1` mirror control** (`positive_window_allOnes_sharp`): the all-ones
   word `w = replicate k 1` (`t = 0, r = 0, G_0 = 1`) attains `v = 2 * 3^k - 1` with exact
   equality, whereas on `3x - 1` (`syracuseNeg_fixed_one`) the all-ones word hits `v = 1`
   at `t = 0` for every `k`.
-/

namespace Langlands
namespace AdelicEndpointInversion

open Langlands.SyracuseClockExcess

/-! ## Section 1: Syracuse clock words and carry arithmetic -/

/-- Total clock sum `S = ∑ eᵢ`. -/
def wordSum (w : List ℕ) : ℕ := w.sum

/-- Clock excess `t = S - k`. -/
def wordExcess (w : List ℕ) : ℕ := w.sum - w.length

/-- Number of steps `r = #{i : eᵢ ≥ 2}` with valuation at least `2`. -/
def wordGeTwoCount (w : List ℕ) : ℕ :=
  (w.filter (fun e => decide (2 ≤ e))).length

/-- Exact Syracuse carry `C_w = ∑_{j < k} 3^(k - 1 - j) * 2^(S_j)`. -/
def wordCarry : List ℕ → ℕ
  | [] => 0
  | e :: rest => 3 ^ rest.length + 2 ^ e * wordCarry rest

lemma wordSum_append_singleton (w : List ℕ) (e : ℕ) :
    wordSum (w ++ [e]) = wordSum w + e := by
  simp [wordSum]

lemma wordCarry_append_singleton (w : List ℕ) (e : ℕ) :
    wordCarry (w ++ [e]) = 3 * wordCarry w + 2 ^ wordSum w := by
  induction w with
  | nil => simp [wordCarry, wordSum]
  | cons a rest ih =>
    simp only [List.cons_append, wordCarry, List.length_append, List.length_singleton,
      wordSum, List.sum_cons, ih]
    rw [pow_succ', pow_add]
    ring

lemma wordGeTwoCount_append_singleton (w : List ℕ) (e : ℕ) :
    wordGeTwoCount (w ++ [e]) = wordGeTwoCount w + if 2 ≤ e then 1 else 0 := by
  unfold wordGeTwoCount
  rw [List.filter_append, List.length_append]
  by_cases he : 2 ≤ e <;> simp [he]

lemma wordGeTwoCount_le_wordExcess {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e) :
    wordGeTwoCount w ≤ wordExcess w := by
  have hsum : w.length + wordGeTwoCount w ≤ w.sum := by
    induction w with
    | nil => simp [wordGeTwoCount]
    | cons e rest ih =>
      have he : 1 ≤ e := hw e (by simp)
      have hrest := ih (fun x hx => hw x (by simp [hx]))
      unfold wordGeTwoCount at hrest ⊢
      simp only [List.length_cons, List.sum_cons, List.filter_cons]
      by_cases h2 : 2 ≤ e
      · simp only [decide_eq_true_eq.mpr h2, ↓reduceIte, List.length_cons]
        omega
      · simp only [decide_eq_false_iff_not.mpr h2, Bool.false_eq_true, ↓reduceIte]
        omega
  unfold wordExcess
  omega

/-- Elementary carry lower bound: `3^k ≤ C_w + 2^k` whenever every entry of `w` is `≥ 1`. -/
theorem wordCarry_lower_bound {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e) :
    3 ^ w.length ≤ wordCarry w + 2 ^ w.length := by
  induction w with
  | nil => simp [wordCarry]
  | cons e rest ih =>
    have he : 1 ≤ e := hw e (by simp)
    have hrest := ih (fun x hx => hw x (by simp [hx]))
    have h2e : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
    simp only [List.length_cons, wordCarry]
    rw [pow_succ', pow_succ']
    have hmul : 2 * wordCarry rest ≤ 2 ^ e * wordCarry rest := Nat.mul_le_mul_right _ h2e
    omega

/-! ## Section 2: Exact `3`-adic endpoint inversion -/

/-- One-step backward Syracuse inversion: given odd `v ≥ 1` and `e ≥ 1` with `3 ∣ 2^e * v - 1`
(equivalently `2^e * v ≡ 1 [MOD 3]`), `u = (2^e * v - 1) / 3` is a positive odd integer
with `syracuseVal u = e` and `syracuseStep u = v`. -/
private lemma backward_one_step {v e : ℕ} (hv : Odd v) (he : 1 ≤ e)
    (hmod : 2 ^ e * v ≡ 1 [MOD 3]) :
    let u := (2 ^ e * v - 1) / 3
    Odd u ∧ 1 ≤ u ∧ 3 * u + 1 = 2 ^ e * v ∧ syracuseVal u = e ∧ syracuseStep u = v := by
  intro u
  have hv_pos : 1 ≤ v := by obtain ⟨t, rfl⟩ := hv; omega
  have h2e_ge2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have h2ev_ge2 : 2 ≤ 2 ^ e * v := by nlinarith
  have h3dvd : 3 ∣ 2 ^ e * v - 1 := by
    rw [Nat.ModEq] at hmod
    omega
  have h3u1 : 3 * u + 1 = 2 ^ e * v := by
    have hmul : 3 * u = 2 ^ e * v - 1 := Nat.mul_div_cancel' h3dvd
    omega
  have hu_pos : 1 ≤ u := by omega
  have hu_odd : Odd u := by
    have h2ev_even : Even (2 ^ e * v) := by
      have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left h2dvd v)
    obtain ⟨m, hm⟩ := h2ev_even
    refine ⟨(u - 1) / 2, ?_⟩
    omega
  have h2ndvd_v : ¬ 2 ∣ v := by
    obtain ⟨t, rfl⟩ := hv; omega
  have hval : syracuseVal u = e := by
    unfold syracuseVal
    rw [h3u1]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by positivity) (by omega),
        Nat.multiplicity_prime_pow,
        multiplicity_eq_zero_of_not_dvd h2ndvd_v, add_zero]
  have hstep : syracuseStep u = v := by
    unfold syracuseStep
    rw [h3u1, hval, Nat.mul_div_cancel_left v (by positivity)]
  exact ⟨hu_odd, hu_pos, h3u1, hval, hstep⟩

/-- **Exact `3`-adic endpoint inversion (Theorem 1a):**
If `v` is positive odd and `2^(wordSum w) * v ≡ wordCarry w [MOD 3^w.length]`, then
`wordCarry w < 2^(wordSum w) * v`, and `y = (2^(wordSum w) * v - wordCarry w) / 3^w.length`
is a positive odd integer whose first `w.length` Syracuse clocks are `w` and whose
`w.length`-th Syracuse iterate is `v`. -/
theorem adelic_endpoint_inversion {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e) {v : ℕ} (hv : Odd v)
    (hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length]) :
    wordCarry w < 2 ^ wordSum w * v ∧
    let y := (2 ^ wordSum w * v - wordCarry w) / 3 ^ w.length
    Odd y ∧ 1 ≤ y ∧
    3 ^ w.length * y + wordCarry w = 2 ^ wordSum w * v ∧
    (∀ i (hi : i < w.length), syracuseVal (syracuseStep^[i] y) = w[i]) ∧
    syracuseStep^[w.length] y = v ∧
    syracuseGeTwoCount y w.length = wordGeTwoCount w := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    have hv_pos : 1 ≤ v := by obtain ⟨t, rfl⟩ := hv; omega
    simp only [wordCarry, wordSum, List.sum_nil, pow_zero, one_mul, List.length_nil,
      Nat.sub_zero, Nat.div_one, Function.iterate_zero, id_eq]
    refine ⟨by omega, hv, hv_pos, by omega, fun i hi => by omega, trivial, ?_⟩
    simp [syracuseGeTwoCount, wordGeTwoCount]
  | append_singleton w' e ih =>
    have hw' : ∀ x ∈ w', 1 ≤ x := fun x hx => hw x (by simp [hx])
    have he : 1 ≤ e := hw e (by simp)
    have hlen : (w' ++ [e]).length = w'.length + 1 := by simp
    have hsum : wordSum (w' ++ [e]) = wordSum w' + e := wordSum_append_singleton w' e
    have hcarry : wordCarry (w' ++ [e]) = 3 * wordCarry w' + 2 ^ wordSum w' :=
      wordCarry_append_singleton w' e
    rw [hlen, hsum, hcarry] at hcongr
    -- First deduce `2^e * v ≡ 1 [MOD 3]` by reducing `hcongr` modulo 3.
    have h3dvd_pow : 3 ∣ 3 ^ (w'.length + 1) := dvd_pow_self 3 (by omega)
    have hmod3 : 2 ^ (wordSum w' + e) * v ≡ 3 * wordCarry w' + 2 ^ wordSum w' [MOD 3] :=
      hcongr.of_dvd h3dvd_pow
    have hmod3_step : 2 ^ wordSum w' * (2 ^ e * v) ≡ 2 ^ wordSum w' * 1 [MOD 3] := by
      have h1 : 2 ^ (wordSum w' + e) * v = 2 ^ wordSum w' * (2 ^ e * v) := by
        rw [pow_add, mul_assoc]
      have h2 : (3 * wordCarry w' + 2 ^ wordSum w') % 3 = (2 ^ wordSum w' * 1) % 3 := by
        rw [mul_one, Nat.mul_add_mod]
      rw [← h1]
      exact hmod3.trans h2
    have hcop23 : Nat.Coprime (2 ^ wordSum w') 3 :=
      (by decide : Nat.Coprime 2 3).pow_left _
    have hmod3_e : 2 ^ e * v ≡ 1 [MOD 3] :=
      Nat.ModEq.cancel_left_of_coprime hcop23.symm hmod3_step
    -- Invert the last step to get `u = (2^e * v - 1) / 3`.
    obtain ⟨hu_odd, hu_pos, h3u1, hval_u, hstep_u⟩ := backward_one_step hv he hmod3_e
    set u := (2 ^ e * v - 1) / 3
    -- Lift congruence to `w'` with endpoint `u`.
    have hmul_eq : 3 * (2 ^ wordSum w' * u) + 2 ^ wordSum w' = 2 ^ (wordSum w' + e) * v := by
      calc
        3 * (2 ^ wordSum w' * u) + 2 ^ wordSum w'
            = 2 ^ wordSum w' * (3 * u + 1) := by ring
        _ = 2 ^ wordSum w' * (2 ^ e * v) := by rw [h3u1]
        _ = 2 ^ (wordSum w' + e) * v := by rw [pow_add, mul_assoc]
    have hcongr' : 2 ^ wordSum w' * u ≡ wordCarry w' [MOD 3 ^ w'.length] := by
      rw [← hmul_eq] at hcongr
      have hcancel_add : 3 * (2 ^ wordSum w' * u) ≡ 3 * wordCarry w' [MOD 3 ^ (w'.length + 1)] :=
        Nat.ModEq.add_right_cancel' (2 ^ wordSum w') hcongr
      rw [pow_succ'] at hcancel_add
      exact Nat.ModEq.mul_left_cancel' (by norm_num : 3 ≠ 0) hcancel_add
    -- Apply inductive hypothesis to `(w', u)`.
    obtain ⟨_, hy_odd, hy_pos, hy_eq', hclocks', hiter', hge2'⟩ := ih hw' hu_odd hcongr'
    set y' := (2 ^ wordSum w' * u - wordCarry w') / 3 ^ w'.length
    have h3_eq : 3 ^ (w'.length + 1) * y' + (3 * wordCarry w' + 2 ^ wordSum w') =
        2 ^ (wordSum w' + e) * v := by
      rw [← hmul_eq, pow_succ']
      calc
        3 * 3 ^ w'.length * y' + (3 * wordCarry w' + 2 ^ wordSum w')
            = 3 * (3 ^ w'.length * y' + wordCarry w') + 2 ^ wordSum w' := by ring
        _ = 3 * (2 ^ wordSum w' * u) + 2 ^ wordSum w' := by rw [hy_eq']
    have hcarry_lt : wordCarry (w' ++ [e]) < 2 ^ wordSum (w' ++ [e]) * v := by
      rw [hsum, hcarry]
      have : 0 < 3 ^ (w'.length + 1) * y' := Nat.mul_pos (by positivity) (by omega)
      omega
    have hy_same : (2 ^ wordSum (w' ++ [e]) * v - wordCarry (w' ++ [e])) /
        3 ^ (w' ++ [e]).length = y' := by
      rw [hsum, hcarry, hlen]
      have hsub : 2 ^ (wordSum w' + e) * v - (3 * wordCarry w' + 2 ^ wordSum w') =
          3 ^ (w'.length + 1) * y' := by omega
      rw [hsub, Nat.mul_div_cancel_left y' (by positivity)]
    refine ⟨hcarry_lt, ?_⟩
    dsimp only
    rw [hy_same]
    refine ⟨hy_odd, hy_pos, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hsum, hcarry]; exact h3_eq
    · intro i hi
      by_cases hilt : i < w'.length
      · rw [List.getElem_append_left hilt]
        exact hclocks' i hilt
      · have hieq : i = w'.length := by rw [hlen] at hi; omega
        subst hieq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hiter', hval_u]
    · rw [hlen, Function.iterate_succ_apply', hiter', hstep_u]
    · rw [hlen, wordGeTwoCount_append_singleton]
      unfold syracuseGeTwoCount at hge2' ⊢
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnotmem : w'.length ∉ (Finset.range w'.length).filter
          (fun j => 2 ≤ syracuseVal (syracuseStep^[j] y')) := by
        simp
      rw [hiter', hval_u]
      by_cases h2e : 2 ≤ e
      · rw [if_pos h2e, if_pos h2e, Finset.card_insert_of_notMem hnotmem, hge2']
      · rw [if_neg h2e, if_neg h2e, add_zero, hge2']

/-! ## Section 3: Positive-window lower bound and emptiness -/

/-- **Positive-window endpoint lower bound (Theorem 1b–c):**
For any clock word `w` (`∀ e ∈ w, 1 ≤ e`) and odd endpoint `v` with
`2^(wordSum w) * v ≡ wordCarry w [MOD 3^w.length]`, putting `k = w.length`,
`r = wordGeTwoCount w`, `t = wordExcess w`, `α = log₂ 3`, and
`G = (α^(r + 1) - 1) / (α - 1)`:
1. `3^k * (y + 1) ≤ 2^(wordSum w) * v + 2^k`,
2. `2^(k + 1) ≤ (y + 1)^G`,
3. `(3/2)^k * 2^((k + 1) / G) - 1 ≤ 2^t * v`. -/
theorem positive_window_endpoint_lower_bound {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e)
    {v : ℕ} (hv : Odd v)
    (hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length]) :
    let k := w.length
    let r := wordGeTwoCount w
    let t := wordExcess w
    let y := (2 ^ wordSum w * v - wordCarry w) / 3 ^ k
    let α := Real.logb 2 3
    let G := (α ^ (r + 1) - 1) / (α - 1)
    3 ^ k * (y + 1) ≤ 2 ^ wordSum w * v + 2 ^ k ∧
    (2 : ℝ) ^ (k + 1) ≤ ((y : ℝ) + 1) ^ G ∧
    ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / G) - 1 ≤ (2 : ℝ) ^ t * (v : ℝ) := by
  intro k r t y α G
  obtain ⟨_, hy_odd, hy_pos, hy_eq, _, _, hge2⟩ := adelic_endpoint_inversion hw hv hcongr
  -- (1) Integer carry inequality: `3^k * (y + 1) ≤ 2^S * v + 2^k`.
  have hcarry_lo : 3 ^ k ≤ wordCarry w + 2 ^ k := wordCarry_lower_bound hw
  have hint : 3 ^ k * (y + 1) ≤ 2 ^ wordSum w * v + 2 ^ k := by
    have hmul : 3 ^ k * (y + 1) = 3 ^ k * y + 3 ^ k := by ring
    change 3 ^ k * y + wordCarry w = 2 ^ wordSum w * v at hy_eq
    omega
  -- (2) Clock-excess lower bound from `SyracuseClockExcess.syracuse_clock_excess_geom`.
  have hexcess : (2 : ℝ) ^ (k + 1) ≤ ((y : ℝ) + 1) ^ G := by
    have h := syracuse_clock_excess_geom hy_odd k
    rw [hge2] at h
    exact h
  -- (3) Combine (1) and (2): first show `G > 0` and `2^((k+1)/G) ≤ y + 1`.
  have hα_gt1 : (1 : ℝ) < α := by
    dsimp [α]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  have hG_pos : 0 < G := by
    dsimp [G]
    have hpow_gt1 : (1 : ℝ) < α ^ (r + 1) := one_lt_pow₀ hα_gt1 (Nat.succ_ne_zero r)
    exact div_pos (by linarith) (by linarith)
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hy1_ge : (2 : ℝ) ^ (((k : ℝ) + 1) / G) ≤ (y : ℝ) + 1 := by
    have h1 : ((2 : ℝ) ^ ((k : ℝ) + 1)) ^ (1 / G) ≤ (((y : ℝ) + 1) ^ G) ^ (1 / G) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have hcast : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
        rw [← Real.rpow_natCast]
        push_cast
        rfl
      rw [hcast]
      exact hexcess
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hy1_pos.le,
        mul_one_div, mul_one_div_cancel hG_pos.ne', Real.rpow_one] at h1
    exact h1
  -- Divide `hint` by `2^k`: `(3/2)^k * (y + 1) ≤ 2^t * v + 1`.
  have hS_ge_k : w.length ≤ w.sum := by
    have hgen : ∀ l : List ℕ, (∀ e ∈ l, 1 ≤ e) → l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons e rest ih =>
        have he : 1 ≤ e := hl e (by simp)
        have hr := ih (fun x hx => hl x (by simp [hx]))
        simp only [List.length_cons, List.sum_cons]
        omega
    exact hgen w hw
  have hS_eq : wordSum w = k + t := by
    change w.sum = w.length + (w.sum - w.length)
    omega
  have hreal_int : (3 : ℝ) ^ k * ((y : ℝ) + 1) ≤ (2 : ℝ) ^ (k + t) * (v : ℝ) + (2 : ℝ) ^ k := by
    have h := (show ((3 ^ k * (y + 1) : ℕ) : ℝ) ≤ ((2 ^ (k + t) * v + 2 ^ k : ℕ) : ℝ) by
      exact_mod_cast (hS_eq ▸ hint))
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hdiv : ((3 : ℝ) / 2) ^ k * ((y : ℝ) + 1) ≤ (2 : ℝ) ^ t * (v : ℝ) + 1 := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hrew : ((3 : ℝ) / 2) ^ k * ((y : ℝ) + 1) =
        ((3 : ℝ) ^ k * ((y : ℝ) + 1)) / (2 : ℝ) ^ k := by
      rw [div_pow, div_mul_eq_mul_div]
    rw [hrew, div_le_iff₀ h2k_pos]
    have hrhs : ((2 : ℝ) ^ t * (v : ℝ) + 1) * (2 : ℝ) ^ k =
        (2 : ℝ) ^ (k + t) * (v : ℝ) + (2 : ℝ) ^ k := by
      rw [pow_add]; ring
    rw [hrhs]
    exact hreal_int
  have hfinal : ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / G) - 1 ≤
      (2 : ℝ) ^ t * (v : ℝ) := by
    have hmul : ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / G) ≤
        ((3 : ℝ) / 2) ^ k * ((y : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hy1_ge (by positivity)
    linarith
  exact ⟨hint, hexcess, hfinal⟩

/-- **Positive-window emptiness corollary:**
If an odd endpoint `v` with `v ≤ M * (3/2)^k` (`M > 0`) lies in the `3`-adic cylinder
`2^S * v ≡ C_w [MOD 3^k]`, then
`k + 1 ≤ G_r * log₂(M * 2^t + 1) ≤ G_t * log₂(M * 2^t + 1)`.
Thus words of excess `t = o(log_α k)` cannot hit any positive window `[1, M * (3/2)^k]`. -/
theorem positive_window_emptiness {w : List ℕ} (hw : ∀ e ∈ w, 1 ≤ e)
    {v : ℕ} (hv : Odd v)
    (hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length])
    {M : ℝ} (hM : 0 < M)
    (hwin : (v : ℝ) ≤ M * ((3 : ℝ) / 2) ^ w.length) :
    let k := w.length
    let r := wordGeTwoCount w
    let t := wordExcess w
    let α := Real.logb 2 3
    let G_r := (α ^ (r + 1) - 1) / (α - 1)
    let G_t := (α ^ (t + 1) - 1) / (α - 1)
    ((k : ℝ) + 1) ≤ G_r * Real.logb 2 (M * (2 : ℝ) ^ t + 1) ∧
    ((k : ℝ) + 1) ≤ G_t * Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
  intro k r t α G_r G_t
  obtain ⟨_, _, hend⟩ := positive_window_endpoint_lower_bound hw hv hcongr
  change ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / G_r) - 1 ≤ (2 : ℝ) ^ t * (v : ℝ) at hend
  have hα_gt1 : (1 : ℝ) < α := by
    dsimp [α]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  have hG_r_pos : 0 < G_r := by
    dsimp [G_r]
    have hpow_gt1 : (1 : ℝ) < α ^ (r + 1) := one_lt_pow₀ hα_gt1 (Nat.succ_ne_zero r)
    exact div_pos (by linarith) (by linarith)
  have h32_ge1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ k := one_le_pow₀ (by norm_num)
  have h32_pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ k := by positivity
  -- `((3/2)^k) * 2^((k+1)/G_r) ≤ 2^t * v + 1 ≤ (M * 2^t + 1) * (3/2)^k`.
  have hcomb : ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / G_r) ≤
      ((3 : ℝ) / 2) ^ k * (M * (2 : ℝ) ^ t + 1) := by
    have hv_mul : (2 : ℝ) ^ t * (v : ℝ) ≤ (2 : ℝ) ^ t * (M * ((3 : ℝ) / 2) ^ k) :=
      mul_le_mul_of_nonneg_left hwin (by positivity)
    have hrhs_eq : (2 : ℝ) ^ t * (M * ((3 : ℝ) / 2) ^ k) + ((3 : ℝ) / 2) ^ k =
        ((3 : ℝ) / 2) ^ k * (M * (2 : ℝ) ^ t + 1) := by ring
    linarith
  have hpow_le : (2 : ℝ) ^ (((k : ℝ) + 1) / G_r) ≤ M * (2 : ℝ) ^ t + 1 :=
    le_of_mul_le_mul_left hcomb h32_pos
  have hlog_ge : ((k : ℝ) + 1) / G_r ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact hpow_le
  have hr_bound : ((k : ℝ) + 1) ≤ G_r * Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
    rw [div_le_iff₀ hG_r_pos] at hlog_ge
    linarith
  have hr_le_t : r ≤ t := wordGeTwoCount_le_wordExcess hw
  have hG_mono : G_r ≤ G_t := by
    dsimp [G_r, G_t]
    have hpow : α ^ (r + 1) ≤ α ^ (t + 1) :=
      pow_le_pow_right₀ hα_gt1.le (by omega)
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hlog_nonneg : 0 ≤ Real.logb 2 (M * (2 : ℝ) ^ t + 1) := by
    apply Real.logb_nonneg (by norm_num)
    have : 0 < M * (2 : ℝ) ^ t := by positivity
    linarith
  exact ⟨hr_bound, le_trans hr_bound (mul_le_mul_of_nonneg_right hG_mono hlog_nonneg)⟩

/-! ## Section 4: Sharpness at `t = 0` (`w = replicate k 1`) -/

private lemma wordSum_replicate_one (k : ℕ) : wordSum (List.replicate k 1) = k := by
  simp [wordSum]

private lemma wordCarry_replicate_one (k : ℕ) : wordCarry (List.replicate k 1) = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [wordCarry]
  | succ k ih =>
    simp only [List.replicate_succ, wordCarry, List.length_replicate, ih]
    have h2le3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ', pow_succ']
    omega

/-- **Exact sharpness at `t = 0` (`w = replicate k 1`):**
`v = 2 * 3^k - 1` is odd, satisfies `2^k * v ≡ C_{1^k} [MOD 3^k]`, inverts to
`y = 2^(k + 1) - 1`, and attains the positive-window endpoint lower bound with equality.
By contrast, `3x - 1` (`syracuseNeg_fixed_one`) hits `v = 1` at `t = 0` for every `k`. -/
theorem positive_window_allOnes_sharp (k : ℕ) :
    let w := List.replicate k 1
    let v := 2 * 3 ^ k - 1
    Odd v ∧
    2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length] ∧
    (2 ^ wordSum w * v - wordCarry w) / 3 ^ w.length = 2 ^ (k + 1) - 1 ∧
    ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / 1) - 1 = (2 : ℝ) ^ (0 : ℕ) * (v : ℝ) := by
  intro w v
  have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h2le3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hv_odd : Odd v := by
    refine ⟨3 ^ k - 1, ?_⟩
    dsimp [v]; omega
  have hsum : wordSum w = k := wordSum_replicate_one k
  have hcarry : wordCarry w = 3 ^ k - 2 ^ k := wordCarry_replicate_one k
  have hlen : w.length = k := List.length_replicate
  have hexact : 3 ^ k * (2 ^ (k + 1) - 1) + (3 ^ k - 2 ^ k) = 2 ^ k * v := by
    have h2k1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h23 : 1 ≤ 2 * 3 ^ k := by omega
    dsimp [v]
    zify [h3pos, h2le3, h2k1, h23]
    rw [pow_succ]
    ring
  have hcongr : 2 ^ wordSum w * v ≡ wordCarry w [MOD 3 ^ w.length] := by
    rw [hsum, hcarry, hlen, ← hexact, Nat.ModEq, Nat.mul_add_mod]
  have hy_eq : (2 ^ wordSum w * v - wordCarry w) / 3 ^ w.length = 2 ^ (k + 1) - 1 := by
    rw [hsum, hcarry, hlen]
    have hsub : 2 ^ k * v - (3 ^ k - 2 ^ k) = 3 ^ k * (2 ^ (k + 1) - 1) := by omega
    rw [hsub, Nat.mul_div_cancel_left _ (by positivity)]
  have hreal_eq :
      ((3 : ℝ) / 2) ^ k * (2 : ℝ) ^ (((k : ℝ) + 1) / 1) - 1 = (2 : ℝ) ^ (0 : ℕ) * (v : ℝ) := by
    have hpow : (2 : ℝ) ^ (((k : ℝ) + 1) / 1) = (2 : ℝ) ^ (k + 1) := by
      rw [div_one, ← Real.rpow_natCast]; push_cast; rfl
    rw [hpow, pow_zero, one_mul, div_pow, pow_succ]
    have hv_cast : (v : ℝ) = 2 * (3 : ℝ) ^ k - 1 := by
      dsimp [v]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * 3 ^ k)]
      push_cast; ring
    rw [hv_cast]
    field_simp
  exact ⟨hv_odd, hcongr, hy_eq, hreal_eq⟩

end AdelicEndpointInversion
end Langlands
