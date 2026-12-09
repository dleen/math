import DleenMath.IntervalEndpoints.MorseGaps

/-!
# The two-adic starting value of the Morse calendar word
-/

namespace DleenMath.IntervalEndpoints

open Filter
open scoped Topology

private theorem odd_padic_norm (p : ℤ) (hp : p % 2 = 1) : ‖(p : ℚ_[2])‖ = 1 :=
  Padic.norm_intCast_eq_one_iff.mpr ⟨1, -(p / 2), by
    change 1 * p + -(p / 2) * 2 = 1
    omega⟩

theorem two_div_odd_norm (p : ℤ) (hp : p % 2 = 1) :
    ‖(2 : ℚ_[2]) / (p : ℚ_[2])‖ = 1 / 2 := by
  rw [norm_div, odd_padic_norm p hp, div_one]
  simpa [one_div] using (Padic.norm_p (p := 2))

private theorem binary_padic_series_summable (e : ℕ → ℤ)
    (he : ∀ n, e n = 0 ∨ e n = 1) (x : ℚ_[2]) (hx : ‖x‖ < 1) (a : ℕ) :
    Summable (fun k : ℕ => (e (a + k) : ℚ_[2]) * x ^ k) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx)
  intro k
  rcases he (a + k) with h | h <;> simp [h, norm_pow]

/-- Every binary calendar has a unique orbit in the unit ball of `ℚ_[2]`.
Reduction modulo two is expressed by the strict norm bound on `y n - e n`. -/
theorem padic_binary_orbit (p : ℤ) (hp : p % 2 = 1) (e : ℕ → ℤ)
    (he : ∀ n, e n = 0 ∨ e n = 1) :
    let r := (2 : ℚ_[2]) / (p : ℚ_[2])
    let y := fun n => -((p : ℚ_[2])⁻¹) * ∑' k : ℕ, (e (n + k) : ℚ_[2]) * r ^ k
    (∀ n, ‖y n‖ ≤ 1) ∧
    (∀ n, ‖y n - (e n : ℚ_[2])‖ < 1) ∧
    (∀ n, 2 * y (n + 1) = p * y n + e n) ∧
    ∀ v : ℕ → ℚ_[2], (∀ n, ‖v n‖ ≤ 1) →
      (∀ n, 2 * v (n + 1) = p * v n + e n) → v = y := by
  let r := (2 : ℚ_[2]) / (p : ℚ_[2])
  let S := fun n => ∑' k : ℕ, (e (n + k) : ℚ_[2]) * r ^ k
  let y := fun n => -((p : ℚ_[2])⁻¹) * S n
  have hp0 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 := odd_padic_norm p hp
  have hr : ‖r‖ = 1 / 2 := two_div_odd_norm p hp
  have hrlt : ‖r‖ < 1 := by rw [hr]; norm_num
  have hS (n : ℕ) : ‖S n‖ ≤ 1 := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro k
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul (Padic.norm_int_le_one (p := 2) (e (n + k)))
      (pow_le_one₀ (norm_nonneg r) hrlt.le (n := k))
      (pow_nonneg (norm_nonneg r) _) zero_le_one
  have hsplit (n : ℕ) : S n = (e n : ℚ_[2]) + r * S (n + 1) := by
    rw [show S n = _ + ∑' k : ℕ, (e (n + (k + 1)) : ℚ_[2]) * r ^ (k + 1) from
      ((binary_padic_series_summable e he r hrlt n).sum_add_tsum_nat_add 1).symm]
    simp only [Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    congr 1
    funext k
    rw [show n + (k + 1) = n + 1 + k by omega, pow_succ]
    ring
  have hy (n : ℕ) : ‖y n‖ ≤ 1 := by
    dsimp [y]
    simpa only [norm_mul, norm_neg, norm_inv, hp1, inv_one, one_mul] using hS n
  have hrec (n : ℕ) : 2 * y (n + 1) = (p : ℚ_[2]) * y n + e n := by
    dsimp only [y]
    rw [hsplit n]
    dsimp [r]
    field_simp
    ring
  refine ⟨hy, ?_, hrec, ?_⟩
  · intro n
    have h : y n - (e n : ℚ_[2]) =
        2 * (((p + 1) / 2 : ℤ) * y n - y (n + 1)) := by
      have heven : 2 * ((p + 1) / 2) = p + 1 := by omega
      have hev : (2 : ℚ_[2]) * (((p + 1) / 2 : ℤ) : ℚ_[2]) = p + 1 := by
        exact_mod_cast heven
      linear_combination hrec n - hev * y n
    have htwo : ‖(2 : ℚ_[2])‖ = 1 / 2 := by simpa [one_div] using (Padic.norm_p (p := 2))
    rw [h, norm_mul, htwo]
    have hb : ‖((p + 1) / 2 : ℤ) * y n - y (n + 1)‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      simp only [max_le_iff, norm_neg, norm_mul]
      refine ⟨?_, hy _⟩
      simpa using mul_le_mul (Padic.norm_int_le_one (p := 2) ((p + 1) / 2)) (hy n)
        (norm_nonneg _) zero_le_one
    nlinarith
  · intro v hv hvrec
    funext n
    have hiter (k : ℕ) : v n - y n = r ^ k * (v (n + k) - y (n + k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : v (n + k) - y (n + k) =
            r * (v (n + k + 1) - y (n + k + 1)) := by
          dsimp [r]
          field_simp
          linear_combination -(hvrec (n + k)) + hrec (n + k)
        rw [ih, hstep, pow_succ, Nat.add_assoc, mul_assoc]
    have hb (k : ℕ) : ‖v (n + k) - y (n + k)‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hv _) (by simpa using hy (n + k)))
    have hlim : Tendsto (fun k : ℕ => ‖r‖ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hrlt
    have hzero : ‖v n - y n‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k => by
      rw [hiter k, norm_mul, norm_pow]
      simpa using mul_le_mul_of_nonneg_left (hb k) (pow_nonneg (norm_nonneg r) k)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- The entire calendar series groups into the pair series, with the
pair boundaries at multiples of the sum of the two gaps. -/
theorem morse_calendar_series {F : Type*} [NormedField F] [CompleteSpace F]
    (c : ℕ → ℤ) (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (r : F) (hr : ‖r‖ < 1) :
    (∑' n : ℕ, (morseParity c g₀ g₁ n : F) * r ^ n) = pairedMorseValue c r g₀ g₁ := by
  let s := g₀ + g₁
  let f := fun n => (morseParity c g₀ g₁ n : F) * r ^ n
  let g := fun j => (r ^ s) ^ j * (1 + r ^ (if morseSign c j = 1 then g₀ else g₁))
  have hs : 0 < s := by dsimp [s]; omega
  have hblock (j : ℕ) : (∑ d ∈ Finset.range s, f (s * j + d)) = g j := by
    let a := if morseSign c j = 1 then g₀ else g₁
    have ha : 0 < a ∧ a < s := by dsimp [a, s]; split_ifs <;> omega
    have hterms (d : ℕ) (hd : d ∈ Finset.range s) :
        f (s * j + d) = (r ^ s) ^ j *
          ((if d = 0 then (1 : F) else 0) + if d = a then r ^ a else 0) := by
      have hd' := Finset.mem_range.mp hd
      have hpar : morseParity c g₀ g₁ (s * j + d) = if d = 0 ∨ d = a then 1 else 0 := by
        unfold morseParity
        change (if (s * j + d) % s = 0 ∨ (s * j + d) % s =
          (if morseSign c ((s * j + d) / s) = 1 then g₀ else g₁) then 1 else 0) = _
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd', Nat.mul_add_div hs, Nat.div_eq_of_lt hd',
          Nat.add_zero]
      dsimp only [f]
      rw [hpar, pow_add, pow_mul]
      by_cases h0 : d = 0
      · subst d
        have hn : (0 : ℕ) ≠ a := Nat.ne_of_lt ha.1
        simp [hn]
      · by_cases hda : d = a
        · subst d
          simp [ha.1.ne']
        · simp [h0, hda]
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp [g, a, Finset.mem_range, hs, ha.2]
  have hprefix (j : ℕ) : (∑ n ∈ Finset.range (s * j), f n) = ∑ k ∈ Finset.range j, g k := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, hblock, Finset.sum_range_succ]
  have hf : Summable f := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg r) hr)
    intro n
    rcases morseParity_binary c g₀ g₁ n with h | h <;> simp [f, h, norm_pow]
  have hg : Summable g := by
    have hr' : ‖r ^ s‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg r) hr (by omega)
    apply Summable.of_norm_bounded (f := g)
      ((summable_geometric_of_lt_one (norm_nonneg (r ^ s)) hr').mul_right (2 : ℝ))
    intro n
    rw [show g n = _ from rfl, norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg r) hr.le
      (n := if morseSign c n = 1 then g₀ else g₁)]
  have hidx : Tendsto (fun n : ℕ => s * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hs) tendsto_id
  have ht := hf.hasSum.tendsto_sum_nat.comp hidx
  simp only [Function.comp_def, hprefix] at ht
  exact tendsto_nhds_unique ht hg.hasSum.tendsto_sum_nat

/-- The unique two-adic orbit for the Morse calendar has the explicit
paired-product starting value, including the norm and parity conditions. -/
theorem morse_padic_start (p : ℤ) (hp : p % 2 = 1)
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) :
    let r := (2 : ℚ_[2]) / p
    let e := morseParity c g₀ g₁
    ∃ y : ℕ → ℚ_[2],
      (∀ n, ‖y n‖ ≤ 1) ∧ (∀ n, ‖y n - (e n : ℚ_[2])‖ < 1) ∧
      (∀ n, 2 * y (n + 1) = p * y n + e n) ∧
      (-(p : ℚ_[2])) * y 0 =
        (2 + r ^ g₀ + r ^ g₁) / (2 * (1 - r ^ (g₀ + g₁))) -
          (r ^ g₁ - r ^ g₀) / 2 * morseProduct c (r ^ (g₀ + g₁)) ∧
      ∀ v : ℕ → ℚ_[2], (∀ n, ‖v n‖ ≤ 1) →
        (∀ n, 2 * v (n + 1) = p * v n + e n) → v = y := by
  let r := (2 : ℚ_[2]) / p
  let e := morseParity c g₀ g₁
  let y := fun n => -((p : ℚ_[2])⁻¹) * ∑' k : ℕ, (e (n + k) : ℚ_[2]) * r ^ k
  obtain ⟨hy, hmod, hrec, huniq⟩ := padic_binary_orbit p hp e (morseParity_binary c g₀ g₁)
  refine ⟨y, hy, hmod, hrec, ?_, huniq⟩
  have hp0 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hr : ‖r‖ < 1 := by
    change ‖(2 : ℚ_[2]) / p‖ < 1
    rw [two_div_odd_norm p hp]
    norm_num
  have hrs : ‖r ^ (g₀ + g₁)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by omega)
  have hstart : (-(p : ℚ_[2])) * y 0 = pairedMorseValue c r g₀ g₁ := by
    dsimp only [y, Nat.zero_add]
    rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hp0, one_mul]
    simpa only [e, Nat.zero_add] using morse_calendar_series c g₀ g₁ hg₀ hg₁ r hr
  exact hstart.trans (paired_morse_value c hc r g₀ g₁ hrs)

/-- Exact rationality criterion for the actual calendar recurrence.
Any irrationality result for the two-adic product can use this bridge. -/
theorem morse_rational_start_iff_padic_product (p : ℤ) (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁) :
    (∃ y : ℕ → ℚ, (∀ n, (y n).den % 2 = 1) ∧
      (∀ n, (y n).num % 2 = morseParity c g₀ g₁ n) ∧
      ∀ n, 2 * y (n + 1) = p * y n + morseParity c g₀ g₁ n) ↔
    ∃ q : ℚ, morseProduct c (((2 : ℚ_[2]) / p) ^ (g₀ + g₁)) = (q : ℚ_[2]) := by
  let r := (2 : ℚ_[2]) / p
  let rQ := (2 : ℚ) / p
  let e := morseParity c g₀ g₁
  let y := fun n => -((p : ℚ_[2])⁻¹) * ∑' k : ℕ, (e (n + k) : ℚ_[2]) * r ^ k
  obtain ⟨hy, _, hrec, huniq⟩ := padic_binary_orbit p hodd e (morseParity_binary c g₀ g₁)
  have hp0 : (p : ℚ_[2]) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hr : ‖r‖ < 1 := by
    change ‖(2 : ℚ_[2]) / p‖ < 1
    rw [two_div_odd_norm p hodd]
    norm_num
  have hQp : (2 : ℚ) < p := by exact_mod_cast (by omega : (2 : ℤ) < p)
  have hQ0 : 0 < (p : ℚ) := by linarith
  have hQr : (rQ : ℚ_[2]) = r := by simp [rQ, r]
  have hrs : ‖r ^ (g₀ + g₁)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by omega)
  have hv := paired_morse_value_rational_iff (F := ℚ_[2]) c hc rQ
    (div_pos (by norm_num) hQ0) ((div_lt_one hQ0).mpr hQp)
    g₀ g₁ hne (by simpa only [hQr] using hrs)
  rw [hQr] at hv
  change _ ↔ ∃ q : ℚ, morseProduct c (r ^ (g₀ + g₁)) = (q : ℚ_[2])
  rw [← hv]
  have hstart : (-(p : ℚ_[2])) * y 0 = pairedMorseValue c r g₀ g₁ := by
    dsimp only [y, Nat.zero_add]
    rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hp0, one_mul]
    simpa only [e, Nat.zero_add] using morse_calendar_series c g₀ g₁ hg₀ hg₁ r hr
  constructor
  · rintro ⟨v, hvden, _, hvrec⟩
    have hyeq : (fun n => (Rat.cast (v n) : ℚ_[2])) = y := huniq _ (fun n =>
      Padic.norm_rat_le_one (by have := hvden n; omega))
      (fun n => by exact_mod_cast hvrec n)
    refine ⟨-(p : ℚ) * v 0, ?_⟩
    rw [← hstart, ← hyeq]
    push_cast
    rfl
  · rintro ⟨q, hq⟩
    let v (n : ℕ) : ℚ :=
      Nat.rec (q / (-(p : ℚ))) (fun j vj => (p * vj + e j) / 2) n
    have hvrec (n : ℕ) : 2 * v (n + 1) = p * v n + e n := by
      change 2 * ((p * v n + e n) / 2) = _
      ring
    have hvc (n : ℕ) : (Rat.cast (v n) : ℚ_[2]) = y n := by
      induction n with
      | zero =>
        change ((q / (-(p : ℚ)) : ℚ) : ℚ_[2]) = y 0
        push_cast
        apply (div_eq_iff (neg_ne_zero.mpr hp0)).mpr
        rw [← hq, ← hstart, mul_comm]
      | succ n ih =>
        have hv' : (2 : ℚ_[2]) * (Rat.cast (v (n + 1)) : ℚ_[2]) = p * (Rat.cast (v n) : ℚ_[2]) + e n := by
          exact_mod_cast hvrec n
        rw [ih] at hv'
        linear_combination (hv' - hrec n) / 2
    have hvden (n : ℕ) : (v n).den % 2 = 1 := by
      have hu := PadicInt.isUnit_den (v n) (by rw [hvc n]; exact hy n)
      have hnot : ¬ (2 : ℤ) ∣ ((v n).den : ℤ) := by
        have hnorm : ‖((v n).den : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp hu
        intro hd
        have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := 2) ((v n).den : ℤ)).mpr (by exact hd)
        push_cast at hlt
        rw [hnorm] at hlt
        exact (lt_irrefl _ hlt)
      omega
    exact ⟨v, hvden, fun n => rational_binary_parity p (e n) _ _ hodd (hvden n)
      (hvden (n + 1)) (morseParity_binary c g₀ g₁ n) (hvrec n), hvrec⟩

end DleenMath.IntervalEndpoints
