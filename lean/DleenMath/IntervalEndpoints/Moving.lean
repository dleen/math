import DleenMath.IntervalEndpoints.Core

/-!
# The explicit Subspace Theorem boundary for Paper 18

`SparseCongruenceInput` is precisely the denominator-cleared finite sparse
congruence assertion (`lem:sparse`). It is a proposition passed as an argument,
rather than a claimed proof of the Subspace Theorem. Everything in the
moving-start assembly is proved below, including the geometric estimates.
-/
namespace DleenMath.IntervalEndpoints
open Filter
open scoped BigOperators Topology

/-- An integer trajectory with arbitrarily large absolute values. -/
def Unbounded (x : ℕ → ℤ) : Prop := ∀ C : ℝ, ∃ n, C < |(x n : ℝ)|

/-- Number of disagreements between two length-`m` factors. -/
def mismatches (c : ℕ → ℤ) (a t m : ℕ) : ℕ :=
  ((Finset.range m).filter fun j => c (t + j) ≠ c (a + j)).card

/-- `lem:sparse`, in integral coordinates. Multiplying its rational congruence
by `P^(m-1)` gives `q^m ∣ P^m*u + wordCode P q b m`. Coprimality makes
localizing at `P` harmless. The finite alphabet and the error budget are
quantified explicitly; the bound is uniform in the error locations and `u`.
-/
structure SparseCongruenceInput (P q : ℤ) : Prop where
  bound : ∀ (B : Finset ℤ) (D : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, ∀ (u : ℤ) (m : ℕ) (b : ℕ → ℤ), 1 ≤ m →
      (∀ j < m, b j ∈ B ∨ b j = 0) →
      ((Finset.range m).filter fun j => b j ≠ 0).card ≤ D →
      q ^ m ∣ P ^ m * u + wordCode P q b m →
      |(u : ℝ)| ≤ (q : ℝ) ^ ((1 - ε) * m) → |(u : ℝ)| ≤ C

/-- Unboundedness forces the shadow multiplier to be nonzero. -/
theorem shadow_ne_zero {x : ℕ → ℤ} {γ lam B : ℝ}
    (hx : Unbounded x) (h : ∀ n, |(x n : ℝ) - γ * lam ^ n| ≤ B) : γ ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := hx B
  exact hn.not_ge (by simpa [hz] using h n)

/-- The two uniform bounds for `x_t-x_a` in the proof of `thm:moving`.
Writing the lower coefficient as `(β-1)/β` avoids negative powers. -/
theorem shadow_difference_bounds {x : ℕ → ℤ} {γ lam B : ℝ}
    (hlam : 1 < |lam|) (hB : 0 ≤ B)
    (h : ∀ n, |(x n : ℝ) - γ * lam ^ n| ≤ B)
    {a t : ℕ} (hat : a < t) :
    |γ| * ((|lam| - 1) / |lam|) * |lam| ^ t - 2 * B ≤ |((x t - x a : ℤ) : ℝ)| ∧
    |((x t - x a : ℤ) : ℝ)| ≤ 2 * (|γ| + B) * |lam| ^ t := by
  have hp : 0 < |lam| := lt_trans zero_lt_one hlam
  have hpow : |lam| ^ a ≤ |lam| ^ t := pow_le_pow_right₀ hlam.le hat.le
  have hpow1 : 1 ≤ |lam| ^ t := one_le_pow₀ hlam.le
  have hnext : |lam| ^ a * |lam| ≤ |lam| ^ t := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hlam.le hat
  have hx (n : ℕ) : |(x n : ℝ)| ≤ |γ| * |lam| ^ n + B := by
    have := abs_add_le ((x n : ℝ) - γ * lam ^ n) (γ * lam ^ n)
    simp only [sub_add_cancel, abs_mul, abs_pow] at this
    linarith [h n]
  have ht : |γ| * |lam| ^ t ≤ |(x t : ℝ)| + B := by
    have := abs_sub_abs_le_abs_sub (γ * lam ^ t) (x t : ℝ)
    rw [abs_sub_comm] at this
    simp only [abs_mul, abs_pow] at this
    linarith [h t]
  have hd : |(x t : ℝ)| ≤ |(x t : ℝ) - (x a : ℝ)| + |(x a : ℝ)| := by
    simpa using abs_add_le ((x t : ℝ) - (x a : ℝ)) (x a : ℝ)
  have hl : |γ| * |lam| ^ t - |γ| * |lam| ^ a - 2 * B ≤
      |(x t : ℝ) - (x a : ℝ)| := by linarith [hx a]
  have hratio : |lam| ^ a ≤ |lam| ^ t / |lam| := (le_div_iff₀ hp).mpr hnext
  have hlow : |γ| * ((|lam| - 1) / |lam|) * |lam| ^ t ≤
      |γ| * |lam| ^ t - |γ| * |lam| ^ a := by
    have hm := mul_le_mul_of_nonneg_left hratio (abs_nonneg γ)
    have heq : |γ| * ((|lam| - 1) / |lam|) * |lam| ^ t =
        |γ| * |lam| ^ t - |γ| * (|lam| ^ t / |lam|) := by field_simp
    rw [heq]
    linarith
  constructor
  · push_cast
    linarith
  · push_cast
    have ha := mul_le_mul_of_nonneg_left hpow (abs_nonneg γ)
    have hb := mul_le_mul_of_nonneg_left hpow1 hB
    have hh : |(x t : ℝ) - (x a : ℝ)| ≤ |(x t : ℝ)| + |(x a : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x t : ℝ) (-(x a : ℝ))
    nlinarith [hx t, hx a]

/-- Any exponential with a strictly larger base eventually absorbs a fixed
multiplicative constant. Used to check the size condition of `lem:sparse`. -/
theorem eventually_mul_pow_le_pow {β R K : ℝ} (hβ : 0 ≤ β) (hR : β < R) :
    ∀ᶠ n : ℕ in atTop, K * β ^ n ≤ R ^ n := by
  have hRp : 0 < R := lt_of_le_of_lt hβ hR
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hβ hRp.le)
    ((div_lt_one hRp).mpr hR)
  have hlim : Tendsto (fun n : ℕ => K * (β / R) ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using hz.const_mul K
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have := le_of_lt hn
  rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hRp n), one_mul] at this

/-- The complete moving-start assembly with an exponential form of the slope
condition. Both signs of `P` and arbitrary moving starting positions are allowed. -/
theorem moving_start_of_sparse_exp (P q : ℤ) (x : ℕ → ℤ)
    (hq : 2 ≤ q) (hP : (q : ℝ) < |(P : ℝ)|)
    (input : SparseCongruenceInput P q)
    (A : ℕ) (hA : ∀ n, |carry P q x n| ≤ (A : ℤ))
    (hx : Unbounded x) (w ε : ℝ) (hw : 0 < w) (hε : 0 < ε) (hε1 : ε < 1)
    (hwexp : |(P : ℝ)| / q < (q : ℝ) ^ ((1 - ε) * w)) (D : ℕ) :
    {ah : ℕ × ℕ | 1 ≤ ah.2 ∧
      mismatches (carry P q x) ah.1 (ah.1 + ah.2) ⌈w * (ah.1 + ah.2)⌉₊ ≤ D}.Finite := by
  classical
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show (1 : ℤ) < q by omega)
  have hqp : (0 : ℝ) < q := lt_trans zero_lt_one hqr
  have hAr (n : ℕ) : |(carry P q x n : ℝ)| ≤ (A : ℝ) := by
    exact_mod_cast hA n
  obtain ⟨γ, _, hγ⟩ := exists_shadow P q x A (by omega) hP hAr
  let β : ℝ := |(P : ℝ)| / q
  let B : ℝ := A / (|(P : ℝ)| - q)
  have hβ : 1 < β := (one_lt_div hqp).mpr hP
  have hB : 0 ≤ B := div_nonneg (Nat.cast_nonneg A) (sub_pos.mpr hP).le
  have hγ0 : γ ≠ 0 := shadow_ne_zero hx hγ
  let c : ℝ := |γ| * ((β - 1) / β)
  have hc : 0 < c := mul_pos (abs_pos.mpr hγ0)
    (div_pos (sub_pos.mpr hβ) (lt_trans zero_lt_one hβ))
  let alphabet := Finset.Icc (-(2 * A : ℤ)) (2 * A)
  obtain ⟨C, hC⟩ := input.bound alphabet D ε hε
  have hlarge : ∀ᶠ t : ℕ in atTop, C < c * β ^ t - 2 * B := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hβ).const_mul_atTop hc
    filter_upwards [ht.eventually_gt_atTop (C + 2 * B)] with t ht
    linarith
  have hsmall := eventually_mul_pow_le_pow (K := 2 * (|γ| + B))
    (le_trans zero_le_one hβ.le) hwexp
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlarge.and hsmall)
  apply ((Set.finite_Iio T).prod (Set.finite_Iio T)).subset
  intro ah hah
  obtain ⟨hh, hm⟩ := hah
  have hsum : ah.1 + ah.2 < T := by
    by_contra hn
    have ht : T ≤ ah.1 + ah.2 := by omega
    let t := ah.1 + ah.2
    let m := ⌈w * (t : ℝ)⌉₊
    have htm : w * (t : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm1 : 1 ≤ m := by
      have htp : (0 : ℝ) < t := by dsimp [t]; exact_mod_cast (show 0 < ah.1 + ah.2 by omega)
      exact Nat.one_le_iff_ne_zero.mpr (fun hz => by simp [hz] at htm; nlinarith)
    have hbd := shadow_difference_bounds (by
      rw [abs_div, abs_of_pos hqp]
      exact hβ) hB hγ
      (show ah.1 < t by dsimp [t]; omega)
    simp only [abs_div, abs_of_pos hqp] at hbd
    have hsize : |((x t - x ah.1 : ℤ) : ℝ)| ≤ (q : ℝ) ^ ((1 - ε) * m) := by
      calc
        _ ≤ 2 * (|γ| + B) * β ^ t := hbd.2
        _ ≤ ((q : ℝ) ^ ((1 - ε) * w)) ^ t := (hT t ht).2
        _ = (q : ℝ) ^ ((1 - ε) * (w * (t : ℝ))) := by
          rw [← Real.rpow_mul_natCast hqp.le]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hqr.le
          (mul_le_mul_of_nonneg_left htm (by linarith))
    have hbound := hC (x t - x ah.1) m
      (fun j => carry P q x (t + j) - carry P q x (ah.1 + j)) hm1
      (fun j _ => Or.inl (by
        apply Finset.mem_Icc.mpr
        have h1 := abs_le.mp (hA (t + j))
        have h2 := abs_le.mp (hA (ah.1 + j))
        constructor <;> omega))
      (by simpa [mismatches, m, t, sub_ne_zero] using hm)
      (difference_congruence P q x ah.1 t m) hsize
    have hlo := (hT t ht).1
    change C < c * β ^ t - 2 * B at hlo
    have := hbd.1
    change c * β ^ t - 2 * B ≤ _ at this
    linarith
  change ah.1 < T ∧ ah.2 < T
  exact ⟨by omega, by omega⟩

/-- `thm:moving`, with exactly the manuscript threshold
`w > log(|P|/q) / log q`. The sole Diophantine hypothesis is `lem:sparse`. -/
theorem moving_start_of_sparse (P q : ℤ) (x : ℕ → ℤ)
    (hq : 2 ≤ q) (hP : (q : ℝ) < |(P : ℝ)|)
    (input : SparseCongruenceInput P q)
    (A : ℕ) (hA : ∀ n, |carry P q x n| ≤ (A : ℤ))
    (hx : Unbounded x) (w : ℝ)
    (hw : Real.log (|(P : ℝ)| / q) / Real.log q < w) (D : ℕ) :
    {ah : ℕ × ℕ | 1 ≤ ah.2 ∧
      mismatches (carry P q x) ah.1 (ah.1 + ah.2) ⌈w * (ah.1 + ah.2)⌉₊ ≤ D}.Finite := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show (1 : ℤ) < q by omega)
  have hqp : (0 : ℝ) < q := lt_trans zero_lt_one hqr
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hqr
  let β : ℝ := |(P : ℝ)| / q
  have hβ : 1 < β := (one_lt_div hqp).mpr hP
  have hlβ : 0 < Real.log β := Real.log_pos hβ
  let w0 := Real.log β / Real.log q
  have hw0 : 0 < w0 := div_pos hlβ hlq
  have hww : w0 < w := hw
  have hwp : 0 < w := lt_trans hw0 hww
  let ε := (w - w0) / (2 * w)
  have he : 0 < ε := div_pos (sub_pos.mpr hww) (by positivity)
  have he1 : ε < 1 := by dsimp [ε]; apply (div_lt_one (by positivity)).mpr; linarith
  have hid : (1 - ε) * w = (w + w0) / 2 := by dsimp [ε]; field_simp; ring
  have hwlog : Real.log β < ((1 - ε) * w) * Real.log q := by
    have heq : w0 * Real.log q = Real.log β := div_mul_cancel₀ _ (ne_of_gt hlq)
    rw [hid]
    nlinarith
  have hpow : β < (q : ℝ) ^ ((1 - ε) * w) := by
    apply (Real.log_lt_log_iff (lt_trans zero_lt_one hβ) (Real.rpow_pos_of_pos hqp _)).mp
    rwa [Real.log_rpow hqp]
  exact moving_start_of_sparse_exp P q x hq hP input A hA hx w ε hwp he he1 hpow D

/-- Local form of `cor:changes`: every sufficiently late multiplicative
window has more than any prescribed fixed number of carry changes. -/
theorem eventually_many_local_changes (P q : ℤ) (x : ℕ → ℤ)
    (hq : 2 ≤ q) (hP : (q : ℝ) < |(P : ℝ)|)
    (input : SparseCongruenceInput P q)
    (A : ℕ) (hA : ∀ n, |carry P q x n| ≤ (A : ℤ))
    (hx : Unbounded x) (w : ℝ)
    (hw : Real.log (|(P : ℝ)| / q) / Real.log q < w) (D : ℕ) :
    ∀ᶠ a : ℕ in atTop,
      D < mismatches (carry P q x) a (a + 1) ⌈w * (a + 1 : ℕ)⌉₊ := by
  classical
  have hf := moving_start_of_sparse P q x hq hP input A hA hx w hw D
  have hb := (hf.image (fun ah => ah.1)).bddAbove
  obtain ⟨N, hN⟩ := hb
  filter_upwards [eventually_ge_atTop (N + 1)] with a ha
  by_contra hn
  have hm : (a, 1) ∈ {ah : ℕ × ℕ | 1 ≤ ah.2 ∧
      mismatches (carry P q x) ah.1 (ah.1 + ah.2) ⌈w * (ah.1 + ah.2)⌉₊ ≤ D} := by
    exact ⟨le_rfl, by simpa only [Nat.cast_add, Nat.cast_one] using le_of_not_gt hn⟩
  have hh := hN (Set.mem_image_of_mem (fun ah : ℕ × ℕ => ah.1) hm)
  change a ≤ N at hh
  omega

end DleenMath.IntervalEndpoints
