import DleenMath.NegativeHaarDrift.OddLinear

/-! # Within-block trough estimates for the sharp odd-prime intercept -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Finset
open scoped Classical
variable {k : Type*} [Field k]

theorem climbCount_le (μ : k) (n : ℕ) (e : k[X]) : climbCount μ n e ≤ n := by
  induction n generalizing e with
  | zero => simp [climbCount]
  | succ n ih =>
    rw [climbCount]
    have hh := ih (W μ e)
    split_ifs <;> omega

theorem climbCount_succ_last (μ : k) (n : ℕ) (e : k[X]) :
    climbCount μ (n + 1) e = climbCount μ n e +
      if (((W μ)^[n] e).coeff 0 = 0) then 1 else 0 := by
  induction n generalizing e with
  | zero => by_cases h : e.coeff 0 = 0 <;> simp [climbCount, h]
  | succ n ih =>
    change (if e.coeff 0 = 0 then 1 else 0) + climbCount μ (n + 1) (W μ e) =
      ((if e.coeff 0 = 0 then 1 else 0) + climbCount μ n (W μ e)) + _
    rw [ih, Function.iterate_succ_apply]
    omega

theorem climbCount_trailing (μ : k) (p t : ℕ) (ht : t ≤ p) (e : k[X]) :
    climbCount μ p e ≤ climbCount μ t e + (p - t) := by
  have hh := climbCount_add μ (p - t) t e
  rw [Nat.sub_add_cancel ht] at hh
  have hl := climbCount_le μ (p - t) ((W μ)^[t] e)
  omega

theorem climbCount_first (μ : k) {e : k[X]} (he : e.coeff 0 = 0) {t : ℕ} (ht : 0 < t) :
    1 ≤ climbCount μ t e := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [climbCount, ite_eq_left he]
  omega

/-- Two elementary degree floors suffice for the exact trough formula;
no additional branch-order hypothesis is needed. -/
theorem T_prefix_trough_floors (a : k) (p r u : ℕ) (hr : r ≤ p) (hu : u < 2 * p)
    (e : k[X]) (he : 0 < e.natDegree) (h0 : e.coeff 0 = 0)
    (hcount : r ≤ climbCount (1 : k) p e) :
    (0 < u → 2 * e.natDegree + 2 ≤ ((T a 1)^[u] (embed a e)).natDegree) ∧
    2 * e.natDegree + 1 + u ≤ ((T a 1)^[u] (embed a e)).natDegree + 2 * (p - r) := by
  let t := u / 2
  have ht : t ≤ p := by dsimp [t]; omega
  have htail := climbCount_trailing (1 : k) p t ht e
  have htail' := climbCount_trailing (1 : k) p (t + 1) (by dsimp [t]; omega) e
  rw [climbCount_succ_last] at htail'
  have hpos := W_iterate_positive (μ := (1 : k)) (by simp) he t
  have hnonzero : (W (1 : k))^[t] e ≠ 0 := by intro hz; simp [hz] at hpos
  have heq : u = 2 * t ∨ u = 2 * t + 1 := by dsimp [t]; omega
  rcases heq with hu' | hu'
  · have hdeg : ((T a 1)^[u] (embed a e)).natDegree =
        2 * (e.natDegree + climbCount (1 : k) t e) + 1 := by
      rw [hu', T_even_embed, embed_natDegree a hnonzero,
        W_iterate_natDegree (by simp) e he]
    rw [hdeg]
    constructor
    · intro hupos
      have hc := climbCount_first (1 : k) h0 (show 0 < t by omega)
      omega
    · omega
  · have hdeg : ((T a 1)^[u] (embed a e)).natDegree =
        2 * (e.natDegree + climbCount (1 : k) t e) +
          if (((W (1 : k))^[t] e).coeff 0 = 0) then 2 else 0 := by
      rw [hu', Function.iterate_succ_apply', T_even_embed,
        T_embed_odd_degree a (by simp) hpos, W_iterate_natDegree (by simp) e he]
    rw [hdeg]
    by_cases hzero : (((W (1 : k))^[t] e).coeff 0 = 0)
    · rw [ite_eq_left hzero]
      rw [ite_eq_left hzero] at htail'
      constructor <;> omega
    · rw [ite_eq_right hzero]
      rw [ite_eq_right hzero] at htail'
      have ht0 : 0 < t := by
        by_contra hh
        have hz : t = 0 := by omega
        simp [hz, h0] at hzero
      have hc := climbCount_first (1 : k) h0 ht0
      constructor <;> omega

/-- The exact within-block surplus appearing inside `B_p`. -/
theorem T_prefix_trough (a : k) (p r u : ℕ) (hr : r ≤ p) (hu : u < 2 * p)
    (e : k[X]) (he : 0 < e.natDegree) (h0 : e.coeff 0 = 0)
    (hcount : r ≤ climbCount (1 : k) p e) (A : ℝ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    (2 * e.natDegree + 1 : ℕ) + A * u + min 0 (1 - A * (2 * (p - r) + 1)) ≤
      (((T a 1)^[u] (embed a e)).natDegree : ℝ) := by
  obtain ⟨hfirst, hlast⟩ := T_prefix_trough_floors a p r u hr hu e he h0 hcount
  by_cases hu0 : u = 0
  · subst u
    have hne : e ≠ 0 := by intro h; simp [h] at he
    rw [Function.iterate_zero_apply, embed_natDegree a hne]
    have hh := min_le_left (0 : ℝ) (1 - A * (2 * (p - r) + 1))
    push_cast
    nlinarith
  · have hfirstR : (2 : ℝ) * e.natDegree + 2 ≤ ((T a 1)^[u] (embed a e)).natDegree := by
      exact_mod_cast hfirst (by omega)
    have hlastR : (2 : ℝ) * e.natDegree + 1 + u ≤
        ((T a 1)^[u] (embed a e)).natDegree + 2 * (p - r : ℕ) := by exact_mod_cast hlast
    have hsub : ((p - r : ℕ) : ℝ) = (p : ℝ) - r := Nat.cast_sub hr
    rw [hsub] at hlastR
    have hmin := min_le_right (0 : ℝ) (1 - A * (2 * (p - r) + 1))
    push_cast at hmin ⊢
    by_cases ht : u ≤ 2 * (p - r) + 1
    · have htR : (u : ℝ) ≤ 2 * (p - r : ℕ) + 1 := by exact_mod_cast ht
      rw [hsub] at htR
      have hm := mul_le_mul_of_nonneg_left htR hA0
      nlinarith
    · have htR0 : (2 : ℝ) * (p - r : ℕ) + 1 ≤ u := by exact_mod_cast (by omega : 2 * (p - r) + 1 ≤ u)
      rw [hsub] at htR0
      have htR : 0 ≤ (u : ℝ) - (2 * ((p : ℝ) - r) + 1) := sub_nonneg.mpr htR0
      have hm := mul_nonneg (sub_nonneg.mpr hA1) htR
      nlinarith

end DleenMath.NegativeHaarDrift
