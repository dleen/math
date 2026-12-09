import DleenMath.NegativeHaarDrift.Dynamics

/-! # Pointwise divergence in the general-field family -/
namespace DleenMath.NegativeHaarDrift
open Polynomial Filter
open scoped Classical
variable {k : Type*} [Field k]

/-- A zero occurs in the linear digit sequence. -/
def HitsZero (μ : k) (e : k[X]) : Prop := ∃ n, linearDigit μ e n = 0

theorem W_iterate_positive {μ : k} (hμ : μ ≠ 0) {e : k[X]}
    (he : 0 < e.natDegree) (n : ℕ) : 0 < ((W μ)^[n] e).natDegree := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply', W_natDegree hμ ih]
    omega

theorem W_degree_monotone {μ : k} (hμ : μ ≠ 0) {e : k[X]}
    (he : 0 < e.natDegree) : Monotone (fun n => ((W μ)^[n] e).natDegree) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply', W_natDegree hμ (W_iterate_positive hμ he n)]
  omega

theorem W_iterate_eq_K_of_no_zero (μ : k) (e : k[X]) (n : ℕ)
    (h : ∀ i < n, linearDigit μ e i ≠ 0) :
    (W μ)^[n] e = (K μ)^[n] e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    exact W_eq_K (h n (by omega))

theorem hitsZero_future_gain {μ : k} (hμ : μ ≠ 0) {e : k[X]}
    (he : 0 < e.natDegree) (h : HitsZero μ e) :
    ∃ n, e.natDegree < ((W μ)^[n] e).natDegree := by
  let n := Nat.find h
  have hz : linearDigit μ e n = 0 := Nat.find_spec h
  have hp : ∀ i < n, linearDigit μ e i ≠ 0 := fun i hi => Nat.find_min h hi
  have hi := W_iterate_eq_K_of_no_zero μ e n hp
  have hc : (((W μ)^[n] e)).coeff 0 = 0 := by rw [hi]; exact hz
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply', W_natDegree hμ (W_iterate_positive hμ he n), hc,
    ite_eq_left rfl]
  have hm := W_degree_monotone hμ he (Nat.zero_le n)
  exact Nat.lt_succ_of_le hm

/-- Degree at every original time is bounded below by the induced degree,
so divergence is not confined to a subsequence. -/
theorem T_degree_lower_all_times (a : k) {μ : k} (hμ : μ ≠ 0) {e : k[X]}
    (he : 0 < e.natDegree) (n : ℕ) :
    ((W μ)^[n / 2] e).natDegree ≤ ((T a μ)^[n] (embed a e)).natDegree := by
  have hn := Nat.mod_add_div n 2
  have hd : 0 < ((W μ)^[n / 2] e).natDegree := W_iterate_positive hμ he _
  have hz : (W μ)^[n / 2] e ≠ 0 := by intro h; simp [h] at hd
  have hdeg := embed_natDegree a hz
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with hm | hm
  · conv_rhs => rw [show n = 2 * (n / 2) by omega, T_even_embed]
    omega
  · have ht := T_degree_lower a μ (embed a ((W μ)^[n / 2] e))
    have hid : (T a μ)^[n] (embed a e) = T a μ (embed a ((W μ)^[n / 2] e)) := by
      calc
        (T a μ)^[n] (embed a e) = (T a μ)^[2 * (n / 2) + 1] (embed a e) := by
          congr 2
          omega
        _ = _ := by rw [Function.iterate_succ_apply', T_even_embed]
    rw [hid]
    omega


variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem hitsZero_W {μ : k} (hμ : μ ≠ 0) {e : k[X]} (he : HitsZero μ e) :
    HitsZero μ (W μ e) := by
  by_cases h : e.coeff 0 = 0
  · simpa [HitsZero, W, h] using exists_zero_digit_square p hμ (divX e)
  · obtain ⟨n, hn⟩ := he
    cases n with
    | zero => exact (h hn).elim
    | succ n =>
      refine ⟨n, ?_⟩
      rw [W_eq_K h]
      exact hn

theorem hitsZero_W_iterate {μ : k} (hμ : μ ≠ 0) {e : k[X]} (he : HitsZero μ e) (n : ℕ) :
    HitsZero μ ((W μ)^[n] e) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hitsZero_W p hμ ih

/-- A zero digit is sufficient for divergence of the induced orbit. -/
theorem W_degree_tendsto_of_hitsZero {μ : k} (hμ : μ ≠ 0) {e : k[X]}
    (he : 0 < e.natDegree) (hz : HitsZero μ e) :
    Tendsto (fun n => ((W μ)^[n] e).natDegree) atTop atTop := by
  apply (W_degree_monotone hμ he).tendsto_atTop_atTop
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨j, hj⟩ := hitsZero_future_gain hμ (W_iterate_positive hμ he n)
      (hitsZero_W_iterate p hμ hz n)
    refine ⟨j + n, ?_⟩
    rw [Function.iterate_add_apply]
    omega

/-- The induced seed in Proposition `extension` diverges over every field
of positive characteristic. -/
theorem W_seed_degree_tendsto {μ : k} (hμ : μ ≠ 0) :
    Tendsto (fun n => ((W μ)^[n] (X : k[X])).natDegree) atTop atTop :=
  W_degree_tendsto_of_hitsZero p hμ (by simp) ⟨0, by simp [linearDigit]⟩

/-- Proposition `extension`: the stated seed diverges in degree at all times. -/
theorem general_field_divergence (a : k) {μ : k} (hμ : μ ≠ 0) :
    Tendsto (fun n => ((T a μ)^[n] (C a + (1 - X) * X ^ 2)).natDegree)
      atTop atTop := by
  have hw := W_seed_degree_tendsto p hμ
  rw [tendsto_atTop_atTop] at hw ⊢
  intro B
  obtain ⟨N, hN⟩ := hw B
  refine ⟨2 * N, fun n hn => ?_⟩
  have hdiv : N ≤ n / 2 := by omega
  have he := T_degree_lower_all_times a hμ (e := (X : k[X])) (by simp) n
  have hb := hN (n / 2) hdiv
  have hid : embed a (X : k[X]) = C a + (1 - X) * X ^ 2 := by simp [embed, center]
  rw [hid] at he
  exact hb.trans he

/-- Theorem `prime`, including characteristic two. -/
theorem prime_field_divergence :
    Tendsto (fun n => ((T (1 : ZMod p) (-1))^[n]
      (1 + X ^ 2 - X ^ 3)).natDegree) atTop atTop := by
  have h := general_field_divergence p (1 : ZMod p) (μ := -1) (by simp)
  have hs : (C (1 : ZMod p) + (1 - X) * X ^ 2 : (ZMod p)[X]) = 1 + X ^ 2 - X ^ 3 := by
    rw [C_1]
    ring
  simpa only [hs] using h

end DleenMath.NegativeHaarDrift
