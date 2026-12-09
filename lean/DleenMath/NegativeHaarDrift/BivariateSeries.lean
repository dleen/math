import DleenMath.NegativeHaarDrift.TaggedHistory

/-! # Coefficients of the full polynomial-state Frobenius history -/
namespace DleenMath.NegativeHaarDrift.BivariateHistory
open Polynomial Finset
open scoped Classical LaurentSeries RatFunc
variable {k : Type*} [Field k]

/-- The coefficient definition of `Σ z^(q^n) f_n(x)^(q^n)`. The two
variables are represented by `RatFunc k` coefficients and the series variable. -/
noncomputable def history (q : ℕ) (f : ℕ → RatFunc k) : PowerSeries (RatFunc k) :=
  PowerSeries.mk fun m => if q ^ (Nat.log q m) = m then f (Nat.log q m) ^ m else 0

@[simp] theorem coeff_history_power {q : ℕ} (hq : 1 < q) (f : ℕ → RatFunc k) (n : ℕ) :
    PowerSeries.coeff (q ^ n) (history q f) = f n ^ (q ^ n) := by
  simp [history, Nat.log_pow hq]

theorem coeff_history_zero {q m : ℕ} (f : ℕ → RatFunc k) (hm : ¬ ∃ n, m = q ^ n) :
    PowerSeries.coeff m (history q f) = 0 := by
  simp only [history, PowerSeries.coeff_mk]
  apply ite_eq_right
  exact fun he => hm ⟨Nat.log q m, he.symm⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem coeff_q_power (e j m : ℕ) (w : PowerSeries (RatFunc k)) :
    PowerSeries.coeff m (w ^ ((p ^ e) ^ j)) =
      if (p ^ e) ^ j ∣ m then (PowerSeries.coeff (m / (p ^ e) ^ j) w) ^ ((p ^ e) ^ j) else 0 := by
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap' k p
  simpa only [pow_mul] using FrobeniusHistory.coeff_pow_char_pow p w (e * j) m

theorem coeff_history_power_power (e : ℕ) (he : 0 < e) (f : ℕ → RatFunc k) (j N : ℕ) (hj : j ≤ N) :
    PowerSeries.coeff ((p ^ e) ^ N) ((history (p ^ e) f) ^ ((p ^ e) ^ j)) =
      f (N - j) ^ ((p ^ e) ^ N) := by
  let q := p ^ e
  have hq : 1 < q := Nat.one_lt_pow he.ne' (Fact.out : Nat.Prime p).one_lt
  have hpos : 0 < q ^ j := Nat.pow_pos (by omega)
  have hfactor : q ^ N = q ^ (N - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [coeff_q_power p]
  change (if q ^ j ∣ q ^ N then _ else _) = _
  rw [ite_eq_left (pow_dvd_pow q hj), hfactor, Nat.mul_div_cancel _ hpos,
    coeff_history_power hq]
  rw [← pow_mul, ← hfactor]

theorem coeff_history_power_zero (e j m : ℕ) (f : ℕ → RatFunc k)
    (hm : ¬ ∃ n, m = (p ^ e) ^ n) :
    PowerSeries.coeff m ((history (p ^ e) f) ^ ((p ^ e) ^ j)) = 0 := by
  rw [coeff_q_power p]
  split_ifs with hd
  · rw [coeff_history_zero f]
    · exact zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero))
    · rintro ⟨n, hn⟩
      apply hm
      refine ⟨n + j, ?_⟩
      calc
        m = (m / (p ^ e) ^ j) * (p ^ e) ^ j := (Nat.div_mul_cancel hd).symm
        _ = _ := by rw [hn, pow_add]
  · rfl

/-- Isolation of one clock exponent from all the others under bounded
polynomial shifts. -/
theorem isolated_power {q B N m a b : ℕ} (hq : 2 ≤ q) (hN : 0 < N)
    (hB : B < q ^ (N - 1)) (ha : a ≤ B) (hb : b ≤ B)
    (he : b + q ^ m = a + q ^ N) : m = N ∧ b = a := by
  have hrec : q ^ N = q ^ (N - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hm : m = N := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have hpow : q ^ m ≤ q ^ (N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith [Nat.pow_pos (n := N - 1) (by omega : 0 < q)]
    · have hpow : q ^ (N + 1) ≤ q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have hprev : q ^ (N - 1) ≤ q ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at hpow
      nlinarith [Nat.pow_pos (n := N) (by omega : 0 < q)]
  subst m
  exact ⟨rfl, by omega⟩

/-- A coefficient of a polynomial-times-history Frobenius power. -/
theorem product_coeff (e : ℕ) (he : 0 < e) (f : ℕ → RatFunc k)
    (B N a j : ℕ) (hN : 0 < N) (hB : B < (p ^ e) ^ (N - 1)) (ha : a ≤ B)
    (hj : j ≤ N) (P : Polynomial (RatFunc k)) (hP : P.natDegree ≤ B) :
    PowerSeries.coeff (a + (p ^ e) ^ N)
      ((P : PowerSeries (RatFunc k)) * (history (p ^ e) f) ^ ((p ^ e) ^ j)) =
      P.coeff a * f (N - j) ^ ((p ^ e) ^ N) := by
  have hq : 2 ≤ p ^ e := by have := Nat.one_lt_pow he.ne' (Fact.out : Nat.Prime p).one_lt; omega
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (a, (p ^ e) ^ N)]
  · rw [Polynomial.coeff_coe, coeff_history_power_power p e he f j N hj]
  · intro x hx hne
    obtain ⟨r, s⟩ := x
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    simp only [Polynomial.coeff_coe]
    by_cases hr : r ≤ P.natDegree
    · by_cases hs : ∃ m, s = (p ^ e) ^ m
      · obtain ⟨m, rfl⟩ := hs
        have hc := isolated_power p hq hN hB ha (hr.trans hP) hsum
        exact (hne (Prod.ext hc.2 (by rw [hc.1]))).elim
      · rw [coeff_history_power_zero p e j s f hs, mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro hn
    exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

end DleenMath.NegativeHaarDrift.BivariateHistory
