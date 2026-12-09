import DleenMath.NegativeHaarDrift.FrobeniusHistory

/-! # Transcendence of injectively tagged Frobenius histories -/
namespace DleenMath.NegativeHaarDrift.FrobeniusHistory
open Finset
open scoped Classical Polynomial LaurentSeries RatFunc
variable {k : Type*} [Field k]

noncomputable def tagged (p : ℕ) (h : ℕ → ℕ) : PowerSeries k :=
  PowerSeries.mk fun m => if ∃ n, m = p ^ n * h n then 1 else 0

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem coeff_pow_char_pow (f : PowerSeries k) (i m : ℕ) :
    PowerSeries.coeff m (f ^ (p ^ i)) =
      if p ^ i ∣ m then (PowerSeries.coeff (m / p ^ i) f) ^ (p ^ i) else 0 := by
  rw [← PowerSeries.map_iterateFrobenius_expand p (Fact.out : Nat.Prime p).ne_zero f i]
  simp only [PowerSeries.coeff_map, iterateFrobenius_def, PowerSeries.coeff_expand]
  split_ifs <;> simp_all [(Fact.out : Nat.Prime p).ne_zero]

theorem coeff_tagged_pow (h : ℕ → ℕ) (i m : ℕ) :
    PowerSeries.coeff m ((tagged p h : PowerSeries k) ^ (p ^ i)) =
      if ∃ n, m = p ^ (n + i) * h n then 1 else 0 := by
  rw [coeff_pow_char_pow p]
  have hp : 0 < p ^ i := Nat.pow_pos (Fact.out : Nat.Prime p).pos
  by_cases hd : p ^ i ∣ m
  · rw [ite_eq_left hd]
    have he : (∃ n, m / p ^ i = p ^ n * h n) ↔ ∃ n, m = p ^ (n + i) * h n := by
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [← Nat.mul_div_cancel' hd, hn, pow_add]
        ring
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_⟩
        rw [pow_add]
        have hh : p ^ n * p ^ i * h n = (p ^ n * h n) * p ^ i := by ring
        rw [hh, Nat.mul_div_cancel _ hp]
    simp only [tagged, PowerSeries.coeff_mk, he]
    split_ifs <;> simp [(Fact.out : Nat.Prime p).ne_zero]
  · rw [ite_eq_right hd, ite_eq_right]
    rintro ⟨n, hn⟩
    apply hd
    rw [hn, pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Distinct state tags give distinct ordinary integer exponents. Thus the
coefficient definition of `tagged` is the formal monomial-sum history. -/
theorem tagged_exponents_injective (h : ℕ → ℕ) (hinj : Function.Injective h)
    (hprime : ∀ n, ¬ p ∣ h n) : Function.Injective (fun n => p ^ n * h n) := by
  intro n m he
  exact (prime_power_parts_unique (Fact.out : Nat.Prime p).pos (hprime n) (hprime m) he).1

/-- Late tagged exponents cannot collide across distinct Frobenius powers,
even after bounded polynomial shifts. -/
theorem late_collision (h : ℕ → ℕ) (hinj : Function.Injective h)
    (hprime : ∀ n, ¬ p ∣ h n) (B s d n i a : ℕ)
    (hB : B < p ^ s) (hn : s ≤ n) (hi : i < d) (ha : a ≤ B)
    (hlarge : B + (p ^ (s + d)) * (∑ j ∈ range s, h j) < p ^ n * h n)
    {m j b : ℕ} (hj : j < d) (hb : b ≤ B)
    (he : b + p ^ (m + j) * h m = a + p ^ (n + i) * h n) :
    m = n ∧ j = i ∧ b = a := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hm : s ≤ m := by
    by_contra hm
    have hms : m < s := by omega
    have hpow : p ^ (m + j) ≤ p ^ (s + d) := Nat.pow_le_pow_right hp (by omega)
    have hsum : h m ≤ ∑ j ∈ range s, h j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hms)
    have hmul := Nat.mul_le_mul hpow hsum
    have hit : p ^ n * h n ≤ p ^ (n + i) * h n := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))
    omega
  have hdivL : p ^ s ∣ p ^ (m + j) * h m := by
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  have hdivR : p ^ s ∣ p ^ (n + i) * h n := by
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  have hba : b = a := by
    have hh := congrArg (fun x : ℕ => x % p ^ s) he
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdivL, add_zero,
      Nat.mod_eq_of_lt (by omega : b < p ^ s), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hdivR, add_zero, Nat.mod_eq_of_lt (by omega : a < p ^ s)] at hh
    simpa only [Nat.mod_eq_of_lt (by omega : b < p ^ s),
      Nat.mod_eq_of_lt (by omega : a < p ^ s)] using hh
  rw [hba] at he
  have hpowers := Nat.add_left_cancel he
  obtain ⟨hexp, hpart⟩ := prime_power_parts_unique hp (hprime m) (hprime n) hpowers
  have hmn := hinj hpart
  exact ⟨hmn, by omega, hba⟩


/-- A single late coefficient isolates a selected polynomial coefficient
from every other term in a finite Frobenius relation. -/
theorem isolated_product_coeff (h : ℕ → ℕ) (hinj : Function.Injective h)
    (hprime : ∀ n, ¬ p ∣ h n) (B s d n i a : ℕ)
    (hB : B < p ^ s) (hn : s ≤ n) (hi : i < d) (ha : a ≤ B)
    (hlarge : B + (p ^ (s + d)) * (∑ j ∈ range s, h j) < p ^ n * h n)
    (P : ℕ → Polynomial k) (hdeg : ∀ j < d, (P j).natDegree ≤ B)
    (j : ℕ) (hj : j < d) :
    PowerSeries.coeff (a + p ^ (n + i) * h n)
      ((P j : PowerSeries k) * (tagged p h) ^ (p ^ j)) =
      if j = i then (P j).coeff a else 0 := by
  let e := p ^ (n + i) * h n
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (a, e)]
  · simp only [Polynomial.coeff_coe]
    rw [coeff_tagged_pow p]
    by_cases he : j = i
    · subst j
      rw [ite_eq_left ⟨n, rfl⟩, mul_one, ite_eq_left rfl]
    · have hnone : ¬ ∃ m, e = p ^ (m + j) * h m := by
        rintro ⟨m, hm⟩
        have hc := late_collision p h hinj hprime B s d n i a hB hn hi ha hlarge hj ha
          (show a + p ^ (m + j) * h m = a + p ^ (n + i) * h n by rw [← hm])
        exact he hc.2.1
      rw [ite_eq_right hnone, mul_zero, ite_eq_right he]
  · intro x hx hne
    obtain ⟨r, t⟩ := x
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    simp only [Polynomial.coeff_coe]
    by_cases hr : r ≤ (P j).natDegree
    · rw [coeff_tagged_pow p]
      split_ifs with ht
      · obtain ⟨m, rfl⟩ := ht
        have hc := late_collision p h hinj hprime B s d n i a hB hn hi ha hlarge hj
          (hr.trans (hdeg j hj)) hsum
        have hrt : (r, p ^ (m + j) * h m) = (a, e) := by
          rw [hc.1, hc.2.1, hc.2.2]
        exact (hne hrt).elim
      · rw [mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- Proposition `tagged`, in its general form: any injective positive
prime-to-`p` tags give a transcendental Frobenius history. -/
theorem tagged_transcendental (h : ℕ → ℕ) (hinj : Function.Injective h)
    (hprime : ∀ n, ¬ p ∣ h n) :
    ¬ IsAlgebraic (RatFunc k) ((tagged p h : PowerSeries k) : LaurentSeries k) := by
  intro halg
  obtain ⟨d, P, ⟨i, hi, hPi⟩, hrel⟩ := algebraic_relation p (tagged p h) halg
  let B := (range d).sup fun j => (P j).natDegree
  let s := B + 1
  let n := s + B + p ^ (s + d) * (∑ j ∈ range s, h j) + 1
  let a := (P i).natDegree
  have hdeg : ∀ j < d, (P j).natDegree ≤ B := fun j hj =>
    Finset.le_sup (f := fun j => (P j).natDegree) (mem_range.mpr hj)
  have hB : B < p ^ s := by
    have hh : s < p ^ s := Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt
    dsimp [s] at *
    omega
  have hn : s ≤ n := by dsimp [n]; omega
  have ha : a ≤ B := hdeg i hi
  have hpos : 0 < h n := Nat.pos_of_ne_zero (fun hz => hprime n (hz ▸ dvd_zero p))
  have hlarge : B + p ^ (s + d) * (∑ j ∈ range s, h j) < p ^ n * h n := by
    have hh : n < p ^ n := Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt
    have hm := Nat.le_mul_of_pos_right (p ^ n) hpos
    dsimp [n] at *
    omega
  have hc := congrArg (PowerSeries.coeff (a + p ^ (n + i) * h n)) hrel
  simp only [map_sum, map_zero] at hc
  have ht : ∀ j ∈ range d, PowerSeries.coeff (a + p ^ (n + i) * h n)
      ((P j : PowerSeries k) * (tagged p h) ^ (p ^ j)) =
      if j = i then (P j).coeff a else 0 := by
    intro j hj
    exact isolated_product_coeff p h hinj hprime B s d n i a hB hn hi ha hlarge P hdeg j
      (mem_range.mp hj)
  have hc' : (∑ j ∈ range d, if j = i then (P j).coeff a else 0) = 0 := by
    calc
      _ = ∑ j ∈ range d, PowerSeries.coeff (a + p ^ (n + i) * h n)
          ((P j : PowerSeries k) * (tagged p h) ^ (p ^ j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (ht j hj).symm
      _ = 0 := hc
  rw [Finset.sum_ite_eq', ite_eq_left (mem_range.mpr hi)] at hc'
  exact (Polynomial.leadingCoeff_ne_zero.mpr hPi) hc' 

/-- The shorter degree tags in equation `degree-tag` satisfy the general
transcendence theorem. -/
theorem linear_degree_tag_transcendental (c : ℕ) (hc : 0 < c) :
    ¬ IsAlgebraic (RatFunc k)
      ((tagged p (fun n => 1 + p * c * n) : PowerSeries k) : LaurentSeries k) := by
  apply tagged_transcendental p
  · intro a b he
    have hp := (Fact.out : Nat.Prime p).pos
    dsimp only at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hc) (Nat.add_left_cancel he)
  · intro n hd
    have hp : p ≠ 1 := (Fact.out : Nat.Prime p).ne_one
    have hh : p ∣ p * c * n := dvd_mul_of_dvd_left (dvd_mul_right p c) n
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hh).mpr hd
    exact hp (Nat.dvd_one.mp h1)

end DleenMath.NegativeHaarDrift.FrobeniusHistory
