import DleenMath.NegativeHaarDrift.BivariateSeries
import DleenMath.NegativeHaarDrift.GeneralExact
import Mathlib.FieldTheory.RatFunc.Degree

/-! # Transcendence of the complete bivariate polynomial-state history -/
namespace DleenMath.NegativeHaarDrift.BivariateHistory
open Polynomial Finset
open scoped Classical LaurentSeries RatFunc
variable {k : Type*} [Field k]

theorem intDegree_pow {f : RatFunc k} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).intDegree = n * f.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem intDegree_sum_le (s : Finset ℕ) (f : ℕ → RatFunc k) (B : ℤ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, (f i).intDegree ≤ B) : (∑ i ∈ s, f i).intDegree ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert i s hi ih =>
    rw [sum_insert hi]
    by_cases hz : f i + ∑ j ∈ s, f j = 0
    · simpa [hz] using hB
    · exact (RatFunc.intDegree_add_le hz).trans
        (max_le (hf i (mem_insert_self _ _)) (ih (fun j hj => hf j (mem_insert_of_mem hj))))

theorem sum_ne_zero_of_unique_degree (s : Finset ℕ) (f : ℕ → RatFunc k) (i : ℕ)
    (hi : i ∈ s) (hfi : f i ≠ 0) (hpos : 0 < (f i).intDegree)
    (hdeg : ∀ j ∈ s, j ≠ i → f j ≠ 0 → (f j).intDegree < (f i).intDegree) :
    ∑ j ∈ s, f j ≠ 0 := by
  intro hz
  have hrest : (∑ j ∈ s.erase i, f j).intDegree ≤ (f i).intDegree - 1 := by
    apply intDegree_sum_le _ _ _ (by omega)
    intro j hj
    by_cases hfj : f j = 0
    · simpa [hfj] using (show 0 ≤ (f i).intDegree - 1 by omega)
    · have hh := hdeg j (mem_of_mem_erase hj) (ne_of_mem_erase hj) hfj
      omega
  have he : f i = -(∑ j ∈ s.erase i, f j) := by
    have hh := sum_erase_add s f hi
    rw [hz] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have hh := congrArg RatFunc.intDegree he
  rw [RatFunc.intDegree_neg] at hh
  omega

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

/-- The direct degree-separation argument for the bivariate history. It
requires the actual linear state degree law, not an integer-orbit criterion. -/
theorem history_transcendental (e : ℕ) (he : 0 < e) (c : ℕ) (hc : 0 < c)
    (f : ℕ → RatFunc k) (hf : ∀ n, f n ≠ 0)
    (hdegree : ∀ n, (f n).intDegree = (c * n : ℕ)) :
    ¬ IsAlgebraic (RatFunc (RatFunc k))
      ((history (p ^ e) f : PowerSeries (RatFunc k)) : LaurentSeries (RatFunc k)) := by
  intro halg
  obtain ⟨d, P, ⟨i, hi, hPi⟩, hrel⟩ := FrobeniusHistory.algebraic_relation (p ^ e) _ halg
  let a := (P i).natDegree
  let C : ℕ → RatFunc k := fun j => (P j).coeff a
  have hC : ∃ j, j < d ∧ C j ≠ 0 :=
    ⟨i, hi, Polynomial.leadingCoeff_ne_zero.mpr hPi⟩
  let i₀ := Nat.find hC
  have hi₀ : i₀ < d := (Nat.find_spec hC).1
  have hCi₀ : C i₀ ≠ 0 := (Nat.find_spec hC).2
  have hbefore : ∀ j < i₀, j < d → C j = 0 := by
    intro j hj hjd
    by_contra hzero
    exact Nat.find_min hC hj ⟨hjd, hzero⟩
  let B := (range d).sup fun j => (P j).natDegree
  let M := (range d).sup (fun j => (C j).intDegree.natAbs) + 1
  let N := d + B + 2 * M + 2
  let q := p ^ e
  let Q := q ^ N * c
  have hq : 2 ≤ q := by have := Nat.one_lt_pow he.ne' (Fact.out : Nat.Prime p).one_lt; omega
  have hN : 0 < N := by dsimp [N]; omega
  have hBN : B < q ^ (N - 1) := by
    have hh : N - 1 < q ^ (N - 1) := Nat.lt_pow_self (by omega)
    dsimp [N] at hh ⊢
    omega
  have haB : a ≤ B := Finset.le_sup (f := fun j => (P j).natDegree) (mem_range.mpr hi)
  have hPN : ∀ j < d, j ≤ N := by intro j hj; dsimp [N]; omega
  have hM (j : ℕ) (hj : j < d) : -(M : ℤ) ≤ (C j).intDegree ∧ (C j).intDegree ≤ M := by
    have hh := Finset.le_sup (f := fun j => (C j).intDegree.natAbs) (mem_range.mpr hj)
    have hh' : (C j).intDegree.natAbs ≤ M := by dsimp [M]; omega
    have hhi : (C j).intDegree ≤ ((C j).intDegree.natAbs : ℤ) := Int.le_natAbs
    have hlo : -(C j).intDegree ≤ ((-(C j).intDegree).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at hlo
    exact ⟨by omega, by omega⟩
  have hQ : 2 * M < Q := by
    have hh : N < q ^ N := Nat.lt_pow_self (by omega)
    have hm := Nat.le_mul_of_pos_right (q ^ N) hc
    dsimp [N, Q] at *
    omega
  let terms : ℕ → RatFunc k := fun j => C j * f (N - j) ^ (q ^ N)
  have hterm_degree (j : ℕ) (hj : j < d) (hCj : C j ≠ 0) :
      (terms j).intDegree = (C j).intDegree + (Q * (N - j) : ℕ) := by
    change (C j * f (N - j) ^ (q ^ N)).intDegree = _
    rw [RatFunc.intDegree_mul hCj (pow_ne_zero _ (hf _)), intDegree_pow (hf _), hdegree]
    dsimp [Q]
    push_cast
    ring
  have hterm_i : terms i₀ ≠ 0 := mul_ne_zero hCi₀ (pow_ne_zero _ (hf _))
  have hterm_pos : 0 < (terms i₀).intDegree := by
    rw [hterm_degree i₀ hi₀ hCi₀]
    have hmn := (hM i₀ hi₀).1
    have hNi : 0 < N - i₀ := by dsimp [N]; omega
    have hmul := Nat.le_mul_of_pos_right Q hNi
    omega
  have hterm_gt : ∀ j ∈ range d, j ≠ i₀ → terms j ≠ 0 →
      (terms j).intDegree < (terms i₀).intDegree := by
    intro j hj hne hnonzero
    have hjd := mem_range.mp hj
    have hCj : C j ≠ 0 := by intro hz; simp [terms, hz] at hnonzero
    have hi₀j : i₀ < j := by
      by_contra hlt
      exact hCj (hbefore j (by omega) hjd)
    rw [hterm_degree j hjd hCj, hterm_degree i₀ hi₀ hCi₀]
    have hlow := (hM i₀ hi₀).1
    have hhigh := (hM j hjd).2
    have hdifference : (N - j) + 1 ≤ N - i₀ := by have := hPN j hjd; omega
    have hmul := Nat.mul_le_mul_left Q hdifference
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hsum_ne := sum_ne_zero_of_unique_degree (range d) terms i₀ (mem_range.mpr hi₀)
    hterm_i hterm_pos hterm_gt
  apply hsum_ne
  have hcoeff := congrArg (PowerSeries.coeff (a + q ^ N)) hrel
  simp only [map_sum, map_zero] at hcoeff
  have heach : ∀ j ∈ range d, PowerSeries.coeff (a + q ^ N)
      ((P j : PowerSeries (RatFunc k)) * history q f ^ (q ^ j)) = terms j := by
    intro j hj
    exact product_coeff p e he f B N a j hN hBN haB (hPN j (mem_range.mp hj)) (P j)
      (Finset.le_sup (f := fun j => (P j).natDegree) hj)
  calc
    _ = ∑ j ∈ range d, PowerSeries.coeff (a + q ^ N)
        ((P j : PowerSeries (RatFunc k)) * history q f ^ (q ^ j)) := by
      apply sum_congr rfl
      intro j hj
      exact (heach j hj).symm
    _ = 0 := hcoeff

/-- The polynomial-state history in Paper 22, for every Frobenius power
`q=p^e`. Finite-field cardinality supplies just such an exponent. -/
theorem exact_orbit_history_transcendental (e b : ℕ) (he : 0 < e) (hb : 0 < b) :
    ¬ IsAlgebraic (RatFunc (RatFunc k))
      ((history (p ^ e) (fun n => algebraMap k[X] (RatFunc k)
        ((GeneralExact.U b p)^[n] (1 : k[X]))) : PowerSeries (RatFunc k)) : LaurentSeries (RatFunc k)) := by
  apply history_transcendental p e he (b * (p - 1))
    (Nat.mul_pos hb (by have := (Fact.out : Nat.Prime p).two_le; omega))
  · intro n
    apply RatFunc.algebraMap_ne_zero
    rw [GeneralExact.orbit p hb]
    exact (Polynomial.expand_injective (R := k) hb).ne (ExactRaw.auxiliary_iterate_degree p n).2
  · intro n
    rw [RatFunc.intDegree_polynomial, GeneralExact.exact_degree p hb]


/-- The history with the manuscript's actual finite-field cardinality `q`. -/
theorem finite_field_history_transcendental [Fintype k] (b : ℕ) (hb : 0 < b) :
    ¬ IsAlgebraic (RatFunc (RatFunc k))
      ((history (Fintype.card k) (fun n => algebraMap k[X] (RatFunc k)
        ((GeneralExact.U b p)^[n] (1 : k[X]))) : PowerSeries (RatFunc k)) : LaurentSeries (RatFunc k)) := by
  obtain ⟨e, _, hcard⟩ := FiniteField.card k p
  rw [hcard]
  exact exact_orbit_history_transcendental p e b e.pos hb

end DleenMath.NegativeHaarDrift.BivariateHistory
