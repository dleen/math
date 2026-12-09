import Langlands.BrauerReturn
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Elementary prime supply for virtual `110` lags

The index `k` represents the positive lag `j = k + 1`.  The corresponding
unreduced numerator is six times `core k`.  This module uses congruences and
prime factorization, rather than finiteness of integral points on a cubic.
No conclusion here asserts eventual avoidance of a fixed prime panel.
-/

namespace Langlands.BrauerLagSupply

noncomputable section

open scoped BigOperators

/-- `core k` is the numerator at lag `k + 1`, divided by six. -/
def core (k : ℕ) : ℕ := 9 ^ (k + 1) + 4 * 8 ^ k

/-- The literal numerator at lag `k + 1`. -/
def numerator (k : ℕ) : ℕ := 6 * core k

/-- The literal denominator at lag `k + 1`. -/
def denominator (k : ℕ) : ℕ := 9 * 9 ^ (k + 1) - 10 * 8 ^ (k + 1)

theorem core_pos (k : ℕ) : 0 < core k := by
  unfold core
  positivity

theorem denominator_parts_lt (k : ℕ) : 10 * 8 ^ (k + 1) < 9 * 9 ^ (k + 1) := by
  have hp : 0 < 8 ^ k := by positivity
  have hc : 8 ^ k ≤ 9 ^ k := by gcongr; norm_num
  rw [pow_succ, pow_succ]
  nlinarith

theorem denominator_pos (k : ℕ) : 0 < denominator k := by
  exact Nat.sub_pos_of_lt (denominator_parts_lt k)

/-- If a prime divides the core and the denominator, it divides `116 * 8^k`. -/
theorem core_denominator_identity (k : ℕ) :
    denominator k + 116 * 8 ^ k = 9 * core k := by
  have h := Nat.sub_add_cancel (denominator_parts_lt k).le
  change denominator k + 10 * 8 ^ (k + 1) = 9 * 9 ^ (k + 1) at h
  unfold core
  rw [pow_succ] at h
  nlinarith

/-- A cube modulo nine is incompatible with four times a square root of one. -/
private theorem cube_mod_nine_obstruction :
    ∀ a b : ZMod 9, b ^ 2 = 1 → a ^ 3 ≠ 4 * b := by
  decide

/-- Every core is a noncube, witnessed by its residue modulo nine. -/
theorem core_not_cube (k : ℕ) : ¬ ∃ a : ℕ, core k = a ^ 3 := by
  rintro ⟨a, ha⟩
  have hroot : ((8 : ZMod 9) ^ k) ^ 2 = 1 := by
    calc
      ((8 : ZMod 9) ^ k) ^ 2 = ((8 : ZMod 9) ^ 2) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := by rw [show (8 : ZMod 9) ^ 2 = 1 by decide, one_pow]
  have hcube : (a : ZMod 9) ^ 3 = 4 * (8 : ZMod 9) ^ k := by
    have hc := congrArg (fun n : ℕ => (n : ZMod 9)) ha
    simpa [core, pow_succ, show (9 : ZMod 9) = 0 by decide] using hc.symm
  exact cube_mod_nine_obstruction _ _ hroot hcube

/-- A nonzero natural noncube has a prime exponent not divisible by three. -/
theorem exists_prime_exponent_not_multiple_three {m : ℕ} (hm : m ≠ 0)
    (hnc : ¬ ∃ a : ℕ, m = a ^ 3) :
    ∃ p : ℕ, p.Prime ∧ m.factorization p % 3 ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hnc
  refine ⟨Nat.floorRoot 3 m, ?_⟩
  have hf : Nat.floorRoot 3 m ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hm⟩
  apply Nat.eq_of_factorization_eq hm (pow_ne_zero _ hf)
  intro p
  have hv : 3 ∣ m.factorization p := by
    by_cases hp : p.Prime
    · exact Nat.dvd_of_mod_eq_zero (h p hp)
    · simp [Nat.factorization_eq_zero_of_not_prime m hp]
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_floorRoot,
    Finsupp.floorDiv_apply]
  change m.factorization p = 3 * (m.factorization p / 3)
  exact (Nat.mul_div_cancel' hv).symm

theorem two_not_dvd_core (k : ℕ) : ¬ 2 ∣ core k := by
  intro h
  have ht : 2 ∣ 4 * 8 ^ k := dvd_mul_of_dvd_left (by norm_num) _
  have hn : 2 ∣ 9 ^ (k + 1) :=
    (Nat.dvd_add_iff_left ht).mpr (by simpa [core] using h)
  have hn' : 2 ∣ 9 := Nat.prime_two.dvd_of_dvd_pow hn
  norm_num at hn'

theorem three_not_dvd_core (k : ℕ) : ¬ 3 ∣ core k := by
  intro h
  have hn : 3 ∣ 9 ^ (k + 1) := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (by norm_num) _
  have ht : 3 ∣ 4 * 8 ^ k :=
    (Nat.dvd_add_iff_right hn).mpr (by simpa [core] using h)
  rcases Nat.prime_three.dvd_mul.mp ht with h4 | h8
  · norm_num at h4
  · have h8' : 3 ∣ 8 := Nat.prime_three.dvd_of_dvd_pow h8
    norm_num at h8'

/-- On a common period for 8 and 9 modulo `p`, the core avoids `p`. -/
theorem core_avoids_period_prime {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hperiod : p - 1 ∣ k + 1) : ¬ p ∣ core k := by
  let : Fact p.Prime := ⟨hp⟩
  have hnot3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp3
  have hnot2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hnot9 : ¬ p ∣ 9 := by
    intro h
    apply hnot3
    apply hp.dvd_of_dvd_pow (n := 2)
    simpa using h
  have hnot8 : ¬ p ∣ 8 := by
    intro h
    apply hnot2
    apply hp.dvd_of_dvd_pow (n := 3)
    simpa using h
  have h9 : (9 : ZMod p) ≠ 0 := fun h => hnot9 ((ZMod.natCast_eq_zero_iff 9 p).mp h)
  have h8 : (8 : ZMod p) ≠ 0 := fun h => hnot8 ((ZMod.natCast_eq_zero_iff 8 p).mp h)
  have h3 : (3 : ZMod p) ≠ 0 := fun h => hnot3 ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  obtain ⟨t, ht⟩ := hperiod
  have h9pow : (9 : ZMod p) ^ (k + 1) = 1 := by
    rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one h9, one_pow]
  have h8pow : (8 : ZMod p) ^ (k + 1) = 1 := by
    rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one h8, one_pow]
  have hcore : (2 : ZMod p) * (core k : ZMod p) = 3 := by
    simp only [core, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h9pow]
    calc
      2 * (1 + 4 * (8 : ZMod p) ^ k) = 2 + (8 : ZMod p) ^ (k + 1) := by
        rw [pow_succ]
        ring
      _ = 3 := by rw [h8pow]; norm_num
  intro hd
  have hz : (core k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (core k) p).mpr hd
  rw [hz, mul_zero] at hcore
  exact h3 hcore.symm

/-- At any prime above 29, a core divisor cannot cancel in the denominator. -/
theorem denominator_not_dvd_of_core_dvd {k p : ℕ} (hp : p.Prime) (hp29 : 29 < p)
    (hc : p ∣ core k) : ¬ p ∣ denominator k := by
  intro hd
  have hs : p ∣ denominator k + 116 * 8 ^ k := by
    rw [core_denominator_identity]
    exact dvd_mul_of_dvd_right hc _
  have hp116 : p ∣ 116 * 8 ^ k := (Nat.dvd_add_iff_right hd).mpr hs
  rcases hp.dvd_mul.mp hp116 with h116 | h8
  · have h : p ∣ 4 * 29 := by simpa using h116
    rcases hp.dvd_mul.mp h with h4 | h29
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) h4
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hp29) h29
  · have h8' : p ∣ 8 := hp.dvd_of_dvd_pow h8
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) h8'

/-- A private noncube prime exists above every prescribed bound. -/
theorem prime_supplier_above (B : ℕ) :
    ∃ k p : ℕ, p.Prime ∧ B < p ∧ 29 < p ∧ p ∣ core k ∧
      ¬ p ∣ denominator k ∧ (core k).factorization p % 3 ≠ 0 := by
  let M := max B 29
  let n := M.factorial
  let k := n - 1
  have hn : 0 < n := Nat.factorial_pos _
  have hk : k + 1 = n := Nat.sub_add_cancel (by omega)
  obtain ⟨p, hp, he⟩ :=
    exists_prime_exponent_not_multiple_three (core_pos k).ne' (core_not_cube k)
  have hc : p ∣ core k := Nat.dvd_of_factorization_pos (by
    intro h
    exact he (by simp [h]))
  have hp3 : 3 < p := by
    have hp2 := hp.two_le
    by_contra h
    have hh : p = 2 ∨ p = 3 := by omega
    rcases hh with rfl | rfl
    · exact two_not_dvd_core k hc
    · exact three_not_dvd_core k hc
  have hlarge : M < p := by
    by_contra h
    have hle : p ≤ M := Nat.le_of_not_gt h
    have hperiod : p - 1 ∣ k + 1 := by
      rw [hk]
      exact Nat.dvd_factorial (by omega) (by omega)
    exact (core_avoids_period_prime hp hp3 hperiod) hc
  have hpB : B < p := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hp29 : 29 < p := lt_of_le_of_lt (le_max_right _ _) hlarge
  exact ⟨k, p, hp, hpB, hp29, hc, denominator_not_dvd_of_core_dvd hp hp29 hc, he⟩

/-- The same supply avoids any specified finite set of rational primes. -/
theorem prime_supplier_avoiding (S : Finset ℕ) :
    ∃ k p : ℕ, p.Prime ∧ p ∉ S ∧ 29 < p ∧ p ∣ core k ∧
      ¬ p ∣ denominator k ∧ (core k).factorization p % 3 ≠ 0 := by
  obtain ⟨k, p, hp, hlarge, hp29, hc, hd, he⟩ := prime_supplier_above (S.sup id)
  refine ⟨k, p, hp, ?_, hp29, hc, hd, he⟩
  intro hpS
  exact (not_lt_of_ge (Finset.le_sup hpS)) hlarge

/-- The original numerator, before cancelling any common factor. -/
theorem numerator_formula (k : ℕ) :
    numerator k = 6 * 9 ^ (k + 1) + 3 * 8 ^ (k + 1) := by
  unfold numerator core
  rw [pow_succ]
  ring

theorem numerator_pos (k : ℕ) : 0 < numerator k := by
  unfold numerator
  exact Nat.mul_pos (by decide) (core_pos k)

/-- The actual rational second character at the virtual lag `k + 1`. -/
def virtualLag (k : ℕ) : ℚ := (numerator k : ℚ) / (denominator k : ℚ)

theorem virtualLag_pos (k : ℕ) : 0 < virtualLag k := by
  unfold virtualLag
  exact div_pos (by exact_mod_cast numerator_pos k) (by exact_mod_cast denominator_pos k)

theorem virtual_return_formula (j : ℕ) :
    (Langlands.BrauerReturn.returnMap^[j]) (-1 : ℚ) = 6 * (9 / 8 : ℚ) ^ j - 7 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    unfold Langlands.BrauerReturn.returnMap
    ring

/-- The numerator/denominator formula is the literal second charge ratio. -/
theorem virtualLag_eq_middleB (k : ℕ) :
    virtualLag k = Langlands.BrauerReturn.middleB
      ((Langlands.BrauerReturn.returnMap^[k + 1]) (-1 : ℚ)) := by
  have h8 : (8 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : 9 * (9 : ℚ) ^ (k + 1) - 10 * (8 : ℚ) ^ (k + 1) ≠ 0 := by
    have h : (denominator k : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos k).ne'
    simpa only [denominator, Nat.cast_sub (denominator_parts_lt k).le, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] using h
  have hden' : 3 * (6 * ((9 : ℚ) ^ (k + 1) / 8 ^ (k + 1)) - 7) + 1 ≠ 0 := by
    have heq : 3 * (6 * ((9 : ℚ) ^ (k + 1) / 8 ^ (k + 1)) - 7) + 1 =
        (2 / (8 : ℚ) ^ (k + 1)) *
          (9 * (9 : ℚ) ^ (k + 1) - 10 * (8 : ℚ) ^ (k + 1)) := by
      field_simp
      ring
    rw [heq]
    exact mul_ne_zero (div_ne_zero (by norm_num) h8) hden
  rw [virtualLag, numerator_formula, virtual_return_formula, div_pow]
  simp only [denominator, Nat.cast_sub (denominator_parts_lt k).le, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Langlands.BrauerReturn.middleB]
  apply (div_eq_div_iff hden hden').mpr
  field_simp [h8]
  ring

theorem numerator_factorization_of_large {k p : ℕ} (hp : 6 < p) :
    (numerator k).factorization p = (core k).factorization p := by
  have h6 : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by decide) hp
  unfold numerator
  rw [Nat.factorization_mul (by decide) (core_pos k).ne']
  simp [Nat.factorization_eq_zero_of_not_dvd h6]

/-- At a private prime the rational valuation is the uncancelled core exponent. -/
theorem virtualLag_valuation_of_private_prime {k p : ℕ} (hp : p.Prime) (hp29 : 29 < p)
    (hd : ¬ p ∣ denominator k) :
    padicValRat p (virtualLag k) = (core k).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (numerator k : ℚ) ≠ 0 := by exact_mod_cast (numerator_pos k).ne'
  have hden : (denominator k : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos k).ne'
  rw [virtualLag, padicValRat.div hn hden, padicValRat.of_nat, padicValRat.of_nat,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_eq_zero_of_not_dvd hd, numerator_factorization_of_large (by omega)]
  simp

/-- A private rational valuation, and the uncancelled numerator exponent, avoid any bound. -/
theorem virtualLag_supplier_above (B : ℕ) :
    ∃ k p : ℕ, p.Prime ∧ B < p ∧ 29 < p ∧ p ∣ numerator k ∧
      ¬ p ∣ denominator k ∧ (numerator k).factorization p % 3 ≠ 0 ∧
      padicValRat p (virtualLag k) % 3 ≠ 0 := by
  obtain ⟨k, p, hp, hpB, hp29, hc, hd, he⟩ := prime_supplier_above B
  have hnum : (numerator k).factorization p = (core k).factorization p :=
    numerator_factorization_of_large (by omega)
  have hval : padicValRat p (virtualLag k) = (core k).factorization p :=
    virtualLag_valuation_of_private_prime hp hp29 hd
  refine ⟨k, p, hp, hpB, hp29, dvd_mul_of_dvd_right hc _, hd, ?_, ?_⟩
  · rwa [hnum]
  · rw [hval]
    intro h
    apply he
    exact_mod_cast h

theorem virtualLag_valuation_zero_of_large {k p : ℕ} (hp : p.Prime)
    (hn : numerator k < p) (hd : denominator k < p) :
    padicValRat p (virtualLag k) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn' : (numerator k : ℚ) ≠ 0 := by exact_mod_cast (numerator_pos k).ne'
  have hd' : (denominator k : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos k).ne'
  have hnp : ¬ p ∣ numerator k := Nat.not_dvd_of_pos_of_lt (numerator_pos k) hn
  have hdp : ¬ p ∣ denominator k := Nat.not_dvd_of_pos_of_lt (denominator_pos k) hd
  rw [virtualLag, padicValRat.div hn' hd', padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hnp, padicValNat.eq_zero_of_not_dvd hdp]
  simp

/-- Rational prime coordinates outside a prescribed finite panel. -/
abbrev PrimeCoordinate (S : Finset ℕ) := {p : ℕ // p.Prime ∧ p ∉ S}

def lagVector (S : Finset ℕ) (k : ℕ) : PrimeCoordinate S → ZMod 3 :=
  fun p => (padicValRat p.1 (virtualLag k) : ZMod 3)

/-- The actual virtual-lag valuation vectors contain independent families of
every finite size, even after any finite set of prime coordinates is discarded.
Each new prime is beyond all previous raw numerators and denominators, so its
coordinate vanishes on every earlier vector. -/
theorem arbitrarily_many_independent_lag_vectors (S : Finset ℕ) (r : ℕ) :
    ∃ f : Fin r → ℕ, LinearIndependent (ZMod 3) (fun i => lagVector S (f i)) := by
  classical
  induction r with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  | succ r ih =>
    obtain ⟨f, hf⟩ := ih
    let U := Finset.univ.sup fun i : Fin r => max (numerator (f i)) (denominator (f i))
    let B := max (S.sup id) U
    obtain ⟨k, p, hp, hpB, hp29, hc, hd, hn, hv⟩ := virtualLag_supplier_above B
    have hpS : p ∉ S := by
      intro h
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) h
      have : p ≤ B := hle.trans (le_max_left _ _)
      exact (not_lt_of_ge this) hpB
    let q : PrimeCoordinate S := ⟨p, hp, hpS⟩
    have hold : ∀ i, lagVector S (f i) q = 0 := by
      intro i
      have hb := Finset.le_sup (f := fun j : Fin r =>
        max (numerator (f j)) (denominator (f j))) (Finset.mem_univ i)
      change max (numerator (f i)) (denominator (f i)) ≤ U at hb
      have hb' : max (numerator (f i)) (denominator (f i)) ≤ B :=
        hb.trans (le_max_right _ _)
      have hnum : numerator (f i) < p :=
        lt_of_le_of_lt ((le_max_left _ _).trans hb') hpB
      have hden : denominator (f i) < p :=
        lt_of_le_of_lt ((le_max_right _ _).trans hb') hpB
      simp [lagVector, q, virtualLag_valuation_zero_of_large hp hnum hden]
    have hnew : lagVector S k q ≠ 0 := by
      intro h
      have hdiv : (3 : ℤ) ∣ padicValRat p (virtualLag k) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
        exact h
      exact hv (Int.emod_eq_zero_of_dvd hdiv)
    let eval : (PrimeCoordinate S → ZMod 3) →ₗ[ZMod 3] ZMod 3 := LinearMap.proj q
    have hsub : Submodule.span (ZMod 3) (Set.range (fun i => lagVector S (f i))) ≤
        LinearMap.ker eval := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change lagVector S (f i) q = 0
      exact hold i
    have hnot : lagVector S k ∉ Submodule.span (ZMod 3)
        (Set.range (fun i => lagVector S (f i))) := by
      intro hmem
      apply hnew
      exact hsub hmem
    refine ⟨Fin.snoc f k, ?_⟩
    have hfamily : (fun i : Fin (r + 1) =>
        lagVector S ((Fin.snoc f k : Fin (r + 1) → ℕ) i)) =
        Fin.snoc (fun i : Fin r => lagVector S (f i)) (lagVector S k) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [hfamily]
    exact hf.finSnoc hnot

/-- Additivity of a rational prime valuation over a finite product of nonzero terms. -/
theorem padicValRat_finset_prod {ι : Type*} (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
      intro j _
      exact hf j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (hf i) hs, ih]

/-- Independent valuation vectors rule out every nontrivial rational cubic
relation, including relations with negative integer exponents. -/
theorem cube_relation_coefficients_divisible {S : Finset ℕ} {r : ℕ} (f : Fin r → ℕ)
    (hf : LinearIndependent (ZMod 3) (fun i => lagVector S (f i)))
    (e : Fin r → ℤ) (y : ℚ)
    (h : (∏ i, virtualLag (f i) ^ e i) = y ^ 3) : ∀ i, (3 : ℤ) ∣ e i := by
  classical
  have hsum : (∑ i, (e i : ZMod 3) • lagVector S (f i)) = 0 := by
    funext p
    let : Fact p.1.Prime := ⟨p.2.1⟩
    have hv := congrArg (padicValRat p.1) h
    rw [padicValRat_finset_prod p.1 Finset.univ
      (fun i => virtualLag (f i) ^ e i)
      (fun i => zpow_ne_zero (e i) (virtualLag_pos (f i)).ne'), padicValRat.pow] at hv
    simp only [padicValRat.zpow] at hv
    have hc := congrArg (fun z : ℤ => (z : ZMod 3)) hv
    push_cast at hc
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at hc
    simpa [Finset.sum_apply, Pi.smul_apply, lagVector, smul_eq_mul] using hc
  intro i
  have hz := (Fintype.linearIndependent_iff.mp hf) (fun i => (e i : ZMod 3)) hsum i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (e i) 3).mp hz

/-- There are arbitrarily many independent actual rational virtual-lag
cubeclasses.  The construction may avoid any fixed finite prime panel. -/
theorem arbitrarily_many_independent_virtual_lag_cubeclasses (S : Finset ℕ) (r : ℕ) :
    ∃ f : Fin r → ℕ, ∀ (e : Fin r → ℤ) (y : ℚ),
      (∏ i, virtualLag (f i) ^ e i) = y ^ 3 → ∀ i, (3 : ℤ) ∣ e i := by
  obtain ⟨f, hf⟩ := arbitrarily_many_independent_lag_vectors S r
  exact ⟨f, cube_relation_coefficients_divisible f hf⟩

/-- Any cubic-class space admitting the displayed prime tests inherits the
independent family.  Constructing those tests for a number field, including
the unramified-place comparison, is a separate input. -/
theorem independent_lifts_of_prime_tests {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] (S : Finset ℕ) (classes : ℕ → V)
    (tests : V →ₗ[ZMod 3] (PrimeCoordinate S → ZMod 3))
    (h : ∀ k, tests (classes k) = lagVector S k) (r : ℕ) :
    ∃ f : Fin r → ℕ, LinearIndependent (ZMod 3) (fun i => classes (f i)) := by
  obtain ⟨f, hf⟩ := arbitrarily_many_independent_lag_vectors S r
  refine ⟨f, LinearIndependent.of_comp tests ?_⟩
  have heq : tests ∘ (fun i => classes (f i)) = (fun i => lagVector S (f i)) := by
    funext i
    exact h _
  rw [heq]
  exact hf

end

end Langlands.BrauerLagSupply
