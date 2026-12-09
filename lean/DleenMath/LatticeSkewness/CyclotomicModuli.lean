import DleenMath.LatticeSkewness.Arithmetic

/-!
# The two coprime cyclotomic moduli

The arithmetic modulus assertions in Section 4 do not require squarefreeness.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def cyclotomicFactor (m : ℕ) (r : ℤ) : ℕ :=
  ((Polynomial.cyclotomic m ℤ).eval r).natAbs

def cyclotomicModulus (m : ℕ) : ℕ := cyclotomicFactor m m * cyclotomicFactor m (-m)

theorem cyclotomic_eval_dvd_geometricSum {m : ℕ} (hm : 1 < m) (r : ℤ) :
    (Polynomial.cyclotomic m ℤ).eval r ∣ geometricSum m r := by
  have h := Polynomial.eval_dvd (x := r) (Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl m) hm.ne')
  simpa [geometricSum] using h

private theorem odd_geometricSum {m : ℕ} (hm : Odd m) {r : ℤ} (hr : Odd r) :
    Odd (geometricSum m r) := by
  have hr₂ : (r : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hr
    rw [hk]
    rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide,
      zero_mul, Int.cast_one, zero_add]
  have hm₂ : (m : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk]
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      zero_mul, Nat.cast_one, zero_add]
  have hsum : ((geometricSum m r : ℤ) : ZMod 2) = 1 := by
    simp [geometricSum, hr₂, hm₂]
  apply Int.not_even_iff_odd.mp
  intro heven
  have hz := heven.intCast_zmod_two
  rw [hsum] at hz
  exact one_ne_zero hz

/-- Each of the cyclotomic factors used for CRT is odd. -/
theorem cyclotomicFactor_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    {r : ℤ} (hr : Odd r) : Odd (cyclotomicFactor m r) := by
  obtain ⟨q, hq⟩ := cyclotomic_eval_dvd_geometricSum hm r
  have h := odd_geometricSum hodd hr
  rw [hq, Int.odd_mul] at h
  exact h.1.natAbs

/-- Evaluation at a multiple of `m` is coprime to `m`, since the constant
coefficient of `Φ_m` is one. -/
theorem cyclotomicFactor_coprime {m : ℕ} (hm : 1 < m) (r : ℤ) (hr : (m : ℤ) ∣ r) :
    Nat.Coprime (cyclotomicFactor m r) m := by
  apply Nat.coprime_of_dvd
  intro p hp hpf hpm
  have hpe : (p : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval r := by
    exact Int.natCast_dvd.mpr hpf
  have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  have hpr : (p : ℤ) ∣ r := hpm'.trans hr
  have hdiff : (p : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval r - 1 := by
    have h := (show (p : ℤ) ∣ r - 0 by simpa using hpr).trans
      (Polynomial.sub_dvd_eval_sub r 0 (Polynomial.cyclotomic m ℤ))
    simpa only [← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.cyclotomic_coeff_zero ℤ hm] using h
  have hone : (p : ℤ) ∣ 1 := by
    convert dvd_sub hpe hdiff using 1
    ring
  have hpone : p ∣ 1 := by exact_mod_cast hone
  exact hp.not_dvd_one hpone

/-- The two cyclotomic factors are coprime: their common primes divide two,
and oddness excludes that prime. -/
theorem cyclotomicFactors_coprime {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    Nat.Coprime (cyclotomicFactor m m) (cyclotomicFactor m (-m)) := by
  have hmInt : Odd (m : ℤ) := by exact_mod_cast hodd
  have hfactor := cyclotomicFactor_odd hm hodd hmInt
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have ha : (p : ℤ) ∣ (m : ℤ) ^ m - 1 := by
    have he : (p : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval m := Int.natCast_dvd.mpr hpa
    have hd := Polynomial.eval_dvd (x := (m : ℤ)) (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ)
    exact he.trans (by simpa using hd)
  have hb : (p : ℤ) ∣ (m : ℤ) ^ m + 1 := by
    have he : (p : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval (-m) := Int.natCast_dvd.mpr hpb
    have hd := Polynomial.eval_dvd (x := -(m : ℤ)) (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ)
    have h := he.trans (by simpa using hd)
    rw [hodd.neg_pow] at h
    have heq : -(m : ℤ) ^ m - 1 = -((m : ℤ) ^ m + 1) := by ring
    rw [heq] at h
    exact dvd_neg.mp h
  have htwo : (p : ℤ) ∣ 2 := by
    convert dvd_sub hb ha using 1
    ring
  have htwoNat : p ∣ 2 := by exact_mod_cast htwo
  have hp₂ : p = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) htwoNat; have := hp.two_le; omega
  exact (hfactor.ne_two_of_dvd_nat hpa) hp₂

theorem cyclotomicModulus_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    Odd (cyclotomicModulus m) := by
  have hi : Odd (m : ℤ) := by exact_mod_cast hodd
  exact (cyclotomicFactor_odd hm hodd hi).mul (cyclotomicFactor_odd hm hodd hi.neg)

theorem cyclotomicModulus_pos {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    0 < cyclotomicModulus m := (cyclotomicModulus_odd hm hodd).pos

/-- The modulus size bound, for the actual integer modulus used in the paper. -/
theorem cyclotomicModulus_lower {m : ℕ} (hm : 1 < m) :
    ((m : ℝ) - 1) ^ (2 * m.totient) ≤ (cyclotomicModulus m : ℝ) := by
  have h := cyclotomic_modulus_lower (Nat.zero_lt_of_lt hm) (r := m) (by simpa using (show (1 : ℝ) < m by exact_mod_cast hm))
  have hcast (r : ℤ) : |(Polynomial.cyclotomic m ℝ).eval (r : ℝ)| =
      (cyclotomicFactor m r : ℝ) := by
    have he : (Polynomial.cyclotomic m ℝ).eval (r : ℝ) =
        (((Polynomial.cyclotomic m ℤ).eval r : ℤ) : ℝ) :=
      Polynomial.cyclotomic.eval_apply r m (Int.castRingHom ℝ)
    rw [he]
    unfold cyclotomicFactor
    have h := congrArg (fun z : ℤ => (z : ℝ))
      (Int.natCast_natAbs ((Polynomial.cyclotomic m ℤ).eval r))
    simpa only [Int.cast_natCast, Int.cast_abs] using h.symm
  have h₀ := hcast (m : ℤ)
  have h₁ := hcast (-(m : ℤ))
  simp only [Int.cast_natCast, Int.cast_neg] at h₀ h₁
  rw [abs_of_nonneg (show (0 : ℝ) ≤ m by positivity), h₀, h₁] at h
  simpa only [cyclotomicModulus, Nat.cast_mul] using h

end

end DleenMath.LatticeSkewness
