import DleenCollatz.TerminalResidueCantor.Gaps

/-!
# Unique finite endpoint codes

The two prime valuations of `3^j u / 2^A` recover `A` and `j` for
odd units `u`, and then recover `u`. Consequently the product identity
gives unique finite-node coding. This does not assert infinite-word
admissibility or the arithmetic construction of the compactification.
-/

noncomputable section

namespace Collatz.TerminalResidueCantor

/-- The exact arithmetic behind the endpoint's unique node. -/
theorem two_three_code_injective {A B j k u v : ℕ}
    (hu : Odd u) (hv : Odd v) (hu3 : ¬3 ∣ u) (hv3 : ¬3 ∣ v)
    (heq : 2 ^ A * (3 ^ j * u) = 2 ^ B * (3 ^ k * v)) :
    A = B ∧ j = k ∧ u = v := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hf2 := congrArg (fun n : ℕ => n.factorization 2) heq
  have hf3 := congrArg (fun n : ℕ => n.factorization 3) heq
  have hu2 := Nat.factorization_eq_zero_of_not_dvd hu.not_two_dvd_nat
  have hv2 := Nat.factorization_eq_zero_of_not_dvd hv.not_two_dvd_nat
  have hu3' := Nat.factorization_eq_zero_of_not_dvd hu3
  have hv3' := Nat.factorization_eq_zero_of_not_dvd hv3
  simp [Nat.factorization_mul, hu0, hv0, Nat.factorization_pow, hu2, hv2] at hf2
  simp [Nat.factorization_mul, hu0, hv0, Nat.factorization_pow, hu3', hv3'] at hf3
  norm_num [Nat.prime_two.factorization, Nat.prime_three.factorization] at hf2 hf3
  refine ⟨hf2, hf3, ?_⟩
  rw [hf2, hf3] at heq
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k)
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ B) heq)

def finiteResidueCode (A j u : ℕ) : ℝ :=
  Real.log ((2 : ℝ) ^ A / ((3 : ℝ) ^ j * u)) / Real.log 2

/-- Equality of finite residues recovers the complete integer code. -/
theorem finiteResidueCode_injective {A B j k u v : ℕ}
    (hu : Odd u) (hv : Odd v) (hu3 : ¬3 ∣ u) (hv3 : ¬3 ∣ v)
    (heq : finiteResidueCode A j u = finiteResidueCode B k v) :
    A = B ∧ j = k ∧ u = v := by
  have huR : (0 : ℝ) < u := by
    exact_mod_cast (show 0 < u from Nat.pos_of_ne_zero (by intro h; simp [h] at hu))
  have hvR : (0 : ℝ) < v := by
    exact_mod_cast (show 0 < v from Nat.pos_of_ne_zero (by intro h; simp [h] at hv))
  have hlog : Real.log ((2 : ℝ) ^ A / ((3 : ℝ) ^ j * u)) =
      Real.log ((2 : ℝ) ^ B / ((3 : ℝ) ^ k * v)) :=
    (div_left_inj₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp heq
  have hreal := Real.log_injOn_pos (by positivity : (0 : ℝ) < 2 ^ A / (3 ^ j * u))
    (by positivity : (0 : ℝ) < 2 ^ B / (3 ^ k * v)) hlog
  have hcross := (div_eq_div_iff (by positivity : (3 : ℝ) ^ j * u ≠ 0)
    (by positivity : (3 : ℝ) ^ k * v ≠ 0)).mp hreal
  have hpow (n : ℕ) : npowRec n (2 : ℝ) = (2 : ℝ) ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [npowRec, pow_succ, ih]
  simp only [hpow] at hcross
  have hnat : 2 ^ A * (3 ^ k * v) = 2 ^ B * (3 ^ j * u) := by
    apply Nat.cast_injective (R := ℝ)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcross
  obtain ⟨hAB, hkj, hvu⟩ := two_three_code_injective hv hu hv3 hu3 hnat
  exact ⟨hAB, hkj.symm, hvu.symm⟩

/-- Once the orbit product identity is supplied, its residue map is
injective on odd units. No separate node-decoder assumption is needed. -/
theorem node_residue_injective {Node : Type*} (value exponent depth : Node → ℕ)
    (residue : Node → ℝ) (hvalue : Function.Injective value)
    (hodd : ∀ v, Odd (value v)) (hunit : ∀ v, ¬3 ∣ value v)
    (hproduct : ∀ v, residue v = finiteResidueCode (exponent v) (depth v) (value v)) :
    Function.Injective residue := by
  intro u v huv
  apply hvalue
  rw [hproduct u, hproduct v] at huv
  exact (finiteResidueCode_injective (hodd u) (hodd v) (hunit u) (hunit v) huv).2.2

end Collatz.TerminalResidueCantor
