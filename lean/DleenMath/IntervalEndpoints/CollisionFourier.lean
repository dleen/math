import DleenMath.IntervalEndpoints.CollisionProbability

/-!
# Sixteenth Fourier moments equal actual eight-versus-eight collisions

The continuous moment on the unit circle is the exact collision probability.
The finite dual-group moment is the congruence collision probability modulo
5^b. Both sample spaces use the genuine sparse-word codes, not matrix values.
-/
namespace DleenMath.IntervalEndpoints.CollisionModel
open scoped BigOperators ComplexConjugate
open MeasureTheory

section Algebra
variable {G : Type*} [AddCommGroup G]

private theorem character_sum (chi : AddChar G ℂ) {ι : Type*} (S : Finset ι) (f : ι → G) :
    chi (∑ i ∈ S, f i) = ∏ i ∈ S, chi (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

def tupleCode (code : List Bool → G) (u : WordTuple) : G := ∑ i, code (u i)

private theorem eighth_expansion (F : Finset (List Bool)) (chi : AddChar G ℂ) (code : List Bool → G) :
    (∑ w ∈ F, chi (code w)) ^ 8 =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin 8 => F), chi (tupleCode code u) := by
  rw [Finset.sum_pow']
  apply Finset.sum_congr rfl
  intro u _
  exact (character_sum chi Finset.univ (fun i => code (u i))).symm

private theorem norm_sixteen (z : ℂ) :
    (‖z‖ : ℂ) ^ 16 = z ^ 8 * (starRingEnd ℂ) (z ^ 8) := by
  calc
    _ = ((‖z‖ : ℂ) ^ 2) ^ 8 := by ring
    _ = (z * (starRingEnd ℂ) z) ^ 8 := by rw [RCLike.mul_conj]; norm_cast
    _ = _ := by rw [map_pow, mul_pow]

/-- Expansion of the sixteenth absolute moment as sixteen independently
chosen words. Unitarity is an explicit property of the supplied character. -/
theorem sixteenth_expansion (F : Finset (List Bool)) (chi : AddChar G ℂ)
    (hneg : ∀ g, chi (-g) = (starRingEnd ℂ) (chi g)) (code : List Bool → G) :
    (‖∑ w ∈ F, chi (code w)‖ : ℂ) ^ 16 =
      ∑ p ∈ sampleSpace F, chi (tupleCode code p.1 - tupleCode code p.2) := by
  classical
  rw [norm_sixteen, eighth_expansion F chi code, map_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [sampleSpace, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [← hneg, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

end Algebra

/-- Evaluation of integer Fourier characters at a point of the unit circle. -/
noncomputable def circleCharacter (x : AddCircle (1 : ℝ)) : AddChar ℤ ℂ where
  toFun n := fourier n x
  map_zero_eq_one' := fourier_zero
  map_add_eq_mul' _ _ := fourier_add

noncomputable def circleSum (F : Finset (List Bool)) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ w ∈ F, fourier (binaryCode w) x

noncomputable def circlePolynomial (F : Finset (List Bool)) (x : AddCircle (1 : ℝ)) : ℂ :=
  circleSum F x / (F.card : ℂ)

noncomputable def circleMoment (F : Finset (List Bool)) : ℝ :=
  ∫ x : AddCircle (1 : ℝ), ‖circlePolynomial F x‖ ^ 16 ∂AddCircle.haarAddCircle

theorem circle_expansion (F : Finset (List Bool)) (x : AddCircle (1 : ℝ)) :
    (‖circleSum F x‖ : ℂ) ^ 16 =
      ∑ p ∈ sampleSpace F, fourier (groupCode p.1 - groupCode p.2) x := by
  simpa only [circleSum, circleCharacter, tupleCode, groupCode, AddChar.coe_mk] using
    sixteenth_expansion F (circleCharacter x) (fun n => fourier_neg) binaryCode

theorem circle_character_integrable (n : ℤ) :
    Integrable (fun x : AddCircle (1 : ℝ) => fourier n x) AddCircle.haarAddCircle :=
  (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Unit-circle orthogonality in the exact normalization used by the paper. -/
theorem circle_character_integral (n : ℤ) :
    (∫ x : AddCircle (1 : ℝ), fourier n x ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h

theorem circle_moment_unnormalized (F : Finset (List Bool)) :
    (∫ x : AddCircle (1 : ℝ), ‖circleSum F x‖ ^ 16 ∂AddCircle.haarAddCircle) =
      ((exactCollisions F).card : ℝ) := by
  classical
  have h : (∫ x : AddCircle (1 : ℝ), (‖circleSum F x‖ : ℂ) ^ 16 ∂AddCircle.haarAddCircle) =
      ((exactCollisions F).card : ℂ) := by
    simp_rw [circle_expansion]
    rw [integral_finsetSum _ (fun p _ => circle_character_integrable _)]
    simp_rw [circle_character_integral, sub_eq_zero]
    simp [exactCollisions]
  have hint : Integrable (fun x : AddCircle (1 : ℝ) => (‖circleSum F x‖ : ℂ) ^ 16)
      AddCircle.haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold circleSum
    fun_prop
  have hr := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at hr
  simpa only [← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re,
    Complex.natCast_re] using hr

/-- Actual continuous sixteenth Fourier moment equals the actual exact
collision probability of the two independent eight-word samples. -/
theorem circle_moment_eq_exactProbability (F : Finset (List Bool)) : circleMoment F = exactProbability F := by
  have hpoint (x : AddCircle (1 : ℝ)) :
      ‖circlePolynomial F x‖ ^ 16 = ‖circleSum F x‖ ^ 16 / (F.card : ℝ) ^ 16 := by
    simp [circlePolynomial, div_pow]
  unfold circleMoment
  simp_rw [hpoint]
  rw [integral_div, circle_moment_unnormalized, exactProbability, sampleSpace_card, Nat.cast_pow]

/-- The trigonometric polynomial P(y) in the paper's collision argument. -/
noncomputable def phasePolynomial (F : Finset (List Bool)) (y : ℝ) : ℂ :=
  (∑ w ∈ F, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (binaryCode w : ℂ) * (y : ℂ))) /
    (F.card : ℂ)

theorem circlePolynomial_coe (F : Finset (List Bool)) (y : ℝ) :
    circlePolynomial F (y : AddCircle (1 : ℝ)) = phasePolynomial F y := by
  simp [circlePolynomial, circleSum, phasePolynomial]

/-- The normalized Haar moment is exactly the ordinary integral on [0,1]. -/
theorem circleMoment_eq_interval (F : Finset (List Bool)) :
    circleMoment F = ∫ y in (0 : ℝ)..1, ‖phasePolynomial F y‖ ^ 16 := by
  unfold circleMoment
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  symm
  simpa only [zero_add, circlePolynomial_coe] using
    AddCircle.intervalIntegral_preimage (1 : ℝ) 0
      (fun x : AddCircle (1 : ℝ) => ‖circlePolynomial F x‖ ^ 16)

/-- Exact identification of the paper's continuous integral with the genuine
independent eight-versus-eight exact-collision probability. -/
theorem interval_moment_eq_exactProbability (F : Finset (List Bool)) :
    (∫ y in (0 : ℝ)..1, ‖phasePolynomial F y‖ ^ 16) = exactProbability F :=
  (circleMoment_eq_interval F).symm.trans (circle_moment_eq_exactProbability F)

/-- The continuous moment estimate in the collision/sampling step for K=1. -/
theorem circle_moment_bound_one (b : ℕ) (hb : 2 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 1 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 2) ≤ (F.card : ℝ)) :
    circleMoment F ≤ 2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  rw [circle_moment_eq_exactProbability]
  exact exact_probability_bound_one b hb F hF lam hl1 hl2 hN

/-- The continuous moment estimate for K=2. -/
theorem circle_moment_bound_two (b : ℕ) (hb : 4 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 2 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 4) ≤ (F.card : ℝ)) :
    circleMoment F ≤ 2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  rw [circle_moment_eq_exactProbability]
  exact exact_probability_bound_two b hb F hF lam hl1 hl2 hN

/-- Character sum on the finite residue group used at the base-five end. -/
noncomputable def residueSum (F : Finset (List Bool)) (b : ℕ)
    (chi : AddChar (ZMod (5 ^ b)) ℂ) : ℂ :=
  ∑ w ∈ F, chi ((binaryCode w : ℤ) : ZMod (5 ^ b))

noncomputable def residuePolynomial (F : Finset (List Bool)) (b : ℕ)
    (chi : AddChar (ZMod (5 ^ b)) ℂ) : ℂ := residueSum F b chi / (F.card : ℂ)

/-- The mean sixteenth Fourier moment over the full dual residue group. -/
noncomputable def residueMoment (F : Finset (List Bool)) (b : ℕ) : ℝ :=
  (∑ chi : AddChar (ZMod (5 ^ b)) ℂ, ‖residuePolynomial F b chi‖ ^ 16) / (5 : ℝ) ^ b

theorem residue_expansion (F : Finset (List Bool)) (b : ℕ) (chi : AddChar (ZMod (5 ^ b)) ℂ) :
    (‖residueSum F b chi‖ : ℂ) ^ 16 = ∑ p ∈ sampleSpace F,
      chi (((groupCode p.1 - groupCode p.2 : ℤ) : ZMod (5 ^ b))) := by
  simpa only [residueSum, tupleCode, groupCode, Int.cast_sum, Int.cast_sub] using
    sixteenth_expansion F chi (AddChar.map_neg_eq_conj chi)
      (fun w => ((binaryCode w : ℤ) : ZMod (5 ^ b)))

/-- Exact finite orthogonality: the unnormalized moment counts congruence
collisions, with precisely 5^b characters in the orthogonality factor. -/
theorem residue_moment_unnormalized (F : Finset (List Bool)) (b : ℕ) :
    (∑ chi : AddChar (ZMod (5 ^ b)) ℂ, ‖residueSum F b chi‖ ^ 16) =
      (5 : ℝ) ^ b * ((collisions F b).card : ℝ) := by
  classical
  have h : (∑ chi : AddChar (ZMod (5 ^ b)) ℂ, (‖residueSum F b chi‖ : ℂ) ^ 16) =
      (5 : ℂ) ^ b * ((collisions F b).card : ℂ) := by
    simp_rw [residue_expansion]
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite, ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
    simp [collisions, ← Finset.sum_filter, mul_comm]
  exact_mod_cast h

/-- Actual discrete sixteenth Fourier moment equals the actual congruence
collision probability, with every normalization accounted for. -/
theorem residue_moment_eq_probability (F : Finset (List Bool)) (b : ℕ) :
    residueMoment F b = probability F b := by
  have hpoint (chi : AddChar (ZMod (5 ^ b)) ℂ) :
      ‖residuePolynomial F b chi‖ ^ 16 = ‖residueSum F b chi‖ ^ 16 / (F.card : ℝ) ^ 16 := by
    simp [residuePolynomial, div_pow]
  unfold residueMoment
  simp_rw [hpoint]
  rw [← Finset.sum_div, residue_moment_unnormalized, probability_eq]
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity : (5 : ℝ) ^ b ≠ 0)]

/-- The base-five discrete moment bound for K=1 boundary families. -/
theorem residue_moment_bound_one (b : ℕ) (hb : 2 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 1 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 2) ≤ (F.card : ℝ)) :
    residueMoment F b ≤ 2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  rw [residue_moment_eq_probability]
  exact probability_bound_one b hb F hF lam hl1 hl2 hN

/-- The base-five discrete moment bound for K=2 boundary families. -/
theorem residue_moment_bound_two (b : ℕ) (hb : 4 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 2 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 4) ≤ (F.card : ℝ)) :
    residueMoment F b ≤ 2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  rw [residue_moment_eq_probability]
  exact probability_bound_two b hb F hF lam hl1 hl2 hN

/-- The standard characters parametrized by the residue frequencies enumerate
the entire dual group exactly once. -/
noncomputable def residueCharacterEquiv (b : ℕ) : ZMod (5 ^ b) ≃ AddChar (ZMod (5 ^ b)) ℂ := by
  classical
  let f : ZMod (5 ^ b) → AddChar (ZMod (5 ^ b)) ℂ := fun k => ZMod.stdAddChar.mulShift k
  have hinj : Function.Injective f := by
    intro k l h
    apply ZMod.injective_stdAddChar
    have hh := congrArg (fun chi : AddChar (ZMod (5 ^ b)) ℂ => chi 1) h
    simpa only [f, AddChar.mulShift_apply, mul_one] using hh
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, AddChar.card_eq.symm⟩)

theorem residuePolynomial_eq_phase (F : Finset (List Bool)) (b : ℕ) (k : ZMod (5 ^ b)) :
    residuePolynomial F b (ZMod.stdAddChar.mulShift k) =
      phasePolynomial F ((k.val : ℝ) / (5 : ℝ) ^ b) := by
  unfold residuePolynomial residueSum phasePolynomial
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [AddChar.mulShift_apply]
  have he : k * ((binaryCode w : ℤ) : ZMod (5 ^ b)) =
      (((k.val : ℤ) * binaryCode w : ℤ) : ZMod (5 ^ b)) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The paper's full base-five grid, expressed directly as phase samples. -/
noncomputable def gridMoment (F : Finset (List Bool)) (b : ℕ) : ℝ :=
  (∑ k : ZMod (5 ^ b), ‖phasePolynomial F ((k.val : ℝ) / (5 : ℝ) ^ b)‖ ^ 16) / (5 : ℝ) ^ b

theorem gridMoment_eq_residueMoment (F : Finset (List Bool)) (b : ℕ) : gridMoment F b = residueMoment F b := by
  unfold gridMoment residueMoment
  congr 1
  simp_rw [← residuePolynomial_eq_phase]
  exact (residueCharacterEquiv b).sum_comp (fun chi => ‖residuePolynomial F b chi‖ ^ 16)

/-- The literal base-five grid average equals the genuine congruence collision
probability, not merely an abstract dual-group moment. -/
theorem gridMoment_eq_probability (F : Finset (List Bool)) (b : ℕ) : gridMoment F b = probability F b :=
  (gridMoment_eq_residueMoment F b).trans (residue_moment_eq_probability F b)

end DleenMath.IntervalEndpoints.CollisionModel
