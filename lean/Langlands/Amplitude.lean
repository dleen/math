import Langlands.PrimeProfile
import Langlands.History
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Cubic amplitudes and their finite support

The source is the reviewed addition to `results/prime-inertia.md`, especially
its cyclic coefficient, weighted recombination, and prefix-field discussion.
The coefficients below are Fourier coefficients of finite functions on a
finite group, not modular-form coefficients.  Identifying those functions
with the original Kummer product, proving stabilization, and supplying
distinct ramified primes are separate arithmetic obligations.
-/

open scoped BigOperators Matrix ComplexConjugate LaurentSeries RatFunc

namespace Langlands.Amplitude

noncomputable section

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Probability-normalized Fourier coefficient, with the actual character
projector rather than an abstract degree label. -/
def fourierCoeff (χ : AddChar G ℂ) (f : G → ℂ) : ℂ :=
  ((Fintype.card G : ℂ)⁻¹) * ∑ g, f g / χ g

/-- A translation of the profile multiplies its coefficient by the character. -/
theorem fourierCoeff_translate (χ : AddChar G ℂ) (f : G → ℂ) (h : G) :
    fourierCoeff χ (fun g => f (g + h)) = χ h * fourierCoeff χ f := by
  have hn (g : G) : χ g ≠ 0 := (χ.val_isUnit g).ne_zero
  have hsum : (∑ g, f (g + h) / χ g) = χ h * ∑ g, f g / χ g := by
    calc
      _ = ∑ g, f g / χ (g - h) := by
        apply Fintype.sum_equiv (Equiv.addRight h)
        intro g
        simp
      _ = ∑ g, (f g / χ g) * χ h := by
        apply Finset.sum_congr rfl
        intro g _
        rw [χ.map_sub_eq_div]
        field_simp [hn g, hn h]
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _; ring
  unfold fourierCoeff
  rw [hsum]
  ring

/-- The coefficient of one character at another is the Kronecker delta. -/
theorem fourierCoeff_character (χ ψ : AddChar G ℂ) :
    fourierCoeff χ ψ = if ψ = χ then 1 else 0 := by
  classical
  by_cases h : ψ = χ
  · subst ψ
    have hn (g : G) : χ g ≠ 0 := (χ.val_isUnit g).ne_zero
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [fourierCoeff, hn, hcard]
  · have hsub : ψ - χ ≠ 0 := sub_ne_zero.mpr h
    have hs : (∑ g, ψ g / χ g) = 0 := by
      simpa only [AddChar.sub_apply'] using
        (AddChar.sum_eq_zero_iff_ne_zero (ψ := ψ - χ)).mpr hsub
    simp [fourierCoeff, h, hs]

/-- The finite coefficient is linear in the complete profile. -/
def fourierCoeffLinear (χ : AddChar G ℂ) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun := fourierCoeff χ
  map_add' := by
    intro f g
    simp [fourierCoeff, add_div, Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro a f
    simp [fourierCoeff, Finset.mul_sum, smul_eq_mul, mul_div_assoc, mul_left_comm]

@[simp] theorem fourierCoeffLinear_apply (χ : AddChar G ℂ) (f : G → ℂ) :
    fourierCoeffLinear χ f = fourierCoeff χ f := rfl

/-- The explicit character projector is the coordinate in Mathlib's finite
Pontryagin-duality basis. -/
theorem fourierCoeffLinear_eq_coord (χ : AddChar G ℂ) :
    fourierCoeffLinear χ = (AddChar.complexBasis G).coord χ := by
  classical
  apply (AddChar.complexBasis G).ext
  intro ψ
  have hr : (AddChar.complexBasis G).repr (ψ : G → ℂ) = Finsupp.single ψ 1 := by
    simpa only [AddChar.complexBasis_apply] using (AddChar.complexBasis G).repr_self ψ
  simp only [fourierCoeffLinear_apply, Module.Basis.coord_apply, AddChar.complexBasis_apply]
  rw [fourierCoeff_character, hr]
  simp [Finsupp.single_apply, eq_comm]

/-- Fourier coefficients determine the complete finite profile. -/
theorem eq_of_fourierCoeff_eq (f g : G → ℂ)
    (h : ∀ χ, fourierCoeff χ f = fourierCoeff χ g) : f = g := by
  classical
  apply (AddChar.complexBasis G).repr.injective
  ext χ
  have hf : fourierCoeff χ f = (AddChar.complexBasis G).repr f χ := by
    change (fourierCoeffLinear χ) f = _
    rw [fourierCoeffLinear_eq_coord]
    rfl
  have hg : fourierCoeff χ g = (AddChar.complexBasis G).repr g χ := by
    change (fourierCoeffLinear χ) g = _
    rw [fourierCoeffLinear_eq_coord]
    rfl
  rw [← hf, ← hg]
  exact h χ

/-- Finite Fourier inversion, using the same normalized coefficients. -/
theorem fourier_inversion (f : G → ℂ) (g : G) :
    f g = ∑ χ : AddChar G ℂ, fourierCoeff χ f * χ g := by
  classical
  have hcoord (χ : AddChar G ℂ) :
      (AddChar.complexBasis G).repr f χ = fourierCoeff χ f := by
    have h := congrArg (fun L : (G → ℂ) →ₗ[ℂ] ℂ => L f) (fourierCoeffLinear_eq_coord χ)
    simpa only [fourierCoeffLinear_apply, Module.Basis.coord_apply] using h.symm
  have h := congrFun ((AddChar.complexBasis G).sum_repr f) g
  simpa only [Finsupp.sum_fintype, AddChar.complexBasis_apply, Fintype.sum_apply,
    Pi.smul_apply, smul_eq_mul, hcoord] using h.symm

/-- Restriction of a character to a subgroup. -/
def restrictCharacter (H : AddSubgroup G) (χ : AddChar G ℂ) : AddChar H ℂ :=
  χ.compAddMonoidHom H.subtype

/-- Exact finite coset recombination: a restricted Fourier coefficient is
the sum of all full coefficients with the given restricted character,
weighted by their character value at the coset representative. -/
theorem fourierCoeff_restrict_coset (H : AddSubgroup G) [Fintype H]
    (ψ : AddChar H ℂ) (f : G → ℂ) (g : G) :
    fourierCoeff ψ (fun h : H => f (g + h)) =
      ∑ χ : AddChar G ℂ,
        if restrictCharacter H χ = ψ then χ g * fourierCoeff χ f else 0 := by
  classical
  have hprofile : (fun h : H => f (g + h)) =
      ∑ χ : AddChar G ℂ, (χ g * fourierCoeff χ f) • (restrictCharacter H χ : H → ℂ) := by
    funext h
    rw [fourier_inversion f (g + h)]
    simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul, restrictCharacter,
      AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, AddChar.map_add_eq_mul]
    apply Finset.sum_congr rfl
    intro χ _
    ring
  rw [hprofile]
  change (fourierCoeffLinear ψ) (∑ χ : AddChar G ℂ,
      (χ g * fourierCoeff χ f) • (restrictCharacter H χ : H → ℂ)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, fourierCoeffLinear_apply, fourierCoeff_character]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs <;> simp

/-- A translation fixes the entire profile exactly when every nonzero
Fourier mode is trivial on that translation. -/
theorem translation_fixes_iff_support_annihilates (f : G → ℂ) (h : G) :
    (∀ g, f (g + h) = f g) ↔
      ∀ χ, fourierCoeff χ f ≠ 0 → χ h = 1 := by
  constructor
  · intro hfix χ hn
    have he : fourierCoeff χ (fun g => f (g + h)) = fourierCoeff χ f := by
      congr 1
      funext g
      exact hfix g
    rw [fourierCoeff_translate] at he
    exact (mul_right_cancel₀ hn (by simpa using he))
  · intro hs
    have he : (fun g => f (g + h)) = f := by
      apply eq_of_fourierCoeff_eq
      intro χ
      rw [fourierCoeff_translate]
      by_cases hχ : fourierCoeff χ f = 0
      · simp [hχ]
      · rw [hs χ hχ, one_mul]
    exact fun g => congrFun he g

/-- An indicator-type three-coset profile has the exact nontrivial cubic
coefficient `(a-b)/3`.  The same two value `b` occurs on both nonidentity
cosets, as it does after complex conjugation pairs them. -/
theorem cubic_two_value_coefficient (χ : AddChar (ZMod 3) ℂ) (hχ : χ ≠ 0)
    (a b : ℂ) :
    fourierCoeff χ (fun g => if g = 0 then a else b) = (a - b) / 3 := by
  classical
  have hneg : -χ ≠ 0 := neg_ne_zero.mpr hχ
  have hs : (∑ g : ZMod 3, (χ g)⁻¹) = 0 := by
    simpa only [AddChar.neg_apply'] using
      (AddChar.sum_eq_zero_iff_ne_zero (ψ := -χ)).mpr hneg
  have hsum : (∑ g : ZMod 3, (if g = 0 then a else b) / χ g) = a - b := by
    calc
      _ = ∑ g : ZMod 3, (b / χ g + if g = 0 then a - b else 0) := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hg : g = 0
        · subst g
          simp
        · simp [hg]
      _ = b * (∑ g : ZMod 3, (χ g)⁻¹) + (a - b) := by
        simp [Finset.sum_add_distrib, div_eq_mul_inv, Finset.mul_sum]
      _ = _ := by rw [hs]; ring
  unfold fourierCoeff
  rw [hsum]
  simp [ZMod.card]
  ring

/-- Every value of a character of the cyclic group of order three is a
cube root of unity. -/
theorem cyclic_character_cube (χ : AddChar (ZMod 3) ℂ) (g : ZMod 3) :
    (χ g) ^ 3 = 1 := by
  rw [← χ.map_nsmul_eq_pow]
  have hg : (3 : ℕ) • g = 0 := by
    exact ZModModule.char_nsmul_eq_zero 3 g
  rw [hg, χ.map_zero_eq_one]

end Fourier

section Recombination

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Rationally independent real amplitudes cannot cancel after multiplication
by cube roots of unity.  The independence is an explicit premise; identifying
actual distinct cubic fields and applying the logarithm theorem is external. -/
theorem cubic_weighted_sum_ne_zero (c : J → ℝ) (phase : J → ℂ)
    (hindep : LinearIndependent ℚ c) (hphase : ∀ j, phase j ^ 3 = 1) :
    (∑ j, (c j : ℂ) * phase j) ≠ 0 := by
  classical
  let r : J → ℚ := fun j => if (phase j).re = 1 then 1 else -(1 / 2)
  have hr (j : J) : (r j : ℝ) = (phase j).re := by
    by_cases hj : (phase j).re = 1
    · simp [r, hj]
    · have hne : phase j ≠ 1 := by
        intro h
        apply hj
        simp [h]
      have hcoord := (PrimeProfile.primitive_cubic_phase_coordinates
        (phase j) (hphase j) hne).1
      dsimp [r]
      rw [if_neg hj, hcoord]
      norm_num
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  have hlin : (∑ j, r j • c j) = 0 := by
    simpa [Rat.smul_def, hr, mul_comm] using hre
  have hz := (Fintype.linearIndependent_iff.mp hindep) r hlin
  obtain ⟨j⟩ := ‹Nonempty J›
  have hj := hz j
  dsimp [r] at hj
  split_ifs at hj <;> norm_num at hj

end Recombination

section CyclicLog

/-- The real cubic coefficient from the three coset-average log values. -/
def cubicLogAmplitude (m b d : ℝ) : ℝ := (Real.log b - Real.log d) / (3 * m)

theorem cubic_log_coefficient (χ : AddChar (ZMod 3) ℂ) (hχ : χ ≠ 0)
    {m b d : ℝ} (hm : 0 < m) :
    fourierCoeff χ (fun g => if g = 0 then ((Real.log b / m : ℝ) : ℂ)
      else ((Real.log d / m : ℝ) : ℂ)) = (cubicLogAmplitude m b d : ℂ) := by
  rw [cubic_two_value_coefficient χ hχ]
  simp only [cubicLogAmplitude, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  field_simp [hmC]

/-- Exponentiating the normalized cubic coefficient yields the algebraic
norm-one ratio once `b,d` are identified with the two absolute embeddings. -/
theorem exp_six_m_cubicLogAmplitude {m b d : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hd : 0 < d) :
    Real.exp (6 * m * cubicLogAmplitude m b d) = b ^ 3 / (b * d ^ 2) := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have harg : 6 * m * cubicLogAmplitude m b d =
      (Real.log b + Real.log b) - (Real.log d + Real.log d) := by
    unfold cubicLogAmplitude
    field_simp [hm0]
    ring
  rw [harg, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hb, Real.exp_log hd]
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp [hb0, hd0]

/-- A common factor 54 clears every site with `m ∣ 9`.  No minimality of
the clearing factor is asserted. -/
theorem exp_fifty_four_sum_cubicLogAmplitude {J : Type*} (s : Finset J)
    (m : J → ℕ) (b d : J → ℝ)
    (hm : ∀ j ∈ s, 0 < m j) (hdiv : ∀ j ∈ s, m j ∣ 9)
    (hb : ∀ j ∈ s, 0 < b j) (hd : ∀ j ∈ s, 0 < d j) :
    Real.exp (54 * ∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) =
      ∏ j ∈ s, (b j ^ 3 / (b j * d j ^ 2)) ^ (9 / m j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have hmR : (0 : ℝ) < m j := by exact_mod_cast hm j hj
  have hfactor : ((9 / m j : ℕ) : ℝ) * (m j : ℝ) = 9 := by
    exact_mod_cast Nat.div_mul_cancel (hdiv j hj)
  rw [← exp_six_m_cubicLogAmplitude hmR (hb j hj) (hd j hj), ← Real.exp_nat_mul]
  congr 1
  calc
    _ = (6 * 9) * cubicLogAmplitude (m j) (b j) (d j) := by ring
    _ = (6 * (((9 / m j : ℕ) : ℝ) * (m j : ℝ))) *
        cubicLogAmplitude (m j) (b j) (d j) := by rw [hfactor]
    _ = _ := by ring

end CyclicLog

section CyclicNorm

variable {F : Type*} [Field F]

/-- The norm over an order-three automorphism, as an element of the ambient
field. -/
def cubicNorm (σ : F ≃+* F) (x : F) : F := x * σ x * σ (σ x)

/-- The algebraic ratio appearing after exponentiating a site amplitude. -/
def cubicRatio (σ : F ≃+* F) (x : F) : F := x ^ 3 / cubicNorm σ x

theorem cubicNorm_mul (σ : F ≃+* F) (x y : F) :
    cubicNorm σ (x * y) = cubicNorm σ x * cubicNorm σ y := by
  simp only [cubicNorm, map_mul]
  ring

theorem cubicNorm_div (σ : F ≃+* F) (x y : F) :
    cubicNorm σ (x / y) = cubicNorm σ x / cubicNorm σ y := by
  simp only [cubicNorm, map_div₀, div_mul_div_comm]

theorem cubicNorm_pow (σ : F ≃+* F) (x : F) (n : ℕ) :
    cubicNorm σ (x ^ n) = (cubicNorm σ x) ^ n := by
  simp only [cubicNorm, map_pow, mul_pow]

theorem cubicNorm_fixed (σ : F ≃+* F)
    (hσ : ∀ x, σ (σ (σ x)) = x) (x : F) : σ (cubicNorm σ x) = cubicNorm σ x := by
  simp only [cubicNorm, map_mul, hσ]
  ring

/-- The actual cubic ratio has norm one; no cubic fields are assumed to be
linearly disjoint. -/
theorem cubicNorm_ratio_one (σ : F ≃+* F) (hσ : ∀ x, σ (σ (σ x)) = x)
    (x : F) (hx : x ≠ 0) : cubicNorm σ (cubicRatio σ x) = 1 := by
  have hx1 : σ x ≠ 0 := by
    intro h
    apply hx
    apply σ.injective
    simpa using h
  have hx2 : σ (σ x) ≠ 0 := by
    intro h
    apply hx1
    apply σ.injective
    simpa using h
  have hN : cubicNorm σ x ≠ 0 := mul_ne_zero (mul_ne_zero hx hx1) hx2
  have hfixed : σ (cubicNorm σ x) = cubicNorm σ x := cubicNorm_fixed σ hσ x
  have hNnorm : cubicNorm σ (cubicNorm σ x) = (cubicNorm σ x) ^ 3 := by
    change cubicNorm σ x * σ (cubicNorm σ x) * σ (σ (cubicNorm σ x)) = _
    simp only [hfixed]
    ring
  rw [cubicRatio, cubicNorm_div, cubicNorm_pow, hNnorm]
  exact div_self (pow_ne_zero _ hN)

/-- Finite products of integer powers of the actual ratios still have norm
one. -/
theorem cubicNorm_product_ratios {J : Type*} (s : Finset J) (σ : F ≃+* F)
    (hσ : ∀ x, σ (σ (σ x)) = x) (x : J → F) (n : J → ℕ)
    (hx : ∀ j ∈ s, x j ≠ 0) :
    cubicNorm σ (∏ j ∈ s, cubicRatio σ (x j) ^ n j) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cubicNorm]
  | @insert j s hj ih =>
    have hxj : x j ≠ 0 := hx j (Finset.mem_insert_self j s)
    have hxs : ∀ k ∈ s, x k ≠ 0 := fun k hk => hx k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hj, cubicNorm_mul, cubicNorm_pow,
      cubicNorm_ratio_one σ hσ (x j) hxj, one_pow, ih hxs, one_mul]

/-- The norm-one field element has the displayed real value when the two
nontrivial embeddings are complex conjugates and the marked embedding is real. -/
theorem cubicRatio_embedding (σ : F ≃+* F) (ι : F →+* ℂ) (x : F) (b d : ℝ)
    (hreal : ι x = (b : ℂ))
    (hconj : conj (ι (σ x)) = ι (σ (σ x))) (hnorm : ‖ι (σ x)‖ = d) :
    ι (cubicRatio σ x) = ((b ^ 3 / (b * d ^ 2) : ℝ) : ℂ) := by
  have hN : ι (cubicNorm σ x) = ((b * d ^ 2 : ℝ) : ℂ) := by
    simp only [cubicNorm, map_mul, ← hconj, hreal,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rw [mul_assoc, Complex.mul_conj', hnorm]
  simp only [cubicRatio, map_div₀, map_pow, hreal, hN, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- The site coefficient exponentiates to the embedded actual norm-one
field element, subject only to the stated embedding identities. -/
theorem cubicLogAmplitude_field_element (σ : F ≃+* F)
    (hσ : ∀ y, σ (σ (σ y)) = y) (ι : F →+* ℂ) (x : F) (hx : x ≠ 0)
    {m b d : ℝ} (hm : 0 < m) (hb : 0 < b) (hd : 0 < d)
    (hreal : ι x = (b : ℂ))
    (hconj : conj (ι (σ x)) = ι (σ (σ x))) (hnorm : ‖ι (σ x)‖ = d) :
    ((Real.exp (6 * m * cubicLogAmplitude m b d) : ℝ) : ℂ) = ι (cubicRatio σ x) ∧
      cubicNorm σ (cubicRatio σ x) = 1 := by
  constructor
  · rw [exp_six_m_cubicLogAmplitude hm hb hd, cubicRatio_embedding σ ι x b d hreal hconj hnorm]
  · exact cubicNorm_ratio_one σ hσ x hx

/-- For finitely many contributing sites the product of the actual cubic
field elements has norm one and embeds as `exp(54 * total amplitude)`. -/
theorem cubicLogAmplitude_finite_field_product {J : Type*} (s : Finset J)
    (σ : F ≃+* F) (hσ : ∀ y, σ (σ (σ y)) = y) (ι : F →+* ℂ)
    (x : J → F) (m : J → ℕ) (b d : J → ℝ)
    (hx : ∀ j ∈ s, x j ≠ 0) (hm : ∀ j ∈ s, 0 < m j)
    (hdiv : ∀ j ∈ s, m j ∣ 9) (hb : ∀ j ∈ s, 0 < b j)
    (hd : ∀ j ∈ s, 0 < d j)
    (hreal : ∀ j ∈ s, ι (x j) = (b j : ℂ))
    (hconj : ∀ j ∈ s, conj (ι (σ (x j))) = ι (σ (σ (x j))))
    (hnorm : ∀ j ∈ s, ‖ι (σ (x j))‖ = d j) :
    let U := ∏ j ∈ s, cubicRatio σ (x j) ^ (9 / m j)
    ((Real.exp (54 * ∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) : ℝ) : ℂ) = ι U ∧
      cubicNorm σ U = 1 := by
  dsimp only
  constructor
  · rw [exp_fifty_four_sum_cubicLogAmplitude s m b d hm hdiv hb hd]
    simp only [map_prod, map_pow, Complex.ofReal_prod, Complex.ofReal_pow]
    apply Finset.prod_congr rfl
    intro j hj
    rw [cubicRatio_embedding σ ι (x j) (b j) (d j)
      (hreal j hj) (hconj j hj) (hnorm j hj)]
  · exact cubicNorm_product_ratios s σ hσ x (fun j => 9 / m j) hx

/-- The finite-site exponential is represented by a nonzero, norm-one field
element that is positive in the specified real embedding. -/
theorem exists_positive_norm_one_amplitude {J : Type*} (s : Finset J)
    (σ : F ≃+* F) (hσ : ∀ y, σ (σ (σ y)) = y) (ι : F →+* ℂ)
    (x : J → F) (m : J → ℕ) (b d : J → ℝ)
    (hx : ∀ j ∈ s, x j ≠ 0) (hm : ∀ j ∈ s, 0 < m j)
    (hdiv : ∀ j ∈ s, m j ∣ 9) (hb : ∀ j ∈ s, 0 < b j)
    (hd : ∀ j ∈ s, 0 < d j)
    (hreal : ∀ j ∈ s, ι (x j) = (b j : ℂ))
    (hconj : ∀ j ∈ s, conj (ι (σ (x j))) = ι (σ (σ (x j))))
    (hnorm : ∀ j ∈ s, ‖ι (σ (x j))‖ = d j) :
    ∃ U : F, U ≠ 0 ∧ cubicNorm σ U = 1 ∧
      ι U = ((Real.exp (54 * ∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) : ℝ) : ℂ) ∧
      0 < (ι U).re := by
  let U := ∏ j ∈ s, cubicRatio σ (x j) ^ (9 / m j)
  have h := cubicLogAmplitude_finite_field_product s σ hσ ι x m b d hx hm hdiv hb hd
    hreal hconj hnorm
  refine ⟨U, ?_, h.2, h.1.symm, ?_⟩
  · intro hzero
    have hnormOne : cubicNorm σ U = 1 := h.2
    simp [hzero, cubicNorm] at hnormOne
  · have hrealU : (ι U).re =
        Real.exp (54 * ∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) := by
      simpa only [Complex.ofReal_re] using (congrArg Complex.re h.1).symm
    rw [hrealU]
    exact Real.exp_pos _

/-- A positive real norm-one element fixed by the cubic automorphism is 1. -/
theorem positive_real_fixed_norm_one_eq_one (σ : F ≃+* F) (ι : F →+* ℂ)
    (u : F) (r : ℝ) (hreal : ι u = (r : ℂ)) (hr : 0 < r)
    (hfixed : σ u = u) (hnorm : cubicNorm σ u = 1) : u = 1 := by
  have hu3 : u ^ 3 = 1 := by
    calc
      _ = cubicNorm σ u := by simp [cubicNorm, hfixed, pow_succ]
      _ = 1 := hnorm
  have hr3 : r ^ 3 = 1 := by
    have hh := congrArg ι hu3
    simp only [map_pow, map_one, hreal, ← Complex.ofReal_pow] at hh
    exact_mod_cast hh
  have hr1 : r = 1 := by
    apply (pow_left_inj₀ (le_of_lt hr) (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
    simpa using hr3
  apply ι.injective
  simp [hreal, hr1]

/-- Equality of cubes preserves the complex modulus under every embedding. -/
theorem norm_eq_of_cube_eq (ι : F →+* ℂ) (x y : F) (h : x ^ 3 = y ^ 3) :
    ‖ι x‖ = ‖ι y‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0)).mp
  have hh := congrArg (fun z : F => ‖ι z‖) h
  simpa only [map_pow, norm_pow] using hh

/-- For a real marked value and an order-three automorphism inverted by
complex conjugation, modulus preservation is exactly cube preservation. -/
theorem modulus_eq_iff_cube_fixed (σ : F ≃+* F) (hσ : ∀ x, σ (σ (σ x)) = x)
    (ι : F →+* ℂ) (x : F) (hreal : conj (ι x) = ι x)
    (hconj : conj (ι (σ x)) = ι (σ (σ x))) :
    ‖ι (σ x)‖ = ‖ι x‖ ↔ σ (x ^ 3) = x ^ 3 := by
  constructor
  · intro hnorm
    have hxnorm : (‖ι x‖ ^ 2 : ℂ) = (ι x) ^ 2 := by
      rw [← Complex.mul_conj', hreal]
      ring
    have hcomplex : ι (σ x) * ι (σ (σ x)) = (ι x) ^ 2 := by
      rw [← hconj, Complex.mul_conj', hnorm, hxnorm]
    have hproduct : σ x * σ (σ x) = x ^ 2 := by
      apply ι.injective
      simpa only [map_mul, map_pow] using hcomplex
    have hshift : σ (σ x) * x = (σ x) ^ 2 := by
      have hh := congrArg σ hproduct
      simpa only [map_mul, map_pow, hσ] using hh
    have hcube : (σ x) ^ 3 = x ^ 3 := by
      calc
        _ = σ x * (σ x) ^ 2 := by ring
        _ = σ x * (σ (σ x) * x) := by rw [hshift]
        _ = (σ x * σ (σ x)) * x := by ring
        _ = x ^ 2 * x := by rw [hproduct]
        _ = _ := by ring
    simpa only [map_pow] using hcube
  · intro h
    have hcube : (σ x) ^ 3 = x ^ 3 := by simpa only [map_pow] using h
    exact norm_eq_of_cube_eq ι (σ x) x hcube

/-- Any fixed nonzero integer power forces the cube to be fixed, provided
the marked embedding has the same cubic-conjugation identities. -/
theorem cube_fixed_of_zpow_fixed (σ : F ≃+* F) (hσ : ∀ x, σ (σ (σ x)) = x)
    (ι : F →+* ℂ) (x : F) (hreal : conj (ι x) = ι x)
    (hconj : conj (ι (σ x)) = ι (σ (σ x))) (j : ℤ) (hj : j ≠ 0)
    (hfixed : σ (x ^ j) = x ^ j) : σ (x ^ 3) = x ^ 3 := by
  have hp : ‖ι (σ x)‖ ^ j = ‖ι x‖ ^ j := by
    have hh := congrArg (fun y : F => ‖ι y‖) hfixed
    simpa only [map_zpow₀, norm_zpow] using hh
  have hnorm : ‖ι (σ x)‖ = ‖ι x‖ :=
    (zpow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hj).mp hp
  exact (modulus_eq_iff_cube_fixed σ hσ ι x hreal hconj).mp hnorm

end CyclicNorm

section PrefixSupport

variable {G F : Type*} [AddCommGroup G] [Fintype G] [Field F]

/-- A finite elementary-cubic action by field automorphisms.  Its action and
order-three laws are explicit; this structure does not identify a Kummer
extension or an actual orbit. -/
structure CubicAction (G F : Type*) [AddCommGroup G] [Field F] where
  act : G → F ≃+* F
  zero_apply : ∀ x, act 0 x = x
  add_apply : ∀ g h x, act (g + h) x = act h (act g x)
  cube_apply : ∀ g x, act g (act g (act g x)) = x

namespace CubicAction

variable (A : CubicAction G F)

omit [Fintype G] in
theorem commute (g h : G) (x : F) : A.act g (A.act h x) = A.act h (A.act g x) := by
  calc
    _ = A.act (h + g) x := (A.add_apply h g x).symm
    _ = A.act (g + h) x := by rw [add_comm]
    _ = _ := A.add_apply g h x

/-- The complete finite log-modulus profile of an actual field element. -/
def logProfile (ι : F →+* ℂ) (x : F) (g : G) : ℂ :=
  Real.log ‖ι (A.act g x)‖

omit [Fintype G] in
/-- In a cubic action with the marked real/conjugation identities, the
translation stabilizer of the log modulus is exactly the stabilizer of `x³`. -/
theorem logProfile_translate_iff_cube_fixed (ι : F →+* ℂ) (x : F) (hx : x ≠ 0)
    (hreal : conj (ι x) = ι x)
    (hconj : ∀ g, conj (ι (A.act g x)) = ι (A.act g (A.act g x))) (h : G) :
    (∀ g, A.logProfile ι x (g + h) = A.logProfile ι x g) ↔
      A.act h (x ^ 3) = x ^ 3 := by
  constructor
  · intro hfix
    have hlog : Real.log ‖ι (A.act h x)‖ = Real.log ‖ι x‖ := by
      have hh := congrArg Complex.re (hfix 0)
      simpa [logProfile, A.zero_apply] using hh
    have hxι : ι x ≠ 0 := (map_ne_zero ι).mpr hx
    have hσx : A.act h x ≠ 0 := (map_ne_zero (A.act h)).mpr hx
    have hσxι : ι (A.act h x) ≠ 0 := (map_ne_zero ι).mpr hσx
    have hnorm : ‖ι (A.act h x)‖ = ‖ι x‖ :=
      Real.log_injOn_pos (norm_pos_iff.mpr hσxι) (norm_pos_iff.mpr hxι) hlog
    exact (modulus_eq_iff_cube_fixed (A.act h) (A.cube_apply h) ι x hreal (hconj h)).mp hnorm
  · intro hfixed g
    have hcube : (A.act h) ((A.act g x) ^ 3) = (A.act g x) ^ 3 := by
      calc
        _ = A.act h (A.act g (x ^ 3)) := by
          congr 1
          exact ((A.act g).map_pow x 3).symm
        _ = A.act g (A.act h (x ^ 3)) := A.commute h g _
        _ = A.act g (x ^ 3) := by rw [hfixed]
        _ = _ := by rw [map_pow]
    have hnorm : ‖ι (A.act h (A.act g x))‖ = ‖ι (A.act g x)‖ := by
      apply norm_eq_of_cube_eq ι
      simpa only [map_pow] using hcube
    simp only [logProfile, A.add_apply, hnorm]

/-- Exact finite support criterion for the marked cube, with the full
Fourier coefficients rather than a rank or degree proxy. -/
theorem cube_fixed_iff_nonzero_modes (ι : F →+* ℂ) (x : F) (hx : x ≠ 0)
    (hreal : conj (ι x) = ι x)
    (hconj : ∀ g, conj (ι (A.act g x)) = ι (A.act g (A.act g x))) (h : G) :
    A.act h (x ^ 3) = x ^ 3 ↔
      ∀ χ, fourierCoeff χ (A.logProfile ι x) ≠ 0 → χ h = 1 := by
  rw [← A.logProfile_translate_iff_cube_fixed ι x hx hreal hconj h]
  exact translation_fixes_iff_support_annihilates (A.logProfile ι x) h

end CubicAction
end PrefixSupport

section PrefixFields

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [FiniteDimensional K F] [IsGalois K F]

omit [FiniteDimensional K F] [IsGalois K F] in
/-- An automorphism fixes a singly generated intermediate field exactly when
it fixes its generator. -/
theorem mem_fixing_adjoin_singleton (σ : F ≃ₐ[K] F) (x : F) :
    σ ∈ (IntermediateField.adjoin K {x}).fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  simpa only [Set.mem_singleton_iff, forall_eq, AlgEquiv.smul_def] using
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K (S := {x}) σ)

omit [FiniteDimensional K F] [IsGalois K F] in
/-- In a cubic extension, a positive real norm-one element other than 1
generates the whole extension over the base. -/
theorem positive_norm_one_generates_cubic (σ : F ≃ₐ[K] F) (ι : F →+* ℂ)
    (u : F) (r : ℝ) (hreal : ι u = (r : ℂ)) (hr : 0 < r)
    (hnorm : cubicNorm σ.toRingEquiv u = 1) (hu : u ≠ 1)
    (hdegree : Module.finrank K F = 3) : IntermediateField.adjoin K {u} = ⊤ := by
  have hp : Nat.Prime (Module.finrank K F) := by rw [hdegree]; decide
  have hs := IntermediateField.isSimpleOrder_of_finrank_prime K F hp
  rcases hs.eq_bot_or_eq_top (IntermediateField.adjoin K {u}) with hbot | htop
  · have hσ : σ ∈ (IntermediateField.adjoin K {u}).fixingSubgroup := by
      rw [hbot, IntermediateField.fixingSubgroup_bot]
      exact Subgroup.mem_top σ
    have hfixed : σ u = u := (mem_fixing_adjoin_singleton σ u).mp hσ
    exact (hu (positive_real_fixed_norm_one_eq_one σ.toRingEquiv ι u r hreal hr hfixed hnorm)).elim
  · exact htop

omit [FiniteDimensional K F] [IsGalois K F] in
/-- A nonzero finite cubic amplitude produces a positive norm-one field
element generating the whole given cubic extension. -/
theorem finite_nonzero_amplitude_generates_cubic {J : Type*} (s : Finset J)
    (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ (σ (σ y)) = y) (ι : F →+* ℂ)
    (x : J → F) (m : J → ℕ) (b d : J → ℝ)
    (hx : ∀ j ∈ s, x j ≠ 0) (hm : ∀ j ∈ s, 0 < m j)
    (hdiv : ∀ j ∈ s, m j ∣ 9) (hb : ∀ j ∈ s, 0 < b j)
    (hd : ∀ j ∈ s, 0 < d j)
    (hreal : ∀ j ∈ s, ι (x j) = (b j : ℂ))
    (hconj : ∀ j ∈ s, conj (ι (σ (x j))) = ι (σ (σ (x j))))
    (hnorm : ∀ j ∈ s, ‖ι (σ (x j))‖ = d j)
    (hdegree : Module.finrank K F = 3)
    (hne : (∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) ≠ 0) :
    ∃ U : F, U ≠ 0 ∧ cubicNorm σ.toRingEquiv U = 1 ∧
      ι U = ((Real.exp (54 * ∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) : ℝ) : ℂ) ∧
      IntermediateField.adjoin K {U} = ⊤ := by
  obtain ⟨U, hU, hU_norm, hU_embed, _⟩ :=
    exists_positive_norm_one_amplitude s σ.toRingEquiv hσ ι x m b d hx hm hdiv hb hd
      hreal hconj hnorm
  have hU_ne_one : U ≠ 1 := by
    intro hu
    have hexp : Real.exp (54 * ∑ j ∈ s, cubicLogAmplitude (m j) (b j) (d j)) = 1 := by
      have he := congrArg Complex.re hU_embed
      simpa only [hu, map_one, Complex.one_re, Complex.ofReal_re] using he.symm
    have hh := (Real.exp_eq_one_iff _).mp hexp
    apply hne
    linarith
  refine ⟨U, hU, hU_norm, hU_embed, ?_⟩
  exact positive_norm_one_generates_cubic σ ι U _ hU_embed (Real.exp_pos _)
    hU_norm hU_ne_one hdegree

/-- In a finite cubic Galois panel, the cube field is contained in every
nonzero-power field.  The inversion of automorphisms by complex conjugation
is an explicit input for the marked element. -/
theorem adjoin_cube_le_adjoin_zpow (ι : F →+* ℂ) (x : F)
    (hreal : conj (ι x) = ι x)
    (horder : ∀ σ : F ≃ₐ[K] F, ∀ y, σ (σ (σ y)) = y)
    (hconj : ∀ σ : F ≃ₐ[K] F, conj (ι (σ x)) = ι (σ (σ x)))
    (j : ℤ) (hj : j ≠ 0) :
    IntermediateField.adjoin K {x ^ (3 : ℕ)} ≤ IntermediateField.adjoin K {x ^ j} := by
  have hsub : (IntermediateField.adjoin K {x ^ j}).fixingSubgroup ≤
      (IntermediateField.adjoin K {x ^ (3 : ℕ)}).fixingSubgroup := by
    intro σ hσ
    rw [mem_fixing_adjoin_singleton] at hσ ⊢
    exact cube_fixed_of_zpow_fixed σ.toRingEquiv (horder σ) ι x hreal (hconj σ) j hj hσ
  calc
    IntermediateField.adjoin K {x ^ (3 : ℕ)} =
        IntermediateField.fixedField
          (IntermediateField.adjoin K {x ^ (3 : ℕ)}).fixingSubgroup :=
      (IsGalois.fixedField_fixingSubgroup _).symm
    _ ≤ IntermediateField.fixedField (IntermediateField.adjoin K {x ^ j}).fixingSubgroup :=
      IntermediateField.fixedField_le hsub
    _ = IntermediateField.adjoin K {x ^ j} := IsGalois.fixedField_fixingSubgroup _

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The subgroup cut out by a character, transported to the actual Galois
group of a finite panel. -/
def modeSubgroup (e : Multiplicative G ≃* (F ≃ₐ[K] F)) (χ : AddChar G ℂ) :
    Subgroup (F ≃ₐ[K] F) := χ.toMonoidHom.ker.map e.toMonoidHom

/-- The field cut out by a character. -/
def modeField (e : Multiplicative G ≃* (F ≃ₐ[K] F)) (χ : AddChar G ℂ) :
    IntermediateField K F := IntermediateField.fixedField (modeSubgroup e χ)

/-- The compositum of all fields appearing in the complete Fourier support.
The trivial mode, when present, only contributes the base field. -/
def supportedCompositum (e : Multiplicative G ≃* (F ≃ₐ[K] F)) (f : G → ℂ) :
    IntermediateField K F :=
  ⨆ χ : AddChar G ℂ, ⨆ (_ : fourierCoeff χ f ≠ 0), modeField e χ

omit [FiniteDimensional K F] [IsGalois K F] [Fintype G] in
theorem mem_modeSubgroup_iff (e : Multiplicative G ≃* (F ≃ₐ[K] F))
    (χ : AddChar G ℂ) (σ : F ≃ₐ[K] F) :
    σ ∈ modeSubgroup e χ ↔ χ (Multiplicative.toAdd (e.symm σ)) = 1 := by
  rw [modeSubgroup, Subgroup.mem_map_equiv, MonoidHom.mem_ker]
  rfl

/-- Exact finite-panel field theorem: the field generated by the marked cube
is the compositum of the fields of every nonzero Fourier mode.  The action,
its Galois identification, and the real-conjugation identity are explicit. -/
theorem adjoin_cube_eq_supportedCompositum (A : CubicAction G F)
    (e : Multiplicative G ≃* (F ≃ₐ[K] F))
    (hact : ∀ g y, A.act g y = e (Multiplicative.ofAdd g) y)
    (ι : F →+* ℂ) (x : F) (hx : x ≠ 0) (hreal : conj (ι x) = ι x)
    (hconj : ∀ g, conj (ι (A.act g x)) = ι (A.act g (A.act g x))) :
    IntermediateField.adjoin K {x ^ (3 : ℕ)} =
      supportedCompositum e (A.logProfile ι x) := by
  classical
  let E : IntermediateField K F := IntermediateField.adjoin K {x ^ (3 : ℕ)}
  let C : IntermediateField K F := supportedCompositum e (A.logProfile ι x)
  have hsupport (σ : F ≃ₐ[K] F) : σ (x ^ (3 : ℕ)) = x ^ (3 : ℕ) ↔
      ∀ χ, fourierCoeff χ (A.logProfile ι x) ≠ 0 → σ ∈ modeSubgroup e χ := by
    let g : G := Multiplicative.toAdd (e.symm σ)
    have hg : e (Multiplicative.ofAdd g) = σ := by simp [g]
    have hactg : A.act g (x ^ (3 : ℕ)) = σ (x ^ (3 : ℕ)) := by
      rw [hact, hg]
    have hchar (χ : AddChar G ℂ) : σ ∈ modeSubgroup e χ ↔ χ g = 1 := by
      rw [mem_modeSubgroup_iff]
    constructor
    · intro hfix χ hχ
      apply (hchar χ).mpr
      apply (A.cube_fixed_iff_nonzero_modes ι x hx hreal hconj g).mp
      · rw [hactg, hfix]
      · exact hχ
    · intro hfix
      rw [← hactg]
      apply (A.cube_fixed_iff_nonzero_modes ι x hx hreal hconj g).mpr
      intro χ hχ
      exact (hchar χ).mp (hfix χ hχ)
  have hC_le_E : C ≤ E := by
    apply iSup_le
    intro χ
    apply iSup_le
    intro hχ
    have hkernel : E.fixingSubgroup ≤ modeSubgroup e χ := by
      intro σ hσ
      have hfix : σ (x ^ (3 : ℕ)) = x ^ (3 : ℕ) := by
        exact (mem_fixing_adjoin_singleton σ (x ^ (3 : ℕ))).mp hσ
      exact (hsupport σ).mp hfix χ hχ
    calc
      modeField e χ = IntermediateField.fixedField (modeSubgroup e χ) := rfl
      _ ≤ IntermediateField.fixedField E.fixingSubgroup := IntermediateField.fixedField_le hkernel
      _ = E := IsGalois.fixedField_fixingSubgroup _
  have hE_le_C : E ≤ C := by
    have hkernel : C.fixingSubgroup ≤ E.fixingSubgroup := by
      intro σ hσ
      apply (mem_fixing_adjoin_singleton σ (x ^ (3 : ℕ))).mpr
      apply (hsupport σ).mpr
      intro χ hχ
      have hle : modeField e χ ≤ C := by
        exact le_iSup_of_le χ (le_iSup (fun _ : fourierCoeff χ (A.logProfile ι x) ≠ 0 =>
          modeField e χ) hχ)
      have hmode : σ ∈ (modeField e χ).fixingSubgroup :=
        (IntermediateField.fixingSubgroup_le hle) hσ
      change σ ∈ (IntermediateField.fixedField (modeSubgroup e χ)).fixingSubgroup at hmode
      rw [IntermediateField.fixingSubgroup_fixedField] at hmode
      exact hmode
    calc
      E = IntermediateField.fixedField E.fixingSubgroup :=
        (IsGalois.fixedField_fixingSubgroup _).symm
      _ ≤ IntermediateField.fixedField C.fixingSubgroup := IntermediateField.fixedField_le hkernel
      _ = C := IsGalois.fixedField_fixingSubgroup _
  exact le_antisymm hE_le_C hC_le_E

end PrefixFields

section OrbitConsumer

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The product through the first `N` actual shortcut departures.  Identifying
`factor` with the elliptic seam factor is an external source obligation. -/
def shortcutPrefixProduct (factor : ℕ → F) (n N : ℕ) : F :=
  ∏ t ∈ Finset.range N, factor ((History.shortcut^[t]) n)

/-- The actual field degree named by the finite-prefix criterion. -/
def shortcutPrefixCubeDegree (factor : ℕ → F) (n N : ℕ) : ℕ :=
  Module.finrank K (IntermediateField.adjoin K {shortcutPrefixProduct factor n N ^ (3 : ℕ)})

/-- Periodicity bounds all literal prefix-cube field degrees: only finitely
many algebraic seam factors occur, and every prefix lies in their compositum. -/
theorem periodic_shortcut_prefixCubeDegree_bounded (factor : ℕ → F) (n : ℕ)
    (halg : ∀ t, IsAlgebraic K (factor ((History.shortcut^[t]) n)))
    (hperiodic : History.EventuallyPeriodic History.shortcut n) :
    ∃ B, ∀ N, shortcutPrefixCubeDegree (K := K) factor n N ≤ B := by
  classical
  let S : Set F := Set.range fun t => factor ((History.shortcut^[t]) n)
  have hS : S.Finite := by
    apply ((History.finite_range_of_eventuallyPeriodic History.shortcut n hperiodic).image factor).subset
    rintro y ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩
  let : Finite S := hS
  let E : IntermediateField K F := IntermediateField.adjoin K S
  let : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (by
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    exact (halg t).isIntegral)
  refine ⟨Module.finrank K E, ?_⟩
  intro N
  have hproduct : shortcutPrefixProduct factor n N ∈ E := by
    unfold shortcutPrefixProduct
    apply E.toSubmonoid.prod_mem
    intro t _
    exact IntermediateField.subset_adjoin K S ⟨t, rfl⟩
  have hcube : shortcutPrefixProduct factor n N ^ (3 : ℕ) ∈ E :=
    E.toSubmonoid.pow_mem hproduct 3
  have hle : IntermediateField.adjoin K {shortcutPrefixProduct factor n N ^ (3 : ℕ)} ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    have heq : y = shortcutPrefixProduct factor n N ^ (3 : ℕ) := Set.mem_singleton_iff.mp hy
    subst y
    exact hcube
  change Module.finrank K
      (IntermediateField.adjoin K {shortcutPrefixProduct factor n N ^ (3 : ℕ)}).toSubalgebra.toSubmodule ≤
      Module.finrank K E.toSubalgebra.toSubmodule
  exact Submodule.finrank_mono hle

/-- The remaining source input: on every aperiodic positive shortcut history,
degrees of the actual prefix-cube fields tend to infinity.  Establishing this
requires the stabilized distinct ramified modes and the actual factor map. -/
def AperiodicPrefixCubeDegreeGrowth (factor : ℕ → F) : Prop :=
  ∀ n, 0 < n → ¬ History.EventuallyPeriodic History.shortcut n →
    Filter.Tendsto (shortcutPrefixCubeDegree (K := K) factor n) Filter.atTop Filter.atTop

/-- A bounded-degree cofinal subsequence characterizes eventual periodicity,
conditional on the stated aperiodic degree-growth input. -/
theorem periodic_iff_cofinally_bounded_prefixCubeDegree (factor : ℕ → F) (n : ℕ)
    (hn : 0 < n) (halg : ∀ t, IsAlgebraic K (factor ((History.shortcut^[t]) n)))
    (hgrowth : AperiodicPrefixCubeDegreeGrowth (K := K) factor) :
    History.EventuallyPeriodic History.shortcut n ↔
      ∃ B, ∀ T, ∃ N, T ≤ N ∧ shortcutPrefixCubeDegree (K := K) factor n N ≤ B := by
  constructor
  · intro hp
    obtain ⟨B, hB⟩ := periodic_shortcut_prefixCubeDegree_bounded factor n halg hp
    exact ⟨B, fun T => ⟨T, le_rfl, hB T⟩⟩
  · rintro ⟨B, hB⟩
    by_contra hp
    have ht := (Filter.tendsto_atTop.mp (hgrowth n hn hp)) (B + 1)
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ht
    obtain ⟨N, hTN, hBN⟩ := hB T
    have hlarge := hT N hTN
    omega

/-- The same conditional criterion can be read on the actual characteristic-2
history, using its separately stated aperiodic transcendence input. -/
theorem history_algebraic_iff_cofinally_bounded_prefixCubeDegree
    (hclass : History.AperiodicTranscendenceImport) (factor : ℕ → F) (n : ℕ) (hn : 0 < n)
    (halg : ∀ t, IsAlgebraic K (factor ((History.shortcut^[t]) n)))
    (hgrowth : AperiodicPrefixCubeDegreeGrowth (K := K) factor) :
    IsAlgebraic History.Base (History.laurentHistory History.shortcut n) ↔
      ∃ B, ∀ T, ∃ N, T ≤ N ∧ shortcutPrefixCubeDegree (K := K) factor n N ≤ B := by
  exact (History.history_algebraic_iff_eventuallyPeriodic hclass n hn).trans
    (periodic_iff_cofinally_bounded_prefixCubeDegree factor n hn halg hgrowth)

end OrbitConsumer

end
end Langlands.Amplitude
