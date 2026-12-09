import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic

/-!
# Finite Heisenberg commutants for theta congruence kernels

Translations and character multiplications on the actual function space of
a finite abelian group have only scalar common commutants.  This is the
finite-algebra input to an Egorov proof of a theta congruence kernel; it does
not by itself construct the theta representation or prove its Egorov laws.
-/

namespace Langlands.ThetaCongruenceKernel

noncomputable section

open scoped Matrix MatrixGroups

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Translation in the standard delta-function basis. -/
def translation (a : A) : Matrix A A ℂ :=
  Matrix.of fun i j => if i = a + j then 1 else 0

/-- Multiplication by an actual additive character. -/
def modulation (χ : AddChar A ℂ) : Matrix A A ℂ := Matrix.diagonal χ

omit [DecidableEq A] in
/-- All complex additive characters of a finite abelian group separate points. -/
theorem characters_separate (i j : A) (hij : i ≠ j) :
    ∃ χ : AddChar A ℂ, χ i ≠ χ j := by
  by_contra hn
  push Not at hn
  apply hij
  apply AddChar.doubleDualEmb_injective
  ext χ
  exact hn χ

/-- Finite Stone--von Neumann commutant: an operator commuting with every
translation and every character multiplication is scalar. -/
theorem scalar_of_commutes_with_heisenberg (M : Matrix A A ℂ)
    (htrans : ∀ a, M * translation a = translation a * M)
    (hmod : ∀ χ : AddChar A ℂ, M * modulation χ = modulation χ * M) :
    M = (M 0 0) • (1 : Matrix A A ℂ) := by
  have hoff : ∀ i j : A, i ≠ j → M i j = 0 := by
    intro i j hij
    obtain ⟨χ, hχ⟩ := characters_separate i j hij
    have h := congrArg (fun B : Matrix A A ℂ => B i j) (hmod χ)
    have h' : M i j * χ j = χ i * M i j := by
      simpa only [modulation, Matrix.mul_diagonal, Matrix.diagonal_mul] using h
    have hz : (χ j - χ i) * M i j = 0 := by linear_combination h'
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hχ.symm)
  have hdiag : ∀ i : A, M i i = M 0 0 := by
    intro i
    have h := congrArg (fun B : Matrix A A ℂ => B i 0) (htrans i)
    simpa [translation, Matrix.mul_apply] using h
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hdiag]
  · simp [hij, hoff i j hij]

theorem mul_translation_apply (M : Matrix A A ℂ) (a i j : A) :
    (M * translation a) i j = M i (a + j) := by
  simp [Matrix.mul_apply, translation]

theorem translation_mul_apply (M : Matrix A A ℂ) (a i j : A) :
    (translation a * M) i j = M (i - a) j := by
  have heq (k : A) : (i = a + k) ↔ k = i - a := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp only [Matrix.mul_apply, translation, Matrix.of_apply, ite_mul, one_mul, zero_mul, heq]
  simp

/-- The canonical Heisenberg commutator, including the actual scalar. -/
theorem modulation_mul_translation (a : A) (χ : AddChar A ℂ) :
    modulation χ * translation a = χ a • (translation a * modulation χ) := by
  ext i j
  simp only [modulation, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    translation, Matrix.of_apply]
  by_cases h : i = a + j
  · subst i
    simp [χ.map_add_eq_mul, mul_comm]
  · simp [h]

/-- The finite Fourier operator with the usual negative-pairing kernel. -/
def fourierMatrix (β : A →+ AddChar A ℂ) (c : ℂ) : Matrix A A ℂ :=
  Matrix.of fun i j => c * β (-i) j

/-- Fourier exchanges a translation with inverse modulation. -/
theorem fourier_mul_translation (β : A →+ AddChar A ℂ)
    (hsym : ∀ a b, β a b = β b a) (c : ℂ) (a : A) :
    fourierMatrix β c * translation a = modulation (β (-a)) * fourierMatrix β c := by
  ext i j
  simp only [modulation]
  rw [mul_translation_apply, Matrix.diagonal_mul]
  simp only [fourierMatrix, Matrix.of_apply, AddChar.map_add_eq_mul]
  have hp : β (-i) a = β (-a) i := by
    rw [hsym (-i) a, map_neg β, AddChar.neg_apply]
  rw [hp]
  ring

/-- Fourier exchanges a modulation with translation. -/
theorem fourier_mul_modulation (β : A →+ AddChar A ℂ) (c : ℂ) (a : A) :
    fourierMatrix β c * modulation (β a) = translation a * fourierMatrix β c := by
  ext i j
  simp only [modulation]
  rw [Matrix.mul_diagonal, translation_mul_apply]
  simp only [fourierMatrix, Matrix.of_apply]
  rw [show -(i - a) = -i + a by abel, map_add β, AddChar.add_apply]
  ring

/-- The `T` operator is diagonal multiplication by the quadratic phase. -/
def phaseMatrix (q : A → ℂ) : Matrix A A ℂ := Matrix.diagonal q

/-- The `T` operator carries a translation to translation followed by the
associated modulation, with the exact quadratic phase. -/
theorem phase_mul_translation (β : A →+ AddChar A ℂ) (q : A → ℂ)
    (hpolar : ∀ a b, q (a + b) = q a * q b * β a b) (a : A) :
    phaseMatrix q * translation a = q a • (translation a * modulation (β a) * phaseMatrix q) := by
  ext i j
  simp only [phaseMatrix, modulation, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, translation, Matrix.of_apply]
  by_cases h : i = a + j
  · subst i
    simp [hpolar, mul_comm, mul_left_comm, mul_assoc]
  · simp [h]

theorem phase_mul_modulation (q : A → ℂ) (χ : AddChar A ℂ) :
    phaseMatrix q * modulation χ = modulation χ * phaseMatrix q := by
  exact Matrix.commute_diagonal q χ

/-- Weyl operators use a half-pairing so both generator actions are exact,
not merely projective. -/
def weyl (β : A →+ AddChar A ℂ) (half : A → A) (a b : A) : Matrix A A ℂ :=
  β b (half a) • (translation a * modulation (β b))

omit [Fintype A] in
@[simp] theorem translation_zero : translation (0 : A) = 1 := by
  ext i j
  simp [translation, Matrix.one_apply]

theorem weyl_zero_right (β : A →+ AddChar A ℂ) (half : A → A) (a : A) :
    weyl β half a 0 = translation a := by
  simp [weyl, modulation]

theorem weyl_zero_left (β : A →+ AddChar A ℂ) (half : A → A)
    (hzero : half 0 = 0) (b : A) : weyl β half 0 b = modulation (β b) := by
  simp [weyl, hzero]

omit [Fintype A] [DecidableEq A] in
theorem half_pairing_swap (β : A →+ AddChar A ℂ)
    (hsym : ∀ a b, β a b = β b a) (half : A → A)
    (hhalf : ∀ a, half a + half a = a) (a b : A) :
    β b (half a) = β a (half b) := by
  calc
    β b (half a) = β (half a) b := hsym _ _
    _ = β (half a) (half b + half b) := by rw [hhalf]
    _ = β (half a) (half b) * β (half a) (half b) := AddChar.map_add_eq_mul _ _ _
    _ = β (half a + half a) (half b) := by rw [map_add β, AddChar.add_apply]
    _ = β a (half b) := by rw [hhalf]

omit [Fintype A] [DecidableEq A] in
theorem half_pairing_fourier_scalar (β : A →+ AddChar A ℂ)
    (hsym : ∀ a b, β a b = β b a) (half : A → A)
    (hhalf : ∀ a, half a + half a = a) (a b : A) :
    β b (half a) * β (-a) b = β (-a) (half b) := by
  rw [half_pairing_swap β hsym half hhalf, map_neg β, AddChar.neg_apply,
    AddChar.neg_apply]
  have hb : -b = -half b + -half b := by
    calc
      -b = -(half b + half b) := congrArg Neg.neg (hhalf b).symm
      _ = -half b + -half b := by simp
  rw [hb, AddChar.map_add_eq_mul]
  have hinv : β a (half b) * β a (-half b) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  calc
    β a (half b) * (β a (-half b) * β a (-half b)) =
        (β a (half b) * β a (-half b)) * β a (-half b) := by ring
    _ = β a (-half b) := by rw [hinv, one_mul]

/-- Exact S-Egorov for all Weyl operators, including the half-pairing. -/
theorem fourier_mul_weyl (β : A →+ AddChar A ℂ)
    (hsym : ∀ a b, β a b = β b a) (half : A → A)
    (hhalf : ∀ a, half a + half a = a) (c : ℂ) (a b : A) :
    fourierMatrix β c * weyl β half a b = weyl β half b (-a) * fourierMatrix β c := by
  unfold weyl
  calc
    _ = β b (half a) • ((fourierMatrix β c * translation a) * modulation (β b)) := by
      rw [mul_smul_comm, mul_assoc]
    _ = β b (half a) • (modulation (β (-a)) * (fourierMatrix β c * modulation (β b))) := by
      rw [fourier_mul_translation β hsym c a, mul_assoc]
    _ = β b (half a) • ((modulation (β (-a)) * translation b) * fourierMatrix β c) := by
      rw [fourier_mul_modulation β c b, ← mul_assoc]
    _ = (β b (half a) * β (-a) b) •
        ((translation b * modulation (β (-a))) * fourierMatrix β c) := by
      rw [modulation_mul_translation, smul_mul_assoc, smul_smul]
    _ = _ := by rw [half_pairing_fourier_scalar β hsym half hhalf, smul_mul_assoc]

theorem modulation_add (β : A →+ AddChar A ℂ) (a b : A) :
    modulation (β (a + b)) = modulation (β a) * modulation (β b) := by
  simp [modulation, map_add, Matrix.diagonal_mul_diagonal]

omit [Fintype A] [DecidableEq A] in
/-- For an even quadratic phase, a half map canonically supplies the
half-pairing normalization needed by the Weyl operators. -/
theorem quadratic_eq_half_pairing (β : A →+ AddChar A ℂ) (q : A → ℂ)
    (hzero : q 0 = 1) (hneg : ∀ a, q (-a) = q a)
    (hpolar : ∀ a b, q (a + b) = q a * q b * β a b)
    (half : A → A) (hhalf : ∀ a, half a + half a = a) (a : A) :
    q a = β a (half a) := by
  let x := half a
  have hx : x + x = a := hhalf a
  have h1 := hpolar x (-x)
  rw [add_neg_cancel, hzero, hneg] at h1
  have hpairinv : β x (-x) * β x x = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have hpair : β x x = q x ^ 2 := by
    calc
      β x x = 1 * β x x := by ring
      _ = (q x * q x * β x (-x)) * β x x := by rw [h1]
      _ = q x ^ 2 * (β x (-x) * β x x) := by ring
      _ = q x ^ 2 := by rw [hpairinv, mul_one]
  calc
    q a = q (x + x) := by rw [hx]
    _ = q x * q x * β x x := hpolar x x
    _ = (β x x) ^ 2 := by rw [hpair]; ring
    _ = β (x + x) x := by rw [map_add β, AddChar.add_apply]; ring
    _ = β a (half a) := by rw [hx]

/-- Exact T-Egorov for all Weyl operators.  The displayed half-pairing
identity is the compatibility needed to fix the scalar normalization. -/
theorem phase_mul_weyl (β : A →+ AddChar A ℂ) (half : A → A) (q : A → ℂ)
    (hpolar : ∀ a b, q (a + b) = q a * q b * β a b)
    (hqhalf : ∀ a, q a = β a (half a)) (a b : A) :
    phaseMatrix q * weyl β half a b = weyl β half a (a + b) * phaseMatrix q := by
  have hprod : (translation a * modulation (β a) * phaseMatrix q) * modulation (β b) =
      (translation a * (modulation (β a) * modulation (β b))) * phaseMatrix q := by
    calc
      _ = (translation a * modulation (β a)) * (phaseMatrix q * modulation (β b)) := by
        rw [mul_assoc]
      _ = (translation a * modulation (β a)) * (modulation (β b) * phaseMatrix q) := by
        rw [phase_mul_modulation]
      _ = (translation a * (modulation (β a) * modulation (β b))) * phaseMatrix q := by
        rw [← mul_assoc, mul_assoc (translation a)]
  have hp : β b (half a) * q a = β (a + b) (half a) := by
    rw [hqhalf, map_add β, AddChar.add_apply]
    ring
  unfold weyl
  calc
    _ = β b (half a) • ((phaseMatrix q * translation a) * modulation (β b)) := by
      rw [mul_smul_comm, mul_assoc]
    _ = β b (half a) • ((q a • (translation a * modulation (β a) * phaseMatrix q)) *
        modulation (β b)) := by rw [phase_mul_translation β q hpolar]
    _ = (β b (half a) * q a) •
        ((translation a * modulation (β a) * phaseMatrix q) * modulation (β b)) := by
      rw [smul_mul_assoc, smul_smul]
    _ = β (a + b) (half a) •
        ((translation a * modulation (β (a + b))) * phaseMatrix q) := by
      rw [hp, hprod, ← modulation_add]
    _ = _ := by rw [smul_mul_assoc]

section Egorov

variable (N : ℕ) [Module (ZMod N) A]

/-- The modular reduction acts on translation/modulation coordinates by
conjugating its standard column action with the coordinate swap. -/
def phaseSpaceAction (g : SL(2, ZMod N)) (w : A × A) : A × A :=
  (g 1 1 • w.1 + g 1 0 • w.2, g 0 1 • w.1 + g 0 0 • w.2)

omit [Fintype A] [DecidableEq A] in
@[simp] theorem phaseSpaceAction_one (w : A × A) :
    phaseSpaceAction N (1 : SL(2, ZMod N)) w = w := by
  rcases w with ⟨a, b⟩
  simp [phaseSpaceAction]

omit [Fintype A] [DecidableEq A] in
theorem phaseSpaceAction_S (w : A × A) :
    phaseSpaceAction N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) ModularGroup.S) w =
      (w.2, -w.1) := by
  rcases w with ⟨a, b⟩
  simp only [phaseSpaceAction, SL_reduction_mod_hom_val]
  simp [ModularGroup.S]

omit [Fintype A] [DecidableEq A] in
theorem phaseSpaceAction_T (w : A × A) :
    phaseSpaceAction N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) ModularGroup.T) w =
      (w.1, w.1 + w.2) := by
  rcases w with ⟨a, b⟩
  simp only [phaseSpaceAction, SL_reduction_mod_hom_val]
  simp [ModularGroup.T]

/-- Exact finite Egorov covariance makes the action of every element of
`Γ(N)` scalar.  Surjectivity of the pairing is the nondegeneracy needed to
obtain every character multiplier.  Covariance is an explicit hypothesis. -/
theorem gamma_scalar_of_egorov (ρ : SL(2, ℤ) → Matrix A A ℂ)
    (W : A × A → Matrix A A ℂ) (pairing : A → AddChar A ℂ)
    (hpair : Function.Surjective pairing)
    (htrans : ∀ a, W (a, 0) = translation a)
    (hmod : ∀ a, W (0, a) = modulation (pairing a))
    (hcov : ∀ (g : SL(2, ℤ)) (w : A × A),
      ρ g * W w = W (phaseSpaceAction N
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g) w) * ρ g)
    (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma N) :
    ρ g = (ρ g 0 0) • (1 : Matrix A A ℂ) := by
  have hr : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g = 1 :=
    CongruenceSubgroup.Gamma_mem'.mp hg
  have hfix (w : A × A) : phaseSpaceAction N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g) w = w := by
    rw [hr, phaseSpaceAction_one]
  apply scalar_of_commutes_with_heisenberg
  · intro a
    have h := hcov g (a, 0)
    rw [hfix, htrans] at h
    exact h
  · intro χ
    obtain ⟨a, rfl⟩ := hpair χ
    have h := hcov g (0, a)
    rw [hfix, hmod] at h
    exact h

end Egorov

section Reflection

/-- The inversion involution on the finite function space. -/
def reflection : Module.End ℂ (A → ℂ) where
  toFun f a := f (-a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem reflection_apply (f : A → ℂ) (a : A) : reflection f a = f (-a) := rfl

/-- Projections onto the even and odd parts for the inversion involution. -/
def evenProjector : Module.End ℂ (A → ℂ) :=
  (1 / 2 : ℂ) • (1 + reflection)

def oddProjector : Module.End ℂ (A → ℂ) :=
  (1 / 2 : ℂ) • (1 - reflection)

omit [Fintype A] [DecidableEq A] in
theorem evenProjector_apply (f : A → ℂ) (a : A) :
    evenProjector f a = (f a + f (-a)) / 2 := by
  simp only [evenProjector, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, Pi.add_apply, reflection_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype A] [DecidableEq A] in
theorem oddProjector_apply (f : A → ℂ) (a : A) :
    oddProjector f a = (f a - f (-a)) / 2 := by
  simp only [oddProjector, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.one_apply, Pi.sub_apply, reflection_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype A] [DecidableEq A] in
theorem evenProjector_idempotent : IsIdempotentElem (evenProjector (A := A)) := by
  change evenProjector * evenProjector = evenProjector
  apply LinearMap.ext
  intro f
  funext a
  simp only [Module.End.mul_apply, evenProjector_apply, neg_neg]
  ring

omit [Fintype A] [DecidableEq A] in
theorem oddProjector_idempotent : IsIdempotentElem (oddProjector (A := A)) := by
  change oddProjector * oddProjector = oddProjector
  apply LinearMap.ext
  intro f
  funext a
  simp only [Module.End.mul_apply, oddProjector_apply, neg_neg]
  ring

/-- Actual even/odd subspaces, as ranges of the two projections. -/
def evenSpace : Submodule ℂ (A → ℂ) := (evenProjector (A := A)).range
def oddSpace : Submodule ℂ (A → ℂ) := (oddProjector (A := A)).range

omit [Fintype A] [DecidableEq A] in
theorem mem_evenSpace_iff (f : A → ℂ) :
    f ∈ evenSpace ↔ ∀ a, f (-a) = f a := by
  constructor
  · rintro ⟨g, rfl⟩ a
    simp [evenProjector_apply, add_comm]
  · intro h
    refine ⟨f, ?_⟩
    ext a
    rw [evenProjector_apply, h]
    ring

omit [Fintype A] [DecidableEq A] in
theorem mem_oddSpace_iff (f : A → ℂ) :
    f ∈ oddSpace ↔ ∀ a, f (-a) = -f a := by
  constructor
  · rintro ⟨g, rfl⟩ a
    simp [oddProjector_apply]
    ring
  · intro h
    refine ⟨f, ?_⟩
    ext a
    rw [oddProjector_apply, h]
    ring

/-- If inversion has only the zero fixed point, its trace is one. -/
theorem reflection_trace (hfixed : ∀ a : A, -a = a → a = 0) :
    LinearMap.trace ℂ (A → ℂ) reflection = 1 := by
  let R : Matrix A A ℂ := Matrix.of fun i j => if j = -i then 1 else 0
  have hR : R.toLin' = reflection := by
    ext f i
    simp [R, reflection, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hiff (a : A) : (a = -a) ↔ a = 0 := by
    constructor
    · intro h
      exact hfixed a h.symm
    · rintro rfl
      simp
  rw [← hR, Matrix.trace_toLin'_eq]
  simp [Matrix.trace, R, hiff]

/-- With one fixed point, the even and odd dimensions are consecutive. -/
theorem finrank_even_eq_succ_finrank_odd
    (hfixed : ∀ a : A, -a = a → a = 0) :
    Module.finrank ℂ (evenSpace (A := A)) = Module.finrank ℂ (oddSpace (A := A)) + 1 := by
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem
    (evenProjector (A := A))).mpr evenProjector_idempotent
  have hm := (LinearMap.isProj_range_iff_isIdempotentElem
    (oddProjector (A := A))).mpr oddProjector_idempotent
  have htp : LinearMap.trace ℂ (A → ℂ) evenProjector =
      (Module.finrank ℂ (evenSpace (A := A)) : ℂ) := hp.trace
  have htm : LinearMap.trace ℂ (A → ℂ) oddProjector =
      (Module.finrank ℂ (oddSpace (A := A)) : ℂ) := hm.trace
  have hdiff : (evenProjector (A := A)) - oddProjector = reflection := by
    apply LinearMap.ext
    intro f
    funext a
    simp only [LinearMap.sub_apply, evenProjector_apply, oddProjector_apply, Pi.sub_apply,
      reflection_apply]
    ring
  have htrace : (Module.finrank ℂ (evenSpace (A := A)) : ℂ) -
      (Module.finrank ℂ (oddSpace (A := A)) : ℂ) = 1 := by
    rw [← htp, ← htm, ← map_sub, hdiff, reflection_trace hfixed]
  have htrace' : (Module.finrank ℂ (evenSpace (A := A)) : ℂ) =
      (Module.finrank ℂ (oddSpace (A := A)) : ℂ) + 1 := by linear_combination htrace
  exact_mod_cast htrace'

omit [DecidableEq A] in
/-- Odd group order rules out a nonzero fixed point of inversion. -/
theorem inversion_fixed_of_odd_card (hodd : Odd (Fintype.card A))
    (a : A) (ha : -a = a) : a = 0 := by
  have htwo : (2 : ℕ) • a = 0 := by
    calc
      2 • a = a + a := two_nsmul a
      _ = -a + a := by rw [ha]
      _ = 0 := neg_add_cancel a
  have hd : addOrderOf a ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr htwo
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · exact False.elim (hodd.not_two_dvd_nat (h2 ▸ (addOrderOf_dvd_card (x := a))))

/-- For a finite abelian group of odd order, the even dimension is one
larger than the odd dimension. -/
theorem finrank_even_eq_succ_finrank_odd_of_odd (hodd : Odd (Fintype.card A)) :
    Module.finrank ℂ (evenSpace (A := A)) = Module.finrank ℂ (oddSpace (A := A)) + 1 :=
  finrank_even_eq_succ_finrank_odd (inversion_fixed_of_odd_card hodd)

/-- A scalar whose determinants on the even and odd spaces are both one
must itself be one; the proof uses their consecutive dimensions. -/
theorem scalar_eq_one_of_even_odd_determinants (c : ℂ)
    (hfixed : ∀ a : A, -a = a → a = 0)
    (he : LinearMap.det (c • (LinearMap.id : evenSpace (A := A) →ₗ[ℂ] evenSpace)) = 1)
    (ho : LinearMap.det (c • (LinearMap.id : oddSpace (A := A) →ₗ[ℂ] oddSpace)) = 1) :
    c = 1 := by
  have he' : c ^ Module.finrank ℂ (evenSpace (A := A)) = 1 := by
    simpa [LinearMap.det_smul, LinearMap.det_id] using he
  have ho' : c ^ Module.finrank ℂ (oddSpace (A := A)) = 1 := by
    simpa [LinearMap.det_smul, LinearMap.det_id] using ho
  rw [finrank_even_eq_succ_finrank_odd hfixed, pow_succ, ho', one_mul] at he'
  exact he'

end Reflection

end

end Langlands.ThetaCongruenceKernel
