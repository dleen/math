import Langlands.CommonSlotIndependence
import Langlands.CubicNonSplit
import Langlands.BrauerResidueDesign
import Langlands.BrauerSteeredTrajectory

/-!
# Actual common-slot tensor independence from a diagonal local panel

The coefficient vectors use literal zero, one, or two copies of each
presented cubic symbol.  The local inputs are embeddings into `ℚ_p`,
integral lifts of the second slots, and their actual residues.  Matrix
splittings are transported along field homomorphisms by mapping the two
generator matrices entrywise.  Thus localization and matrix cancellation
are proved operations, not extra hypotheses on a symbol pairing.

Mathlib currently provides the Brauer quotient without group operations.
The independence conclusion is its exact tensor formulation: each nonzero
vector in `{0,1,2}^r` gives a literal tensor word whose class is not the
field class and which stays nonsplit after every positive-size matrix
stabilization. The checked threefold-tensor splitting in
`CommonSlotIndependence` gives tensor order dividing three for each factor.
Under the usual tensor-product addition on the Brauer group these are
precisely the equations defining linear independence over `𝔽₃`.
-/

namespace Langlands.BrauerDelayedRank

noncomputable section

universe u v

open CubicSymbolAlgebra CommonSlotIndependence

abbrev Mat (F : Type*) := Matrix (Fin 3) (Fin 3) F

section Transport

variable {F : Type u} {K : Type v} [Field F] [Field K]

theorem map_middleA (f : F →+* K) (x : F) :
    f (BrauerReturn.middleA x) = BrauerReturn.middleA (f x) := by
  simp [BrauerReturn.middleA, map_ofNat]

theorem map_middleB (f : F →+* K) (x : F) :
    f (BrauerReturn.middleB x) = BrauerReturn.middleB (f x) := by
  simp [BrauerReturn.middleB, map_ofNat]

theorem mapMatrix_smul (f : F →+* K) (s : F) (M : Mat F) :
    f.mapMatrix (s • M) = f s • f.mapMatrix M := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]

theorem mapMatrix_algebraMap (f : F →+* K) (s : F) :
    f.mapMatrix (algebraMap F (Mat F) s) = algebraMap K (Mat K) (f s) := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp_all

/-- Base change of a split symbol, at the level of its actual generator matrices. -/
def splitTransportHom (f : F →+* K) (a b ζ : F)
    (e : Symbol a b ζ ≃ₐ[F] Mat F) :
    Symbol (f a) (f b) (f ζ) →ₐ[K] Mat K :=
  CubicSymbolAlgebra.lift (f a) (f b) (f ζ)
    (f.mapMatrix (e (x a b ζ))) (f.mapMatrix (e (y a b ζ)))
    (by
      have h := congrArg (fun z : Symbol a b ζ => f.mapMatrix (e z)) (x_cube a b ζ)
      simpa only [map_pow, e.commutes, mapMatrix_algebraMap] using h)
    (by
      have h := congrArg (fun z : Symbol a b ζ => f.mapMatrix (e z)) (y_cube a b ζ)
      simpa only [map_pow, e.commutes, mapMatrix_algebraMap] using h)
    (by
      have h := congrArg (fun z : Symbol a b ζ => f.mapMatrix (e z)) (y_mul_x a b ζ)
      simpa only [map_mul, map_smul, mapMatrix_smul] using h)

/-- A splitting over the source field induces a genuine splitting of the
mapped symbol over the target field. Simplicity and exact dimension make
the mapped generator representation an isomorphism. -/
def splitTransportEquiv [CharZero K] (f : F →+* K) (a b ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (e : Symbol a b ζ ≃ₐ[F] Mat F) :
    Symbol (f a) (f b) (f ζ) ≃ₐ[K] Mat K := by
  have haK : f a ≠ 0 := (map_ne_zero f).mpr ha
  have hbK : f b ≠ 0 := (map_ne_zero f).mpr hb
  have hζK : (f ζ) ^ 2 + f ζ + 1 = 0 := by simpa using congrArg f hζ
  letI : IsSimpleRing (Symbol (f a) (f b) (f ζ)) :=
    symbol_isSimple _ _ _ haK hbK hζK
  let φ := splitTransportHom f a b ζ e
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hdim : Module.finrank K (Symbol (f a) (f b) (f ζ)) = Module.finrank K (Mat K) := by
    rw [finrank_eq_nine _ _ _ haK hbK hζK]
    simp [Mat, Module.finrank_matrix]
  exact AlgEquiv.ofBijective φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) hdim).mp hinj⟩

end Transport

section LocalPanel

variable {F : Type u} [Field F] {r : ℕ}

/-- Concrete local data for a finite identity matrix of cubic residue tests.
Each row has its own prime and embedding. Off-diagonal entries reduce to
one; diagonal entries are noncubes. -/
structure DiagonalLocalPanel (a : F) (b : Fin r → F) (p : Fin r → ℕ)
    [∀ i, Fact (Nat.Prime (p i))] where
  embedding : (i : Fin r) → F →+* ℚ_[p i]
  unitLift : (i j : Fin r) → ℤ_[p i]
  map_slot : ∀ i j, (unitLift i j : ℚ_[p i]) = embedding i (b j)
  valuation_first : ∀ i, (embedding i a).valuation = 1
  diagonal : ∀ i, ∀ c : ZMod (p i), c ^ 3 ≠ PadicInt.toZMod (unitLift i i)
  off_diagonal : ∀ i j, i ≠ j → PadicInt.toZMod (unitLift i j) = 1

variable {a : F} {b : Fin r → F} {p : Fin r → ℕ} [∀ i, Fact (Nat.Prime (p i))]

theorem DiagonalLocalPanel.residue_ne_zero (D : DiagonalLocalPanel a b p) (i j : Fin r) :
    PadicInt.toZMod (D.unitLift i j) ≠ 0 := by
  by_cases hij : i = j
  · subst j
    exact BrauerResidueDesign.Noncube.ne_zero (D.diagonal i)
  · rw [D.off_diagonal i j hij]
    exact one_ne_zero

theorem DiagonalLocalPanel.isUnit (D : DiagonalLocalPanel a b p) (i j : Fin r) :
    IsUnit (D.unitLift i j) :=
  CubicLocalObstruction.isUnit_of_residue_ne_zero (p i) (D.unitLift i j)
    (D.residue_ne_zero i j)

theorem DiagonalLocalPanel.slot_ne_zero (D : DiagonalLocalPanel a b p) (j : Fin r) :
    b j ≠ 0 := by
  intro hzero
  have hunit : D.unitLift j j ≠ 0 := by
    intro h
    exact D.residue_ne_zero j j (by simp [h])
  have hmap : (D.unitLift j j : ℚ_[p j]) = 0 := by
    rw [D.map_slot, hzero, map_zero]
  exact hunit (PadicInt.coe_eq_zero.mp hmap)

/-- The integral local representative of an arbitrary coefficient product. -/
def localProduct (D : DiagonalLocalPanel a b p) (e : Fin r → Fin 3) (i : Fin r) : ℤ_[p i] :=
  ∏ j, D.unitLift i j ^ (e j).val

theorem localProduct_residue (D : DiagonalLocalPanel a b p)
    (e : Fin r → Fin 3) (i : Fin r) :
    PadicInt.toZMod (localProduct D e i) =
      PadicInt.toZMod (D.unitLift i i) ^ (e i).val := by
  classical
  simp only [localProduct, map_prod, map_pow]
  apply Finset.prod_eq_single i
  · intro j _ hji
    rw [D.off_diagonal i j hji.symm, one_pow]
  · simp

theorem localProduct_noncube (D : DiagonalLocalPanel a b p)
    (e : Fin r → Fin 3) (i : Fin r) (hi : e i ≠ 0) :
    ∀ c : ZMod (p i), c ^ 3 ≠ PadicInt.toZMod (localProduct D e i) := by
  rw [localProduct_residue]
  have hne : (e i).val ≠ 0 := by
    intro h
    exact hi (Fin.ext h)
  have hv : (e i).val = 1 ∨ (e i).val = 2 := by
    have := (e i).isLt
    omega
  rcases hv with h | h
  · simpa [h] using D.diagonal i
  · simpa [h] using CubicLocalObstruction.square_noncube _ (D.diagonal i)

theorem localProduct_coe (D : DiagonalLocalPanel a b p)
    (e : Fin r → Fin 3) (i : Fin r) :
    (localProduct D e i : ℚ_[p i]) = D.embedding i (coefficientProduct b e) := by
  change PadicInt.Coe.ringHom (∏ j, D.unitLift i j ^ (e j).val) = _
  simp only [coefficientProduct, map_prod, map_pow]
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun z : ℚ_[p i] => z ^ (e j).val) (D.map_slot i j)

theorem mapped_product_not_split (D : DiagonalLocalPanel a b p) (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (e : Fin r → Fin 3) (i : Fin r) (hi : e i ≠ 0) :
    ¬ Nonempty (Symbol (D.embedding i a) (D.embedding i (coefficientProduct b e))
      (D.embedding i ζ) ≃ₐ[ℚ_[p i]] Mat (ℚ_[p i])) := by
  have hζK : (D.embedding i ζ) ^ 2 + D.embedding i ζ + 1 = 0 := by
    simpa using congrArg (D.embedding i) hζ
  have h := CubicNonSplit.padic_commonSlot_not_split (p i) (localProduct D e i)
    (localProduct_noncube D e i hi) (D.embedding i a) (D.embedding i ζ)
    (D.valuation_first i) hζK
  rw [← localProduct_coe D e i]
  exact h

/-- A nonzero coefficient vector has a nonsplit actual common-product
symbol over the original field. -/
theorem product_not_split (D : DiagonalLocalPanel a b p) (ha : a ≠ 0) (ζ : F)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (e : Fin r → Fin 3) (he : ∃ i, e i ≠ 0) :
    ¬ Nonempty (Symbol a (coefficientProduct b e) ζ ≃ₐ[F] Mat F) := by
  obtain ⟨i, hi⟩ := he
  rintro ⟨split⟩
  exact mapped_product_not_split D ζ hζ e i hi
    ⟨splitTransportEquiv (D.embedding i) a (coefficientProduct b e) ζ ha
      (coefficientProduct_ne_zero b D.slot_ne_zero e) hζ split⟩

theorem DiagonalLocalPanel.first_ne_zero (D : DiagonalLocalPanel a b p) (i : Fin r) :
    a ≠ 0 := by
  intro hzero
  have h := D.valuation_first i
  simp [hzero] at h

/-- Every nonzero coefficient product has a genuinely nontrivial class in
Mathlib's matrix-stabilization quotient. -/
theorem productClass_ne_field [CharZero F] (D : DiagonalLocalPanel a b p)
    (ha : a ≠ 0) (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (e : Fin r → Fin 3) (he : ∃ i, e i ≠ 0) :
    symbolClass a (coefficientProduct b e) ζ ha
      (coefficientProduct_ne_zero b D.slot_ne_zero e) hζ ≠ fieldClass F :=
  CubicNonSplit.symbolClass_ne_field_of_not_split _ _ _ ha
    (coefficientProduct_ne_zero b D.slot_ne_zero e) hζ
    (product_not_split D ha ζ hζ e he)

/-- The literal tensor representative of any nonzero coefficient vector
has nontrivial actual Brauer class. -/
theorem coefficientTensorClass_ne_field [CharZero F] (D : DiagonalLocalPanel a b p)
    (ha : a ≠ 0) (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (e : Fin r → Fin 3) (he : ∃ i, e i ≠ 0) :
    (Quotient.mk (Brauer.CSA_Setoid F)
      (coefficientTensorCSA a ζ ha hζ b D.slot_ne_zero e) : BrauerGroup F) ≠ fieldClass F := by
  rw [coefficientTensor_class_eq_symbolClass]
  exact productClass_ne_field D ha ζ hζ e he

/-- The diagonal p-adic panel gives independence of the actual cubic
symbol classes, with every coefficient tensor constructed concretely. -/
theorem coefficientTensorClasses_independent [CharZero F] (D : DiagonalLocalPanel a b p)
    (ha : a ≠ 0) (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    CoefficientClassesIndependent (coefficientTensorCSA a ζ ha hζ b D.slot_ne_zero) := by
  intro e he
  by_contra hnonzero
  exact coefficientTensorClass_ne_field D ha ζ hζ e (not_forall.mp hnonzero) he

/-- No positive-size matrix stabilization of a nonzero coefficient tensor
can be a scalar matrix algebra. -/
theorem coefficientTensor_not_stably_split [CharZero F] (D : DiagonalLocalPanel a b p)
    (ha : a ≠ 0) (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (e : Fin r → Fin 3) (he : ∃ i, e i ≠ 0) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ¬ Nonempty (Matrix (Fin n) (Fin n) (tensorSymbols a ζ (coefficientSlots b e)) ≃ₐ[F]
      Matrix (Fin m) (Fin m) F) := by
  rintro ⟨split⟩
  apply coefficientTensorClass_ne_field D ha ζ hζ e he
  exact Quotient.sound ⟨n, m, Nat.ne_of_gt hn, Nat.ne_of_gt hm, ⟨split⟩⟩

end LocalPanel

/-- The first literal middle-coordinate charge on an actual shortcut orbit. -/
def firstCharge (F : Type u) [Field F] (n : ℕ) : F :=
  BrauerReturn.middleA (Collatz.shortcutStep n : F)

/-- The delayed literal charges at selected actual middle-state clocks. -/
def delayedCharges (F : Type u) [Field F] {r : ℕ} (n : ℕ) (clocks : Fin r → ℕ) : Fin r → F :=
  fun i => BrauerReturn.middleB ((Collatz.shortcutStep^[clocks i]) n : F)

theorem firstCharge_ne_zero (F : Type u) [Field F] [CharZero F] (n : ℕ) :
    firstCharge F n ≠ 0 := by
  unfold firstCharge BrauerReturn.middleA
  apply div_ne_zero
  · exact_mod_cast (show Collatz.shortcutStep n + 1 ≠ 0 by omega)
  · exact_mod_cast (show Collatz.shortcutStep n + 5 ≠ 0 by omega)

theorem delayedCharges_ne_zero (F : Type u) [Field F] [CharZero F]
    {r : ℕ} (n : ℕ) (clocks : Fin r → ℕ) (i : Fin r) :
    delayedCharges F n clocks i ≠ 0 := by
  unfold delayedCharges BrauerReturn.middleB
  apply div_ne_zero
  · apply mul_ne_zero (by norm_num)
    exact_mod_cast (show (Collatz.shortcutStep^[clocks i]) n + 10 ≠ 0 by omega)
  · exact_mod_cast (show 3 * (Collatz.shortcutStep^[clocks i]) n + 1 ≠ 0 by omega)

section TerminalPanels

open BrauerSteeredTrajectory

variable (F : Type u) [Field F] [CharZero F] {r : ℕ} {p : Fin r → ℕ}
    [∀ i, Fact (Nat.Prime (p i))] {c E s : ℕ} {gaps : List (List Bool)}
    {clocks : Fin r → ℕ}

/-- The concrete terminating itinerary supplies every local hypothesis for
the literal delayed charges over any field admitting the selected embeddings. -/
def primePanelLocalData
    (D : PrimePanelRealization p (fun i => ({i} : Set (Fin r))) c gaps clocks E s)
    (embedding : (i : Fin r) → F →+* ℚ_[p i]) :
    DiagonalLocalPanel (firstCharge F D.source) (delayedCharges F D.source clocks) p := by
  let u := Classical.choose D.diagonal_local_lifts
  have hspec := Classical.choose_spec D.diagonal_local_lifts
  have hval := hspec.2.1
  have hdiag := hspec.2.2.1
  have hoff := hspec.2.2.2
  exact {
    embedding := embedding
    unitLift := u
    map_slot := fun i j => by
      simpa only [delayedCharges, map_middleB, map_natCast] using hval i j
    valuation_first := fun i => by
      simpa only [firstCharge, map_middleA, map_natCast] using D.initial_valuation i
    diagonal := hdiag
    off_diagonal := hoff
  }

/-- One actual terminating trajectory, its literal selected clocks, the
concrete local tests, and independence in Mathlib's actual Brauer quotient. -/
structure IndependentPrimePanel (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : Fin r → ℕ) [∀ i, Fact (Nat.Prime (p i))]
    (c : ℕ) (gaps : List (List Bool)) (clocks : Fin r → ℕ) (E s : ℕ)
    extends PrimePanelRealization p (fun i => ({i} : Set (Fin r))) c gaps clocks E s where
  local_data : DiagonalLocalPanel (firstCharge F source) (delayedCharges F source clocks) p
  independent : CoefficientClassesIndependent
    (coefficientTensorCSA (firstCharge F source) ζ (firstCharge_ne_zero F source) hζ
      (delayedCharges F source clocks) (delayedCharges_ne_zero F source clocks))

/-- Attach the proved algebraic rank theorem to an actual steered trajectory. -/
def independentPrimePanelOfRealization (ζ : F) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (D : PrimePanelRealization p (fun i => ({i} : Set (Fin r))) c gaps clocks E s)
    (embedding : (i : Fin r) → F →+* ℚ_[p i]) :
    IndependentPrimePanel F ζ hζ p c gaps clocks E s := by
  let P := primePanelLocalData F D embedding
  exact {
    toPrimePanelRealization := D
    local_data := P
    independent := coefficientTensorClasses_independent P (firstCharge_ne_zero F D.source) ζ hζ
  }

end TerminalPanels

/-- For every finite number field containing the specified cubic root of
unity and every requested rank, a uniform family of complete terminating
trajectories has that many independent actual delayed symbol classes.
The selected clocks are fixed across the arbitrarily high terminal family. -/
theorem number_field_delayed_rank_family (L : Type u) [Field L] [CharZero L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (r : ℕ) :
    ∃ (p : Fin r → ℕ) (hp : ∀ i, Nat.Prime (p i)), Function.Injective p ∧
      (∀ i, 29 < p i ∧ p i % 3 = 1) ∧
      (letI : ∀ i, Fact (Nat.Prime (p i)) := fun i => ⟨hp i⟩
       ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ, ∃ E : ℕ,
         StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
         ∀ s : ℕ, E + 2 ≤ s →
           Nonempty (IndependentPrimePanel L ζ hζ p c gaps clocks E s)) := by
  classical
  obtain ⟨p, hp, hinj, hgood, hfamily⟩ :=
    BrauerSteeredTrajectory.number_field_panel_terminal_family L ζ
      (CubicSymbolAlgebra.primitiveRoot_three ζ hζ) r r (fun i => ({i} : Set (Fin r)))
  let : ∀ i, Fact (Nat.Prime (p i)) := fun i => ⟨hp i⟩
  let embedding : (i : Fin r) → L →+* ℚ_[p i] :=
    fun i => (Classical.choice ((hgood i).2.2)).toRingHom
  obtain ⟨c, gaps, clocks, E, hstrict, hpos, hfamily⟩ := hfamily
  refine ⟨p, hp, hinj, fun i => ⟨(hgood i).1, (hgood i).2.1⟩,
    c, gaps, clocks, E, hstrict, hpos, ?_⟩
  intro s hs
  obtain ⟨D⟩ := hfamily s hs
  exact ⟨independentPrimePanelOfRealization L ζ hζ D embedding⟩

end

end Langlands.BrauerDelayedRank
