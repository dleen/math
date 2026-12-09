import Langlands.CommonSlotBrauer
import Langlands.BrauerMatrixCancellation

/-!
# Finite common-slot tensor products and the Brauer independence criterion

Every tensor relation below is obtained from the explicit common-slot
isomorphism, rather than an assumed bilinear symbol pairing.
-/

namespace Langlands.CommonSlotIndependence

noncomputable section

universe u

open Langlands.CubicSymbolAlgebra Langlands.CommonSlotBrauer
open scoped TensorProduct

variable {F : Type u} [Field F]

/-- Transport the actual presentation along an equality of second slots. -/
def secondSlotCongr (a b c ζ : F) (h : b = c) : Symbol a b ζ ≃ₐ[F] Symbol a c ζ := by
  subst c
  exact AlgEquiv.refl

theorem symbolClass_congr_second [CharZero F] (a b c ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) (h : b = c) :
    symbolClass a b ζ ha hb hζ = symbolClass a c ζ ha hc hζ := by
  subst c
  rfl

/-- A one by one matrix is its single entry. The indices use the same
`Fin.fintype` instance as Mathlib's Brauer-equivalence definition. -/
def oneMatrixEquiv (A : Type u) [Ring A] [Algebra F A] :
    Matrix (Fin 1) (Fin 1) A ≃ₐ[F] A where
  toFun M := M 0 0
  invFun z := Matrix.of fun _ _ => z
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

/-- Pull a matrix factor outside a tensor product. -/
def tensorMatrixEquiv (n : ℕ) (A B : Type u) [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] :
    (A ⊗[F] Matrix (Fin n) (Fin n) B) ≃ₐ[F]
      Matrix (Fin n) (Fin n) (A ⊗[F] B) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[F] A)
    (matrixEquivTensor (Fin n) F B)).trans
      ((Algebra.TensorProduct.assoc F F F A B (Matrix (Fin n) (Fin n) F)).symm.trans
        (matrixEquivTensor (Fin n) F (A ⊗[F] B)).symm)

/-- Combine two successive matrix stabilizations. -/
def nestedMatrixEquiv (n m : ℕ) (A : Type u) [Ring A] [Algebra F A] :
    Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A) ≃ₐ[F]
      Matrix (Fin (n * m)) (Fin (n * m)) A :=
  (Matrix.compAlgEquiv (Fin n) (Fin m) A F).trans
    (Matrix.reindexAlgEquiv F A finProdFinEquiv)

/-- A nonempty, ordered tensor product of actual presented symbols. -/
def tensorTail (a b ζ : F) : List F → AlgCat.{u} F
  | [] => AlgCat.of F (Symbol a b ζ)
  | c :: cs => AlgCat.of F (Symbol a b ζ ⊗[F] tensorTail a c ζ cs)

/-- The empty tensor product is the scalar field. -/
def tensorSymbols (a ζ : F) : List F → AlgCat.{u} F
  | [] => AlgCat.of F F
  | b :: bs => tensorTail a b ζ bs

private theorem prod_ne_zero_of_mem {bs : List F} (hbs : ∀ b ∈ bs, b ≠ 0) :
    bs.prod ≠ 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      exact mul_ne_zero (hbs b (by simp))
        (ih (fun c hc => hbs c (by simp [hc])))

/-- A finite tensor product with a common first slot is a matrix algebra
over the one symbol whose second slot is the product. -/
def tensorTailEquiv [CharZero F] (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (bs : List F) (hbs : ∀ c ∈ bs, c ≠ 0) :
    tensorTail a b ζ bs ≃ₐ[F]
      Matrix (Fin (3 ^ bs.length)) (Fin (3 ^ bs.length)) (Symbol a (b * bs.prod) ζ) := by
  induction bs generalizing b with
  | nil =>
      exact (secondSlotCongr a b (b * ([] : List F).prod) ζ (by simp)).trans
        ((oneMatrixEquiv (F := F) (Symbol a (b * ([] : List F).prod) ζ)).symm.trans
          (Matrix.reindexAlgEquiv F _ (finCongr (by simp))))
  | cons c cs ih =>
      have hc : c ≠ 0 := hbs c (by simp)
      have hcs : ∀ d ∈ cs, d ≠ 0 := fun d hd => hbs d (by simp [hd])
      have hprod : c * cs.prod ≠ 0 := mul_ne_zero hc (prod_ne_zero_of_mem hcs)
      have e := (Algebra.TensorProduct.congr (AlgEquiv.refl : Symbol a b ζ ≃ₐ[F] _)
          (ih c hc hcs)).trans
        ((tensorMatrixEquiv (F := F) (3 ^ cs.length)
          (Symbol a b ζ) (Symbol a (c * cs.prod) ζ)).trans
          (((commonSlotMatrixEquiv a b (c * cs.prod) ζ ha hprod hζ).mapMatrix
            (m := Fin (3 ^ cs.length))).trans
              (nestedMatrixEquiv (F := F) (3 ^ cs.length) 3
                (Symbol a (b * (c * cs.prod)) ζ))))
      exact e.trans (Matrix.reindexAlgEquiv F _ (finCongr (pow_succ 3 cs.length).symm))

/-- The finite common-slot relation for a nonempty tensor, including the
exact size of its matrix factor. -/
def tensorSymbolsEquiv [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (bs : List F) (hne : bs ≠ [])
    (hbs : ∀ c ∈ bs, c ≠ 0) :
    tensorSymbols a ζ bs ≃ₐ[F]
      Matrix (Fin (3 ^ (bs.length - 1))) (Fin (3 ^ (bs.length - 1))) (Symbol a bs.prod ζ) := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs =>
      exact tensorTailEquiv a b ζ ha (hbs b (by simp)) hζ bs
        (fun c hc => hbs c (by simp [hc]))

/-- Transport a stable scalar-matrix splitting of the actual finite tensor
to a stable splitting of its product-slot symbol. -/
def stabilizedProductEquiv [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (bs : List F) (hne : bs ≠ [])
    (hbs : ∀ c ∈ bs, c ≠ 0) {n m : ℕ}
    (e : Matrix (Fin n) (Fin n) (tensorSymbols a ζ bs) ≃ₐ[F]
      Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (n * 3 ^ (bs.length - 1))) (Fin (n * 3 ^ (bs.length - 1)))
      (Symbol a bs.prod ζ) ≃ₐ[F] Matrix (Fin m) (Fin m) F :=
  (nestedMatrixEquiv (F := F) n (3 ^ (bs.length - 1)) (Symbol a bs.prod ζ)).symm.trans
    (((tensorSymbolsEquiv a ζ ha hζ bs hne hbs).symm.mapMatrix).trans e)

/-- Matrix stabilization cannot erase a nonsplit common-product symbol.
The exact rank is supplied by the proved symbol-algebra basis theorem. -/
def productSplitEquivOfStableTensorEquiv [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (bs : List F) (hne : bs ≠ [])
    (hbs : ∀ c ∈ bs, c ≠ 0)
    {n m : ℕ} (hn : 0 < n)
    (e : Matrix (Fin n) (Fin n) (tensorSymbols a ζ bs) ≃ₐ[F]
      Matrix (Fin m) (Fin m) F) :
    Symbol a bs.prod ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  BrauerMatrixCancellation.matrixThreeEquivOfStableEquiv
    (mul_pos hn (pow_pos (by decide) _))
    (stabilizedProductEquiv a ζ ha hζ bs hne hbs e)
    (finrank_eq_nine a bs.prod ζ ha (prod_ne_zero_of_mem hbs) hζ)

/-- The coefficient vector is expanded literally into zero, one or two
copies of each symbol; no group operation is introduced on the quotient. -/
def coefficientSlots {r : ℕ} (b : Fin r → F) (e : Fin r → Fin 3) : List F :=
  (List.finRange r).flatMap (fun i => List.replicate (e i).val (b i))

/-- The common product parameter corresponding to a coefficient vector. -/
def coefficientProduct {r : ℕ} (b : Fin r → F) (e : Fin r → Fin 3) : F :=
  ∏ i, b i ^ (e i).val

theorem coefficientSlots_nonzero {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (e : Fin r → Fin 3) : ∀ c ∈ coefficientSlots b e, c ≠ 0 := by
  intro c hc
  obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
  have hci : c = b i := List.eq_of_mem_replicate hc
  simpa only [hci] using hb i

theorem coefficientSlots_prod {r : ℕ} (b : Fin r → F) (e : Fin r → Fin 3) :
    (coefficientSlots b e).prod = coefficientProduct b e := by
  have h (l : List (Fin r)) :
      (l.flatMap (fun i => List.replicate (e i).val (b i))).prod =
        (l.map (fun i => b i ^ (e i).val)).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
        simp only [List.flatMap_cons, List.prod_append, List.prod_replicate,
          List.map_cons, List.prod_cons, ih]
  rw [coefficientSlots, h, ← List.ofFn_eq_map, List.prod_ofFn]
  rfl

omit [Field F] in
theorem coefficientSlots_eq_nil_iff {r : ℕ} (b : Fin r → F) (e : Fin r → Fin 3) :
    coefficientSlots b e = [] ↔ ∀ i, e i = 0 := by
  constructor
  · intro h i
    have hi := List.flatMap_eq_nil_iff.mp h i (List.mem_finRange i)
    exact Fin.ext ((List.replicate_eq_nil_iff (b i)).mp hi)
  · intro h
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    simp [h i]

theorem coefficientProduct_ne_zero {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (e : Fin r → Fin 3) : coefficientProduct b e ≠ 0 := by
  rw [← coefficientSlots_prod]
  exact prod_ne_zero_of_mem (coefficientSlots_nonzero b hb e)

/-- Two copies realize coefficient two with the literal squared slot. -/
def squareTensorEquiv [CharZero F] (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (Symbol a b ζ ⊗[F] Symbol a b ζ) ≃ₐ[F]
      Matrix (Fin 3) (Fin 3) (Symbol a (b ^ 2) ζ) :=
  (commonSlotMatrixEquiv a b b ζ ha hb hζ).trans
    ((secondSlotCongr a (b * b) (b ^ 2) ζ (pow_two b).symm).mapMatrix)

/-- Coefficients one and two are complementary: the corresponding actual
two-factor tensor is a scalar matrix algebra. -/
def complementaryPowersSplitEquiv [CharZero F] (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (Symbol a b ζ ⊗[F] Symbol a (b ^ 2) ζ) ≃ₐ[F] Matrix (Fin 9) (Fin 9) F :=
  (commonSlotMatrixEquiv a b (b ^ 2) ζ ha (pow_ne_zero 2 hb) hζ).trans
    ((((secondSlotCongr a (b * b ^ 2) (b ^ 3) ζ (pow_succ' b 2).symm).trans
      (secondSlotCubeEquiv a b ζ ha hb hζ)).mapMatrix).trans
        (nestedMatrixEquiv (F := F) 3 3 F))

/-- Three copies of a symbol split as an actual `27 × 27` matrix algebra.
This is the tensor relation underlying its order dividing three. -/
def tripleTensorSplitEquiv [CharZero F] (a b ζ : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    tensorTail a b ζ [b, b] ≃ₐ[F] Matrix (Fin 27) (Fin 27) F := by
  have he : tensorTail a b ζ [b, b] ≃ₐ[F]
      Matrix (Fin 9) (Fin 9) (Symbol a (b ^ 3) ζ) := by
    have e := tensorTailEquiv a b ζ ha hb hζ [b, b] (by simpa using hb)
    have hprod : b * ([b, b] : List F).prod = b ^ 3 := by simp [pow_succ, mul_assoc]
    exact e.trans ((secondSlotCongr a _ _ ζ hprod).mapMatrix)
  exact he.trans (((secondSlotCubeEquiv a b ζ ha hb hζ).mapMatrix
    (m := Fin 9)).trans (nestedMatrixEquiv (F := F) 9 3 F))

/-- The actual finite tensor is central simple. For a nonempty tensor this
follows from its explicit matrix equivalence to the product-slot symbol. -/
def tensorSymbolsCSA [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (bs : List F) (hbs : ∀ c ∈ bs, c ≠ 0) : CSA.{u, u} F := by
  let T := tensorSymbols a ζ bs
  have h : Algebra.IsCentral F T ∧ IsSimpleRing T ∧ FiniteDimensional F T := by
    cases bs with
    | nil =>
        exact ⟨(inferInstance : Algebra.IsCentral F F),
          (inferInstance : IsSimpleRing F), (inferInstance : FiniteDimensional F F)⟩
    | cons b bs =>
        have hprod : (b :: bs).prod ≠ 0 := prod_ne_zero_of_mem hbs
        let C := Symbol a (b :: bs).prod ζ
        let : Algebra.IsCentral F C := symbol_isCentral a _ ζ ha hprod hζ
        let : IsSimpleRing C := symbol_isSimple a _ ζ ha hprod hζ
        let : NeZero (3 ^ bs.length) := ⟨pow_ne_zero _ (by decide)⟩
        let e := tensorSymbolsEquiv a ζ ha hζ (b :: bs) (by simp) hbs
        exact ⟨Algebra.IsCentral.of_algEquiv F _ _ e.symm,
          IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance,
          Module.Finite.equiv e.symm.toLinearEquiv⟩
  letI : Algebra.IsCentral F T := h.1
  letI : IsSimpleRing T := h.2.1
  letI : FiniteDimensional F T := h.2.2
  exact { toAlgCat := T }

/-- The coefficient representatives are actual central simple tensor
products, built from the literal zero, one or two copies. -/
def coefficientTensorCSA [CharZero F] (a ζ : F) (ha : a ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (e : Fin r → Fin 3) : CSA.{u, u} F :=
  tensorSymbolsCSA a ζ ha hζ (coefficientSlots b e) (coefficientSlots_nonzero b hb e)

/-- The class of the actual finite tensor equals the class of its product
symbol, including the empty tensor and product one. -/
theorem tensorSymbols_class_eq_symbolClass [CharZero F] (a ζ : F)
    (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (bs : List F) (hbs : ∀ c ∈ bs, c ≠ 0) :
    (Quotient.mk (Brauer.CSA_Setoid F) (tensorSymbolsCSA a ζ ha hζ bs hbs) : BrauerGroup F) =
      symbolClass a bs.prod ζ ha (prod_ne_zero_of_mem hbs) hζ := by
  apply Quotient.sound
  cases bs with
  | nil =>
      have e := secondSlotCubeEquiv a (1 : F) ζ ha one_ne_zero hζ
      rw [one_pow] at e
      exact ⟨3, 1, by decide, by decide,
        ⟨e.symm.trans (oneMatrixEquiv (Symbol a 1 ζ)).symm⟩⟩
  | cons b bs =>
      exact ⟨1, 3 ^ bs.length, by decide, pow_ne_zero _ (by decide),
        ⟨(oneMatrixEquiv (tensorSymbols a ζ (b :: bs))).trans
          (tensorSymbolsEquiv a ζ ha hζ (b :: bs) (by simp) hbs)⟩⟩

/-- The Brauer class of the literal coefficient tensor is the genuine
symbol class with parameter `∏ bᵢ^eᵢ`. -/
theorem coefficientTensor_class_eq_symbolClass [CharZero F] (a ζ : F)
    (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0) (e : Fin r → Fin 3) :
    (Quotient.mk (Brauer.CSA_Setoid F) (coefficientTensorCSA a ζ ha hζ b hb e) : BrauerGroup F) =
      symbolClass a (coefficientProduct b e) ζ ha (coefficientProduct_ne_zero b hb e) hζ := by
  have h := tensorSymbols_class_eq_symbolClass a ζ ha hζ (coefficientSlots b e)
    (coefficientSlots_nonzero b hb e)
  exact h.trans (symbolClass_congr_second a _ _ ζ ha
    (prod_ne_zero_of_mem (coefficientSlots_nonzero b hb e))
    (coefficientProduct_ne_zero b hb e) hζ (coefficientSlots_prod b e))

/-- For the actual cubic symbol, scalar-field Brauer class and an actual
`3 × 3` splitting are equivalent. The reverse implication uses matrix
cancellation and the proved nine-dimensional basis. -/
theorem symbolClass_eq_field_iff_split [CharZero F] (a b ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    symbolClass a b ζ ha hb hζ = fieldClass F ↔
      Nonempty (Symbol a b ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) := by
  constructor
  · intro h
    obtain ⟨n, m, hn, _, ⟨e⟩⟩ := Quotient.exact h
    exact ⟨BrauerMatrixCancellation.matrixThreeEquivOfStableEquiv
      (Nat.pos_of_ne_zero hn) e (finrank_eq_nine a b ζ ha hb hζ)⟩
  · rintro ⟨e⟩
    exact symbolClass_eq_field_of_matrixEquiv a b ζ ha hb hζ e

/-- The exact finite relation criterion: a coefficient tensor has the
field class precisely when its common-product cubic symbol actually splits. -/
theorem coefficientTensor_class_eq_field_iff_split [CharZero F] (a ζ : F)
    (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0) (e : Fin r → Fin 3) :
    (Quotient.mk (Brauer.CSA_Setoid F) (coefficientTensorCSA a ζ ha hζ b hb e) : BrauerGroup F) =
      fieldClass F ↔ Nonempty (Symbol a (coefficientProduct b e) ζ ≃ₐ[F]
        Matrix (Fin 3) (Fin 3) F) := by
  have hc := coefficientTensor_class_eq_symbolClass a ζ ha hζ b hb e
  have hs := symbolClass_eq_field_iff_split a (coefficientProduct b e) ζ ha
    (coefficientProduct_ne_zero b hb e) hζ
  exact ⟨fun h => hs.mp (hc.symm.trans h), fun h => hc.trans (hs.mpr h)⟩

/-- Package an actual matrix splitting as an actual central simple algebra. -/
def csaOfScalarMatrixEquiv (A : Type u) [Ring A] [Algebra F A]
    (n : ℕ) (hn : 0 < n) (e : A ≃ₐ[F] Matrix (Fin n) (Fin n) F) : CSA F := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI : Algebra.IsCentral F A := Algebra.IsCentral.of_algEquiv F _ _ e.symm
  letI : IsSimpleRing A := IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
  letI : FiniteDimensional F A := Module.Finite.equiv e.symm.toLinearEquiv
  exact { toAlgCat := AlgCat.of F A }

/-- Equality with the scalar-field class follows from the displayed
splitting, using Mathlib's actual matrix-stabilization relation. -/
theorem scalarMatrixEquiv_class_eq_field (A : Type u) [Ring A] [Algebra F A]
    (n : ℕ) (hn : 0 < n) (e : A ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    (Quotient.mk (Brauer.CSA_Setoid F) (csaOfScalarMatrixEquiv A n hn e) : BrauerGroup F) =
      Quotient.mk (Brauer.CSA_Setoid F) (fieldCSA F) := by
  apply Quotient.sound
  exact ⟨1, n, by decide, Nat.ne_of_gt hn, ⟨(oneMatrixEquiv A).trans e⟩⟩

/-- The class of the actual threefold tensor is the field class. -/
theorem tripleTensor_class_eq_field [CharZero F] (a b ζ : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (Quotient.mk (Brauer.CSA_Setoid F)
      (tensorSymbolsCSA a ζ ha hζ [b, b, b] (by simpa using hb)) : BrauerGroup F) =
      Quotient.mk (Brauer.CSA_Setoid F) (fieldCSA F) := by
  apply Quotient.sound
  exact ⟨1, 27, by decide, by decide,
    ⟨(oneMatrixEquiv (tensorSymbols a ζ [b, b, b])).trans
      (tripleTensorSplitEquiv a b ζ ha hb hζ)⟩⟩

/-- Independence of coefficient classes means that only the all-zero
vector has the scalar-field class in the actual Brauer quotient. -/
def CoefficientClassesIndependent {r : ℕ} (T : (Fin r → Fin 3) → CSA.{u, u} F) : Prop :=
  ∀ e, (Quotient.mk (Brauer.CSA_Setoid F) (T e) : BrauerGroup F) =
      Quotient.mk (Brauer.CSA_Setoid F) (fieldCSA F) → ∀ i, e i = 0

/-- A nonsplit-product detector proves independence for actual finite
tensor representatives in Mathlib's Brauer quotient. The common-slot law,
coefficient expansion, exact dimension and cancellation are all proved
above; the stated nonsplitting is the additional mathematical input. -/
theorem quotient_independent_of_nonsplit_products [CharZero F]
    (a ζ : F) (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (T : (Fin r → Fin 3) → CSA.{u, u} F)
    (realizes : ∀ e, T e ≃ₐ[F] tensorSymbols a ζ (coefficientSlots b e))
    (nonsplit : ∀ e, (∃ i, e i ≠ 0) →
      ¬ Nonempty (Symbol a (coefficientProduct b e) ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F)) :
    CoefficientClassesIndependent T := by
  intro e he
  by_contra hzero
  have hnonzero : ∃ i, e i ≠ 0 := not_forall.mp hzero
  have hne : coefficientSlots b e ≠ [] := by
    intro hnil
    exact hzero ((coefficientSlots_eq_nil_iff b e).mp hnil)
  obtain ⟨n, m, hn, _, ⟨stable⟩⟩ := Quotient.exact he
  have eprod : Symbol a (coefficientSlots b e).prod ζ ≃ₐ[F]
      Symbol a (coefficientProduct b e) ζ :=
    secondSlotCongr a _ _ ζ (coefficientSlots_prod b e)
  have split := productSplitEquivOfStableTensorEquiv a ζ ha hζ
    (coefficientSlots b e) hne (coefficientSlots_nonzero b hb e)
    (Nat.pos_of_ne_zero hn) (((realizes e).symm.mapMatrix).trans stable)
  exact nonsplit e hnonzero ⟨eprod.symm.trans split⟩

/-- The independence criterion with the concrete tensor representatives;
its only additional mathematical input is nonsplitting of each nonzero
coefficient product. -/
theorem coefficientTensorClasses_independent_of_nonsplit_products [CharZero F]
    (a ζ : F) (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {r : ℕ} (b : Fin r → F) (hb : ∀ i, b i ≠ 0)
    (nonsplit : ∀ e, (∃ i, e i ≠ 0) →
      ¬ Nonempty (Symbol a (coefficientProduct b e) ζ ≃ₐ[F] Matrix (Fin 3) (Fin 3) F)) :
    CoefficientClassesIndependent (coefficientTensorCSA a ζ ha hζ b hb) :=
  quotient_independent_of_nonsplit_products a ζ ha hζ b hb _
    (fun _ => AlgEquiv.refl) nonsplit

end

end Langlands.CommonSlotIndependence
