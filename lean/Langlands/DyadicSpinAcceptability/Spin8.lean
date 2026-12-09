import Langlands.DyadicSpinAcceptability.Spin8Data

/-!
# Spin(8) local conjugacy and the split order-72 example

The compact-group interface records the fundamental-character theorem and the
Clifford/orthogonal realization. The finite certificates are in `Spin8Data`.
-/

namespace DyadicSpinAcceptability.Spin8

abbrev ComplexEight := Fin 8 → ℂ
def c2neg : C2 := Multiplicative.ofAdd 1

section Partners

variable {Γ G : Type*} [Group Γ] [Group G]

def GloballyConjugate (r s : Γ →* G) : Prop :=
  ∃ u : G, ∀ x, u * r x * u⁻¹ = s x

def LocallyConjugate (r s : Γ →* G) : Prop :=
  ∀ x, IsConj (r x) (s x)

theorem globally_implies_locally {r s : Γ →* G} (h : GloballyConjugate r s) :
    LocallyConjugate r s := by
  obtain ⟨u, hu⟩ := h
  intro x
  exact isConj_iff.2 ⟨u, hu x⟩

abbrev ParitySign (Γ : Type*) [Group Γ] := C2 × (Γ →* C2)

section Quotient
variable {A X Y : Type*} [Group A] [MulAction A X] [MulAction A Y]

def L (f : X → Y) (r : X) : Subgroup A := MulAction.stabilizer A (f r)
def D (f : X → Y) (r : X) : Subgroup (L (A := A) f r) :=
  MulAction.stabilizer (L (A := A) f r) r

omit [MulAction A X] in
theorem mem_L (f : X → Y) (r : X) (p : A) :
    p ∈ L f r ↔ p • f r = f r := Iff.rfl

theorem mem_D (f : X → Y) (r : X) (p : L (A := A) f r) :
    p ∈ D f r ↔ (p : A) • r = r := Iff.rfl

/-- Orbit–stabilizer for a fiber of global classes over a local class.
Exhaustiveness is the transitivity input. -/
noncomputable def partnersEquivQuotient (f : X → Y) (r : X)
    (equivariant : ∀ a : A, ∀ x, f (a • x) = a • f x)
    (exhaustive : ∀ x, f x = f r → ∃ a : A, a • r = x) :
    {x : X // f x = f r} ≃ L (A := A) f r ⧸ D f r := by
  let e : MulAction.orbit (L (A := A) f r) r ≃ {x : X // f x = f r} :=
    Equiv.ofBijective (fun x => ⟨x.1, by
      obtain ⟨a, ha⟩ := x.2
      rw [← ha]
      exact (equivariant a r).trans a.property⟩)
      ⟨fun _ _ h => Subtype.ext (congrArg (fun z : {x : X // f x = f r} => z.val) h), by
        intro x
        obtain ⟨a, ha⟩ := exhaustive x.1 x.2
        have hL : a ∈ L f r := (equivariant a r).symm.trans ((congrArg f ha).trans x.2)
        exact ⟨⟨x, ⟨⟨a, hL⟩, ha⟩⟩, rfl⟩⟩
  exact e.symm.trans (MulAction.orbitEquivQuotientStabilizer _ r)

end Quotient

def globalSetoid (Γ G : Type*) [Group Γ] [Group G] : Setoid (Γ →* G) where
  r := GloballyConjugate
  iseqv := by
    refine ⟨fun r => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro r s ⟨u, hu⟩
      refine ⟨u⁻¹, fun x => ?_⟩
      rw [← hu x]
      group
    · rintro r s t ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨v * u, fun x => ?_⟩
      rw [← hv x, ← hu x]
      group

def localSetoid (Γ G : Type*) [Group Γ] [Group G] : Setoid (Γ →* G) where
  r := LocallyConjugate
  iseqv :=
    ⟨fun _ _ => IsConj.refl _, fun h x => (h x).symm, fun h k x => (h x).trans (k x)⟩

abbrev GlobalClasses (Γ G : Type*) [Group Γ] [Group G] := Quotient (globalSetoid Γ G)
abbrev LocalClasses (Γ G : Type*) [Group Γ] [Group G] := Quotient (localSetoid Γ G)

def forgetGlobal : GlobalClasses Γ G → LocalClasses Γ G :=
  Quotient.map id (fun _ _ h => globally_implies_locally h)

def centralTwist {Z : Type*} [Group Z] (center : Z →* Subgroup.center G)
    (signChar : Γ →* Z) (r : Γ →* G) : Γ →* G where
  toFun x := (center (signChar x) : G) * r x
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, Subgroup.coe_mul]
    have h := Subgroup.mem_center_iff.mp (center (signChar b)).property (r a)
    calc
      _ = (center (signChar a) : G) * ((center (signChar b) : G) * r a) * r b := by simp only [mul_assoc]
      _ = _ := by rw [← h]; simp only [mul_assoc]

/-- Lifts of the same projected morphism differ by a central sign character. -/
theorem sign_of_equal_projection {O : Type*} [Group O]
    (π : G →* O) (sign : C2 →* Subgroup.center G) (hinj : Function.Injective sign)
    (fiber : ∀ g, π g = 1 → ∃ b, (sign b : G) = g)
    (r s : Γ →* G) (hproj : ∀ x, π (r x) = π (s x)) :
    ∃ signChar : Γ →* C2, centralTwist sign signChar r = s := by
  have hex (x : Γ) : ∃ b, s x = (sign b : G) * r x := by
    obtain ⟨b, hb⟩ := fiber (s x * (r x)⁻¹) (by simp [hproj x])
    exact ⟨b, mul_inv_eq_iff_eq_mul.mp hb.symm⟩
  choose b hb using hex
  let signChar : Γ →* C2 :=
    { toFun := b
      map_one' := by
        apply hinj
        apply Subtype.ext
        simpa using (hb 1).symm
      map_mul' := fun x y => by
        apply hinj
        apply Subtype.ext
        have hval : (sign (b (x * y)) : G) * (r x * r y) =
            (sign (b x * b y) : G) * (r x * r y) := by
          have hcomm := Subgroup.mem_center_iff.mp (sign (b y)).property (r x)
          calc
            _ = s (x * y) := by simpa only [map_mul] using (hb (x * y)).symm
            _ = ((sign (b x) : G) * r x) * ((sign (b y) : G) * r y) := by
              rw [map_mul, hb x, hb y]
            _ = _ := by
              simp only [map_mul, Subgroup.coe_mul]
              calc
                _ = (sign (b x) : G) * ((r x * (sign (b y) : G)) * r y) := by
                  simp only [mul_assoc]
                _ = _ := by rw [hcomm]; simp only [mul_assoc]
        exact mul_right_cancel hval }
  exact ⟨signChar, MonoidHom.ext fun x => (hb x).symm⟩

/-- The proper/improper orthogonal intertwiner reduction and the kernel
calculation give the parity–sign normal form. -/
theorem parity_sign_exhaustion {O : Type*} [Group O]
    (π : G →* O) (parity : C2 →* MulAut G)
    (sign : C2 →* Subgroup.center G) (hinj : Function.Injective sign)
    (fiber : ∀ g, π g = 1 → ∃ b, (sign b : G) = g)
    (r s : Γ →* G)
    (intertwiner : ∃ (p : C2) (u : G),
      ∀ x, π (u * parity p (r x) * u⁻¹) = π (s x)) :
    ∃ p : ParitySign Γ, GloballyConjugate
      (centralTwist sign p.2 ((parity p.1).toMonoidHom.comp r)) s := by
  obtain ⟨p,u,hu⟩ := intertwiner
  let v := (parity p).toMonoidHom.comp r
  let w := (MulAut.conj u).toMonoidHom.comp v
  obtain ⟨signChar, hs⟩ := sign_of_equal_projection π sign hinj fiber w s hu
  refine ⟨(p, signChar), u, fun x => ?_⟩
  have he := DFunLike.congr_fun hs x
  change (sign (signChar x) : G) * (u * v x * u⁻¹) = s x at he
  change u * ((sign (signChar x) : G) * v x) * u⁻¹ = s x
  rw [← he, ← mul_assoc, Subgroup.mem_center_iff.mp (sign (signChar x)).property u]
  simp only [mul_assoc]

/-- Compact geometric data for the parity–sign classification. The orbit
exhaustion comes from an orthogonal vector intertwiner and the two spin
lifts. The determinant condition comes from the components of its
orthogonal centralizer and the Clifford volume identity. -/
structure PartnerClassification (Γ G : Type*) [Group Γ] [Group G]
    [MulAction (ParitySign Γ) (GlobalClasses Γ G)]
    [MulAction (ParitySign Γ) (LocalClasses Γ G)] where
  parity : C2 →* MulAut G
  sign : C2 →* Subgroup.center G
  globalFormula : ∀ p : ParitySign Γ, ∀ r : Γ →* G,
    p • Quotient.mk (globalSetoid Γ G) r =
      Quotient.mk (globalSetoid Γ G) (centralTwist sign p.2 ((parity p.1).toMonoidHom.comp r))
  localFormula : ∀ p : ParitySign Γ, ∀ r : Γ →* G,
    p • Quotient.mk (localSetoid Γ G) r =
      Quotient.mk (localSetoid Γ G) (centralTwist sign p.2 ((parity p.1).toMonoidHom.comp r))
  exhausts : ∀ r s : Γ →* G, LocallyConjugate r s → ∃ p : ParitySign Γ,
    GloballyConjugate (centralTwist sign p.2 ((parity p.1).toMonoidHom.comp r)) s
  invariantSubspace : (Γ →* G) → Type*
  dimParity : ∀ r, invariantSubspace r → C2
  determinant : ∀ r, invariantSubspace r → Γ →* C2
  volumeCriterion : ∀ (r : Γ →* G) (p : ParitySign Γ),
    GloballyConjugate (centralTwist sign p.2 ((parity p.1).toMonoidHom.comp r)) r ↔
      ∃ B : invariantSubspace r, (dimParity r B, determinant r B) = p

section
variable [MulAction (ParitySign Γ) (GlobalClasses Γ G)]
    [MulAction (ParitySign Γ) (LocalClasses Γ G)] (m : PartnerClassification Γ G)
include m

/-- Local partners of `r` modulo global conjugacy are parametrized by L(r)/D(r). -/
noncomputable def paritySignQuotient (r : Γ →* G) :
    {s : GlobalClasses Γ G // forgetGlobal s = forgetGlobal (Quotient.mk _ r)} ≃
      L (A := ParitySign Γ) forgetGlobal (Quotient.mk _ r) ⧸ D forgetGlobal (Quotient.mk _ r) := by
  apply partnersEquivQuotient
  · intro p x
    induction x using Quotient.inductionOn with
    | _ r => rw [m.globalFormula]; exact (m.localFormula p r).symm
  · intro x
    induction x using Quotient.inductionOn with
    | _ s =>
      intro h
      have h' : Quotient.mk (localSetoid Γ G) r = Quotient.mk (localSetoid Γ G) s := h.symm
      obtain ⟨a, ha⟩ := m.exhausts r s (Quotient.exact h')
      exact ⟨a, (m.globalFormula a r).trans (Quotient.sound ha)⟩

theorem mem_paritySign_L (r : Γ →* G) (p : ParitySign Γ) :
    p ∈ L forgetGlobal (Quotient.mk _ r) ↔
    LocallyConjugate (centralTwist m.sign p.2 ((m.parity p.1).toMonoidHom.comp r)) r := by
  rw [mem_L]
  change p • Quotient.mk (localSetoid Γ G) r = Quotient.mk (localSetoid Γ G) r ↔ _
  rw [m.localFormula]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem mem_paritySign_D (r : Γ →* G) (p : L (A := ParitySign Γ) forgetGlobal (Quotient.mk _ r)) :
    p ∈ D forgetGlobal (Quotient.mk _ r) ↔
      ∃ B : m.invariantSubspace r, (m.dimParity r B, m.determinant r B) = p.val := by
  rw [mem_D, m.globalFormula, ← m.volumeCriterion]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

end

/-- Core compact character input for type D₄. The fourth fundamental
character is that of the exterior square of the vector representation. -/
structure CompactCharacters (G : Type*) [Group G] where
  vector : Representation ℂ G ComplexEight
  halfPlus : Representation ℂ G ComplexEight
  halfMinus : Representation ℂ G ComplexEight
  exteriorSquare : G → ℂ
  exterior_identity : ∀ g, exteriorSquare g =
    (vector.character g ^ 2 - vector.character (g * g)) / 2
  four_separate : ∀ g h, vector.character g = vector.character h →
    halfPlus.character g = halfPlus.character h →
    halfMinus.character g = halfMinus.character h →
    exteriorSquare g = exteriorSquare h → IsConj g h
  triality : G ≃* G
  triality_vector : ∀ g, vector.character (triality g) = halfPlus.character g
  triality_plus : ∀ g, halfPlus.character (triality g) = halfMinus.character g
  triality_minus : ∀ g, halfMinus.character (triality g) = vector.character g

noncomputable def CompactCharacters.triple (m : CompactCharacters G) (g : G) : ℂ × ℂ × ℂ :=
  (m.vector.character g, m.halfPlus.character g, m.halfMinus.character g)

theorem triality_cycles_characters (m : CompactCharacters G) (g : G) :
    m.triple (m.triality g) =
      (m.halfPlus.character g, m.halfMinus.character g, m.vector.character g) := by
  simp [CompactCharacters.triple, m.triality_vector, m.triality_plus, m.triality_minus]

theorem character_conj {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {g h : G} (hc : IsConj g h) :
    ρ.character g = ρ.character h := by
  obtain ⟨u, rfl⟩ := isConj_iff.1 hc
  exact (ρ.char_conj g u).symm

theorem locallyConjugate_iff_characters (m : CompactCharacters G) (r s : Γ →* G) :
    LocallyConjugate r s ↔ ∀ x, m.triple (r x) = m.triple (s x) := by
  constructor
  · intro h x
    exact Prod.ext (character_conj m.vector (h x))
      (Prod.ext (character_conj m.halfPlus (h x)) (character_conj m.halfMinus (h x)))
  · intro h x
    have hv := congrArg Prod.fst (h x)
    have hv2 := congrArg Prod.fst (h (x * x))
    apply m.four_separate _ _ hv (congrArg (fun t => t.2.1) (h x))
      (congrArg (fun t => t.2.2) (h x))
    change m.vector.character (r (x * x)) = m.vector.character (s (x * x)) at hv2
    rw [map_mul, map_mul] at hv2
    change m.vector.character (r x) = m.vector.character (s x) at hv
    rw [m.exterior_identity, m.exterior_identity, hv, hv2]

/-- The half-angle formulas identify these two zero loci with the two vector
eigenvalue conditions. The actions of the sign and the Pin reflection on
the three characters are recorded separately. -/
structure LocalTests (m : CompactCharacters G) where
  neg : G → G
  reflect : G ≃* G
  hasPlus : G → Prop
  hasMinus : G → Prop
  hasPlus_iff : ∀ g, hasPlus g ↔ m.halfPlus.character g - m.halfMinus.character g = 0
  hasMinus_iff : ∀ g, hasMinus g ↔ m.halfPlus.character g + m.halfMinus.character g = 0
  neg_vector : ∀ g, m.vector.character (neg g) = m.vector.character g
  reflect_vector : ∀ g, m.vector.character (reflect g) = m.vector.character g
  neg_ext : ∀ g, m.exteriorSquare (neg g) = m.exteriorSquare g
  reflect_ext : ∀ g, m.exteriorSquare (reflect g) = m.exteriorSquare g
  neg_plus : ∀ g, m.halfPlus.character (neg g) = -m.halfPlus.character g
  neg_minus : ∀ g, m.halfMinus.character (neg g) = -m.halfMinus.character g
  reflect_plus : ∀ g, m.halfPlus.character (reflect g) = m.halfMinus.character g
  reflect_minus : ∀ g, m.halfMinus.character (reflect g) = m.halfPlus.character g

theorem sign_local_test {m : CompactCharacters G} (t : LocalTests m) (g : G) :
    IsConj g (t.neg g) ↔ t.hasPlus g ∧ t.hasMinus g := by
  rw [t.hasPlus_iff, t.hasMinus_iff]
  constructor
  · intro h
    have hp := character_conj m.halfPlus h
    have hm := character_conj m.halfMinus h
    rw [t.neg_plus] at hp
    rw [t.neg_minus] at hm
    exact ⟨by linear_combination hp / 2 - hm / 2,
      by linear_combination hp / 2 + hm / 2⟩
  · rintro ⟨hp, hm⟩
    apply m.four_separate _ _ (t.neg_vector g).symm _ _ (t.neg_ext g).symm
    · rw [t.neg_plus]; linear_combination hp + hm
    · rw [t.neg_minus]; linear_combination hm - hp

theorem exterior_local_test {m : CompactCharacters G} (t : LocalTests m) (g : G) :
    IsConj g (t.reflect g) ↔ t.hasPlus g := by
  rw [t.hasPlus_iff]
  constructor
  · intro h
    exact sub_eq_zero.mpr ((character_conj m.halfPlus h).trans (t.reflect_plus g))
  · intro h
    have he := sub_eq_zero.mp h
    exact m.four_separate _ _ (t.reflect_vector g).symm
      (he.trans (t.reflect_plus g).symm) (he.symm.trans (t.reflect_minus g).symm)
      (t.reflect_ext g).symm

theorem signed_exterior_local_test {m : CompactCharacters G} (t : LocalTests m) (g : G) :
    IsConj g (t.neg (t.reflect g)) ↔ t.hasMinus g := by
  rw [t.hasMinus_iff]
  constructor
  · intro h
    have he := character_conj m.halfPlus h
    rw [t.neg_plus, t.reflect_plus] at he
    linear_combination he
  · intro h
    apply m.four_separate _ _ _ _ _ _
    · rw [t.neg_vector, t.reflect_vector]
    · rw [t.neg_plus, t.reflect_plus]; linear_combination h
    · rw [t.neg_minus, t.reflect_minus]; linear_combination h
    · rw [t.neg_ext, t.reflect_ext]

end Partners

/-! The interpretation boundary for the exact normalized Clifford rays. -/

inductive SpinRay : Ray → Prop
  | one : SpinRay rayOne
  | subgroup (h : H) : SpinRay (liftRay h)
  | implementer (c : Fin 4) : SpinRay (planeImplementer c)
  | minus : SpinRay rayMinus
  | omega : SpinRay rayOmega
  | collisionLeft : SpinRay collisionA
  | collisionRight : SpinRay collisionB
  | mul {a b} : SpinRay a → SpinRay b → SpinRay (rayMul a b)

noncomputable def coefficientValue (a : Entry) : ℂ :=
  (a.1 : ℂ) + (a.2 : ℂ) * (Real.sqrt 3 : ℝ)

/-- The unit Clifford realization and orthogonal covering data. The Schur
field states the scalar-centralizer consequence of vector irreducibility. -/
structure CliffordModel (G O : Type*) [Group G] [Group O] where
  chars : CompactCharacters G
  tests : LocalTests chars
  eval : Ray → G
  eval_one : eval rayOne = 1
  eval_mul : ∀ a b, SpinRay a → SpinRay b → eval (rayMul a b) = eval a * eval b
  eval_inj : ∀ a b, SpinRay a → SpinRay b → eval a = eval b → a = b
  center : CenterBits →* Subgroup.center G
  center_inj : Function.Injective center
  eval_minus : eval rayMinus = (center (1, c2neg) : G)
  eval_omega : eval rayOmega = (center (c2neg, 1) : G)
  half_value : ∀ r, SpinRay r → ∀ plus : Bool,
    (if plus then chars.halfPlus else chars.halfMinus).character (eval r) =
      8 * coefficientValue (halfNumerator plus r) / (Real.sqrt (rayNorm r : ℝ) : ℝ)
  subgroup_vector : ∀ h, chars.vector.character (eval (liftRay h)) = (vectorTrace h : ℂ)
  signed_axis_vector :
    ∀ r ∈ [collisionA, collisionB, rayMul collisionA collisionA, rayMul collisionB collisionB],
      chars.vector.character (eval r) = coefficientValue (rayVectorTrace r)
  central_zero : ∀ (b : CenterBits) g, chars.triple g = (0,0,0) →
    chars.triple ((center b : G) * g) = (0,0,0)
  project : G →* O
  parity : O →* C2
  proper : ∀ g, parity (project g) = 1
  reflectOrthogonal : O
  improper : parity reflectOrthogonal = c2neg
  reflects : ∀ g, project (tests.reflect g) = reflectOrthogonal * project g * reflectOrthogonal⁻¹
  project_center : ∀ (b : CenterBits), project (center b : G) = project (center (b.1,1) : G)
  scalar_fibers : ∀ g, project g = 1 ∨ project g = project (center (c2neg,1) : G) →
    g ∈ Subgroup.center G
  schur : ∀ (r : H →* G), Representation.IsIrreducible (chars.vector.comp r) →
    ∀ u : O, (∀ h, u * project (r h) * u⁻¹ = project (r h)) →
      u = 1 ∨ u = project (center (c2neg,1) : G)

namespace CliffordModel
variable {G O : Type*} [Group G] [Group O] (m : CliffordModel G O)

private theorem map_mul_of_steps {D : Type*} [Monoid D] (gens : List D)
    (word : D → List D) (product : ∀ a, (word a).prod = a)
    (mem_word : ∀ a, ∀ g ∈ word a, g ∈ gens)
    (f : D → G) (h1 : f 1 = 1)
    (step : ∀ g ∈ gens, ∀ h, f (g * h) = f g * f h) :
    ∀ a b, f (a * b) = f a * f b := by
  have aux (w : List D) (hw : ∀ g ∈ w, g ∈ gens) :
      ∀ b, f (w.prod * b) = f w.prod * f b := by
    induction w with
    | nil => simp [h1]
    | cons g w ih =>
      have hg := hw g (by simp)
      have hw' : ∀ g' ∈ w, g' ∈ gens := fun g' h => hw g' (by simp [h])
      intro b
      simp only [List.prod_cons, mul_assoc, step g hg, ih hw']
  intro a b
  have h := aux (word a) (mem_word a) b
  rwa [product] at h

private theorem hom_eq_on_words {D : Type*} [Monoid D] (gens : List D)
    (word : D → List D) (product : ∀ a, (word a).prod = a)
    (mem_word : ∀ a, ∀ g ∈ word a, g ∈ gens) (r s : D →* G)
    (he : ∀ g ∈ gens, r g = s g) : r = s := by
  have aux (w : List D) (hw : ∀ g ∈ w, g ∈ gens) : r w.prod = s w.prod := by
    induction w with
    | nil => simp
    | cons g t ih =>
      simp only [List.prod_cons, map_mul, he g (hw g (by simp))]
      rw [ih (fun a ha => hw a (by simp [ha]))]
  ext h
  rw [← product h]
  exact aux _ (mem_word h)

private def translationLift : Multiplicative Translations →* G where
  toFun a := m.eval (trRay a)
  map_one' := by change m.eval (liftRay 1) = 1; rw [lift_generators.1, m.eval_one]
  map_mul' := map_mul_of_steps _ trWord trWord_product trWord_mem
    (fun a => m.eval (trRay a))
    (by change m.eval (liftRay 1) = 1; rw [lift_generators.1, m.eval_one])
    fun g hg a => by
      rw [← tr_steps g hg a]
      exact m.eval_mul _ _ (.subgroup _) (.subgroup _)

private def quaternionLift : Q →* G where
  toFun q := m.eval (qRay q)
  map_one' := by change m.eval (liftRay 1) = 1; rw [lift_generators.1, m.eval_one]
  map_mul' := map_mul_of_steps _ qWord qWord_product qWord_mem
    (fun q => m.eval (qRay q))
    (by change m.eval (liftRay 1) = 1; rw [lift_generators.1, m.eval_one])
    fun g hg q => by
      rw [← q_steps g hg q]
      exact m.eval_mul _ _ (.subgroup _) (.subgroup _)

/-- All sign characters on the split subgroup are inflated from the two
quaternion generators modulo the commutator. -/
theorem all_sign_forms (ℓ : H →* C2) : ∃! c : Fin 4, signForm c = ℓ := by
  let code (i j : C2) : Fin 4 := OfNat.ofNat (i.toAdd.val + 2 * j.toAdd.val)
  have hcode : ∀ i j : C2, signForm (code i j) qi = i ∧ signForm (code i j) qj = j := by
    decide +kernel
  have hthree : ∀ z : C2, z ^ 3 = 1 → z = 1 := by decide +kernel
  have ht (x : H) (hx : x ^ 3 = 1) : ℓ x = 1 :=
    hthree _ (by rw [← map_pow, hx, map_one])
  let c := code (ℓ qi) (ℓ qj)
  have hc : signForm c = ℓ := by
    apply hom_eq_on_words generators normalWord normalWord_product normalWord_mem
    intro g hg
    simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · rw [ht tx (by decide +kernel)]
      have h : ∀ d : Fin 4, signForm d tx = 1 := by decide +kernel
      exact h _
    · rw [ht ty (by decide +kernel)]
      have h : ∀ d : Fin 4, signForm d ty = 1 := by decide +kernel
      exact h _
    · exact (hcode (ℓ qi) (ℓ qj)).1
    · exact (hcode (ℓ qi) (ℓ qj)).2
  refine ⟨c, hc, fun d hd => ?_⟩
  have eq := hd.trans hc.symm
  exact signs_distinct d c ⟨DFunLike.congr_fun eq qi, DFunLike.congr_fun eq qj⟩

private theorem lifts_compatible (q : Q) :
    m.translationLift.comp (dualAction q).toMonoidHom =
      (MulAut.conj (m.quaternionLift q)).toMonoidHom.comp m.translationLift := by
  apply hom_eq_on_words [txA, tyA] trWord trWord_product trWord_mem
  intro g hg
  have h := congrArg m.eval (cross_steps g hg q)
  rw [m.eval_mul (qRay q) (trRay g) (.subgroup _) (.subgroup _),
      m.eval_mul (trRay (dualAction q g)) (qRay q) (.subgroup _) (.subgroup _)] at h
  change m.eval (trRay (dualAction q g)) =
    m.eval (qRay q) * m.eval (trRay g) * (m.eval (qRay q))⁻¹
  rw [h, mul_inv_cancel_right]

def inclusion : H →* G := SemidirectProduct.lift m.translationLift m.quaternionLift m.lifts_compatible

theorem inclusion_apply (h : H) : m.inclusion h = m.eval (liftRay h) := by
  change m.eval (trRay h.left) * m.eval (qRay h.right) = _
  rw [← m.eval_mul (trRay h.left) (qRay h.right) (.subgroup _) (.subgroup _), lift_decomposition]

theorem inclusion_injective : Function.Injective m.inclusion := fun a b h =>
  distinct_rays a b (m.eval_inj _ _ (.subgroup a) (.subgroup b) (by
    simpa only [m.inclusion_apply] using h))

theorem inclusion_range_order : Nat.card m.inclusion.range = 72 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective m.inclusion_injective).toEquiv]
  simpa only [Nat.card_eq_fintype_card] using subgroup_order

theorem half_characters (h : H) (plus : Bool) :
    (if plus then m.chars.halfPlus else m.chars.halfMinus).character (m.inclusion h) =
      (halfTrace h : ℂ) := by
  obtain ⟨hv, hb, _, hp, hs, he⟩ := half_trace_certificate h
  have hs' : (Int.sqrt (rayNorm (liftRay h)) : ℝ) *
      (Int.sqrt (rayNorm (liftRay h)) : ℝ) = (rayNorm (liftRay h) : ℝ) := by exact_mod_cast hs
  have hp' : 0 < (Int.sqrt (rayNorm (liftRay h)) : ℝ) := by exact_mod_cast hp
  have hroot : Real.sqrt (rayNorm (liftRay h) : ℝ) = (Int.sqrt (rayNorm (liftRay h)) : ℝ) := by
    rw [← hs', Real.sqrt_mul_self (le_of_lt hp')]
  rw [m.inclusion_apply]
  rw [m.half_value _ (.subgroup h), hroot]
  have hd : ((Int.sqrt (rayNorm (liftRay h)) : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  cases plus <;> simp [halfNumerator, hv, coefficientValue, hb] <;>
    rw [div_eq_iff hd] <;> exact_mod_cast he

theorem inclusion_characters (h : H) :
    m.chars.triple (m.inclusion h) =
      ((vectorTrace h : ℂ), (halfTrace h : ℂ), (halfTrace h : ℂ)) :=
  Prod.ext (by
      change m.chars.vector.character (m.inclusion h) = _
      rw [m.inclusion_apply, m.subgroup_vector])
    (Prod.ext (m.half_characters h true) (m.half_characters h false))

theorem three_values_collision :
    m.chars.triple (m.eval collisionA) = m.chars.triple (m.eval collisionB) ∧
    m.chars.exteriorSquare (m.eval collisionA) = -4 ∧
    m.chars.exteriorSquare (m.eval collisionB) = 0 ∧
    ¬ IsConj (m.eval collisionA) (m.eval collisionB) := by
  obtain ⟨ha, hb, haa, hbb, hap, ham, hbp, hbm⟩ := collision_certificate
  have va := m.signed_axis_vector collisionA (by simp)
  have vb := m.signed_axis_vector collisionB (by simp)
  have vaa := m.signed_axis_vector (rayMul collisionA collisionA) (by simp)
  have vbb := m.signed_axis_vector (rayMul collisionB collisionB) (by simp)
  rw [ha] at va
  rw [hb] at vb
  rw [haa, m.eval_mul _ _ .collisionLeft .collisionLeft] at vaa
  rw [hbb, m.eval_mul _ _ .collisionRight .collisionRight] at vbb
  have pa := m.half_value collisionA .collisionLeft true
  have ma := m.half_value collisionA .collisionLeft false
  have pb := m.half_value collisionB .collisionRight true
  have mb := m.half_value collisionB .collisionRight false
  rw [hap] at pa
  rw [ham] at ma
  rw [hbp] at pb
  rw [hbm] at mb
  simp only [ite_true, Bool.false_eq_true, ite_false] at pa ma pb mb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [CompactCharacters.triple, va, vb, pa, ma, pb, mb, coefficientValue]
  · rw [m.chars.exterior_identity, va, vaa]; norm_num [coefficientValue]
  · rw [m.chars.exterior_identity, vb, vbb]; norm_num [coefficientValue]
  · intro hc
    have hsq : IsConj (m.eval collisionA * m.eval collisionA)
        (m.eval collisionB * m.eval collisionB) := by
      obtain ⟨u, hu⟩ := isConj_iff.1 hc
      refine isConj_iff.2 ⟨u, ?_⟩
      rw [← hu]
      group
    have ht := character_conj m.chars.vector hsq
    rw [vaa, vbb] at ht
    norm_num [coefficientValue] at ht

open scoped MonoidAlgebra

private theorem norm_one_irreducible (ρ : Representation ℂ H ComplexEight)
    (hn : (Nat.card H : ℂ)⁻¹ * ∑ g : H, ρ.character g * ρ.character g⁻¹ = 1) :
    Representation.IsIrreducible ρ := by
  have hc : Nat.card H = 72 := by
    simpa only [Nat.card_eq_fintype_card] using subgroup_order
  have : NeZero (Nat.card H : ℂ) := ⟨by rw [hc]; norm_num⟩
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have hr := ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ
  rw [hn] at hr
  have hd : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    exact_mod_cast hr.symm
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  have : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  refine ⟨?_⟩
  intro p
  obtain ⟨q, hpq⟩ := MonoidAlgebra.Submodule.exists_isCompl p
  let f : Module.End ℂ[H] ρ.asModule := p.projection q hpq
  have hd' : Module.finrank ℂ (Module.End ℂ[H] ρ.asModule) = 1 :=
    (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).toLinearEquiv.finrank_eq.symm.trans hd
  obtain ⟨c, hcf⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (1 : Module.End ℂ[H] ρ.asModule) one_ne_zero).1 hd' f
  have hf : LinearMap.range f = p := Submodule.range_projection hpq
  by_cases hz : c = 0
  · left
    rw [hz, zero_smul] at hcf
    rw [← hf, ← hcf, LinearMap.range_zero]
  · right
    rw [← hf, LinearMap.range_eq_top]
    intro x
    refine ⟨c⁻¹ • x, ?_⟩
    rw [← hcf]
    change c • (c⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

private theorem list_character_sum (f : H → ℤ) :
    characterSquare f = ∑ h : H, f h * f h := by
  have h : allH.toFinset = Finset.univ := by
    ext x
    simp [allH_complete x]
  rw [characterSquare, ← List.sum_toFinset _ allH_nodup, h]

theorem character_inner_products :
    let v := m.chars.vector.comp m.inclusion
    let p := m.chars.halfPlus.comp m.inclusion
    let s := m.chars.halfMinus.comp m.inclusion
    let inner (ρ : Representation ℂ H ComplexEight) :=
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, ρ.character h * ρ.character h⁻¹
    inner v = 1 ∧ inner p = 1 ∧ inner s = 1 := by
  have hc : Nat.card H = 72 := by simpa only [Nat.card_eq_fintype_card] using subgroup_order
  have v (h : H) : Representation.character (m.chars.vector.comp m.inclusion) h = (vectorTrace h : ℂ) :=
    (congrArg m.chars.vector.character (m.inclusion_apply h)).trans (m.subgroup_vector h)
  have p (h : H) : Representation.character (m.chars.halfPlus.comp m.inclusion) h = (halfTrace h : ℂ) :=
    m.half_characters h true
  have s (h : H) : Representation.character (m.chars.halfMinus.comp m.inclusion) h = (halfTrace h : ℂ) :=
    m.half_characters h false
  have vi (h : H) : vectorTrace h⁻¹ = vectorTrace h :=
    congrArg Prod.fst (characters_inverse h)
  have si (h : H) : halfTrace h⁻¹ = halfTrace h :=
    congrArg (fun t => t.2.1) (characters_inverse h)
  have vs : ∑ h : H, (vectorTrace h : ℂ) * (vectorTrace h : ℂ) = 72 := by
    exact_mod_cast (list_character_sum vectorTrace).symm.trans character_sums.1
  have ss : ∑ h : H, (halfTrace h : ℂ) * (halfTrace h : ℂ) = 72 := by
    exact_mod_cast (list_character_sum halfTrace).symm.trans character_sums.2
  dsimp only
  simp only [v, p, s, vi, si, hc, vs, ss]
  norm_num

theorem absolutely_irreducible :
    Representation.IsIrreducible (m.chars.vector.comp m.inclusion) ∧
    Representation.IsIrreducible (m.chars.halfPlus.comp m.inclusion) ∧
    Representation.IsIrreducible (m.chars.halfMinus.comp m.inclusion) := by
  obtain ⟨hv, hp, hm⟩ := m.character_inner_products
  exact ⟨norm_one_irreducible _ hv, norm_one_irreducible _ hp, norm_one_irreducible _ hm⟩

theorem stable_vector_centralizer (u : G)
    (hu : ∀ h, u * m.inclusion h * u⁻¹ = m.inclusion h) :
    u ∈ Subgroup.center G := by
  apply m.scalar_fibers
  apply m.schur m.inclusion m.absolutely_irreducible.1
  intro h
  simpa only [map_mul, map_inv] using congrArg m.project (hu h)

def twist (c l : Fin 4) : H →* G := centralTwist m.center (centerForm c l) m.inclusion

theorem twists_local (c l : Fin 4) : LocallyConjugate m.inclusion (m.twist c l) := by
  apply (locallyConjugate_iff_characters m.chars _ _).2
  intro h
  by_cases hq : h.right = 1
  · have hz : centerForm c l h = 1 := by
      change (form c h.right, form l h.right) = 1
      rw [hq]
      have hform (a : Fin 4) : form a (1 : Q) = 1 := by revert a; decide +kernel
      rw [hform, hform]
      rfl
    change m.chars.triple (m.inclusion h) =
      m.chars.triple ((m.center (centerForm c l h) : G) * m.inclusion h)
    rw [hz, map_one, Subgroup.coe_one, one_mul]
  · have hz : m.chars.triple (m.inclusion h) = (0,0,0) := by
      have ht := character_off_translations h hq
      simpa [traceTriple, m.inclusion_characters] using
        congrArg (fun t : ℤ × ℤ × ℤ => ((t.1 : ℂ), (t.2.1 : ℂ), (t.2.2 : ℂ))) ht
    exact hz.trans (m.central_zero _ _ hz).symm

private theorem generator_twist_value (c l : Fin 4) (g : H) (hg : g ∈ generators) :
    SpinRay (twistRay c l g) ∧ m.eval (twistRay c l g) = m.twist c l g := by
  let b := centerForm c l g
  let a' := if b.1 = 1 then rayOne else rayOmega
  let b' := if b.2 = 1 then rayOne else rayMinus
  have hz : ∀ z : C2, z = 1 ∨ z = c2neg := by decide +kernel
  have ha : SpinRay a' ∧ m.eval a' = (m.center (b.1, 1) : G) := by
    rcases hz b.1 with h | h
    · simp [a', h, SpinRay.one, m.eval_one, show ((1,1) : CenterBits) = 1 from rfl]
    · have hp : c2neg ≠ (1 : C2) := by decide +kernel
      simp [a', h, hp, SpinRay.omega, m.eval_omega]
  have hb : SpinRay b' ∧ m.eval b' = (m.center (1, b.2) : G) := by
    rcases hz b.2 with h | h
    · simp [b', h, SpinRay.one, m.eval_one, show ((1,1) : CenterBits) = 1 from rfl]
    · have hp : c2neg ≠ (1 : C2) := by decide +kernel
      simp [b', h, hp, SpinRay.minus, m.eval_minus]
  have he : twistRay c l g = rayMul b' (rayMul a' (liftRay g)) := by
    by_cases hc : signForm c g = 1 <;> by_cases hl : signForm l g = 1
    · simpa only [twistRay, a', b', b, centerForm, MonoidHom.prod_apply, hc, hl, ite_true]
        using twistRay_product g hg true true
    · simpa only [twistRay, a', b', b, centerForm, MonoidHom.prod_apply, hc, hl, ite_true, Bool.false_eq_true, ite_false]
        using twistRay_product g hg true false
    · simpa only [twistRay, a', b', b, centerForm, MonoidHom.prod_apply, hc, hl, ite_true, Bool.false_eq_true, ite_false]
        using twistRay_product g hg false true
    · simpa only [twistRay, a', b', b, centerForm, MonoidHom.prod_apply, hc, hl, Bool.false_eq_true, ite_false]
        using twistRay_product g hg false false
  rw [he]
  refine ⟨.mul hb.1 (.mul ha.1 (.subgroup g)), ?_⟩
  rw [m.eval_mul _ _ hb.1 (.mul ha.1 (.subgroup g)),
    m.eval_mul _ _ ha.1 (.subgroup g), ha.2, hb.2, ← mul_assoc, ← Subgroup.coe_mul, ← map_mul]
  rw [← m.inclusion_apply]
  change (m.center ((1,b.2) * (b.1,1)) : G) * m.inclusion g = m.twist c l g
  rw [show (1,b.2) * (b.1,1) = b by ext <;> simp]
  rfl

theorem implementer_global (c : Fin 4) :
    ∀ h, m.eval (planeImplementer c) * m.inclusion h * (m.eval (planeImplementer c))⁻¹ =
      m.twist c (implementedSign c) h := by
  let b := m.eval (planeImplementer c)
  have hh := hom_eq_on_words generators normalWord normalWord_product normalWord_mem ((MulAut.conj b).toMonoidHom.comp m.inclusion)
    (m.twist c (implementedSign c)) ?_
  · exact fun h => DFunLike.congr_fun hh h
  · intro g hg
    obtain ⟨hs, hev⟩ := m.generator_twist_value c (implementedSign c) g hg
    have h := congrArg m.eval (implementer_certificate c g hg)
    rw [m.eval_mul _ _ (.implementer _) (.subgroup g),
        m.eval_mul _ _ hs (.implementer _), hev] at h
    change b * m.inclusion g * b⁻¹ = _
    rw [m.inclusion_apply]
    exact (mul_inv_eq_iff_eq_mul).2 h

private theorem projected_twist_independent (c l l' : Fin 4) (h : H) :
    m.project (m.twist c l h) = m.project (m.twist c l' h) := by
  change m.project ((m.center (centerForm c l h) : G) * m.inclusion h) =
    m.project ((m.center (centerForm c l' h) : G) * m.inclusion h)
  simp only [map_mul, m.project_center]
  rfl

theorem central_twist_global_iff (c l : Fin 4) :
    GloballyConjugate m.inclusion (m.twist c l) ↔ l = implementedSign c := by
  constructor
  · rintro ⟨u, hu⟩
    let b := m.eval (planeImplementer c)
    have hb := m.implementer_global c
    have hk (h : H) : m.project (b⁻¹ * u) * m.project (m.inclusion h) *
        (m.project (b⁻¹ * u))⁻¹ = m.project (m.inclusion h) := by
      have e := (congrArg m.project (hu h)).trans
        ((m.projected_twist_independent c l (implementedSign c) h).trans
          (congrArg m.project (hb h)).symm)
      simp only [map_mul, map_inv] at e
      change m.project u * m.project (m.inclusion h) * (m.project u)⁻¹ =
        m.project b * m.project (m.inclusion h) * (m.project b)⁻¹ at e
      simp only [map_mul, map_inv]
      calc
        _ = (m.project b)⁻¹ * (m.project u * m.project (m.inclusion h) * (m.project u)⁻¹) *
            m.project b := by group
        _ = m.project (m.inclusion h) := by rw [e]; group
    have hc := m.scalar_fibers _ (m.schur m.inclusion m.absolutely_irreducible.1 _ hk)
    have he (h : H) : m.twist c l h = m.twist c (implementedSign c) h := by
      rw [← hu h, ← hb h]
      have comm := Subgroup.mem_center_iff.mp hc (m.inclusion h)
      calc
        _ = b * ((b⁻¹ * u) * m.inclusion h * (b⁻¹ * u)⁻¹) * b⁻¹ := by group
        _ = _ := by
          change _ = b * m.inclusion h * b⁻¹
          rw [← comm, mul_inv_cancel_right]
    apply signs_distinct l (implementedSign c)
    have hsign (h : H) : signForm l h = signForm (implementedSign c) h := by
      have ht := he h
      change (m.center (centerForm c l h) : G) * m.inclusion h =
        (m.center (centerForm c (implementedSign c) h) : G) * m.inclusion h at ht
      exact congrArg Prod.snd (m.center_inj (Subtype.ext (mul_right_cancel ht)))
    exact ⟨hsign qi, hsign qj⟩
  · rintro rfl
    exact ⟨_, m.implementer_global c⟩

def exterior : H →* G := m.tests.reflect.toMonoidHom.comp m.inclusion

theorem exterior_local : LocallyConjugate m.inclusion m.exterior := by
  intro h
  apply (exterior_local_test m.tests (m.inclusion h)).2
  rw [m.tests.hasPlus_iff]
  rw [show m.chars.halfPlus.character (m.inclusion h) = (halfTrace h : ℂ) from
        m.half_characters h true,
      show m.chars.halfMinus.character (m.inclusion h) = (halfTrace h : ℂ) from
        m.half_characters h false, sub_self]

theorem exterior_inequivalent_to_central (c l : Fin 4) :
    ¬ GloballyConjugate m.exterior (m.twist c l) := by
  rintro ⟨u, hu⟩
  let b := m.eval (planeImplementer c)
  let a := m.project u * m.reflectOrthogonal
  have hk (h : H) : (m.project b)⁻¹ * a * m.project (m.inclusion h) *
      ((m.project b)⁻¹ * a)⁻¹ = m.project (m.inclusion h) := by
    have he := (congrArg m.project (hu h)).trans
      ((m.projected_twist_independent c l (implementedSign c) h).trans
        (congrArg m.project (m.implementer_global c h)).symm)
    have he' : a * m.project (m.inclusion h) * a⁻¹ =
        m.project b * m.project (m.inclusion h) * (m.project b)⁻¹ := by
      change m.project (u * m.tests.reflect (m.inclusion h) * u⁻¹) = _ at he
      simp only [map_mul, map_inv, m.reflects] at he
      dsimp [a]
      calc
        _ = m.project u * (m.reflectOrthogonal * m.project (m.inclusion h) *
              m.reflectOrthogonal⁻¹) * (m.project u)⁻¹ := by group
        _ = _ := he
    calc
      _ = (m.project b)⁻¹ * (a * m.project (m.inclusion h) * a⁻¹) * m.project b := by group
      _ = _ := by rw [he']; group
  have hpar : m.parity ((m.project b)⁻¹ * a) = c2neg := by
    simp [a, m.proper, m.improper]
  rcases m.schur m.inclusion m.absolutely_irreducible.1 _ hk with e | e
  · rw [e, map_one] at hpar
    exact (by decide +kernel : (1 : C2) ≠ c2neg) hpar
  · rw [e, m.proper] at hpar
    exact (by decide +kernel : (1 : C2) ≠ c2neg) hpar

theorem sign_partner :
    LocallyConjugate m.inclusion (m.twist 0 1) ∧
    ¬ GloballyConjugate m.inclusion (m.twist 0 1) := by
  refine ⟨m.twists_local 0 1, ?_⟩
  rw [m.central_twist_global_iff]
  decide +kernel

theorem surjective_center_partner :
    Function.Surjective (centerForm 1 2) ∧ LocallyConjugate m.inclusion (m.twist 1 2) ∧
    ¬ GloballyConjugate m.inclusion (m.twist 1 2) := by
  refine ⟨selected_center_surjective, m.twists_local 1 2, ?_⟩
  rw [m.central_twist_global_iff]
  decide +kernel

/-- In this choice of witnesses the full-center twist and the sign twist
have globally conjugate target morphisms. Their twist images differ. -/
theorem chosen_central_targets_conjugate :
    GloballyConjugate (m.twist 0 1) (m.twist 1 2) := by
  let b := m.eval (planeImplementer 1)
  refine ⟨b, fun h => ?_⟩
  have hbits : ∀ x : H,
      centerForm 0 1 x * centerForm 1 (implementedSign 1) x = centerForm 1 2 x := by
    decide +kernel
  have hcomm := Subgroup.mem_center_iff.mp (m.center (centerForm 0 1 h)).property b
  change b * ((m.center (centerForm 0 1 h) : G) * m.inclusion h) * b⁻¹ = _
  calc
    _ = (m.center (centerForm 0 1 h) : G) * (b * m.inclusion h * b⁻¹) := by
      rw [← mul_assoc b, hcomm]
      simp only [mul_assoc]
    _ = _ := by
      change (m.center (centerForm 0 1 h) : G) *
        (m.eval (planeImplementer 1) * m.inclusion h * (m.eval (planeImplementer 1))⁻¹) = _
      rw [m.implementer_global]
      change (m.center (centerForm 0 1 h) : G) *
        ((m.center (centerForm 1 (implementedSign 1) h) : G) * m.inclusion h) =
        (m.center (centerForm 1 2 h) : G) * m.inclusion h
      rw [← mul_assoc, ← Subgroup.coe_mul, ← map_mul, hbits]

theorem exterior_partner :
    LocallyConjugate m.inclusion m.exterior ∧
    ¬ GloballyConjugate m.inclusion m.exterior := by
  refine ⟨m.exterior_local, ?_⟩
  rintro ⟨u, hu⟩
  apply m.exterior_inequivalent_to_central 0 0
  refine ⟨u⁻¹, fun h => ?_⟩
  have hc : ∀ g : H, centerForm 0 0 g = 1 := by decide +kernel
  change u⁻¹ * m.exterior h * (u⁻¹)⁻¹ =
    (m.center (centerForm 0 0 h) : G) * m.inclusion h
  rw [← hu, hc, map_one, Subgroup.coe_one, one_mul]
  group

end CliffordModel
end DyadicSpinAcceptability.Spin8
