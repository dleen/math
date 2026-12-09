import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-!
# The parity/sign quotient

The action is on global conjugacy classes, with the equivariant map to local
classes. For the Clifford groups, constructing these actions and identifying
their stabilizers requires the Pin cover, orthogonal intertwiner, and
centralizer calculations. The quotient construction below uses those inputs
explicitly and is valid for either choice of target group.
-/

namespace AllRankSpinAcceptability

abbrev Bit := ZMod 2
abbrev ParitySign := Bit × Bit

/-- The two possible determinant/commutator contributions of a sign space. -/
def signContribution (sign : Bit) : ParitySign := (1, sign)

/-- Table 1, with the availability of each sign supplied by the vector calculation. -/
def Allowed (plus minus : Prop) (x : ParitySign) : Prop :=
  (x = (0, 0)) ∨ (plus ∧ x = signContribution 0) ∨
    (minus ∧ x = signContribution 1) ∨ (plus ∧ minus ∧ x = (0, 1))

theorem allowed_iff_generators (plus minus : Prop) (x : ParitySign) :
    Allowed plus minus x ↔
      ∃ a b : Bit, (a ≠ 0 → plus) ∧ (b ≠ 0 → minus) ∧
        x = (a + b, b) := by
  constructor
  · rintro (rfl | ⟨hp, rfl⟩ | ⟨hm, rfl⟩ | ⟨hp, hm, rfl⟩)
    · exact ⟨0, 0, by simp, by simp, by decide⟩
    · exact ⟨1, 0, fun _ => hp, by simp, by decide⟩
    · exact ⟨0, 1, by simp, fun _ => hm, by decide⟩
    · exact ⟨1, 1, fun _ => hp, fun _ => hm, by decide⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    fin_cases a <;> fin_cases b
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr (Or.inl ⟨hb (by change (1 : Bit) ≠ 0; decide), by decide⟩))
    · exact Or.inr (Or.inl ⟨ha (by change (1 : Bit) ≠ 0; decide), by decide⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨ha (by change (1 : Bit) ≠ 0; decide), hb (by change (1 : Bit) ≠ 0; decide), by decide⟩))

theorem allowed_negative_lift (plus minus : Prop) :
    Allowed plus minus (0, 1) ↔ plus ∧ minus := by
  simp [Allowed, signContribution]

theorem allowed_exterior_reflection (plus minus : Prop) :
    Allowed plus minus (1, 0) ↔ plus := by
  simp [Allowed, signContribution]

theorem allowed_negative_reflection (plus minus : Prop) :
    Allowed plus minus (1, 1) ↔ minus := by
  simp [Allowed, signContribution]

section CentralProjection

variable {Γ G V : Type*} [Group Γ] [Group G] [Group V]

/-- The residual twist after aligning vector projections. For GSpin use the
product of vector projection and multiplier as π. When its kernel is the
order-two scalar subgroup, this homomorphism is the sign character. -/
def residualCharacter (π : G →* V) (central : π.ker ≤ Subgroup.center G)
    (r s : Γ →* G) (aligned : ∀ x, π (s x) = π (r x)) : Γ →* π.ker where
  toFun x := ⟨s x * (r x)⁻¹, by simp [MonoidHom.mem_ker, aligned x]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := by
    apply Subtype.ext
    change s (x*y) * (r (x*y))⁻¹ = (s x * (r x)⁻¹) * (s y * (r y)⁻¹)
    have hz : s y * (r y)⁻¹ ∈ π.ker := by simp [MonoidHom.mem_ker, aligned y]
    have hc := Subgroup.mem_center_iff.mp (central hz) ((r x)⁻¹)
    simp only [map_mul, mul_inv_rev]
    calc
      s x * s y * ((r y)⁻¹ * (r x)⁻¹) =
          s x * ((s y * (r y)⁻¹) * (r x)⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [← hc, ← mul_assoc]

theorem residual_character_recovers (π : G →* V) (central : π.ker ≤ Subgroup.center G)
    (r s : Γ →* G) (aligned : ∀ x, π (s x) = π (r x)) (x : Γ) :
    (residualCharacter π central r s aligned x : G) * r x = s x := by
  change s x * (r x)⁻¹ * r x = s x
  rw [inv_mul_cancel_right]

theorem residual_character_unique (π : G →* V) (central : π.ker ≤ Subgroup.center G)
    (r s : Γ →* G) (aligned : ∀ x, π (s x) = π (r x))
    (c : Γ →* π.ker) (twist : ∀ x, (c x : G) * r x = s x) :
    c = residualCharacter π central r s aligned := by
  ext x
  apply mul_right_cancel (b := r x)
  rw [twist, residual_character_recovers]

end CentralProjection

section Action

variable {A X Y : Type*} [CommGroup A] [MulAction A X] [MulAction A Y]

/-- Locally stabilizing parity/sign pairs. -/
def localPairs (f : X → Y) (r : X) : Subgroup A :=
  MulAction.stabilizer A (f r)

/-- Globally stabilizing pairs, regarded as a subgroup of the locally allowed pairs. -/
def globalPairs (f : X → Y) (r : X) : Subgroup (localPairs (A := A) f r) :=
  (MulAction.stabilizer A r).comap (localPairs (A := A) f r).subtype

/-- Identifies the quotient with the full fiber once vector alignment gives transitively
many representatives. The map sends a coset representative to its action on the base point. -/
noncomputable def fiberEquiv
    (f : X → Y) (r : X)
    (equivariant : ∀ (a : A) (x : X), f (a • x) = a • f x)
    (alignment : ∀ x, f x = f r → ∃ a : A, a • r = x) :
    (localPairs (A := A) f r ⧸ globalPairs (A := A) f r) ≃ {x : X // f x = f r} :=
  (MulAction.orbitEquivQuotientStabilizer (localPairs (A := A) f r) r).symm.trans
    (Equiv.subtypeEquivRight fun x => by
      change (∃ a : localPairs (A := A) f r, a • r = x) ↔ f x = f r
      constructor
      · rintro ⟨a, rfl⟩
        exact (equivariant (a : A) r).trans a.property
      · intro hx
        obtain ⟨a, ha⟩ := alignment x hx
        refine ⟨⟨a, ?_⟩, ha⟩
        change a • f r = f r
        rw [← equivariant, ha, hx])

theorem fiberEquiv_apply
    (f : X → Y) (r : X)
    (equivariant : ∀ (a : A) (x : X), f (a • x) = a • f x)
    (alignment : ∀ x, f x = f r → ∃ a : A, a • r = x)
    (a : localPairs (A := A) f r) :
    (fiberEquiv f r equivariant alignment (QuotientGroup.mk a)).val = a • r := by
  exact MulAction.orbitEquivQuotientStabilizer_symm_apply (localPairs (A := A) f r) r a

theorem fiberEquiv_base
    (f : X → Y) (r : X)
    (equivariant : ∀ (a : A) (x : X), f (a • x) = a • f x)
    (alignment : ∀ x, f x = f r → ∃ a : A, a • r = x) :
    (fiberEquiv f r equivariant alignment 1).val = r := by
  change (fiberEquiv f r equivariant alignment (QuotientGroup.mk 1)).val = r
  rw [fiberEquiv_apply, one_smul]

/-- Geometric inputs to the fiber theorem. In the compact case the two
availability predicates mean eigenvalue presence. For actual conjugacy
with reductive closure they mean odd blocks. The block predicate records
the pairs supplied by invariant nondegenerate subspaces. -/
structure FiberTests {Γ : Type*} (f : X → Y) (r : X)
    (evaluatedPair : A → Γ → ParitySign) (plus minus : Γ → Prop)
    (invariantBlockPair : A → Prop) : Prop where
  localTest : ∀ a, f (a • r) = f r ↔
    ∀ γ, Allowed (plus γ) (minus γ) (evaluatedPair a γ)
  globalTest : ∀ a, a • r = r ↔ invariantBlockPair a

theorem stabilizers_from_vector_tests {Γ : Type*} (f : X → Y) (r : X)
    (evaluatedPair : A → Γ → ParitySign) (plus minus : Γ → Prop)
    (invariantBlockPair : A → Prop)
    (test : FiberTests f r evaluatedPair plus minus invariantBlockPair)
    (equivariant : ∀ (a : A) (x : X), f (a • x) = a • f x) (a : A) :
    (a ∈ localPairs (A := A) f r ↔ ∀ γ, Allowed (plus γ) (minus γ) (evaluatedPair a γ)) ∧
    (∀ h : a ∈ localPairs (A := A) f r,
      (⟨a, h⟩ : localPairs (A := A) f r) ∈ globalPairs (A := A) f r ↔
        invariantBlockPair a) := by
  constructor
  · change a • f r = f r ↔ _
    rw [← equivariant]
    exact test.localTest a
  · intro h
    change a • r = r ↔ _
    exact test.globalTest a

end Action

/-- Every coset has a sign-only representative when the full volume contributes
the pure parity generator. The quotient membership hypothesis is the paper's
odd-dimensional volume input. -/
theorem remove_parity {S : Type*} [AddCommGroup S]
    (D : AddSubgroup (Bit × S)) (volume : (1, 0) ∈ D) (b : Bit) (s : S) :
    (b, s) - (0, s) ∈ D := by
  have h : (b, s) - (0, s) = (b, 0) := by ext <;> simp
  rw [h]
  fin_cases b
  · exact D.zero_mem
  · exact volume

end AllRankSpinAcceptability
