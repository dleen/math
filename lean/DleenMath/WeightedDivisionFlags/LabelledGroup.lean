import DleenMath.WeightedDivisionFlags.Path
import DleenMath.WeightedDivisionFlags.Isotropy

/-!
The finite-group model of the labelled family in Paper 17.  The identification
of a native arithmetic joint quotient with this model requires the stated
state-class independence and native presentation; that identification is not
asserted by this file.
-/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

def pathBracket {N : ℕ} (v w : Fin (N + 2) → ZMod 3) : Fin N → ZMod 3 := fun i =>
  v ⟨i.val + 1, by omega⟩ * (w ⟨i.val, by omega⟩ + w ⟨i.val + 2, by omega⟩) -
  w ⟨i.val + 1, by omega⟩ * (v ⟨i.val, by omega⟩ + v ⟨i.val + 2, by omega⟩)

theorem pathBracket_add_left {N : ℕ} (u v w : Fin (N + 2) → ZMod 3) :
    pathBracket (u + v) w = pathBracket u w + pathBracket v w := by
  funext i
  simp only [pathBracket, Pi.add_apply]
  ring

theorem pathBracket_add_right {N : ℕ} (u v w : Fin (N + 2) → ZMod 3) :
    pathBracket u (v + w) = pathBracket u v + pathBracket u w := by
  funext i
  simp only [pathBracket, Pi.add_apply]
  ring

@[simp] theorem pathBracket_self {N : ℕ} (v : Fin (N + 2) → ZMod 3) :
    pathBracket v v = 0 := by funext i; simp [pathBracket]

@[simp] theorem pathBracket_neg_left {N : ℕ} (v w : Fin (N + 2) → ZMod 3) :
    pathBracket (-v) w = -pathBracket v w := by
  funext i
  simp only [pathBracket, Pi.neg_apply]
  ring

@[simp] theorem pathBracket_neg_right {N : ℕ} (v w : Fin (N + 2) → ZMod 3) :
    pathBracket v (-w) = -pathBracket v w := by
  funext i
  simp only [pathBracket, Pi.neg_apply]
  ring

@[simp] theorem pathBracket_zero_left {N : ℕ} (v : Fin (N + 2) → ZMod 3) :
    pathBracket 0 v = 0 := by funext i; simp [pathBracket]

@[simp] theorem pathBracket_zero_right {N : ℕ} (v : Fin (N + 2) → ZMod 3) :
    pathBracket v 0 = 0 := by funext i; simp [pathBracket]

theorem pathBracket_skew {N : ℕ} (v w : Fin (N + 2) → ZMod 3) :
    pathBracket v w = -pathBracket w v := by funext i; simp only [pathBracket, Pi.neg_apply]; ring

@[ext] structure LabelledGroup (N : ℕ) where
  v : Fin (N + 2) → ZMod 3
  z : Fin N → ZMod 3
  deriving DecidableEq, Fintype

namespace LabelledGroup

variable {N : ℕ}

instance : Group (LabelledGroup N) where
  one := ⟨0, 0⟩
  mul g h := ⟨g.v + h.v, g.z + h.z + 2 • pathBracket g.v h.v⟩
  inv g := ⟨-g.v, -g.z⟩
  mul_assoc g h k := by
    apply LabelledGroup.ext
    · exact add_assoc _ _ _
    · change (g.z + h.z + 2 • pathBracket g.v h.v) + k.z +
          2 • pathBracket (g.v + h.v) k.v =
        g.z + (h.z + k.z + 2 • pathBracket h.v k.v) +
          2 • pathBracket g.v (h.v + k.v)
      rw [pathBracket_add_left, pathBracket_add_right, smul_add, smul_add]
      abel
  one_mul g := by
    apply LabelledGroup.ext
    · exact zero_add _
    · change 0 + g.z + 2 • pathBracket 0 g.v = g.z
      simp
  mul_one g := by
    apply LabelledGroup.ext
    · exact add_zero _
    · change g.z + 0 + 2 • pathBracket g.v 0 = g.z
      simp
  inv_mul_cancel g := by
    apply LabelledGroup.ext
    · exact neg_add_cancel _
    · change -g.z + g.z + 2 • pathBracket (-g.v) g.v = 0
      simp

@[simp] theorem mul_v (g h : LabelledGroup N) : (g * h).v = g.v + h.v := rfl
@[simp] theorem mul_z (g h : LabelledGroup N) :
    (g * h).z = g.z + h.z + 2 • pathBracket g.v h.v := rfl
@[simp] theorem inv_v (g : LabelledGroup N) : g⁻¹.v = -g.v := rfl
@[simp] theorem inv_z (g : LabelledGroup N) : g⁻¹.z = -g.z := rfl
@[simp] theorem one_v : (1 : LabelledGroup N).v = 0 := rfl
@[simp] theorem one_z : (1 : LabelledGroup N).z = 0 := rfl

theorem card (N : ℕ) : Fintype.card (LabelledGroup N) = 3 ^ (2 * N + 2) := by
  let e : LabelledGroup N ≃ (Fin (N + 2) → ZMod 3) × (Fin N → ZMod 3) :=
    { toFun := fun g => (g.v, g.z)
      invFun := fun g => ⟨g.1, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_add]
  congr 1
  omega

theorem commutator_formula (g h : LabelledGroup N) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, pathBracket g.v h.v⟩ := by
  apply LabelledGroup.ext
  · simp
  · simp only [mul_z, mul_v, inv_v, inv_z, pathBracket_add_left,
      pathBracket_neg_right, pathBracket_neg_left, pathBracket_self, add_zero, zero_add,
      smul_add, smul_neg]
    rw [pathBracket_skew h.v g.v]
    ext i
    simp only [two_nsmul, Pi.add_apply, Pi.neg_apply]
    have hthree : (3 : ZMod 3) = 0 := by decide
    linear_combination hthree * pathBracket g.v h.v i

/-- The native finite model has exponent three. -/
theorem exponent_three (g : LabelledGroup N) : g ^ 3 = 1 := by
  have hv : g.v + g.v + g.v = 0 := by
    funext i
    change g.v i + g.v i + g.v i = 0
    have h : (3 : ZMod 3) = 0 := by decide
    linear_combination h * g.v i
  have hz : g.z + g.z + g.z = 0 := by
    funext i
    change g.z i + g.z i + g.z i = 0
    have h : (3 : ZMod 3) = 0 := by decide
    linear_combination h * g.z i
  apply LabelledGroup.ext
  · simpa only [pow_succ, pow_zero, one_mul, mul_v, one_v] using hv
  · simpa only [pow_succ, pow_zero, one_mul, mul_v, mul_z,
      pathBracket_self, pathBracket_add_left, smul_zero, zero_add, add_zero, one_z] using hz

/-- The centre coordinates are all the labelled scalar characters together. -/
def CentralFaithful (D : Subgroup (LabelledGroup N)) : Prop :=
  ∀ g ∈ D, g.v = 0 → g = 1

def projectionAddSubgroup (D : Subgroup (LabelledGroup N)) :
    AddSubgroup (Fin (N + 2) → ZMod 3) where
  carrier := {v | ∃ g ∈ D, g.v = v}
  zero_mem' := ⟨1, D.one_mem, rfl⟩
  add_mem' := by
    rintro u v ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, D.mul_mem hg hh, rfl⟩
  neg_mem' := by
    rintro v ⟨g, hg, rfl⟩
    exact ⟨g⁻¹, D.inv_mem hg, rfl⟩

def projectionSpace (D : Subgroup (LabelledGroup N)) :=
  AddSubgroup.toZModSubmodule 3 (projectionAddSubgroup D)

theorem projection_isotropic (D : Subgroup (LabelledGroup N)) (hD : CentralFaithful D)
    (u v : projectionSpace D) : pathBracket u.val v.val = 0 := by
  obtain ⟨g, hg, hgv⟩ := u.property
  obtain ⟨h, hh, hhv⟩ := v.property
  have hmem : g * h * g⁻¹ * h⁻¹ ∈ D := D.mul_mem (D.mul_mem (D.mul_mem hg hh)
    (D.inv_mem hg)) (D.inv_mem hh)
  have he := hD _ hmem (by simp)
  have hz := congrArg LabelledGroup.z he
  rw [commutator_formula] at hz
  simpa only [one_z, ← hgv, ← hhv] using hz

theorem projection_card (D : Subgroup (LabelledGroup N)) (hD : CentralFaithful D) :
    Nat.card D = 3 ^ Module.finrank (ZMod 3) (projectionSpace D) := by
  classical
  let := Fintype.ofFinite (projectionSpace D)
  let f : D → projectionSpace D := fun g => ⟨g.val.v, g.val, g.property, rfl⟩
  have hinj : Function.Injective f := by
    intro g h he
    have hv : g.val.v = h.val.v := congrArg Subtype.val he
    have hz : (h.val⁻¹ * g.val).v = 0 := by simp [hv]
    have hh := hD _ (D.mul_mem (D.inv_mem h.property) g.property) hz
    exact Subtype.ext (inv_mul_eq_one.mp hh).symm
  have hsurj : Function.Surjective f := by
    intro u
    obtain ⟨g, hg, hgu⟩ := u.property
    exact ⟨⟨g, hg⟩, Subtype.ext hgu⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]
  simpa using Module.card_eq_pow_finrank (K := ZMod 3) (V := projectionSpace D)

/-- The unrestricted lower bound of `thm:labelled`(1), in its native finite-group model. -/
theorem faithful_index_lower_bound (hN : 2 ≤ N) (D : Subgroup (LabelledGroup N))
    (hD : CentralFaithful D) : 3 ^ (N + (N + 2) / 2) ≤ D.index := by
  have hdim : Module.finrank (ZMod 3) (projectionSpace D) ≤ (N + 3) / 2 := by
    apply common_isotropic_dimension_bound hN
    intro i hi u v
    exact congrFun (projection_isotropic D hD u v) ⟨i, hi⟩
  have hcard := projection_card D hD
  have hprod := D.index_mul_card
  rw [hcard, Nat.card_eq_fintype_card, card] at hprod
  have hsmall : 3 ^ Module.finrank (ZMod 3) (projectionSpace D) ≤ 3 ^ ((N + 3) / 2) :=
    Nat.pow_le_pow_right (by decide) hdim
  have hmult : 3 ^ (N + (N + 2) / 2) * 3 ^ ((N + 3) / 2) ≤
      D.index * 3 ^ ((N + 3) / 2) := by
    calc
      _ = 3 ^ (2 * N + 2) := by rw [← pow_add]; congr 1; omega
      _ = D.index * 3 ^ Module.finrank (ZMod 3) (projectionSpace D) := hprod.symm
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall
  exact Nat.le_of_mul_le_mul_right hmult (by positivity)

/-- A normal subgroup faithful on all centre coordinates must be trivial. -/
theorem normal_faithful_eq_bot (hN : 2 ≤ N) (D : Subgroup (LabelledGroup N))
    [hNormal : D.Normal] (hD : CentralFaithful D) : D = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have hcomm (h : LabelledGroup N) : pathBracket g.v h.v = 0 := by
    have hmem : g * h * g⁻¹ * h⁻¹ ∈ D := by
      rw [mul_assoc g h g⁻¹, mul_assoc g (h * g⁻¹) h⁻¹]
      exact D.mul_mem hg (hNormal.conj_mem _ (D.inv_mem hg) h)
    have he := hD _ hmem (by simp)
    have hz := congrArg LabelledGroup.z he
    rw [commutator_formula] at hz
    exact hz
  let v : ℕ → ZMod 3 := fun j => if hj : j < N + 2 then g.v ⟨j, hj⟩ else 0
  have hrad : ∀ i < N, ∀ w : ℕ → ZMod 3, pathFlag v w i = 0 := by
    intro i hi w
    let h : LabelledGroup N := ⟨fun j => w j.val, 0⟩
    have he := congrFun (hcomm h) ⟨i, hi⟩
    simpa only [pathBracket, pathFlag, v, h, dite_eq_left (show i < N + 2 by omega),
      dite_eq_left (show i + 1 < N + 2 by omega),
      dite_eq_left (show i + 2 < N + 2 by omega), Pi.zero_apply] using he
  have hz := path_common_radical hN v hrad
  have hv : g.v = 0 := by
    funext j
    simpa only [v, dite_eq_left j.isLt, Pi.zero_apply] using hz j j.isLt
  exact Subgroup.mem_bot.mpr (hD g hg hv)

/-- The Galois (normal-subgroup) minimum in the labelled finite-group model. -/
theorem normal_faithful_index (hN : 2 ≤ N) (D : Subgroup (LabelledGroup N))
    [D.Normal] (hD : CentralFaithful D) : D.index = 3 ^ (2 * N + 2) := by
  rw [normal_faithful_eq_bot hN D hD, Subgroup.index_bot, Nat.card_eq_fintype_card, card]

private theorem even_bracket_zero (u v : Fin (N + 2) → ZMod 3)
    (hu : u ∈ LinearMap.range (evenEmbedding (K := ZMod 3) (N + 2)))
    (hv : v ∈ LinearMap.range (evenEmbedding (K := ZMod 3) (N + 2))) :
    pathBracket u v = 0 := by
  funext i
  exact even_subspace_isotropic i.val i.isLt ⟨u, hu⟩ ⟨v, hv⟩

/-- The even-coordinate, zero-centre polarization attains the unrestricted minimum. -/
def evenPolarization (N : ℕ) : Subgroup (LabelledGroup N) where
  carrier := {g | g.z = 0 ∧ g.v ∈ LinearMap.range (evenEmbedding (K := ZMod 3) (N + 2))}
  one_mem' := ⟨rfl, Submodule.zero_mem _⟩
  mul_mem' := by
    rintro g h ⟨hgz, hgv⟩ ⟨hhz, hhv⟩
    refine ⟨?_, Submodule.add_mem _ hgv hhv⟩
    change g.z + h.z + 2 • pathBracket g.v h.v = 0
    rw [hgz, hhz, even_bracket_zero g.v h.v hgv hhv]
    simp
  inv_mem' := by
    rintro g ⟨hgz, hgv⟩
    refine ⟨?_, Submodule.neg_mem _ hgv⟩
    change -g.z = 0
    rw [hgz, neg_zero]

theorem evenPolarization_faithful (N : ℕ) : CentralFaithful (evenPolarization N) := by
  intro g hg hv
  apply LabelledGroup.ext
  · exact hv
  · exact hg.1

theorem evenPolarization_projection (N : ℕ) :
    projectionSpace (evenPolarization N) =
      LinearMap.range (evenEmbedding (K := ZMod 3) (N + 2)) := by
  ext u
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg.2
  · intro hu
    exact ⟨⟨u, 0⟩, ⟨rfl, hu⟩, rfl⟩

theorem evenPolarization_index (N : ℕ) :
    (evenPolarization N).index = 3 ^ (N + (N + 2) / 2) := by
  have hc := projection_card _ (evenPolarization_faithful N)
  rw [evenPolarization_projection, even_subspace_dimension] at hc
  have hp := (evenPolarization N).index_mul_card
  rw [hc, Nat.card_eq_fintype_card, card] at hp
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ ((N + 2 + 1) / 2))
  rw [hp, ← pow_add]
  congr 1
  omega

/-- Thus the attaining nonnormal action has full normal closure in this model. -/
theorem evenPolarization_core (hN : 2 ≤ N) : (evenPolarization N).normalCore = ⊥ := by
  apply normal_faithful_eq_bot hN
  intro g hg hv
  exact evenPolarization_faithful N g ((evenPolarization N).normalCore_le hg) hv

/-- Exact minimum, including an explicit attaining subgroup, in the labelled model. -/
theorem exact_labelled_minimum (hN : 2 ≤ N) :
    (∃ D : Subgroup (LabelledGroup N), CentralFaithful D ∧
      D.index = 3 ^ (N + (N + 2) / 2)) ∧
    (∀ D : Subgroup (LabelledGroup N), CentralFaithful D →
      3 ^ (N + (N + 2) / 2) ≤ D.index) :=
  ⟨⟨evenPolarization N, evenPolarization_faithful N, evenPolarization_index N⟩,
    faithful_index_lower_bound hN⟩

end LabelledGroup

end DleenMath.WeightedDivisionFlags
