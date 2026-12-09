import Langlands.JointOrbitAlgebra
import Langlands.JointTaylorSplitting

/-!
# All Laurent-valued models of the positive shortcut graph

Any two graph models differ by an element in every Frobenius image, hence by a
constant bit. The edge equation forces that bit to be constant along each
shortcut component. Conversely every such bit function shifts the actual model
to a graph model. These are abstract algebraic models; no continuity assertion
about the Laurent completion is made.
-/

open scoped RatFunc LaurentSeries

namespace Langlands.JointModelSymmetry

open Langlands.History Langlands.JointOrbitAlgebra

local instance : CharP Laurent 2 :=
  charP_of_injective_ringHom (algebraMap F₂ Laurent).injective 2

/-- Bits constant along every positive shortcut edge form an additive subgroup. -/
def edgeBitsSubgroup : AddSubgroup (Positive → F₂) where
  carrier := {b | ∀ n, b (next n) = b n}
  zero_mem' := by intro n; rfl
  add_mem' hb hc := by intro n; simp only [Pi.add_apply, hb n, hc n]
  neg_mem' hb := by intro n; simp only [Pi.neg_apply, hb n]

abbrev EdgeBits := ↥edgeBitsSubgroup

instance : CoeFun EdgeBits (fun _ => Positive → F₂) := ⟨fun b => b.val⟩

@[simp] theorem edgeBits_zero_apply (n : Positive) : (0 : EdgeBits) n = 0 := rfl

@[simp] theorem edgeBits_add_apply (b c : EdgeBits) (n : Positive) :
    (b + c) n = b n + c n := rfl

@[simp] theorem edgeBits_neg_apply (b : EdgeBits) (n : Positive) : (-b) n = -(b n) := rfl

theorem edgeBits_ext {b c : EdgeBits} (h : ∀ n, b n = c n) : b = c :=
  Subtype.ext (funext h)

theorem edgeBits_next (b : EdgeBits) (n : Positive) : b (next n) = b n := b.property n

/-- Constant bit functions include the zero and global-one shifts. -/
def constantBits (c : F₂) : EdgeBits := ⟨fun _ => c, fun _ => rfl⟩

@[simp] theorem constantBits_apply (c : F₂) (n : Positive) : constantBits c n = c := rfl

theorem edgeBits_advance (b : EdgeBits) (n : Positive) (t : ℕ) : b (advance n t) = b n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance_succ, edgeBits_next, ih]

/-- Bit functions are constant on actual orbit-meeting components. -/
theorem edgeBits_of_meet (b : EdgeBits) (n m : Positive)
    (h : HistoryDetector.Meet n.val m.val) : b n = b m := by
  obtain ⟨i, j, hij⟩ := h
  have ha : advance n i = advance m j := Subtype.ext hij
  calc
    b n = b (advance n i) := (edgeBits_advance b n i).symm
    _ = b (advance m j) := congrArg b ha
    _ = b m := edgeBits_advance b m j

private theorem constant_sq (c : F₂) :
    (algebraMap F₂ Laurent c) ^ 2 = algebraMap F₂ Laurent c := by
  rw [← map_pow, ZMod.pow_card]

/-- Shifting the actual histories by a componentwise constant bit gives a model. -/
noncomputable def shiftModel (b : EdgeBits) : EdgeModel Laurent where
  lookup n := actualModel.lookup n + algebraMap F₂ Laurent (b n)
  step n := by
    rw [actualModel.step n, CharTwo.add_sq, constant_sq, edgeBits_next]
    abel

@[simp] theorem shiftModel_lookup (b : EdgeBits) (n : Positive) :
    (shiftModel b).lookup n = actualModel.lookup n + algebraMap F₂ Laurent (b n) := rfl

theorem model_ext {E F : EdgeModel Laurent} (h : E.lookup = F.lookup) : E = F := by
  cases E
  cases F
  cases h
  rfl

/-- The difference from the actual history is a constant Laurent series. -/
theorem model_discrepancy_constant (E : EdgeModel Laurent) (n : Positive) :
    ∃ c : F₂, E.lookup n - actualModel.lookup n = algebraMap F₂ Laurent c := by
  apply mem_all_laurentFrobeniusSubfields
  intro s
  apply (mem_laurentFrobeniusSubfield s _).mpr
  refine ⟨E.lookup (advance n s) - actualModel.lookup (advance n s), ?_⟩
  rw [sub_pow_char_pow, E.head_transport n s, actualModel.head_transport n s]
  ring

/-- The unique constant bit of a Laurent-valued model at one positive state. -/
noncomputable def modelBit (E : EdgeModel Laurent) (n : Positive) : F₂ :=
  Classical.choose (model_discrepancy_constant E n)

theorem modelBit_spec (E : EdgeModel Laurent) (n : Positive) :
    E.lookup n - actualModel.lookup n = algebraMap F₂ Laurent (modelBit E n) :=
  Classical.choose_spec (model_discrepancy_constant E n)

theorem modelBit_next (E : EdgeModel Laurent) (n : Positive) : modelBit E (next n) = modelBit E n := by
  have hd : E.lookup n - actualModel.lookup n =
      (E.lookup (next n) - actualModel.lookup (next n)) ^ 2 := by
    rw [E.step n, actualModel.step n]
    simp only [CharTwo.sub_eq_add, CharTwo.add_sq]
    calc
      _ = (algebraMap Base Laurent (headPolynomial shortcut n.val 1 : Base) +
          algebraMap Base Laurent (headPolynomial shortcut n.val 1 : Base)) +
          (E.lookup (next n) ^ 2 + actualModel.lookup (next n) ^ 2) := by abel
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
  apply (algebraMap F₂ Laurent).injective
  rw [← constant_sq, ← modelBit_spec E (next n), ← hd, modelBit_spec]

/-- Extract the componentwise constant bits of any Laurent-valued model. -/
noncomputable def bitsOfModel (E : EdgeModel Laurent) : EdgeBits :=
  ⟨modelBit E, modelBit_next E⟩

theorem model_lookup_eq_bitsOfModel (E : EdgeModel Laurent) (n : Positive) :
    E.lookup n = actualModel.lookup n + algebraMap F₂ Laurent (bitsOfModel E n) := by
  simpa only [bitsOfModel, add_comm] using (sub_eq_iff_eq_add.mp (modelBit_spec E n))

/-- Laurent-valued graph models are exactly componentwise bit shifts of the
actual histories. -/
noncomputable def modelEquivBits : EdgeModel Laurent ≃ EdgeBits where
  toFun := bitsOfModel
  invFun := shiftModel
  left_inv E := by
    apply model_ext
    funext n
    exact (model_lookup_eq_bitsOfModel E n).symm
  right_inv b := by
    apply Subtype.ext
    funext n
    apply (algebraMap F₂ Laurent).injective
    have h := modelBit_spec (shiftModel b) n
    simpa only [bitsOfModel, shiftModel_lookup, add_sub_cancel_left] using h.symm

/-- Pointwise reconstruction in the equivalence's public interface. -/
theorem model_lookup_eq (E : EdgeModel Laurent) (n : Positive) :
    E.lookup n = actualModel.lookup n + algebraMap F₂ Laurent (modelEquivBits E n) :=
  model_lookup_eq_bitsOfModel E n

@[simp] theorem modelEquivBits_symm_apply (b : EdgeBits) : modelEquivBits.symm b = shiftModel b := rfl

@[simp] theorem modelEquivBits_shiftModel (b : EdgeBits) : modelEquivBits (shiftModel b) = b :=
  modelEquivBits.apply_symm_apply b

theorem shiftModel_injective : Function.Injective shiftModel := modelEquivBits.symm.injective

theorem meet_symm {n m : ℕ} (h : HistoryDetector.Meet n m) : HistoryDetector.Meet m n := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, hij.symm⟩

/-- Moving one endpoint one step forward preserves orbit meeting. -/
theorem meet_next_left_iff (n m : ℕ) :
    HistoryDetector.Meet (shortcut n) m ↔ HistoryDetector.Meet n m := by
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i + 1, j, ?_⟩
    simpa only [Function.iterate_succ_apply] using hij
  · rintro ⟨i, j, hij⟩
    cases i with
    | zero =>
        refine ⟨0, j + 1, ?_⟩
        simp only [Function.iterate_zero_apply] at hij ⊢
        rw [Function.iterate_succ_apply']
        exact congrArg shortcut hij
    | succ i =>
        exact ⟨i, j, by simpa only [Function.iterate_succ_apply] using hij⟩

/-- Indicator of the entire actual meeting component of a positive state. -/
noncomputable def componentIndicator (n : Positive) : EdgeBits := by
  classical
  refine ⟨fun m => if HistoryDetector.Meet m.val n.val then 1 else 0, ?_⟩
  intro m
  simp only [next_val, meet_next_left_iff]

@[simp] theorem componentIndicator_self (n : Positive) : componentIndicator n n = 1 := by
  classical
  have h : HistoryDetector.Meet n.val n.val := ⟨0, 0, rfl⟩
  simp [componentIndicator, h]

theorem componentIndicator_of_not_meet (n m : Positive)
    (h : ¬ HistoryDetector.Meet n.val m.val) : componentIndicator n m = 0 := by
  classical
  have h' : ¬ HistoryDetector.Meet m.val n.val := fun hm => h (meet_symm hm)
  simp [componentIndicator, h']

/-- Two nonmeeting positive states can be assigned different invariant bits. -/
theorem exists_bits_separating (n m : Positive)
    (h : ¬ HistoryDetector.Meet n.val m.val) :
    ∃ b : EdgeBits, b n = 1 ∧ b m = 0 :=
  ⟨componentIndicator n, componentIndicator_self n, componentIndicator_of_not_meet n m h⟩

/-- Invariant bit functions detect exactly actual forward-orbit meeting. -/
theorem meet_iff_all_bits_eq (n m : Positive) :
    HistoryDetector.Meet n.val m.val ↔ ∀ b : EdgeBits, b n = b m := by
  constructor
  · intro h b
    exact edgeBits_of_meet b n m h
  · intro hall
    by_contra h
    obtain ⟨b, hn, hm⟩ := exists_bits_separating n m h
    have hh := hall b
    rw [hn, hm] at hh
    exact one_ne_zero hh

end Langlands.JointModelSymmetry
