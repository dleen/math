import Mathlib

/-!
# Finite-group carrier capacity

Conjugation and the diagonal coset action have uniform fibres over a conjugacy class.
The weighted bound optimizes the captured class mass over elementary abelian subgroups.
-/

namespace DleenMath.CarrierCapacity

open Set
open scoped BigOperators

noncomputable section

private theorem card_eq_mul_card_fibre {X Y : Type*} (f : X → Y) (y : Y)
    (e : ∀ z : Y, Nonempty ({x // f x = z} ≃ {x // f x = y})) :
    Nat.card X = Nat.card Y * Nat.card {x // f x = y} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv fun z => (e z).some))

section Conjugacy

variable {Q : Type*} [Group Q]

/-- Conjugation with the convention used in left coset actions. -/
def conjugate (q g : Q) : Q := q * g * q⁻¹

/-- The conjugacy class as a subset of the finite quotient. -/
def conjugacyClass (g : Q) : Set Q := range (fun q => conjugate q g)

@[simp] private theorem conjugate_one (g : Q) : conjugate 1 g = g := by
  simp [conjugate]

private theorem conjugate_mul (a b g : Q) :
    conjugate (a * b) g = conjugate a (conjugate b g) := by
  simp [conjugate, mul_assoc]

private theorem class_eq_of_mem {g h : Q} (hh : h ∈ conjugacyClass g) :
    conjugacyClass h = conjugacyClass g := by
  obtain ⟨r, rfl⟩ := hh
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q * r, conjugate_mul q r g⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q * r⁻¹, ?_⟩
    change conjugate (q * r⁻¹) (conjugate r g) = conjugate q g
    rw [← conjugate_mul, inv_mul_cancel_right]

private theorem self_mem_class (g : Q) : g ∈ conjugacyClass g := ⟨1, conjugate_one g⟩

/-- A class that meets the subgroup contributes the reciprocal of its size. -/
def classMass (M : Subgroup Q) (g : Q) : ℝ := by
  classical
  exact if (conjugacyClass g ∩ (M : Set Q)).Nonempty then (Nat.card (conjugacyClass g) : ℝ)⁻¹ else 0

/-- Fraction of quotient elements whose conjugate lands in the subgroup. -/
def fixedFrac (M : Subgroup Q) (g : Q) : ℝ :=
  (Nat.card {q : Q // conjugate q g ∈ M} : ℝ) / Nat.card Q

private theorem uniform_conjugation [Finite Q] {g h : Q} (hh : h ∈ conjugacyClass g) :
    Nat.card Q = Nat.card (conjugacyClass g) * Nat.card {q : Q // conjugate q g = h} := by
  let f (q : Q) : conjugacyClass g := ⟨conjugate q g, q, rfl⟩
  let y : conjugacyClass g := ⟨h, hh⟩
  have hf : ∀ z : conjugacyClass g, Nonempty ({q // f q = z} ≃ {q // f q = y}) := by
    intro z
    obtain ⟨a, ha : conjugate a _ = (z : Q)⟩ := z.property
    obtain ⟨b, hb : conjugate b g = h⟩ := hh
    let r := b * a⁻¹
    have hr : conjugate r z = h := by
      rw [← ha, ← conjugate_mul, inv_mul_cancel_right, hb]
    refine ⟨(Equiv.mulLeft r).subtypeEquiv fun q => ?_⟩
    change f q = z ↔ f (r * q) = y
    rw [Subtype.ext_iff, Subtype.ext_iff]
    change conjugate q g = (z : Q) ↔ conjugate (r * q) g = h
    rw [conjugate_mul, ← hr]
    exact (show Function.Injective (conjugate r) from
      fun x x' e => by simpa [conjugate] using e).eq_iff.symm
  rw [card_eq_mul_card_fibre f y hf]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => Subtype.ext_iff)

theorem fixedFrac_eq_zero_of_no_capture [Finite Q] {M : Subgroup Q} {g : Q}
    (hempty : ¬ (conjugacyClass g ∩ (M : Set Q)).Nonempty) : fixedFrac M g = 0 := by
  have hem : IsEmpty {q : Q // conjugate q g ∈ M} :=
    ⟨fun q => hempty ⟨_, ⟨q, rfl⟩, q.property⟩⟩
  simp [fixedFrac]

theorem fixedFrac_eq_inv_classCard_of_unique_capture [Finite Q] {M : Subgroup Q} {g h : Q}
    (hh : h ∈ conjugacyClass g ∩ (M : Set Q))
    (hunique : ∀ q : Q, conjugate q g ∈ M → conjugate q g = h) :
    fixedFrac M g = (Nat.card (conjugacyClass g) : ℝ)⁻¹ := by
  have hc := Nat.card_congr (Equiv.subtypeEquivRight fun q =>
    show conjugate q g ∈ M ↔ conjugate q g = h from ⟨hunique q, fun e => e ▸ hh.2⟩)
  have htotal := uniform_conjugation hh.1
  have hQ : (Nat.card Q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply (div_eq_iff hQ).mpr
  have hC : (Nat.card (conjugacyClass g) : ℝ) ≠ 0 := by
    let : Nonempty (conjugacyClass g) := ⟨⟨g, self_mem_class g⟩⟩
    exact_mod_cast Nat.card_pos.ne'
  rw [hc]
  rw [show (Nat.card Q : ℝ) = (Nat.card (conjugacyClass g) : ℝ) *
      Nat.card {q : Q // conjugate q g = h} by exact_mod_cast htotal]
  exact (inv_mul_cancel_left₀ hC _).symm

/-- At most one conjugate can be captured under the uniqueness hypothesis. -/
theorem fixedFrac_le_inv_classCard [Finite Q] {M : Subgroup Q} {g h : Q}
    (hunique : ∀ q : Q, conjugate q g ∈ M → conjugate q g = h) :
    fixedFrac M g ≤ (Nat.card (conjugacyClass g) : ℝ)⁻¹ := by
  by_cases hc : (conjugacyClass g ∩ (M : Set Q)).Nonempty
  · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hc
    rw [fixedFrac_eq_inv_classCard_of_unique_capture
      ⟨⟨q, hunique q hq⟩, hunique q hq ▸ hq⟩ hunique]
  · rw [fixedFrac_eq_zero_of_no_capture hc]
    positivity

end Conjugacy

section Weighted

variable {Q : Type*} [Group Q] [Finite Q]

/-- For prime p, this is an elementary abelian p-subgroup, including the trivial subgroup. -/
def ElementaryAbelian (p : ℕ) (H : Subgroup Q) : Prop :=
  (∀ a b : H, Commute a b) ∧ ∀ a : H, (a : Q) ^ p = 1

/-- A finite weighted sum of the reciprocal class sizes for the captured classes. -/
def capturedWeight {V : Type*} (s : Finset V) (g : V → Q) (w : V → ℝ)
    (H : Subgroup Q) : ℝ :=
  ∑ v ∈ s, w v * classMass H (g v)

/-- The cost is at least total weight minus the maximum captured weight. The same
maximizer works for all fixed-fraction families bounded by their subgroup's class masses. -/
theorem exists_max_carrier_capacity {V : Type*} (s : Finset V) (g : V → Q) (w : V → ℝ)
    (hw : ∀ v ∈ s, 0 ≤ w v) (p : ℕ) :
    ∃ H : Subgroup Q, ElementaryAbelian p H ∧
      (∀ M : Subgroup Q, ElementaryAbelian p M →
        capturedWeight s g w M ≤ capturedWeight s g w H) ∧
      ∀ M : Subgroup Q, ElementaryAbelian p M → ∀ f : V → ℝ,
        (∀ v ∈ s, f v ≤ classMass M (g v)) →
        (∑ v ∈ s, w v) - capturedWeight s g w H ≤ ∑ v ∈ s, (1 - f v) * w v := by
  classical
  let : Finite (Subgroup Q) := Finite.of_injective (fun M : Subgroup Q => (M : Set Q))
    SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup Q)
  let candidates := Finset.univ.filter (ElementaryAbelian p : Subgroup Q → Prop)
  have hbot : ElementaryAbelian p (⊥ : Subgroup Q) := by
    constructor
    · intro a b
      apply Subtype.ext
      simp [Subgroup.mem_bot.mp a.property, Subgroup.mem_bot.mp b.property]
    · intro a
      simp [Subgroup.mem_bot.mp a.property]
  have hne : candidates.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image candidates (capturedWeight s g w) hne
  have hmax' (M : Subgroup Q) (hM : ElementaryAbelian p M) :
      capturedWeight s g w M ≤ capturedWeight s g w H :=
    hmax M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  refine ⟨H, (Finset.mem_filter.mp hH).2, hmax', fun M hM f hf => ?_⟩
  calc
    _ ≤ (∑ v ∈ s, w v) - capturedWeight s g w M := sub_le_sub_left (hmax' M hM) _
    _ = ∑ v ∈ s, (1 - classMass M (g v)) * w v := by
      simp only [capturedWeight, sub_mul, one_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun v _ => by rw [mul_comm (w v)])
    _ ≤ _ := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hf v hv) _) (hw v hv)

/-- When every captured class has a unique representative, its fixed fraction is its class mass. -/
theorem fixedFrac_eq_classMass (M : Subgroup Q) (g : Q)
    (hunique : ∀ a b : Q, conjugate a g ∈ M → conjugate b g ∈ M →
      conjugate a g = conjugate b g) : fixedFrac M g = classMass M g := by
  classical
  unfold classMass
  split_ifs with hc
  · obtain ⟨h, ⟨q, hq : conjugate q g = h⟩, hm⟩ := hc
    refine fixedFrac_eq_inv_classCard_of_unique_capture ⟨⟨q, hq⟩, hm⟩ (fun a ha => ?_)
    exact (hunique a q ha (hq ▸ hm)).trans hq
  · exact fixedFrac_eq_zero_of_no_capture hc

/-- The p-torsion subgroup of an abelian subgroup contains every captured order-p element. -/
private def pTorsion (p : ℕ) (M : Subgroup Q) (hM : ∀ a b : M, Commute a b) : Subgroup Q where
  carrier := {x | x ∈ M ∧ x ^ p = 1}
  one_mem' := ⟨M.one_mem, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx, hxp⟩ ⟨hy, hyp⟩
    have hc : Commute x y := congrArg Subtype.val (hM ⟨x, hx⟩ ⟨y, hy⟩).eq
    exact ⟨M.mul_mem hx hy, by rw [hc.mul_pow, hxp, hyp, one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx, hxp⟩
    exact ⟨M.inv_mem hx, by rw [inv_pow, hxp, inv_one]⟩

/-- The maximizing subgroup bounds the cost of any abelian carrier with unique captures. -/
theorem exists_max_carrier_capacity_of_unique_capture {V : Type*}
    (s : Finset V) (g : V → Q) (w : V → ℝ) (hw : ∀ v ∈ s, 0 ≤ w v)
    (p : ℕ) (hp : ∀ v ∈ s, g v ^ p = 1) :
    ∃ H : Subgroup Q, ElementaryAbelian p H ∧
      (∀ M : Subgroup Q, ElementaryAbelian p M →
        capturedWeight s g w M ≤ capturedWeight s g w H) ∧
      ∀ (M : Subgroup Q), (∀ a b : M, Commute a b) →
        (∀ v ∈ s, ∀ a b : Q, conjugate a (g v) ∈ M → conjugate b (g v) ∈ M →
          conjugate a (g v) = conjugate b (g v)) →
        (∑ v ∈ s, w v) - capturedWeight s g w H ≤ ∑ v ∈ s, (1 - fixedFrac M (g v)) * w v := by
  obtain ⟨H, hH, hmax, hlower⟩ := exists_max_carrier_capacity s g w hw p
  refine ⟨H, hH, hmax, fun M hM huniq => ?_⟩
  let T := pTorsion p M hM
  have hT : ElementaryAbelian p T := by
    refine ⟨fun a b => ?_, fun a => a.property.2⟩
    apply Subtype.ext
    exact congrArg (fun x : M => (x : Q)) (hM ⟨a, a.property.1⟩ ⟨b, b.property.1⟩).eq
  apply hlower T hT
  intro v hv
  have hfrac : fixedFrac M (g v) = fixedFrac T (g v) := by
    unfold fixedFrac
    congr 2
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q =>
      ⟨fun h => ⟨h, by rw [conjugate, conj_pow, hp v hv, mul_one, mul_inv_cancel]⟩, And.left⟩)
  rw [hfrac, fixedFrac_eq_classMass T (g v) (fun a b ha hb => huniq v hv a b ha.1 hb.1)]

end Weighted

section Diagonal

variable {Γ Q H : Type*} [Group Γ] [Group Q] [CommGroup H]

/-- The subgroup on which the two homomorphisms agree after inclusion into Q. -/
def diagonal (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q) : Subgroup Γ where
  carrier := {γ | ρ γ = ι (χ γ)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ρ a = ι (χ a) at ha
    change ρ b = ι (χ b) at hb
    simp only [mem_ofPred_eq, map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change ρ a = ι (χ a) at ha
    simp only [mem_ofPred_eq, map_inv, ha]

private theorem diagonal_fixed_mk_iff (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q)
    (γ₀ a : Γ) :
    γ₀ • (a : Γ ⧸ diagonal ρ χ ι) = a ↔ conjugate (ρ a) (ι (χ γ₀)) = ρ γ₀ := by
  rw [← eq_comm, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  change ρ (a⁻¹ * (γ₀ * a)) = ι (χ (a⁻¹ * (γ₀ * a))) ↔ _
  have he : χ (a⁻¹ * (γ₀ * a)) = χ γ₀ := by
    simp only [map_mul, map_inv]
    rw [mul_comm (χ γ₀), inv_mul_cancel_left]
  rw [he, map_mul, map_mul, map_inv]
  constructor
  · intro e
    simpa [conjugate, mul_assoc] using (congrArg (fun x => ρ a * x * (ρ a)⁻¹) e).symm
  · intro e
    simpa [conjugate, mul_assoc] using (congrArg (fun x => (ρ a)⁻¹ * x * ρ a) e).symm

private def diagonalClassMap (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q) (h : H) :
    (Γ ⧸ diagonal ρ χ ι) → conjugacyClass (ι h) :=
  Quotient.lift (fun a : Γ => ⟨conjugate (ρ a) (ι h), ρ a, rfl⟩) (by
    intro a b hab
    have he : ρ (a⁻¹ * b) = ι (χ (a⁻¹ * b)) :=
      QuotientGroup.leftRel_apply.mp hab
    apply Subtype.ext
    change conjugate (ρ a) (ι h) = conjugate (ρ b) (ι h)
    rw [show ρ b = ρ a * ρ (a⁻¹ * b) by simp, conjugate_mul, he]
    have hc : ι (χ (a⁻¹ * b)) * ι h = ι h * ι (χ (a⁻¹ * b)) := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [show conjugate (ι (χ (a⁻¹ * b))) (ι h) = ι h by
      rw [conjugate, hc, mul_inv_cancel_right]])

private theorem diagonalClassMap_smul (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q)
    (h : H) (a : Γ) (x : Γ ⧸ diagonal ρ χ ι) :
    (diagonalClassMap ρ χ ι h (a • x) : Q) =
      conjugate (ρ a) (diagonalClassMap ρ χ ι h x) := by
  induction x using Quotient.inductionOn with
  | _ b =>
    change conjugate (ρ (a * b)) (ι h) = conjugate (ρ a) (conjugate (ρ b) (ι h))
    rw [map_mul, conjugate_mul]

private theorem diagonalClassMap_eq_iff (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q)
    (γ₀ : Γ) (x : Γ ⧸ diagonal ρ χ ι) :
    γ₀ • x = x ↔ (diagonalClassMap ρ χ ι (χ γ₀) x : Q) = ρ γ₀ := by
  induction x using Quotient.inductionOn with
  | _ a => exact diagonal_fixed_mk_iff ρ χ ι γ₀ a

/-- Exact fixed-sheet count for every conjugate in the class of the auxiliary image. -/
theorem diagonal_fixed_card_of_mem [Finite Γ] (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q)
    (hρ : Function.Surjective ρ) (γ₀ : Γ) (hc : ι (χ γ₀) ∈ conjugacyClass (ρ γ₀)) :
    Nat.card {x : Γ ⧸ diagonal ρ χ ι // γ₀ • x = x} =
      Nat.card (Γ ⧸ diagonal ρ χ ι) / Nat.card (conjugacyClass (ρ γ₀)) := by
  have hclass := class_eq_of_mem hc
  let y : conjugacyClass (ι (χ γ₀)) := ⟨ρ γ₀, hclass.symm ▸ self_mem_class (ρ γ₀)⟩
  let f := diagonalClassMap ρ χ ι (χ γ₀)
  have hf : ∀ z : conjugacyClass (ι (χ γ₀)), Nonempty ({x // f x = z} ≃ {x // f x = y}) := by
    intro z
    obtain ⟨a, ha : conjugate a _ = (z : Q)⟩ := z.property
    obtain ⟨b, hb : conjugate b _ = (y : Q)⟩ := y.property
    obtain ⟨r, hr⟩ := hρ (b * a⁻¹)
    have hre : conjugate (ρ r) z = (y : Q) := by
      rw [hr, ← ha, ← conjugate_mul, inv_mul_cancel_right, hb]
    refine ⟨(MulAction.toPerm r).subtypeEquiv fun x => ?_⟩
    change f x = z ↔ f (r • x) = y
    rw [Subtype.ext_iff, Subtype.ext_iff, diagonalClassMap_smul, ← hre]
    exact (show Function.Injective (conjugate (ρ r)) from
      fun u v e => by simpa [conjugate] using e).eq_iff.symm
  have hfix : Nat.card {x : Γ ⧸ diagonal ρ χ ι // γ₀ • x = x} =
      Nat.card {x // f x = y} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [Subtype.ext_iff]
      exact diagonalClassMap_eq_iff ρ χ ι γ₀ x)
  have : Finite Q := Finite.of_surjective ρ hρ
  let : Nonempty (conjugacyClass (ρ γ₀)) := ⟨⟨ρ γ₀, self_mem_class (ρ γ₀)⟩⟩
  have hcard : Nat.card (conjugacyClass (ι (χ γ₀))) =
      Nat.card (conjugacyClass (ρ γ₀)) := by rw [hclass]
  rw [hfix, card_eq_mul_card_fibre f y hf, hcard, Nat.mul_comm, Nat.mul_div_cancel _ Finite.card_pos]

/-- If the auxiliary image misses the conjugacy class, there are no fixed sheets. -/
theorem diagonal_fixed_card_of_not_mem [Finite Γ] (ρ : Γ →* Q) (χ : Γ →* H) (ι : H →* Q)
    (γ₀ : Γ) (hc : ι (χ γ₀) ∉ conjugacyClass (ρ γ₀)) :
    Nat.card {x : Γ ⧸ diagonal ρ χ ι // γ₀ • x = x} = 0 := by
  apply Finite.card_eq_zero_iff.mpr
  refine ⟨fun x => hc ?_⟩
  have he := (diagonalClassMap_eq_iff ρ χ ι γ₀ x).mp x.property
  have hm : ρ γ₀ ∈ conjugacyClass (ι (χ γ₀)) :=
    he ▸ (diagonalClassMap ρ χ ι (χ γ₀) x).property
  rw [class_eq_of_mem hm]
  exact self_mem_class _

end Diagonal

theorem simply_laced_exponents : (28 - 15 : ℕ) = 13 ∧ (28 - 21 : ℕ) = 7 ∧
    (18 - 2 - 12 : ℕ) = 4 := by decide

/-- In the disjointness graph on triples, the star at zero attains the EKR bound. -/
theorem kneser_three_capacity {n : ℕ} (hn : 6 ≤ n) :
    (∀ A : Finset (Finset (Fin n)), (A : Set (Finset (Fin n))).Intersecting →
      (A : Set (Finset (Fin n))).Sized 3 → A.card ≤ (n - 1).choose 2) ∧
    ∃ A : Finset (Finset (Fin n)), (A : Set (Finset (Fin n))).Intersecting ∧
      (A : Set (Finset (Fin n))).Sized 3 ∧ A.card = (n - 1).choose 2 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun _ hi hs => Finset.erdos_ko_rado hi hs (by omega), ?_⟩
  let tails := (Finset.univ.erase (0 : Fin n)).powersetCard 2
  have hzero {s : Finset (Fin n)} (hs : s ∈ tails) : 0 ∉ s := by
    exact fun h => (Finset.notMem_erase 0 _) ((Finset.mem_powersetCard.mp hs).1 h)
  refine ⟨tails.image (insert 0), ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.disjoint_left.mp hab (Finset.mem_insert_self 0 s) (Finset.mem_insert_self 0 t)
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.card_insert_of_notMem (hzero hs), (Finset.mem_powersetCard.mp hs).2]
  · rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
    · simp
    · intro s hs t ht hst
      simpa [Finset.erase_insert, hzero hs, hzero ht] using
        congrArg (fun u : Finset (Fin n) => u.erase 0) hst

theorem kneser_three_capacity_values :
    (6 - 1 : ℕ).choose 2 = 10 ∧ (7 - 1 : ℕ).choose 2 = 15 ∧ (8 - 1 : ℕ).choose 2 = 21 := by decide

end

end DleenMath.CarrierCapacity
