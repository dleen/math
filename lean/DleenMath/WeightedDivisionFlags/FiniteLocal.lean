import Mathlib

/-! Finite algebra behind the two-displacement argument.  In particular the
earliest-term lifting theorem allows arbitrarily correlated later marks. -/

namespace DleenMath.WeightedDivisionFlags

section FiniteLifting

variable {H M : Type*} [AddCommGroup H] [AddCommGroup M]

/-- Finite-depth Nakayama by repeated approximation; no topology is needed. -/
theorem surjective_of_surjective_mod_three (φ : H →+ M) (h : ℕ)
    (hnil : ∀ x : M, (3 ^ h) • x = 0)
    (hmod : ∀ x : M, ∃ y : H, ∃ z : M, x = φ y + 3 • z) : Function.Surjective φ := by
  have approx (k : ℕ) (x : M) : ∃ y : H, ∃ z : M, x = φ y + (3 ^ k) • z := by
    induction k generalizing x with
    | zero => exact ⟨0, x, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, hab⟩ := hmod x
      obtain ⟨c, d, hcd⟩ := ih b
      refine ⟨a + 3 • c, d, ?_⟩
      rw [hab, hcd, nsmul_add, map_add, map_nsmul, pow_succ', mul_nsmul']
      abel
  intro x
  obtain ⟨y, z, he⟩ := approx h x
  exact ⟨y, by simpa only [hnil, add_zero] using he.symm⟩

/-- The image of a surjective earliest term survives all later contributions
lying in three times the paid lattice.  The summands share the SAME domain. -/
theorem earliest_term_dominates (f g : H →+ M) (h : ℕ)
    (hnil : ∀ x : M, (3 ^ h) • x = 0) (hf : Function.Surjective f)
    (hg : ∀ y, ∃ z : M, g y = 3 • z) : Function.Surjective (f + g) := by
  apply surjective_of_surjective_mod_three (f + g) h hnil
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨z, hz⟩ := hg y
  refine ⟨y, -z, ?_⟩
  simp only [AddMonoidHom.add_apply, hz, smul_neg, add_neg_cancel_right]

end FiniteLifting

section DisplacementImage

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

/-- The joint two-displacement image after a shear of its diagonal. -/
def shearedImage (d : A →+ A) (g : C →+ A) : AddSubgroup (A × A) where
  carrier := {v | v.2 - d v.1 ∈ g.range}
  zero_mem' := by
    change (0 : A) - d 0 ∈ g.range
    rw [map_zero, sub_zero]
    exact g.range.zero_mem
  add_mem' := by
    intro a b ha hb
    change a.2 + b.2 - d (a.1 + b.1) ∈ g.range
    rw [map_add, show a.2 + b.2 - (d a.1 + d b.1) =
      (a.2 - d a.1) + (b.2 - d b.1) by abel]
    exact g.range.add_mem ha hb
  neg_mem' := by
    intro a ha
    change -a.2 - d (-a.1) ∈ g.range
    rw [map_neg, show -a.2 - -d a.1 = -(a.2 - d a.1) by abel]
    exact g.range.neg_mem ha

theorem shearedImage_eq_range (d : A →+ A) (g : C →+ A) (v : A × A) :
    v ∈ shearedImage d g ↔ ∃ a b, (a, d a + g b) = v := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨v.1, b, ?_⟩
    apply Prod.ext
    · rfl
    · change d v.1 + g b = v.2
      rw [hb]
      abel
  · rintro ⟨a, b, rfl⟩
    change d a + g b - d a ∈ g.range
    simpa only [add_sub_cancel_left] using (show g b ∈ g.range from ⟨b, rfl⟩)

/-- A shear preserves the precise image count, rather than just its rank. -/
theorem shearedImage_card (d : A →+ A) (g : C →+ A) :
    Nat.card (shearedImage d g) = Nat.card A * Nat.card g.range := by
  let e : shearedImage d g ≃ A × g.range :=
    { toFun := fun v => (v.val.1, ⟨v.val.2 - d v.val.1, v.property⟩)
      invFun := fun v => ⟨(v.1, d v.1 + v.2.val), by
        change d v.1 + v.2.val - d v.1 ∈ g.range
        simpa only [add_sub_cancel_left] using v.2.property⟩
      left_inv := by intro v; apply Subtype.ext; apply Prod.ext <;> simp
      right_inv := by intro v; apply Prod.ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod]

/-- The exact exponent `4k-1` in the finite local calculation. -/
theorem two_displacement_image_card (d : A →+ A) (g : C →+ A) (k : ℕ) (hk : 1 ≤ k)
    (hA : Nat.card A = 3 ^ (2 * k)) (hg : Nat.card g.range = 3 ^ (2 * k - 1)) :
    Nat.card (shearedImage d g) = 3 ^ (4 * k - 1) := by
  rw [shearedImage_card, hA, hg, ← pow_add]
  congr 1
  omega

end DisplacementImage

end DleenMath.WeightedDivisionFlags
