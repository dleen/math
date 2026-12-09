import DleenMath.LatticeSkewness.Cube

/-!
# Existence of full-cube window words

A finite permutation argument joins disjoint transition cycles.
-/

namespace DleenMath.LatticeSkewness

open Equiv Equiv.Perm

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Swapping the exits of two distinct permutation cycles joins their orbits. -/
theorem sameCycle_mul_swap_of_not_sameCycle (f : Perm α) (x y : α)
    (hxy : ¬ f.SameCycle x y) : (f * Equiv.swap x y).SameCycle x y := by
  classical
  let g := f * Equiv.swap x y
  have hne : x ≠ y := fun h => hxy (h.sameCycle f)
  have hgy : g y = f x := by simp [g]
  by_contra hnot
  let T := {z : α // f.SameCycle x z ∧ g.SameCycle x z}
  have hclosed (z : T) : f.SameCycle x (f.symm z.val) ∧ g.SameCycle x (f.symm z.val) := by
    have hf : f.SameCycle x (f.symm z.val) := by simpa using z.property.1
    have htx : f.symm z.val ≠ x := by
      intro ht
      apply hnot
      have heq : z.val = f x := by
        calc
          z.val = f (f.symm z.val) := (f.apply_symm_apply _).symm
          _ = f x := congrArg f ht
      have hz := z.property.2
      rw [heq, ← hgy, sameCycle_apply_right] at hz
      exact hz
    have hty : f.symm z.val ≠ y := fun ht => hxy (ht ▸ hf)
    have heq : g (f.symm z.val) = z.val := by
      simp [g, Equiv.swap_apply_of_ne_of_ne htx hty]
    have hg : g.SameCycle x (f.symm z.val) := by
      have hz := z.property.2
      rwa [← heq, sameCycle_apply_right] at hz
    exact ⟨hf, hg⟩
  let F : T → T := fun z => ⟨f.symm z.val, hclosed z⟩
  have hF : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    exact f.symm.injective (congrArg Subtype.val hab)
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hF
    (⟨x, SameCycle.rfl, SameCycle.rfl⟩ : T)
  have hval := congrArg Subtype.val hz
  have heq : z.val = f x := by
    have h := congrArg f hval
    simpa only [F, f.apply_symm_apply] using h
  apply hnot
  have h := z.property.2
  rwa [heq, ← hgy, sameCycle_apply_right] at h

/-- Joining two distinct cycles preserves every old orbit relation. -/
theorem sameCycle_mono_mul_swap (f : Perm α) (x y : α) (hxy : ¬ f.SameCycle x y) :
    ∀ a b, f.SameCycle a b → (f * Equiv.swap x y).SameCycle a b := by
  classical
  let g := f * Equiv.swap x y
  have hnew := sameCycle_mul_swap_of_not_sameCycle f x y hxy
  have hstep (a : α) : g.SameCycle a (f a) := by
    by_cases hax : a = x
    · subst a
      have h : g.SameCycle y (g y) := SameCycle.rfl.apply_right
      simpa [g] using hnew.trans h
    by_cases hay : a = y
    · subst a
      have h : g.SameCycle x (g x) := SameCycle.rfl.apply_right
      simpa [g] using hnew.symm.trans h
    · have heq : g a = f a := by simp [g, Equiv.swap_apply_of_ne_of_ne hax hay]
      rw [← heq]
      exact SameCycle.rfl.apply_right
  intro a b hab
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (hstep _)

end

end DleenMath.LatticeSkewness
