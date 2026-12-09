import DleenMath.LatticeSkewness.DeBruijn

/-!
# A cyclic matching in a rectangular transition relation

The transition relation on fixed-width overlapping words is rectangular:
two inputs sharing a possible output have the same set of possible outputs.
-/

namespace DleenMath.LatticeSkewness

open Equiv Equiv.Perm

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private def orbitPairs (f : Perm α) : Finset (α × α) := by
  classical
  exact Finset.univ.filter fun p => f.SameCycle p.1 p.2

/-- A connected rectangular relation admitting a permutation matching admits
a matching consisting of a single cycle. -/
theorem exists_cyclic_matching (R : α → α → Prop)
    (hrect : ∀ a b c d, R a c → R b c → R b d → R a d)
    (hreach : ∀ a b, Relation.ReflTransGen R a b)
    (hmatch : ∃ f : Perm α, ∀ a, R a (f a)) :
    ∃ f : Perm α, (∀ a, R a (f a)) ∧ ∀ a b, f.SameCycle a b := by
  classical
  let candidates := Finset.univ.filter fun f : Perm α => ∀ a, R a (f a)
  have hne : candidates.Nonempty := by
    obtain ⟨f, hf⟩ := hmatch
    exact ⟨f, by simp [candidates, hf]⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image candidates (fun f => (orbitPairs f).card) hne
  have hfR : ∀ a, R a (f a) := (Finset.mem_filter.mp hf).2
  refine ⟨f, hfR, ?_⟩
  by_contra hnot
  have hcross : ∃ a b, R a b ∧ ¬ f.SameCycle a b := by
    by_contra h
    push Not at h
    apply hnot
    intro a b
    have hr := hreach a b
    induction hr with
    | refl => exact SameCycle.rfl
    | @tail b c _ hbc ih => exact ih.trans (h b c hbc)
  obtain ⟨a, b, hab, hcycle⟩ := hcross
  let y := f.symm b
  have hnon : ¬ f.SameCycle a y := by
    intro h
    apply hcycle
    simpa [y] using h.apply_right
  have hRa : R a (f y) := by simpa [y] using hab
  have hRy : R y (f a) := hrect y a (f y) (f a) (hfR y) hRa (hfR a)
  let g := f * Equiv.swap a y
  have hgR : ∀ z, R z (g z) := by
    intro z
    by_cases hza : z = a
    · subst z
      simpa [g] using hRa
    by_cases hzy : z = y
    · subst z
      simpa [g] using hRy
    · simpa [g, Equiv.swap_apply_of_ne_of_ne hza hzy] using hfR z
  have hg : g ∈ candidates := by simp [candidates, hgR]
  have hsub : orbitPairs f ⊆ orbitPairs g := by
    intro p hp
    simp only [orbitPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact sameCycle_mono_mul_swap f a y hnon p.1 p.2 hp
  have hstrict : orbitPairs f ⊂ orbitPairs g := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    have hnew : (a, y) ∈ orbitPairs g := by
      simp only [orbitPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact sameCycle_mul_swap_of_not_sameCycle f a y hnon
    rw [← heq] at hnew
    exact hnon (by simpa only [orbitPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hnew)
  exact (not_lt_of_ge (hmax g hg)) (Finset.card_lt_card hstrict)

end

end DleenMath.LatticeSkewness
