import Mathlib

/-!
# Paper 19, Section 2: the harmonic charge and the reciprocal coefficient

The finite charge is unconditional. `MarkedShellInput` names precisely the
two analytic limits and the marked-reserve inequality needed after the finite
construction. In particular it does not assume a reciprocal density floor.
The Mazur buffered construction, fixed-residue density theorem and Tao mark
approximation are not reconstructed by this module.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace Collatz.TerminalResidueCantor

/-- Charging to owner/source pairs permits different owners at the same source. -/
theorem finite_owner_source_charge
    {History Owner Source : Type*} [Fintype History] [Fintype Owner]
    [DecidableEq Source]
    (owner : History → Owner) (source : History → Source)
    (potential : Owner → ℝ) (charge : History → ℝ) (test : Source → ℝ)
    (hinj : Function.Injective (fun z => (owner z, source z)))
    (hpotential : ∀ i, 0 ≤ potential i) (htest : ∀ x, 0 ≤ test x)
    (hcharge : ∀ z, charge z ≤ potential (owner z)) :
    (∑ z, charge z * test (source z)) ≤
      (∑ i, potential i) * ∑ x ∈ univ.image source, test x := by
  classical
  let cell := fun z => (owner z, source z)
  have hsub : univ.image cell ⊆ univ.product (univ.image source) := by
    rintro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    exact mem_product.mpr ⟨mem_univ _, mem_image.mpr ⟨z, hz, rfl⟩⟩
  calc
    _ ≤ ∑ z, potential (owner z) * test (source z) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hcharge z) (htest _)
    _ = ∑ c ∈ univ.image cell, potential c.1 * test c.2 := by
      rw [sum_image]
      exact fun _ _ _ _ h => hinj h
    _ ≤ ∑ c ∈ univ.product (univ.image source), potential c.1 * test c.2 :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun c _ _ => mul_nonneg (hpotential _) (htest _))
    _ = ∑ i : Owner, ∑ x ∈ univ.image source, potential i * test x :=
      sum_product _ _ _
    _ = _ := by simp only [← mul_sum, ← sum_mul]

/-- Paper 19, Lemma `lem:charge`, retaining the actual physical height. -/
theorem harmonic_source_charge
    {History Owner : Type*} [Fintype History] [Fintype Owner]
    (owner : History → Owner) (source : History → ℕ)
    (potential : Owner → ℝ) (weight : History → ℝ) (psi : ℕ → ℝ)
    (hinj : Function.Injective (fun z => (owner z, source z)))
    (hpotential : ∀ i, 0 ≤ potential i) (hpsi : ∀ x, 0 ≤ psi x)
    (hsource : ∀ z, 0 < source z)
    (hcharge : ∀ z, (source z : ℝ) * weight z ≤ potential (owner z)) :
    (∑ z, weight z * psi (source z)) ≤
      (∑ i, potential i) * ∑ x ∈ univ.image source, psi x / (x : ℝ) := by
  have h := finite_owner_source_charge owner source potential
    (fun z => (source z : ℝ) * weight z) (fun x => psi x / (x : ℝ))
    hinj hpotential (fun x => div_nonneg (hpsi x) (Nat.cast_nonneg x)) hcharge
  have hc (z : History) :
      ((source z : ℝ) * weight z) * (psi (source z) / (source z : ℝ)) =
        weight z * psi (source z) := by
    have hs : (source z : ℝ) ≠ 0 := by exact_mod_cast (hsource z).ne'
    field_simp
  simpa only [hc] using h

/-- The exact-height estimate also gives the older, weaker uniform-height bound. -/
theorem uniform_height_charge
    {History Owner : Type*} [Fintype History] [Fintype Owner]
    (owner : History → Owner) (source : History → ℕ)
    (potential : Owner → ℝ) (weight : History → ℝ) (psi : ℕ → ℝ)
    (hinj : Function.Injective (fun z => (owner z, source z)))
    (hpotential : ∀ i, 0 ≤ potential i) (hpsi : ∀ x, 0 ≤ psi x)
    (X : ℝ) (hX : 0 < X) (hsource : ∀ z, X ≤ (source z : ℝ))
    (hcharge : ∀ z, (source z : ℝ) * weight z ≤ potential (owner z)) :
    (∑ z, weight z * psi (source z)) ≤
      ((∑ i, potential i) / X) * ∑ x ∈ univ.image source, psi x := by
  classical
  have hp : ∀ z, 0 < source z := fun z => by exact_mod_cast hX.trans_le (hsource z)
  refine (harmonic_source_charge owner source potential weight psi hinj
    hpotential hpsi hp hcharge).trans ?_
  have hs : (∑ x ∈ univ.image source, psi x / (x : ℝ)) ≤
      (1 / X) * ∑ x ∈ univ.image source, psi x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    simpa only [one_div_mul_eq_div] using
      div_le_div_of_nonneg_left (hpsi _) hX (hsource z)
  have hP : 0 ≤ ∑ i, potential i := sum_nonneg fun i _ => hpotential i
  calc
    _ ≤ (∑ i, potential i) * ((1 / X) * ∑ x ∈ univ.image source, psi x) :=
      mul_le_mul_of_nonneg_left hs hP
    _ = _ := by ring

/-- The limit interface for equations (lower), (mean), and (l1).
`shell m X` is the safe-set sum of `F_m(x)/x` on `[X,32X)`.
The modulus `m` is fixed before `X` tends to infinity. -/
structure MarkedShellInput (density seed : ℝ) where
  error : ℕ → ℝ
  shell : ℕ → ℕ → ℝ
  error_zero : Tendsto error atTop (𝓝 0)
  shell_limit : ∀ m, Tendsto (shell m) atTop (𝓝 ((8 / 9) * density * Real.log 32))
  reserve : ∀ m, ∀ᶠ X in atTop,
    (2 / 3 : ℝ) ≤ seed * shell m X + 44 * seed * error m

/-- The two successive limits give the sharp harmonic coefficient. -/
theorem reciprocal_floor_of_marked_shell {density seed : ℝ}
    (hseed : 0 < seed) (input : MarkedShellInput density seed) :
    3 / (4 * seed * Real.log 32) ≤ density := by
  have hm (m : ℕ) : (2 / 3 : ℝ) ≤
      seed * ((8 / 9) * density * Real.log 32) + 44 * seed * input.error m :=
    ge_of_tendsto ((input.shell_limit m).const_mul seed |>.add_const
      (44 * seed * input.error m)) (input.reserve m)
  have h : (2 / 3 : ℝ) ≤ seed * ((8 / 9) * density * Real.log 32) := by
    have ht := (input.error_zero.const_mul (44 * seed)).const_add
      (seed * ((8 / 9) * density * Real.log 32))
    exact ge_of_tendsto (by simpa using ht) (Eventually.of_forall hm)
  have hlog : 0 < Real.log 32 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ (by positivity : 0 < 4 * seed * Real.log 32)).mpr
  nlinarith

/-- A seed bound fixed before the target yields a strict absolute floor. -/
theorem strict_reciprocal_floor {density seed B L a : ℝ}
    (hseed : 0 < seed)
    (hbound : seed < B * L * a) (input : MarkedShellInput density seed) :
    (3 / (4 * B * L * Real.log 32)) / a < density := by
  have hlog : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hd := reciprocal_floor_of_marked_shell hseed input
  have hlt : 3 / (4 * B * L * a * Real.log 32) <
      3 / (4 * seed * Real.log 32) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith
  calc
    _ = 3 / (4 * B * L * a * Real.log 32) := by ring
    _ < _ := hlt
    _ ≤ _ := hd

/-- The final finite addition in the safe-sibling cycle budget. Disjointness
and containment of the predecessor sets are the producer of `hbudget`. -/
theorem safe_sibling_cycle_budget {ι : Type*} (vertices : Finset ι)
    (value : ι → ℕ) (density : ℕ → ℝ) (cellMass c : ℝ)
    (hne : vertices.Nonempty)
    (hfloor : ∀ i ∈ vertices, c / (6 * (value i : ℝ) + 2) < density (6 * value i + 2))
    (hbudget : (∑ i ∈ vertices, density (6 * value i + 2)) ≤ cellMass) :
    c * (∑ i ∈ vertices, 1 / (6 * (value i : ℝ) + 2)) < cellMass := by
  have h := sum_lt_sum_of_nonempty hne hfloor
  have hrewrite : (∑ i ∈ vertices, c / (6 * (value i : ℝ) + 2)) =
      c * (∑ i ∈ vertices, 1 / (6 * (value i : ℝ) + 2)) := by
    simp only [mul_sum, div_eq_mul_inv, one_mul]
  rw [hrewrite] at h
  exact h.trans_le hbudget

end Collatz.TerminalResidueCantor
