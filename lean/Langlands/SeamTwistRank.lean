import Langlands.CMTwistTrajectory
import Langlands.BrauerSpectrumSupport
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# A rank test for the second mark at a completed 110

The descent identity and the sign count use no analytic hypotheses. The application
to orders of vanishing takes the rational BSD statement as a parameter. Neither
3-descent, the Thue bounds nor truncated Vojta are imported as axioms.
-/

noncomputable section

namespace Langlands.SeamTwistRank

open CMTwistTrajectory BrauerSpectrumSupport UniqueFactorizationMonoid

/-- Both rational marks use two factors of fixed difference. -/
theorem mark_parameters (s : ℚ) :
    markCube (6*s-1) 0 = 4 * (2*s+3) * (2*s) / 3^2 ∧
    markOrdinate (6*s-1) 0 = -((2*s+3) + 2*s) / 3 ∧
    markCube (6*s-1) 1 = 4 * (9*s) * (9*s-1) ∧
    markOrdinate (6*s-1) 1 = -(9*s + (9*s-1)) := by
  norm_num [markCube, markOrdinate]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A rational twist carrying the original ordinate, and the representative for
the descent map. Dividing the second identity by U gives the class of V/U. -/
theorem descent_identity (U V k d h : ℚ) (hk : k ≠ 0) (hh : h ≠ 0)
    (gap : U - V = k) (label : 4 * U * V = k^2 * d * h^3) :
    (twistCurve d).toAffine.Equation (d*h) (-d*(U+V)/k) ∧
    (-d*(U+V)/k - d) * U = V * (-2*U/(k*h))^3 := by
  rw [twist_equation]
  constructor
  · field_simp
    linear_combination d^2 * label + d^2 * (U - V + k) * gap
  · field_simp
    linear_combination 2 * U^2 * label + d * U * k^2 * h^3 * gap

/-- The numerator product of three sites in the same integral twist class
is a cube. This is the finite radical bound in the three-variable argument. -/
theorem triple_radical {a b c d u v w : ℕ}
    (ha : a = d * u^3) (hb : b = d * v^3) (hc : c = d * w^3) :
    radical (a*b*c) ^ 3 ∣ a*b*c := by
  have ht : a*b*c = (d*u*v*w)^3 := by rw [ha, hb, hc]; ring
  rw [ht, radical_pow _ (by decide : 3 ≠ 0)]
  exact pow_dvd_pow_of_dvd radical_dvd_self 3

/-- A weak consequence of the three-variable truncated height inequality
used in the note. Exceptions, including a bounded head, lie on f = 0. -/
def TripleEstimate (f : MvPolynomial (Fin 3) ℚ) : Prop :=
  ∀ y : Fin 3 → ℕ, (∀ i, 1 < y i) →
    MvPolynomial.eval (fun i => (y i : ℚ)) f ≠ 0 →
    (y 0 * y 1 * y 2)^2 <
      radical ((y 0 ^ 2 - 1) * (y 1 ^ 2 - 1) * (y 2 ^ 2 - 1)) ^ 3

/-- The degree of one exceptional polynomial bounds every integral fibre.
There is no assumption about which tuples avoid the exceptional locus. -/
theorem grid_bound {f : MvPolynomial (Fin 3) ℚ} (hf : f ≠ 0)
    (estimate : TripleEstimate f) (S : Finset ℕ)
    (large : ∀ y ∈ S, 1 < y)
    (rad : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      let t := (a^2-1)*(b^2-1)*(c^2-1)
      radical t ^ 3 ∣ t) :
    S.card ≤ f.totalDegree := by
  classical
  by_contra! many
  apply hf
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => Finset.image (Nat.cast : ℕ → ℚ) S)
  · intro i
    rw [Finset.card_image_of_injective _ (Nat.cast_injective (R := ℚ))]
    exact lt_of_le_of_lt (f.degreeOf_le_totalDegree i) many
  intro x hx
  have mem (i : Fin 3) : ∃ n ∈ S, (n : ℚ) = x i := Finset.mem_image.mp (hx i)
  choose y hy ey using mem
  rw [← funext ey]
  by_contra outside
  have big (i : Fin 3) := large (y i) (hy i)
  have lower := estimate y big outside
  have pos (i : Fin 3) : 0 < y i ^ 2 - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (big i) (by decide))
  have upper := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2))
    (rad _ (hy 0) _ (hy 1) _ (hy 2))
  apply (not_le.mpr lower)
  rw [mul_pow, mul_pow]
  exact upper.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    (Nat.sub_le _ _))

/-- Specialization to the second mark with its integral ordinate. -/
theorem uniform_fibre {f : MvPolynomial (Fin 3) ℚ} (hf : f ≠ 0)
    (estimate : TripleEstimate f) (d : ℕ) (S : Finset ℕ)
    (label : ∀ y ∈ S, 1 < y ∧ ∃ u : ℕ, y^2 - 1 = d * u^3) :
    S.card ≤ f.totalDegree := by
  apply grid_bound hf estimate S (fun y hy => (label y hy).1)
  intro a ha b hb c hc
  obtain ⟨u, hu⟩ := (label a ha).2
  obtain ⟨v, hv⟩ := (label b hb).2
  obtain ⟨w, hw⟩ := (label c hc).2
  exact triple_radical hu hv hw

/-- A first-mark collision on two terminating starts. -/
theorem twist55 :
    shortcut 59 = 89 ∧ shortcut 89 = 134 ∧
    shortcut 323 = 485 ∧ shortcut 485 = 728 ∧
    markCube 89 0 = 55 * 2^3 ∧ markCube 485 0 = 55 * 6^3 ∧
    (twistCurve 55).toAffine.Equation 110 (-1155) ∧
    (twistCurve 55).toAffine.Equation 330 (-5995) := by
  norm_num [shortcut, markCube, twist_equation]

open Module
local notation "F" => ZMod 3

/-- An F₃ matrix of rank at most r+1 with no zero entries and pairwise
projectively distinct rows has at most 2^r rows. P indexes the primes.
The injectivity hypothesis encodes both signs of the Thue comparison. -/
theorem signed_rows {I P : Type*} [Fintype I] (c : P → I → F)
    (nz : ∀ p i, c p i ≠ 0)
    (separate : Function.Injective (fun z : I × Fˣ => fun p => (z.2 : F) * c p z.1))
    (r : ℕ) (hr : finrank F (Submodule.span F (Set.range c)) ≤ r + 1) :
    Fintype.card I ≤ 2 ^ r := by
  classical
  obtain ⟨b, sub, spans, li⟩ := exists_linearIndependent F (Set.range c)
  let := li.finite
  let := Fintype.ofFinite b
  have size : Fintype.card b ≤ r + 1 := by
    rw [← finrank_span_eq_card li, Subtype.range_coe, spans]
    exact hr
  have nonzero (p : b) (i : I) : p.val i ≠ 0 := by
    obtain ⟨q, hq⟩ := sub p.property
    rw [← hq]
    exact nz q i
  let code : I × Fˣ → b → Fˣ := fun z p => z.2 * Units.mk0 (p.val z.1) (nonzero p z.1)
  have inj : Function.Injective code := by
    intro x y h
    apply separate
    funext p
    have eq (f : I → F) (hf : f ∈ Submodule.span F b) :
        (x.2 : F) * f x.1 = (y.2 : F) * f y.1 := by
      induction hf using Submodule.span_induction with
      | mem f hmem => exact congrArg Units.val (congrFun h ⟨f, hmem⟩)
      | zero => simp
      | add f g _ _ ihf ihg => simp only [Pi.add_apply, mul_add, ihf, ihg]
      | smul a f _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, ih, mul_left_comm]
    exact eq (c p) (by rw [spans]; exact Submodule.subset_span ⟨p, rfl⟩)
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_units, ZMod.card] at bound
  have h := bound.trans (Nat.pow_le_pow_right (by decide) size)
  change Fintype.card I * 2 ≤ 2 ^ (r+1) at h
  rw [pow_succ] at h
  omega

/-- The conclusion of OpenAI's rational weak BSD challenge, expanded in the
local Mathlib. The name is local so it does not shadow the upstream theorem. -/
def RankFormula (E : WeierstrassCurve.Affine ℚ) : Prop :=
  ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
    meromorphicOrderAt L 1 = finrank ℤ E.Point

/-- The descent dimension estimate and signed separation are explicit
hypotheses. The only analytic input is the rank formula. -/
theorem analytic_capacity
    (bsd : ∀ E : WeierstrassCurve.Affine ℚ, E.IsElliptic → RankFormula E)
    (d : ℚ) (hd : d ≠ 0) {I P : Type*} [Fintype I] (c : P → I → F)
    (nz : ∀ p i, c p i ≠ 0)
    (separate : Function.Injective (fun z : I × Fˣ => fun p => (z.2 : F) * c p z.1))
    (descent : finrank F (Submodule.span F (Set.range c)) ≤
        finrank ℤ (twistCurve d).toAffine.Point + 1) :
    ∃ (L : ℂ → ℂ) (r : ℕ),
      (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (twistCurve d).LSeries s) ∧
      meromorphicOrderAt L 1 = r ∧ Fintype.card I ≤ 2 ^ r := by
  obtain ⟨L, ext, ord⟩ := bsd (twistCurve d).toAffine (twist_isElliptic d hd)
  exact ⟨L, _, ext, ord, signed_rows c nz separate _ descent⟩

end Langlands.SeamTwistRank
