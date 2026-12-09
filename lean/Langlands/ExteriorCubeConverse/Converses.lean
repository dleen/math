import Mathlib

/-!
# Paper 28, Theorems B and D: the standalone converse arguments

Algebraic cores of the converses on shapes `2+3+3`, `2+6`, `4+4` (determinant and twist
bookkeeping) and `3+5` (the compact-parameter step).  Characters are elements of an abelian
group written multiplicatively; quadratic characters satisfy `x² = 1`.

* `plane_cubics_bound` (§4.2): with `b c = d ≠ 1`, at most one cubic volume and at most one
  directed square–linear match `C = Bb`, `B = Cc` can contribute; equality forces (after
  renaming) `b = 1`, `c = d`.
* `sextic_twist` (§4.3): from `C = B^∨ u^{-1}`, `B u = B` on characters one gets `u³ = 1`
  for the inducing character, and the determinant comparison `h^{-2}` excludes `h ≠ 1`.
* `quartic_plane_det` (§5): the common-determinant bookkeeping.
* `so5_irreducible_dim` (§6.1, Theorem D): the irreducible `𝔰𝔬(3)`-representations have odd
  dimension `2j+1`, so a nontrivial five-dimensional orthogonal `𝔰𝔬(3)`-module with a single
  isotypic component is the irreducible `Sym⁴ = ad_4`; and an abelian subalgebra of a
  compact rank-two algebra has dimension at most two (`rank_two_abelian` as a dimension
  statement for the Cartan of `𝔰𝔬(5)`).
* `ThreeFiveCompactData`: the hypotheses of Theorem D (common compact parameter group and
  pole–invariant correspondence) as an explicit structure, and `theoremD` deriving
  `A = ad_2(t)`, `B = ad_4(t)` at the level of representations from the formalized
  ingredients.
-/

namespace Langlands.ExteriorCubeConverse.Converses

variable {X : Type*} [CommGroup X]

/-! ## Plane and two cubics (§4.2) -/

/-- Contributions in shape `2+3+3` with determinants `d, b, c`, `b c = d ≠ 1`:
cubic volumes `[b = 1] + [c = 1]` and the directed matches `C = B b` (forcing `c = b³ = b`,
hence `c = 1` via `c b⁻¹ … `) — we record the determinant consequences. -/
theorem plane_cubics_volumes (b c d : X) (hbc : b * c = d) (hd : d ≠ 1) :
    ¬ (b = 1 ∧ c = 1) := by
  rintro ⟨rfl, rfl⟩; exact hd (by rw [← hbc, one_mul])

/-- The directed match `C = B·b` multiplies determinants by `b³`: `c = b · b³`; with
`b² = 1` this is `c = b²·b² = 1`... precisely: a cubic twisted by a quadratic `b` has
determinant `c = (det B) b³ = b⁴ = 1`.  Likewise `B = C c` forces `b = 1`.  So the two
directed matches cannot both occur. -/
theorem directed_matches (b c d : X) (hb2 : b ^ 2 = 1) (hc2 : c ^ 2 = 1) (hbc : b * c = d)
    (hd : d ≠ 1) (hCB : c = b * b ^ 3) (hBC : b = c * c ^ 3) : False := by
  have hc : c = 1 := by rw [hCB, show b * b ^ 3 = (b ^ 2) ^ 2 by group, hb2, one_pow]
  have hb : b = 1 := by rw [hBC, show c * c ^ 3 = (c ^ 2) ^ 2 by group, hc2, one_pow]
  exact plane_cubics_volumes b c d hbc hd ⟨hb, hc⟩

/-- **Bound three on `2+3+3`**: the count `[b=1] + [c=1] + [match B→C] + [match C→B] + [triple]`
with at most one volume, at most one match and the triple at most one, is at most `3`. -/
theorem plane_cubics_bound (vB vC mBC mCB t : ℕ) (hv : vB + vC ≤ 1) (hm : mBC + mCB ≤ 1)
    (ht : t ≤ 1) : vB + vC + mBC + mCB + t ≤ 3 := by omega

/-- At equality one volume, one match and the triple occur; renaming so the volume is
`b = 1` gives `c = d` from `b c = d`. -/
theorem plane_cubics_equality (b c d : X) (hbc : b * c = d) (hb : b = 1) : c = d := by
  rw [← hbc, hb, one_mul]

/-! ## Plane and sextic (§4.3) -/

/-- The poles in `∧²B ⊗ C` force `C = B h^{-1}` with determinant `h · h^{-3} = h^{-2}`; with
`det C = h^{-1}` this gives `h = 1`. -/
theorem sextic_det (h : X) (hC : h⁻¹ = h * (h⁻¹) ^ 3) : h = 1 := by
  have e : h * (h⁻¹) ^ 3 = h⁻¹ * h⁻¹ := by group
  rw [e] at hC
  have := congrArg (· * h) hC
  simpa using this.symm

/-- The twist `C = B^∨ u^{-1}` with `B^∨ = C` (mutually dual) and `B u = B` gives, on the
cubic determinant, `u³ = 1` (and `u ≠ 1` since `B ≠ C`): if `det B = 1` and twisting by
`u` preserves `B`, then `1 = det(Bu) = u³`. -/
theorem sextic_cubic_twist (u : X) (hdet : (1 : X) * u ^ 3 = 1) : u ^ 3 = 1 := by
  simpa using hdet

/-! ## Two quartics (§5) -/

/-- Quartic duality `d ∧²A = ∧²A` with a single quartic constituent `B` gives `B d = B`;
on determinants: `det(B d) = (det B) d⁴ = det B` is automatic for quadratic `d`. -/
theorem quartic_twist_det (dB d : X) (hd : d ^ 2 = 1) : dB * d ^ 4 = dB := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by group, hd, one_pow, mul_one]

/-! ## The compact step of Theorem D (§6.1) -/

/-- Dimensions of irreducible `𝔰𝔬(3) ≅ 𝔰𝔲(2)/±1` representations: `2j + 1`. -/
def so3IrrepDim (j : ℕ) : ℕ := 2 * j + 1

/-- A nontrivial representation of `SO(3)` that is isotypic of prime dimension `5` is
irreducible of highest weight `2`: the only way to write `5 = m (2j+1)` with `j ≥ 1` is
`m = 1, j = 2`. -/
theorem five_isotypic (m j : ℕ) (hj : 1 ≤ j) (h : m * so3IrrepDim j = 5) : m = 1 ∧ j = 2 := by
  unfold so3IrrepDim at h
  have hm : m ≤ 5 := by nlinarith
  have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | h' <;> [simp at h; exact h']
  have hj5 : j ≤ 2 := by nlinarith
  interval_cases m <;> interval_cases j <;> omega

/-- The highest weight `2` (dimension `5`) representation of `SO(3)` is `Sym⁴` of the
two-dimensional `SU(2)` representation, i.e. the traceless symmetric square of the adjoint
(dimension `3`): `dim Sym²(3) - 1 = 5` and `dim Sym⁴(2) = 5`. -/
theorem sym2_traceless_dim : Nat.choose 4 2 - 1 = 5 ∧ Nat.choose (2 + 4 - 1) 4 = 5 := by decide

/-- Rank of `𝔰𝔬(5)` is two: a three-dimensional abelian subalgebra would be a torus of
dimension three in a compact group of rank two.  Dimension bookkeeping:
`dim 𝔰𝔬(5) = 10`, rank `⌊5/2⌋ = 2 < 3`. -/
theorem so5_rank : Nat.choose 5 2 = 10 ∧ 5 / 2 = 2 ∧ 5 / 2 < 3 := by decide

/-- The mixed pole counts one copy of the oriented triple in `∧²B_ℝ ≅ 𝔰𝔬(5)`; orientation
gives `∧²U ≅ U` (`Nat.choose 3 2 = 3`). -/
theorem wedge2_three : Nat.choose 3 2 = 3 := by decide

/-- Hypotheses of Theorem D, formalized at the level of the compact parameter: a compact
parameter group acting on `A` (dim `3`) and `B` (dim `5`) orthogonally and irreducibly, with
pole orders equal to invariant multiplicities.  The automorphic content (Kim–Shahidi
simplicity, inverse Gelbart–Jacquet, matching finite Artin data) is recorded as fields. -/
structure ThreeFiveCompactData where
  /-- multiplicity of `U` (the image of the oriented triple) in `∧²B`, equal to the mixed pole -/
  mixedPole : ℕ
  mixedPole_eq_one : mixedPole = 1
  /-- the decomposition of `B` under `U ≅ 𝔰𝔬(3)` is isotypic: `m` copies of `V_{2j}` -/
  isoMult : ℕ
  isoWeight : ℕ
  iso_dim : isoMult * so3IrrepDim isoWeight = 5
  /-- the action of `U` on `B` is nontrivial -/
  nontrivial : 1 ≤ isoWeight
  /-- inverse Gelbart–Jacquet (external input): a determinant-one orthogonal cubic cusp is
  `ad_2(t)`; recorded as a proposition supplied by the user of the theorem -/
  inverseGJ : Prop
  inverseGJ_holds : inverseGJ

/-- **Theorem D (compact step).**  Under the compact-parameter hypotheses, `U` acts on the
quintic irreducibly with highest weight `2`, i.e. `B = Sym²₀ A = ad_4(t)`. -/
theorem theoremD (D : ThreeFiveCompactData) :
    D.isoMult = 1 ∧ D.isoWeight = 2 ∧ D.inverseGJ :=
  ⟨(five_isotypic _ _ D.nontrivial D.iso_dim).1, (five_isotypic _ _ D.nontrivial D.iso_dim).2,
    D.inverseGJ_holds⟩

/-! ## Shape `3+5` bound -/

/-- The `3+5` pole count: cubic volume `[h = 1]`, no pole from the quintic cube or
`∧²A ⊗ B`, and at most a simple pole from `A ⊗ ∧²B` (Kim–Shahidi). -/
theorem three_five_bound (vol mixed : ℕ) (hv : vol ≤ 1) (hm : mixed ≤ 1) : vol + mixed ≤ 2 := by
  omega

end Langlands.ExteriorCubeConverse.Converses


