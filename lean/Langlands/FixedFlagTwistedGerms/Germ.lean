import Mathlib

/-!
# The fixed-flag twisted character germ (Theorem A, algebraic layer)

This module formalizes the algebraic skeleton of Theorem A (`th:flags`) of Paper 33.
The deep `p`-adic inputs — Lemaire's twisted parabolic descent
(*Caractères tordus*, `7.3, Cor. 3), Clozel's twisted expansion and the ordinary
induced-character formula — are **not** formalized; they are recorded as fields of the
explicit hypothesis structure `TwistedDescentData`.  Everything that the paper derives
from them by algebra is proved:

* `det_one_sub_sq`: `det(1 - h^2) = det(1 - h) det(1 + h)` on any tangent space;
* `abs_det_one_sub_sq_of_unit`: if `|det(1 + h)| = 1` (true near `1` for odd `p`,
  `padicInt_one_add_isUnit`) then `|det(1-h^2)| = |det(1-h)|`;
* `jacobian_identity`: `|det D|^{1/2} |det(1 - D^{-1})| = (|det(1-D)| |det(1-D^{-1})|)^{1/2}`,
  the normalized descent Jacobian of `2.2`;
* `trace_kronecker_flip`: `tr((D ⊗ E) ∘ flip) = tr(DE)`, the outer-factor trace identity
  of `2.1`;
* `flagGerm_eq_ordinary`: with trivial middle data the fixed-flag sum (`eq:flags`)
  regroups into the orbit sum (`eq:ordinary`);
* `flagGerm_split_two_orbits`: in split even symmetric maximal rank, the ordinary sum has
  exactly the two orbit summands, which agree after transport by a determinant `-1`
  isometry;
* `flagGerm_eq_zero_of_isEmpty`: with no rational fixed flag (nonsplit even orthogonal,
  `m = 0`) the germ vanishes.
-/

namespace FixedFlagTwistedGerms

open Matrix

/-! ## Determinant algebra on the flag tangent -/

section Det

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- `1 - h^2 = (1 - h)(1 + h)` on the tangent, at the level of determinants. -/
theorem det_one_sub_sq (h : Matrix n n R) :
    det (1 - h * h) = det (1 - h) * det (1 + h) := by
  rw [← det_mul]
  congr 1
  noncomm_ring

/-- If `1 + h` has unit absolute determinant, the tangent determinants of `h` and
`h^2` have the same absolute value. -/
theorem abs_det_one_sub_sq_of_unit {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (h : Matrix n n F) (hunit : v (det (1 + h)) = 1) :
    v (det (1 - h * h)) = v (det (1 - h)) := by
  rw [det_one_sub_sq, map_mul, hunit, mul_one]

/-- On the negative eigenspace the twisted factor is `1 + h`; near the identity this is
`2` plus a topologically nilpotent term, hence a unit in `ℤ_p` for odd `p`. -/
theorem padicInt_one_add_isUnit {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : ℤ_[p]}
    (hx : ‖x - 1‖ < 1) : IsUnit (1 + x) := by
  rw [PadicInt.isUnit_iff]
  have h2 : ‖(2 : ℤ_[p])‖ = 1 := by
    have : ((2 : ℕ) : ℤ_[p]) = 2 := by norm_num
    rw [← this, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out) Nat.prime_two).mpr hp
  have hsum : (1 + x) = 2 + (x - 1) := by ring
  rw [hsum]
  have hne : ‖(x - 1)‖ ≠ ‖(2 : ℤ_[p])‖ := by rw [h2]; exact ne_of_lt hx
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne.symm, h2]
  exact max_eq_left (le_of_lt hx)

/-- The normalized descent Jacobian.  With `a = |det D|`, `b = |det(1-D)|`,
`c = |det(1 - D^{-1})|` and `det(1 - D) = (-1)^n det D det(1 - D^{-1})`, so that
`b = a c`, one has `a^{1/2} c = (b c)^{1/2}`. -/
theorem jacobian_identity {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b = a * c) :
    Real.sqrt a * c = Real.sqrt (b * c) := by
  rw [hb, show a * c * c = a * (c * c) by ring, Real.sqrt_mul ha, Real.sqrt_mul_self hc]

/-- `det(1 - D) = det(-D) det(1 - D^{-1})` for invertible `D`, the identity behind
`b = a c` in `jacobian_identity`. -/
theorem det_one_sub_eq (D : Matrix n n R) (hD : IsUnit D.det) :
    det (1 - D) = det (-D) * det (1 - D⁻¹) := by
  rw [← det_mul]
  congr 1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_nonsing_inv D hD]
  abel

/-- The twisted-modulus factor is trivial when `D` is unipotent-like: if
`|det D| = 1` then the normalized Jacobian is `|det(1 - D^{-1})|` and equals
`(|det(1-D)| |det(1-D^{-1})|)^{1/2}`. -/
theorem jacobian_of_unit_modulus {b c : ℝ} (hc : 0 ≤ c) (hb : b = c) :
    c = Real.sqrt (b * c) := by
  rw [hb, Real.sqrt_mul_self hc]

/-- **The outer-factor trace identity.**  The trace of `(D ⊗ E) ∘ flip` on `W ⊗ W` is
`tr(DE)`. -/
theorem trace_kronecker_flip {m : Type*} [Fintype m] [DecidableEq m] (D E : Matrix m m R) :
    trace (kroneckerMap (· * ·) D E * Matrix.of (fun (i : m × m) (j : m × m) =>
      if i.1 = j.2 ∧ i.2 = j.1 then (1 : R) else 0)) = trace (D * E) := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_eq_single (b, a)]
  · simp [kroneckerMap_apply]
  · rintro ⟨x, y⟩ hxy
    rw [Matrix.of_apply, ite_eq_right_iff.mpr, mul_zero]
    rintro ⟨h1, h2⟩
    exact absurd (Prod.ext h1 h2) hxy

end Det

/-! ## The fixed-flag summation formula -/

/-- Abstract data at a regular element `h` near `1` (Theorem A).  `Fl` is the finite
set `𝓕_r(h)` of rational `h`-stable totally isotropic `r`-planes, partitioned into
`H(F)`-orbits `orbit : Fl → O` on `IGr_r(V)(F)`.  For each flag the record stores the
Levi character values and the absolute tangent determinant. -/
structure FixedFlagData (Fl O : Type*) [Fintype Fl] where
  /-- `Θ_σ(a_U^2)`. -/
  outer : Fl → ℝ
  /-- `Θ_{τ, A_U}(b_U θ_{0,U})`. -/
  middle : Fl → ℝ
  /-- `|det_F(1 - h^2 | T_U)|_F`. -/
  tangentDet : Fl → ℝ
  tangentDet_pos : ∀ U, 0 < tangentDet U
  /-- The `H(F)`-orbit of the isotropic plane. -/
  orbit : Fl → O

namespace FixedFlagData

variable {Fl O : Type*} [Fintype Fl]

/-- The right side of (`eq:flags`). -/
noncomputable def germ (D : FixedFlagData Fl O) : ℝ :=
  ∑ U, D.outer U * D.middle U / D.tangentDet U

/-- The contribution of an orbit: the fixed points of `h^2` in `H/Q_U`. -/
noncomputable def orbitTerm [DecidableEq O] (D : FixedFlagData Fl O) (o : O) : ℝ :=
  ∑ U ∈ Finset.univ.filter (fun U => D.orbit U = o), D.outer U * D.middle U / D.tangentDet U

/-- **(`eq:flags`) ⟹ (`eq:ordinary`).** The fixed-flag sum regroups into a sum over
`H(F)`-orbits of isotropic planes. -/
theorem germ_eq_sum_orbitTerm [Fintype O] [DecidableEq O] (D : FixedFlagData Fl O) :
    D.germ = ∑ o, D.orbitTerm o := by
  unfold germ orbitTerm
  rw [← Finset.sum_fiberwise_of_maps_to (g := D.orbit) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

/-- With trivial middle data (`m = 0`, `τ = 1`) the middle weight is `1` and each orbit
term is the ordinary fixed-point formula for `i_{Q_U}^H(σ ⊠ 1)` at `h^2`. -/
theorem germ_trivial_middle [Fintype O] [DecidableEq O] (D : FixedFlagData Fl O)
    (hmid : ∀ U, D.middle U = 1) :
    D.germ = ∑ o, ∑ U ∈ Finset.univ.filter (fun U => D.orbit U = o), D.outer U / D.tangentDet U := by
  rw [germ_eq_sum_orbitTerm]
  unfold orbitTerm
  simp [hmid]

/-- **Vanishing.** With no rational fixed flag the germ is zero. -/
theorem germ_eq_zero_of_isEmpty [IsEmpty Fl] (D : FixedFlagData Fl O) : D.germ = 0 := by
  simp [germ]

/-- **The split even maximal-rank case.**  If the orbits are indexed by `Fin 2` and a
bijection `ε` of `Fl` (a determinant `-1` isometry) exchanges the two orbits and
preserves the inducing data, the ordinary sum has two equal summands. -/
theorem germ_split_two_orbits (D : FixedFlagData Fl (Fin 2)) (ε : Fl ≃ Fl)
    (hswap : ∀ U, D.orbit (ε U) = 1 - D.orbit U) (hout : ∀ U, D.outer (ε U) = D.outer U)
    (hmid : ∀ U, D.middle (ε U) = D.middle U) (htan : ∀ U, D.tangentDet (ε U) = D.tangentDet U) :
    D.germ = D.orbitTerm 0 + D.orbitTerm 1 ∧ D.orbitTerm 0 = D.orbitTerm 1 := by
  refine ⟨by rw [germ_eq_sum_orbitTerm, Fin.sum_univ_two], ?_⟩
  unfold orbitTerm
  apply Finset.sum_nbij' ε ε.symm
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    rw [hswap, hU]; rfl
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
    have := hswap (ε.symm U)
    rw [Equiv.apply_symm_apply, hU] at this
    revert this
    generalize D.orbit (ε.symm U) = x
    fin_cases x <;> decide
  · intro U _; simp
  · intro U _; simp
  · intro U _; rw [hout, hmid, htan]

end FixedFlagData

/-- **Theorem A, conditional on twisted descent.**  `TwistedDescentData` packages the
deep inputs for a fixed regular `h`: Lemaire's descent identifies the twisted character
`Θ_{I, flip ⊗ A}(hθ_B)` with the fixed-flag sum, and (for trivial middle data) the
ordinary induced character formula identifies each orbit term with
`Θ_{i_{Q_U}^H(σ ⊠ 1)}(h^2)`. -/
structure TwistedDescentData (Fl O : Type*) [Fintype Fl] [Fintype O] [DecidableEq O] where
  flags : FixedFlagData Fl O
  /-- `Θ_{I, flip ⊗ A}(hθ_B)`. -/
  twistedCharacter : ℝ
  /-- `Θ_{i_{Q_U}^H(σ ⊠ 1)}(h^2)` for the orbit `o`. -/
  inducedCharacter : O → ℝ
  /-- Lemaire `7.3 Cor. 3, with the absolute tangent normalization. -/
  descent : twistedCharacter = flags.germ
  /-- The ordinary induced character formula on each connected isotropic-flag orbit. -/
  induced_formula : (∀ U, flags.middle U = 1) → ∀ o, inducedCharacter o = flags.orbitTerm o

namespace TwistedDescentData

variable {Fl O : Type*} [Fintype Fl] [Fintype O] [DecidableEq O]

/-- (`eq:flags`). -/
theorem flags_formula (T : TwistedDescentData Fl O) :
    T.twistedCharacter = ∑ U, T.flags.outer U * T.flags.middle U / T.flags.tangentDet U :=
  T.descent

/-- (`eq:ordinary`). -/
theorem ordinary_formula (T : TwistedDescentData Fl O) (hmid : ∀ U, T.flags.middle U = 1) :
    T.twistedCharacter = ∑ o, T.inducedCharacter o := by
  rw [T.descent, FixedFlagData.germ_eq_sum_orbitTerm]
  exact Finset.sum_congr rfl fun o _ => (T.induced_formula hmid o).symm

/-- No fixed flags: the germ vanishes. -/
theorem vanishing [IsEmpty Fl] (T : TwistedDescentData Fl O) : T.twistedCharacter = 0 := by
  rw [T.descent, FixedFlagData.germ_eq_zero_of_isEmpty]

end TwistedDescentData

end FixedFlagTwistedGerms

