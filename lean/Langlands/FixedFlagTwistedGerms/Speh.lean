import Langlands.FixedFlagTwistedGerms.PartitionChecks

/-!
# The `GL_5` Speh quotient `U(ρ,2) × 1` (Theorem C)

Formalization of Theorem C (`th:speh`) of Paper 33.

## Proved unconditionally

* **The subregular fibre over any field of characteristic `≠ 2`.**  In
  `L^⊥/L ≃ 𝔥 ⊕ ⟨b⟩` with bilinear form `xy' + yx' + b zz'`, take `v` in the normal form
  `(1, c/2, 0)` of norm `c ≠ 0` (every vector of norm `c` is carried there by the line
  Levi, by Witt extension).  The fibre of the cotangent moment map over `X = e ∧ v` is the
  set of isotropic lines of `D_X = v^⊥`.  We prove: every nonzero fibre point has
  nonzero first coordinate (`fibre_first_ne_zero`); the normalized fibre points are
  exactly `(1, -c/2, ±r/b)` when `cb = r^2` and there are none otherwise
  (`normalizedFibre_eq`); hence `|fibre| = 2` if `D_X` is split and `0` otherwise
  (`normalizedFibre_ncard`).
* **Uniqueness of the split orbit** (`split_class_unique`): the norm classes with split
  `D_X` form a single square class, namely that of `b`.
* **The coefficient (eq:coefficient)** (`SubregularData.coeff_formula`): with
  `c_O(M) = #(rational sheets) · c_{0}(σ)` and Huntsinger's `c_{0}(σ) = -d(ρ)/d(St_2)`,
  `c_O(M) = -2 d(ρ)/d(St_2) · 1_{D_X split}`.
* **Sign algebra**: the stable Aubert identity gives `η_ψ = Θ_{π_b} - Θ_{π_c}`
  (`stable_identity`); the Bessel coefficient is `1 - 0 = 1`.
* **The separating test and the wavefront** (`SpehGermData.speh_coefficient_ne_zero`,
  `SpehGermData.M_ne_T`, `SpehGermData.wavefront_eq`): `𝔭^m(S) = {[3,1,1]}`.
* **Partition bookkeeping**: `[3,2]_B = [3,1,1]` and the Arthur partition `[2,2,1]` of
  `ψ = 1 ⊕ (ρ ⊠ S_2^A)` has transpose `[3,2]` (`arthur_partition_speh`).

## Hypotheses (not formalized)

`SubregularData` and `SpehGermData` record the `p`-adic inputs as explicit fields:
Huntsinger's formal degree identity, the moment-map count of rational sheets
(Ciubotaru–Kim induction and étaleness), the Zelevinsky sequence `0 → T → M → S → 0`
with inherited extensions, the Roberts–Schmidt degenerate-model dimensions,
Mœglin–Waldspurger, the Liu–Lo–Shahidi Aubert identities, Oi/Ganapathy–Varma
nonstandard matching and Waldspurger's transfer of homogeneous germs.
-/

namespace FixedFlagTwistedGerms

open Classical

/-! ## The subregular fibre over a field -/

section Fibre

variable {K : Type*} [Field K]

/-- The bilinear form `xy' + yx' + b zz'` on `L^⊥/L ≃ 𝔥 ⊕ ⟨b⟩`. -/
def ternaryForm (b : K) (v w : K × K × K) : K := v.1 * w.2.1 + v.2.1 * w.1 + b * v.2.2 * w.2.2

/-- The normal form `(1, c/2, 0)` of a vector of norm `c`. -/
noncomputable def normalVec (c : K) : K × K × K := (1, c / 2, 0)

theorem ternaryForm_normalVec (b c : K) (h2 : (2 : K) ≠ 0) :
    ternaryForm b (normalVec c) (normalVec c) = c := by
  simp only [ternaryForm, normalVec]
  field_simp
  ring

/-- Points of the moment-map fibre over `X = e ∧ v`: isotropic vectors of `D_X = v^⊥`. -/
def IsFibrePoint (b : K) (v w : K × K × K) : Prop :=
  ternaryForm b w w = 0 ∧ ternaryForm b v w = 0

theorem isFibrePoint_normal_iff (b c : K) (h2 : (2 : K) ≠ 0) (w : K × K × K) :
    IsFibrePoint b (normalVec c) w ↔ w.2.1 = -(c / 2) * w.1 ∧ b * w.2.2 ^ 2 = c * w.1 ^ 2 := by
  obtain ⟨x, y, z⟩ := w
  have h2' : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  simp only [IsFibrePoint, ternaryForm, normalVec]
  constructor
  · rintro ⟨h1, h3⟩
    have hy : y = -(c / 2) * x := by linear_combination h3
    refine ⟨hy, ?_⟩
    subst hy
    linear_combination h1 + c * x ^ 2 * h2'
  · rintro ⟨hy, hz⟩
    subst hy
    constructor
    · linear_combination hz - c * x ^ 2 * h2'
    · ring

/-- Nonzero fibre points have nonzero first coordinate (so each fibre line has a unique
representative with first coordinate `1`). -/
theorem fibre_first_ne_zero {b c : K} (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) {w : K × K × K}
    (hw : IsFibrePoint b (normalVec c) w) (hne : w ≠ 0) : w.1 ≠ 0 := by
  rw [isFibrePoint_normal_iff b c h2] at hw
  intro hx
  obtain ⟨hy, hz⟩ := hw
  rw [hx] at hy hz
  have hz0 : w.2.2 = 0 := by
    have : b * w.2.2 ^ 2 = 0 := by simpa using hz
    simpa [hb] using this
  apply hne
  obtain ⟨x, y, z⟩ := w
  simp only at hx hy hz0
  simp [hx, hy, hz0, Prod.ext_iff]

/-- The fibre points normalized by first coordinate `1`. -/
def normalizedFibre (b c : K) : Set (K × K × K) :=
  {w | IsFibrePoint b (normalVec c) w ∧ w.1 = 1}

/-- **The fibre.**  If `cb = r^2` with `r ≠ 0`, the normalized fibre is
`{(1, -c/2, r/b), (1, -c/2, -r/b)}`, two distinct points. -/
theorem normalizedFibre_eq {b c r : K} (hb : b ≠ 0) (hr : r ≠ 0) (h2 : (2 : K) ≠ 0)
    (hcb : c * b = r * r) :
    normalizedFibre b c = {(1, -(c / 2), r / b), (1, -(c / 2), -(r / b))} ∧
      ((1 : K), -(c / 2), r / b) ≠ (1, -(c / 2), -(r / b)) := by
  have hsq : b * (r / b) ^ 2 = c := by
    rw [div_pow, mul_div_assoc', sq r, ← hcb, div_eq_iff (pow_ne_zero 2 hb)]
    ring
  constructor
  · ext ⟨x, y, z⟩
    simp only [normalizedFibre, Set.mem_ofPred_eq, isFibrePoint_normal_iff b c h2,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hz⟩, rfl⟩
      simp only [mul_one, one_pow] at hy hz
      have hfac : (b * z - r) * (b * z + r) = 0 := by linear_combination b * hz + hcb
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl ⟨rfl, hy, (eq_div_iff hb).mpr (by linear_combination h)⟩
      · refine Or.inr ⟨rfl, hy, ?_⟩
        have : z = -r / b := (eq_div_iff hb).mpr (by linear_combination h)
        rw [this, neg_div]
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨by ring, by rw [one_pow, mul_one]; exact hsq⟩, rfl⟩
      · exact ⟨⟨by ring, by rw [one_pow, mul_one, neg_sq]; exact hsq⟩, rfl⟩
  · intro h
    simp only [Prod.mk.injEq, true_and] at h
    have : 2 * (r / b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact hr (by simpa [hb] using h')

/-- If `cb` is not a square the fibre is empty. -/
theorem normalizedFibre_empty {b c : K} (h2 : (2 : K) ≠ 0) (hns : ¬ IsSquare (c * b)) :
    normalizedFibre b c = ∅ := by
  ext ⟨x, y, z⟩
  simp only [normalizedFibre, Set.mem_ofPred_eq, isFibrePoint_normal_iff b c h2,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hz⟩, rfl⟩
  apply hns
  refine ⟨b * z, ?_⟩
  simp only [one_pow, mul_one] at hz
  rw [← hz]
  ring

/-- **The rational fibre has two points if `D_X` is split and none otherwise.**  Here
`D_X` is split iff `cb` is a square (the determinant criterion in dimension two). -/
theorem normalizedFibre_ncard {b c : K} (hb : b ≠ 0) (hc : c ≠ 0) (h2 : (2 : K) ≠ 0) :
    (normalizedFibre b c).ncard = if IsSquare (c * b) then 2 else 0 := by
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp [hb, hc] at hr
    obtain ⟨heq, hne⟩ := normalizedFibre_eq hb hr0 h2 hr
    rw [heq, Set.ncard_pair hne]
  · rw [normalizedFibre_empty h2 hsq, Set.ncard_empty]

/-- **Exactly one split class.**  The classes `c` with `D_X` split are the square class
of `b`: `b` itself is split, and any two split classes differ by a square. -/
theorem split_class_unique {b : K} (hb : b ≠ 0) :
    IsSquare (b * b) ∧ ∀ c c' : K, c' ≠ 0 → IsSquare (c * b) → IsSquare (c' * b) →
      IsSquare (c / c') := by
  refine ⟨⟨b, rfl⟩, ?_⟩
  rintro c c' hc' ⟨r, hr⟩ ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [hb, hc'] at hs
  refine ⟨r / s, ?_⟩
  field_simp
  have : c * (s * s) = c' * (r * r) := by rw [← hr, ← hs]; ring
  linear_combination this

end Fibre

/-! ## The standard-module coefficient -/

/-- Inputs for (eq:coefficient) at the pinned split `SO_5` point over `F`.  The orbit `O`
of shape `[3,1,1]` is represented by `X = e ∧ v` with norm class `c O` of `v̄` in
`L^⊥/L ≃ 𝔥 ⊕ ⟨b⟩`. -/
structure SubregularData (F : Type*) [Field F] (Orbit : Type*) where
  b : F
  b_ne : b ≠ 0
  two_ne : (2 : F) ≠ 0
  norm : Orbit → F
  norm_ne : ∀ O, norm O ≠ 0
  /-- `d(ρ)` and `d(St_2)`. -/
  dRho : ℝ
  dSt : ℝ
  /-- `c_{0}(σ)` on `GL_2(F)`. -/
  cZeroSigma : ℝ
  /-- Huntsinger, Prop. 1, on `PGL_2(F)`. -/
  huntsinger : cZeroSigma = -(dRho / dSt)
  /-- The coefficient `c_O(M, flip)`. -/
  cM : Orbit → ℝ
  /-- Theorem A + Ciubotaru–Kim induction from the zero orbit of the Siegel-type Levi:
  each rational sheet of the étale cotangent moment map over `X` contributes one copy of
  `c_{0}(σ)`; the rational sheets are the rational fibre points. -/
  sheets : ∀ O, cM O = ((normalizedFibre b (norm O)).ncard : ℝ) * cZeroSigma

namespace SubregularData

variable {F : Type*} [Field F] {Orbit : Type*}

/-- **(eq:coefficient)** `c_O(M, flip) = -2 d(ρ)/d(St_2) · 1_{D_X split}`. -/
theorem coeff_formula (D : SubregularData F Orbit) (O : Orbit) :
    D.cM O = -2 * (D.dRho / D.dSt) * (if IsSquare (D.norm O * D.b) then 1 else 0) := by
  rw [D.sheets, normalizedFibre_ncard D.b_ne (D.norm_ne O) D.two_ne, D.huntsinger]
  split_ifs <;> push_cast <;> ring

/-- The coefficient vanishes off the split orbit and is nonzero on it. -/
theorem coeff_ne_zero_iff (D : SubregularData F Orbit) (hρ : 0 < D.dRho) (hS : 0 < D.dSt)
    (O : Orbit) : D.cM O ≠ 0 ↔ IsSquare (D.norm O * D.b) := by
  rw [coeff_formula]
  split_ifs with h
  · simp only [h, iff_true, mul_one]
    have : D.dRho / D.dSt ≠ 0 := div_ne_zero hρ.ne' hS.ne'
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · norm_num at h1
    · exact this h1
  · simp [h]

end SubregularData

/-- `c_{0}(St_2) = -1`: `c_{0}(1) = 1` and Borel induction contributes only the regular
orbit, so `c_{0}(1) + c_{0}(St_2) = 0`. -/
theorem steinberg_zero_coeff {cOne cSt : ℝ} (hone : cOne = 1) (hps : cOne + cSt = 0) :
    cSt = -1 := by linarith

/-! ## Signs -/

/-- **The stable Aubert identity.**  If `D_K(Θ_{π_a}) = -Θ_{π_b}`, `D_K(Θ_{π_c}) = Θ_{π_c}`
and `D_K(Θ_{π_a} + Θ_{π_c}) = β η` with `β = -1`, then `η = Θ_{π_b} - Θ_{π_c}`. -/
theorem stable_identity {A : Type*} [AddCommGroup A] (DK : A →+ A) (a b c η : A)
    (ha : DK a = -b) (hc : DK c = c) (hβ : DK (a + c) = -η) : η = b - c := by
  rw [map_add, ha, hc] at hβ
  have := congrArg Neg.neg hβ
  simp only [neg_neg, neg_add_rev] at this
  rw [← this]
  abel

/-- The Whittaker sign on `S`: `(-1)^2 β(φ_ψ) = -1` for `β = -1`. -/
theorem whittaker_sign : ((-1 : ℤ) ^ 2) * (-1) = -1 := by norm_num

/-- The twisted Aubert character of `T`: `Θ_T - Θ_M = -Θ_S` from `Θ_M = Θ_T + Θ_S`. -/
theorem twisted_aubert_T {A : Type*} [AddCommGroup A] (M T S : A) (hseq : M = T + S) :
    T - M = -S := by rw [hseq]; abel

/-! ## The separating test and the wavefront of the Speh quotient -/

/-- The inputs to the separating test of ``5–6.  `Orbit` indexes the rational nilpotent
orbits of `𝔰𝔬_5(F)` with partitions `part`; `Orbit6` the rational orbits of dimension six
(shape `[3,1,1]`); `Orbit6C` the rational `[2,2]`-orbits of `𝔰𝔭_4(F)`. -/
structure SpehGermData (Orbit Orbit6C : Type*) [Fintype Orbit] [Fintype Orbit6C] where
  part : Orbit → List ℕ
  part_isPartition : ∀ O, isPartition (part O) = true
  part_sum : ∀ O, (part O).sum = 5
  part_B : ∀ O, classical (part O) .B = true
  /-- Dimension-six coefficients of `M`, `T`, `S` and of `η_ψ`. -/
  cM : Orbit → ℝ
  cT : Orbit → ℝ
  cS : Orbit → ℝ
  cEta : Orbit6C → ℝ
  /-- Zelevinsky: `0 → T → M → S → 0` with inherited extensions, so
  `Θ_M = Θ_T + Θ_S` and the same for every homogeneous germ. -/
  exact_sequence : ∀ O, cM O = cT O + cS O
  /-- The split rational orbit `𝓔_split` of shape `[2,2]`. -/
  eSplit : Orbit6C
  /-- Roberts–Schmidt + Mœglin–Waldspurger: the split degenerate-model dimensions of
  `π_b` and `π_c`. -/
  besselB : ℕ
  besselC : ℕ
  bessel_values : besselB = 1 ∧ besselC = 0
  /-- `η = Θ_{π_b} - Θ_{π_c}` and MW identify the maximal coefficient at `𝓔_split`. -/
  eta_split : cEta eSplit = (besselB : ℝ) - besselC
  /-- A regular test `f_C` pairing `1` with `μ̂_{𝓔_split}` and `0` with the other
  dimension-six transforms, and its regular match `f_B` with pairing weights `w` on the
  dimension-six orbits of `𝔰𝔬_5`. -/
  testC : Orbit6C → ℝ
  testC_split : testC eSplit = 1
  testC_other : ∀ E, E ≠ eSplit → testC E = 0
  w : Orbit → ℝ
  w_support : ∀ O, part O ≠ [3, 1, 1] → w O = 0
  /-- Endoscopic transfer of homogeneous germs (eq:homog), dimension six. -/
  transfer6 : ∑ O, w O * cS O = ∑ E, testC E * cEta E
  /-- Dimension eight: nongenericity of `η` and transfer give a vanishing regular germ
  of `S`. -/
  regular_vanishes : ∀ O, part O = [5] → cS O = 0

namespace SpehGermData

variable {Orbit Orbit6C : Type*} [Fintype Orbit] [Fintype Orbit6C]

/-- The test value on `η` is the split Bessel coefficient `1` (eq:bessel). -/
theorem test_eta (D : SpehGermData Orbit Orbit6C) : ∑ E, D.testC E * D.cEta E = 1 := by
  classical
  rw [Fintype.sum_eq_single D.eSplit (fun E hE => by rw [D.testC_other E hE, zero_mul]),
    D.testC_split, one_mul, D.eta_split, D.bessel_values.1, D.bessel_values.2]
  norm_num

/-- **(eq:difference)** `Θ_{M,6}(f_B) - Θ_{T,6}(f_B) = 1`. -/
theorem difference (D : SpehGermData Orbit Orbit6C) :
    ∑ O, D.w O * (D.cM O - D.cT O) = 1 := by
  have : ∀ O, D.cM O - D.cT O = D.cS O := fun O => by rw [D.exact_sequence]; ring
  simp only [this]
  rw [D.transfer6, D.test_eta]

/-- The dimension-six germs of `M` and `T` differ. -/
theorem M_ne_T (D : SpehGermData Orbit Orbit6C) : D.cM ≠ D.cT := by
  intro h
  have := D.difference
  simp [h] at this

/-- **The separating test detects a nonzero `[3,1,1]`-coefficient of `S`.** -/
theorem speh_coefficient_ne_zero (D : SpehGermData Orbit Orbit6C) :
    ∃ O, D.part O = [3, 1, 1] ∧ D.cS O ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := D.transfer6
  rw [D.test_eta] at h1
  have h0 : ∑ O, D.w O * D.cS O = 0 := by
    apply Finset.sum_eq_zero
    intro O _
    by_cases hp : D.part O = [3, 1, 1]
    · rw [hcon O hp, mul_zero]
    · rw [D.w_support O hp, zero_mul]
  rw [h0] at h1
  exact zero_ne_one h1

/-- The type-`B` partitions of `5`. -/
theorem part_cases (D : SpehGermData Orbit Orbit6C) (O : Orbit) :
    D.part O = [5] ∨ D.part O = [3, 1, 1] ∨ D.part O = [2, 2, 1] ∨ D.part O = [1, 1, 1, 1, 1] := by
  have hmem : D.part O ∈ (partitions 5).filter (fun l => classical l .B) :=
    List.mem_filter.mpr ⟨mem_partitions_iff.mpr ⟨D.part_isPartition O, D.part_sum O⟩,
      D.part_B O⟩
  rw [typeB_five_chain] at hmem
  simpa using hmem

/-- `𝔭^m(S)`: dominance-maximal partitions of orbits with nonzero coefficient. -/
def wavefront (D : SpehGermData Orbit Orbit6C) : Set (List ℕ) :=
  {μ | (∃ O, D.part O = μ ∧ D.cS O ≠ 0) ∧
    ∀ O, D.cS O ≠ 0 → dominates (D.part O) μ = true → D.part O = μ}

/-- **Theorem C, conditional on the germ inputs.**  `𝔭^m(S) = {[3,1,1]}`. -/
theorem wavefront_eq (D : SpehGermData Orbit Orbit6C) : D.wavefront = {[3, 1, 1]} := by
  obtain ⟨O₀, hO₀, hc₀⟩ := D.speh_coefficient_ne_zero
  ext μ
  simp only [wavefront, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨O, rfl, hO⟩, hmax⟩
    rcases D.part_cases O with h | h | h | h
    · exact absurd (D.regular_vanishes O h) hO
    · exact h
    · have := hmax O₀ hc₀ (by rw [hO₀, h]; decide)
      rw [hO₀, h] at this
      exact absurd this (by decide)
    · have := hmax O₀ hc₀ (by rw [hO₀, h]; decide)
      rw [hO₀, h] at this
      exact absurd this (by decide)
  · rintro rfl
    refine ⟨⟨O₀, hO₀, hc₀⟩, ?_⟩
    intro O hO hdom
    rcases D.part_cases O with h | h | h | h
    · exact absurd (D.regular_vanishes O h) hO
    · exact h
    · rw [h] at hdom; exact absurd hdom (by decide)
    · rw [h] at hdom; exact absurd hdom (by decide)

end SpehGermData

/-- The Arthur partition of `ψ = 1 ⊕ (ρ ⊠ S_2^A)` (`ρ` two-dimensional) is `[2,2,1]`; its
transpose is `[3,2]` with `B`-collapse `[3,1,1]`, matching `𝔭^m(S)` (Conjecture 1.3 of
Liu–Shahidi for this parameter). -/
theorem arthur_partition_speh :
    partTranspose [2, 2, 1] = [3, 2] ∧ IsCollapse .B [3, 2] [3, 1, 1] ∧
      addRows (double [1, 1]) [1] = [3, 2] :=
  ⟨by decide, collapse_three_two_B, by decide⟩

end FixedFlagTwistedGerms

