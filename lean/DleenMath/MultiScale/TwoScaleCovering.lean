import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Universal two-scale covering inequality and Hausdorff dimension one

For coprime integers `d, e ≥ 2`, any nonempty subset `B` of the unit circle
`𝕋 = ℝ / ℤ` obeying the two-scale preimage inclusion
`d⁻¹ B ⊆ B ∪ e⁻¹ B` satisfies the finite covering inequality:
for every finite cover `B ⊆ ⋃ i ∈ s, J i` with `diam(J i) < d ^ (-m i)`,
`∑ i ∈ s, (m i + 1) * d ^ (-m i) ≥ 1`.

When `B` is closed (hence compact), extracting a finite open subcover yields
`0 < μH[σ] B` for every `σ < 1`, and therefore `dimH B = 1`. This unifies and
upgrades both pure classes of five-slot Cartier survivors (antipodal-free with
`(d, e) = (3, 2)` and symmetric with `(d, e) = (2, 3)`) to full Hausdorff
dimension one.

No `sorry`, no new axioms, no `native_decide`.
-/

namespace DleenMath.MultiScale.TwoScaleCovering

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- The unit circle `𝕋 = ℝ / ℤ` with its standard quotient norm metric. -/
abbrev CircleT := UnitAddCircle

/-- Two distinct elements in the same `d^m`-torsion coset of `𝕋` are separated
by at least `1 / d^m`. -/
theorem dist_ge_inv_pow_of_nsmul_eq {d m : ℕ} (hd : 0 < d) {x y : CircleT}
    (hxy : x ≠ y) (h : d ^ m • x = d ^ m • y) :
    ((d : ℝ) ^ m)⁻¹ ≤ dist x y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hd) m
  have hsub : d ^ m • (x - y) = 0 := by
    rw [smul_sub, h, sub_self]
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x - y)
  let t' : ℝ := t - (round t : ℝ)
  have hmk : (t' : CircleT) = x - y := by
    have hround : (((round t : ℤ) : ℝ) : CircleT) = 0 := by
      have : ((round t : ℤ) : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := ⟨round t, by simp⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr this
    have : (t' : CircleT) = (t : CircleT) - (((round t : ℤ) : ℝ) : CircleT) := by
      simp [t', QuotientAddGroup.mk_sub]
    rw [this, hround, sub_zero, ht]
  have hnorm : ‖x - y‖ = |t'| := by
    rw [← ht, UnitAddCircle.norm_eq]
  have hdm : (((d ^ m : ℕ) : ℝ) * t' : CircleT) = 0 := by
    have : (d ^ m • (t' : CircleT)) = (((d ^ m : ℕ) : ℝ) * t' : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [← this, hmk, hsub]
  rw [QuotientAddGroup.eq_zero_iff] at hdm
  obtain ⟨k, hk⟩ := hdm
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, Int.cast_zero] at hk
    have ht0 : t' = 0 := by
      have hne' : ((d ^ m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_ne_zero m hd.ne')
      exact (mul_eq_zero.mp hk.symm).resolve_left hne'
    apply hne
    rw [← hmk, ht0]
    rfl
  have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    exact_mod_cast this
  have habs : |(k : ℝ)| = (d : ℝ) ^ m * |t'| := by
    rw [hk, abs_mul, Nat.cast_pow, abs_of_pos hd_pos]
  rw [dist_eq_norm, hnorm, inv_le_iff_one_le_mul₀ hd_pos]
  linarith

/-- Explicit enumeration of the `d^k` solutions of `d^k • η = (b₀ : 𝕋)`. -/
noncomputable def dyadicRoot (d : ℕ) (b₀ : ℝ) (k : ℕ) (t : Fin (d ^ k)) : CircleT :=
  (((b₀ + (t.val : ℝ)) / (d : ℝ) ^ k : ℝ) : CircleT)

theorem dyadicRoot_zero (d : ℕ) (b₀ : ℝ) (t : Fin (d ^ 0)) :
    dyadicRoot d b₀ 0 t = (b₀ : CircleT) := by
  have ht : t.val = 0 := by have := t.isLt; simp at this; omega
  simp [dyadicRoot, ht]

theorem nsmul_dyadicRoot_succ {d : ℕ} (hd : 0 < d) (b₀ : ℝ) (k : ℕ) (t : Fin (d ^ (k + 1))) :
    d • dyadicRoot d b₀ (k + 1) t =
      dyadicRoot d b₀ k ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdk0 : (d : ℝ) ^ k ≠ 0 := pow_ne_zero k hd0
  unfold dyadicRoot
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
  have hdiv : (t.val : ℝ) = ((t.val % d ^ k : ℕ) : ℝ) + ((t.val / d ^ k : ℕ) : ℝ) * (d : ℝ) ^ k := by
    have := (Nat.mod_add_div t.val (d ^ k)).symm
    have h' : (t.val : ℝ) = ((t.val % d ^ k : ℕ) : ℝ) + (d : ℝ) ^ k * ((t.val / d ^ k : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  refine ⟨-((t.val / d ^ k : ℕ) : ℤ), ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]
  have hpow : (d : ℝ) ^ (k + 1) = (d : ℝ) ^ k * (d : ℝ) := pow_succ (d : ℝ) k
  rw [hpow, hdiv]
  field_simp [hd0, hdk0]
  ring

theorem dyadicRoot_injective {d : ℕ} (hd : 0 < d) (b₀ : ℝ) (k : ℕ) :
    Function.Injective (dyadicRoot d b₀ k) := by
  intro t₁ t₂ h
  have hdk0 : (d : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hd.ne')
  unfold dyadicRoot at h
  rw [QuotientAddGroup.eq] at h
  obtain ⟨z, hz⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hz
  have heq : ((t₂.val : ℤ) - (t₁.val : ℤ) : ℝ) = (z : ℝ) * ((d ^ k : ℕ) : ℝ) := by
    have h2 : ((t₂.val : ℝ) - (t₁.val : ℝ)) / (d : ℝ) ^ k = (z : ℝ) := by
      linarith [show (b₀ + (t₂.val : ℝ)) / (d : ℝ) ^ k - (b₀ + (t₁.val : ℝ)) / (d : ℝ) ^ k =
        ((t₂.val : ℝ) - (t₁.val : ℝ)) / (d : ℝ) ^ k by ring]
    have h3 := (div_eq_iff hdk0).mp h2
    push_cast
    linarith
  have heqZ : (t₂.val : ℤ) - (t₁.val : ℤ) = z * ((d ^ k : ℕ) : ℤ) := by exact_mod_cast heq
  have hlt1 : (t₁.val : ℤ) < ((d ^ k : ℕ) : ℤ) := by exact_mod_cast t₁.isLt
  have hlt2 : (t₂.val : ℤ) < ((d ^ k : ℕ) : ℤ) := by exact_mod_cast t₂.isLt
  have hz0 : z = 0 := by nlinarith
  have hval : t₁.val = t₂.val := by
    rw [hz0, zero_mul] at heqZ
    omega
  exact Fin.ext hval

theorem nsmul_dyadicRoot_eq_of_mod_eq {d : ℕ} (hd : 0 < d) (b₀ : ℝ) {M m : ℕ} (hm : m ≤ M)
    {t₁ t₂ : Fin (d ^ M)} (hmod : t₁.val % d ^ (M - m) = t₂.val % d ^ (M - m)) :
    d ^ m • dyadicRoot d b₀ M t₁ = d ^ m • dyadicRoot d b₀ M t₂ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hM : (d : ℝ) ^ M = (d : ℝ) ^ m * (d : ℝ) ^ (M - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hdm0 : (d : ℝ) ^ (M - m) ≠ 0 := pow_ne_zero _ hd0
  unfold dyadicRoot
  rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul,
    nsmul_eq_mul, nsmul_eq_mul, QuotientAddGroup.eq]
  have h1 := (Nat.mod_add_div t₁.val (d ^ (M - m))).symm
  have h2 := (Nat.mod_add_div t₂.val (d ^ (M - m))).symm
  refine ⟨((t₂.val / d ^ (M - m) : ℕ) : ℤ) - ((t₁.val / d ^ (M - m) : ℕ) : ℤ), ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_natCast, Nat.cast_pow]
  have h1r : (t₁.val : ℝ) = ((t₁.val % d ^ (M - m) : ℕ) : ℝ) +
      (d : ℝ) ^ (M - m) * ((t₁.val / d ^ (M - m) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2r : (t₂.val : ℝ) = ((t₂.val % d ^ (M - m) : ℕ) : ℝ) +
      (d : ℝ) ^ (M - m) * ((t₂.val / d ^ (M - m) : ℕ) : ℝ) := by exact_mod_cast h2
  rw [hM, h1r, h2r, hmod]
  field_simp [hd0, hdm0]
  ring

section ShiftStep
open Classical in
/-- Recursive shift function choosing `j(t) ∈ {j(parent), j(parent) + 1}` so that
`e ^ j(t) • dyadicRoot d b₀ k t ∈ B`. -/
noncomputable def shiftStep {d e : ℕ} (hd : 0 < d) {B : Set CircleT}
    (b₀ : ℝ) (hb : (b₀ : CircleT) ∈ B)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    (k : ℕ) → { j : Fin (d ^ k) → ℕ // ∀ t, e ^ j t • dyadicRoot d b₀ k t ∈ B }
  | 0 => ⟨fun _ => 0, fun t => by simpa [dyadicRoot_zero] using hb⟩
  | k + 1 =>
    let prev := shiftStep hd b₀ hb hB k
    let p (t : Fin (d ^ (k + 1))) : Fin (d ^ k) :=
      ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩
    ⟨fun t =>
      if e ^ prev.1 (p t) • dyadicRoot d b₀ (k + 1) t ∈ B
      then prev.1 (p t)
      else prev.1 (p t) + 1,
     fun t => by
      dsimp only
      split_ifs with h0
      · exact h0
      · have hmem : d • (e ^ prev.1 (p t) • dyadicRoot d b₀ (k + 1) t) ∈ B := by
          rw [smul_comm, nsmul_dyadicRoot_succ hd b₀ k t]
          exact prev.2 (p t)
        rcases hB _ hmem with h | h
        · exact absurd h h0
        · rw [pow_succ', mul_smul]
          exact h⟩

open Classical in
theorem shiftStep_parent_bounds {d e : ℕ} (hd : 0 < d) {B : Set CircleT}
    (b₀ : ℝ) (hb : (b₀ : CircleT) ∈ B)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    (k : ℕ) (t : Fin (d ^ (k + 1))) :
    (shiftStep hd b₀ hb hB k).1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ ≤
      (shiftStep hd b₀ hb hB (k + 1)).1 t ∧
    (shiftStep hd b₀ hb hB (k + 1)).1 t ≤
      (shiftStep hd b₀ hb hB k).1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ + 1 := by
  dsimp only [shiftStep]
  split_ifs <;> omega

theorem shiftStep_ancestor_bounds_add {d e : ℕ} (hd : 0 < d) {B : Set CircleT}
    (b₀ : ℝ) (hb : (b₀ : CircleT) ∈ B)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    (k m : ℕ) (t : Fin (d ^ (k + m))) :
    (shiftStep hd b₀ hb hB k).1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ ≤
      (shiftStep hd b₀ hb hB (k + m)).1 t ∧
    (shiftStep hd b₀ hb hB (k + m)).1 t ≤
      (shiftStep hd b₀ hb hB k).1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ + m := by
  induction m with
  | zero =>
    have hmod : t.val % d ^ k = t.val := Nat.mod_eq_of_lt t.isLt
    have heq : (⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ : Fin (d ^ k)) = t := Fin.ext hmod
    simp [heq]
  | succ m ih =>
    let p : Fin (d ^ (k + m)) := ⟨t.val % d ^ (k + m), Nat.mod_lt _ (pow_pos hd _)⟩
    have h1 : (shiftStep hd b₀ hb hB (k + m)).1 p ≤ (shiftStep hd b₀ hb hB (k + m + 1)).1 t ∧
        (shiftStep hd b₀ hb hB (k + m + 1)).1 t ≤ (shiftStep hd b₀ hb hB (k + m)).1 p + 1 :=
      shiftStep_parent_bounds hd b₀ hb hB (k + m) t
    have h2 := ih p
    have hdvd : d ^ k ∣ d ^ (k + m) := Nat.pow_dvd_pow d (Nat.le_add_right k m)
    have hmod_eq : p.val % d ^ k = t.val % d ^ k := Nat.mod_mod_of_dvd t.val hdvd
    have hanc : (⟨p.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ : Fin (d ^ k)) =
        ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ := Fin.ext hmod_eq
    rw [hanc] at h2
    exact ⟨le_trans h2.1 h1.1, le_trans h1.2 (Nat.add_le_add_right h2.2 1)⟩

theorem shiftStep_ancestor_bounds {d e : ℕ} (hd : 0 < d) {B : Set CircleT}
    (b₀ : ℝ) (hb : (b₀ : CircleT) ∈ B)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    {M m : ℕ} (hm : m ≤ M) (t : Fin (d ^ M)) :
    (shiftStep hd b₀ hb hB (M - m)).1 ⟨t.val % d ^ (M - m), Nat.mod_lt _ (pow_pos hd _)⟩ ≤
      (shiftStep hd b₀ hb hB M).1 t ∧
    (shiftStep hd b₀ hb hB M).1 t ≤
      (shiftStep hd b₀ hb hB (M - m)).1 ⟨t.val % d ^ (M - m), Nat.mod_lt _ (pow_pos hd _)⟩ + m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := shiftStep_ancestor_bounds_add hd b₀ hb hB k m t
  have heq : k + m - m = k := Nat.add_sub_cancel k m
  generalize k + m - m = k' at *
  subst heq
  exact h
end ShiftStep

/-- In a `d^m`-torsion subgroup of `𝕋`, multiplication by a coprime `e^j` is injective. -/
theorem nsmul_coprime_inj_of_nsmul_eq {d e m j : ℕ} (hcop : Nat.Coprime d e)
    {x y : CircleT} (hdm : d ^ m • x = d ^ m • y) (hej : e ^ j • x = e ^ j • y) :
    x = y := by
  have hcop' : Nat.Coprime (d ^ m) (e ^ j) := (hcop.pow_left m).pow_right j
  have hsub1 : d ^ m • (x - y) = 0 := by rw [smul_sub, hdm, sub_self]
  have hsub2 : e ^ j • (x - y) = 0 := by rw [smul_sub, hej, sub_self]
  have hbez := Nat.gcd_eq_gcd_ab (d ^ m) (e ^ j)
  rw [hcop'.gcd_eq_one, Nat.cast_one] at hbez
  have h1 : (1 : ℤ) • (x - y) = 0 := by
    calc (1 : ℤ) • (x - y)
        = (((d ^ m : ℕ) : ℤ) * Nat.gcdA (d ^ m) (e ^ j) +
            ((e ^ j : ℕ) : ℤ) * Nat.gcdB (d ^ m) (e ^ j)) • (x - y) := by
          rw [← hbez]
      _ = Nat.gcdA (d ^ m) (e ^ j) • (d ^ m • (x - y)) +
            Nat.gcdB (d ^ m) (e ^ j) • (e ^ j • (x - y)) := by
          rw [add_smul, mul_comm ((d ^ m : ℕ) : ℤ), mul_comm ((e ^ j : ℕ) : ℤ),
            mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hsub1, hsub2, smul_zero, smul_zero, add_zero]
  rw [one_zsmul] at h1
  exact sub_eq_zero.mp h1

/-- **Theorem C (Universal Two-Scale Covering Inequality).**
Let `d, e ≥ 2` be coprime integers and let `B ⊆ 𝕋` be nonempty with
`d⁻¹ B ⊆ B ∪ e⁻¹ B`. For any finite cover `B ⊆ ⋃ i ∈ s, J i` where each `J i`
has pairwise distances strictly smaller than `d ^ (-m i)`, we have
`1 ≤ ∑ i ∈ s, (m i + 1) * d ^ (-m i)`. -/
theorem twoScale_covering_bound {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    {ι : Type*} (s : Finset ι) (J : ι → Set CircleT) (m : ι → ℕ)
    (hcov : B ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < ((d : ℝ) ^ m i)⁻¹) :
    (1 : ℝ) ≤ ∑ i ∈ s, ((m i : ℝ) + 1) * ((d : ℝ) ^ m i)⁻¹ := by
  classical
  have hd_pos : 0 < d := by omega
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨b₀, rfl⟩ := QuotientAddGroup.mk_surjective b
  let M : ℕ := s.sup m
  let j := (shiftStep hd_pos b₀ hb hB M).1
  let p (t : Fin (d ^ M)) : CircleT := e ^ j t • dyadicRoot d b₀ M t
  have hp_mem : ∀ t, p t ∈ B := (shiftStep hd_pos b₀ hb hB M).2
  have hcard_le : ∀ i ∈ s,
      (Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)).card ≤
        (m i + 1) * d ^ (M - m i) := by
    intro i hi
    have hmi : m i ≤ M := Finset.le_sup (f := m) hi
    let anc (t : Fin (d ^ M)) : Fin (d ^ (M - m i)) :=
      ⟨t.val % d ^ (M - m i), Nat.mod_lt _ (pow_pos hd_pos _)⟩
    let janc (a : Fin (d ^ (M - m i))) : ℕ := (shiftStep hd_pos b₀ hb hB (M - m i)).1 a
    let f (t : Fin (d ^ M)) : Fin (d ^ (M - m i)) × Fin (m i + 1) :=
      (anc t, ⟨j t - janc (anc t), by
        have hbnd := shiftStep_ancestor_bounds hd_pos b₀ hb hB hmi t
        have : j t ≤ janc (anc t) + m i := hbnd.2
        omega⟩)
    have hinj : Set.InjOn f (Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)) := by
      intro t₁ ht₁ t₂ ht₂ hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
      by_contra hne
      have hanc_eq : anc t₁ = anc t₂ := congrArg Prod.fst hf
      have hmod_eq : t₁.val % d ^ (M - m i) = t₂.val % d ^ (M - m i) := congrArg Fin.val hanc_eq
      have hdiff_eq : j t₁ - janc (anc t₁) = j t₂ - janc (anc t₂) :=
        congrArg (fun x => x.2.val) hf
      have hb1 := shiftStep_ancestor_bounds hd_pos b₀ hb hB hmi t₁
      have hb2 := shiftStep_ancestor_bounds hd_pos b₀ hb hB hmi t₂
      have hj_eq : j t₁ = j t₂ := by
        have hlo1 : janc (anc t₁) ≤ j t₁ := hb1.1
        have hlo2 : janc (anc t₂) ≤ j t₂ := hb2.1
        rw [hanc_eq] at hdiff_eq hlo1
        omega
      have hdm : d ^ m i • dyadicRoot d b₀ M t₁ = d ^ m i • dyadicRoot d b₀ M t₂ :=
        nsmul_dyadicRoot_eq_of_mod_eq hd_pos b₀ hmi hmod_eq
      have hp_dm : d ^ m i • p t₁ = d ^ m i • p t₂ := by
        simp only [p, hj_eq]
        rw [smul_comm, smul_comm (d ^ m i), hdm]
      have hp_ne : p t₁ ≠ p t₂ := by
        intro hpeq
        simp only [p, hj_eq] at hpeq
        have hroot := nsmul_coprime_inj_of_nsmul_eq hcop hdm hpeq
        exact hne (dyadicRoot_injective hd_pos b₀ M hroot)
      have hdist_ge := dist_ge_inv_pow_of_nsmul_eq hd_pos hp_ne hp_dm
      have hdist_lt := hdiam i hi (p t₁) ht₁ (p t₂) ht₂
      linarith
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
    linarith [mul_comm (d ^ (M - m i)) (m i + 1)]
  have huniv : (Finset.univ : Finset (Fin (d ^ M))) ⊆
      s.biUnion (fun i => Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)) := by
    intro t _
    have hmem := hcov (hp_mem t)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i, hi, hti⟩ := hmem
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hti⟩⟩
  have hsum_nat : d ^ M ≤ ∑ i ∈ s, (m i + 1) * d ^ (M - m i) := calc
    d ^ M = (Finset.univ : Finset (Fin (d ^ M))).card := by simp
    _ ≤ (s.biUnion (fun i => Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i))).card :=
      Finset.card_le_card huniv
    _ ≤ ∑ i ∈ s, (Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, (m i + 1) * d ^ (M - m i) := Finset.sum_le_sum hcard_le
  have hsum_real : ((d : ℝ) ^ M) ≤ ∑ i ∈ s, ((m i : ℝ) + 1) * (d : ℝ) ^ (M - m i) := by
    exact_mod_cast hsum_nat
  have hdM_pos : (0 : ℝ) < (d : ℝ) ^ M := pow_pos (by positivity) M
  rw [← div_self hdM_pos.ne']
  rw [div_le_iff₀ hdM_pos, Finset.sum_mul]
  refine hsum_real.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hmi : m i ≤ M := Finset.le_sup (f := m) hi
  have hpow : (d : ℝ) ^ M = (d : ℝ) ^ m i * (d : ℝ) ^ (M - m i) := by
    rw [← pow_add, Nat.add_sub_of_le hmi]
  have hd_mi_ne : (d : ℝ) ^ m i ≠ 0 := pow_ne_zero _ (by positivity)
  rw [hpow]
  field_simp [hd_mi_ne]

/-- Elementary Bernoulli constant: for `q > 1` and every `m : ℕ`,
`(m + 1) ≤ (1 + 1 / (q - 1)) * q ^ m`. -/
theorem nat_succ_le_const_mul_pow {q : ℝ} (hq : 1 < q) (m : ℕ) :
    ((m : ℝ) + 1) ≤ (1 + (q - 1)⁻¹) * q ^ m := by
  have hδ : 0 < q - 1 := sub_pos.mpr hq
  have hbern : 1 + (m : ℝ) * (q - 1) ≤ q ^ m := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) m
    simpa [add_sub_cancel] using this
  have h1 : (m : ℝ) + 1 ≤ (1 + (q - 1)⁻¹) * (1 + (m : ℝ) * (q - 1)) := by
    have hmul : (q - 1)⁻¹ * ((m : ℝ) * (q - 1)) = (m : ℝ) := by
      field_simp [hδ.ne']
    nlinarith [inv_pos.mpr hδ, mul_nonneg (Nat.cast_nonneg m) hδ.le]
  exact h1.trans (mul_le_mul_of_nonneg_left hbern (by positivity))

/-- Scale-selection lemma: for any `d ≥ 2`, `0 < σ < 1`, and `0 < ρ < 1`,
there exists `m : ℕ` with `ρ < d ^ (-m)` and
`(m + 1) * d ^ (-m) ≤ (1 + (d^(1-σ) - 1)⁻¹) * d^σ * ρ^σ`. -/
theorem exists_scale_bound {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ m : ℕ, ρ < ((d : ℝ) ^ m)⁻¹ ∧
      ((m : ℝ) + 1) * ((d : ℝ) ^ m)⁻¹ ≤
        (1 + ((d : ℝ) ^ (1 - σ) - 1)⁻¹) * (d : ℝ) ^ σ * ρ ^ σ := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hinv_gt1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hex : ∃ n : ℕ, ρ⁻¹ ≤ (d : ℝ) ^ n := by
    have htend : Filter.Tendsto (fun n : ℕ => (d : ℝ) ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hd_gt1
    exact ((Filter.tendsto_atTop.mp htend) ρ⁻¹).exists
  let N := Nat.find hex
  have hN_spec : ρ⁻¹ ≤ (d : ℝ) ^ N := Nat.find_spec hex
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero] at hN_spec
    linarith
  let m := N - 1
  have hm_lt : (d : ℝ) ^ m < ρ⁻¹ := lt_of_not_ge (Nat.find_min hex (by omega : m < N))
  have hN_eq : m + 1 = N := by omega
  have hdm_pos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos hd_pos m
  have hρ_lt : ρ < ((d : ℝ) ^ m)⁻¹ := by
    rw [lt_inv_comm₀ hρ0 hdm_pos]
    exact hm_lt
  have hinv_le : ((d : ℝ) ^ m)⁻¹ ≤ (d : ℝ) * ρ := by
    have hle : ρ⁻¹ ≤ (d : ℝ) ^ m * (d : ℝ) := by
      simpa [← pow_succ, hN_eq] using hN_spec
    rw [inv_le_iff_one_le_mul₀ hdm_pos]
    have h1 := (inv_le_iff_one_le_mul₀ hρ0).mp hle
    linarith
  refine ⟨m, hρ_lt, ?_⟩
  let q : ℝ := (d : ℝ) ^ (1 - σ)
  have hq : 1 < q := Real.one_lt_rpow hd_gt1 (sub_pos.mpr hσ1)
  have hbern := nat_succ_le_const_mul_pow hq m
  have hq_pow : q ^ m = (d : ℝ) ^ ((1 - σ) * (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
  have hdm_rpow : ((d : ℝ) ^ m)⁻¹ = (d : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, Real.rpow_natCast]
  have hprod : q ^ m * ((d : ℝ) ^ m)⁻¹ = (((d : ℝ) ^ m)⁻¹) ^ σ := by
    rw [hq_pow, hdm_rpow, ← Real.rpow_add hd_pos, ← Real.rpow_mul hd_pos.le]
    congr 1
    ring
  have hrpow_le : (((d : ℝ) ^ m)⁻¹) ^ σ ≤ ((d : ℝ) * ρ) ^ σ :=
    Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg hd_pos.le m)) hinv_le hσ0.le
  calc ((m : ℝ) + 1) * ((d : ℝ) ^ m)⁻¹
      ≤ ((1 + (q - 1)⁻¹) * q ^ m) * ((d : ℝ) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right hbern (inv_nonneg.mpr (pow_nonneg hd_pos.le m))
    _ = (1 + (q - 1)⁻¹) * (q ^ m * ((d : ℝ) ^ m)⁻¹) := by ring
    _ = (1 + (q - 1)⁻¹) * (((d : ℝ) ^ m)⁻¹) ^ σ := by rw [hprod]
    _ ≤ (1 + (q - 1)⁻¹) * ((d : ℝ) * ρ) ^ σ :=
        mul_le_mul_of_nonneg_left hrpow_le (by have := sub_pos.mpr hq; positivity)
    _ = (1 + (q - 1)⁻¹) * (d : ℝ) ^ σ * ρ ^ σ := by
        rw [Real.mul_rpow hd_pos.le hρ0.le]; ring

/-- Every nonempty closed `B ⊆ 𝕋` obeying `d⁻¹ B ⊆ B ∪ e⁻¹ B` (coprime `d, e ≥ 2`)
has strictly positive `σ`-dimensional Hausdorff measure for every `0 < σ < 1`. -/
theorem hausdorffMeasure_ne_zero_of_twoScale {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    μH[σ] B ≠ 0 := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let C₀ : ℝ := (1 + ((d : ℝ) ^ (1 - σ) - 1)⁻¹) * (d : ℝ) ^ σ
  have hC₀_pos : 0 < C₀ := by
    have hq : 1 < (d : ℝ) ^ (1 - σ) := Real.one_lt_rpow hd_gt1 (sub_pos.mpr hσ1)
    have : 0 < (d : ℝ) ^ (1 - σ) - 1 := sub_pos.mpr hq
    positivity
  let C : ℝ := C₀ * (4 : ℝ) ^ σ
  have hC_pos : 0 < C := mul_pos hC₀_pos (Real.rpow_pos_of_pos (by norm_num) σ)
  let c : ℝ := (2 * C)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hBcomp : IsCompact B := hBclosed.isCompact
  suffices hle : ENNReal.ofReal c ≤ μH[σ] B by
    intro h0
    rw [h0] at hle
    exact (ENNReal.ofReal_pos.mpr hc_pos).not_ge hle
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (1 / 8)) (ENNReal.ofReal_pos.mpr (by norm_num)) ?_
  refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hdiam => ?_
  by_contra hlt
  push Not at hlt
  have hsum_ne_top : (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ) ≠ ⊤ :=
    ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  have hsum_real_lt :
      (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal < c :=
    ENNReal.toReal_lt_of_lt_ofReal hlt
  have hopen : ∀ n : ℕ, ∃ (U : Set CircleT) (m : ℕ),
      IsOpen U ∧ t n ⊆ U ∧
      (∀ x ∈ U, ∀ y ∈ U, dist x y < ((d : ℝ) ^ m)⁻¹) ∧
      ((m : ℝ) + 1) * ((d : ℝ) ^ m)⁻¹ ≤
        C * (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal +
        (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro n
    by_cases hne : (t n).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hne' : (t n).Nonempty := ⟨x₀, hx₀⟩
      have hdiam_le : Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 8) := hdiam n
      have hdiam_ne_top : Metric.ediam (t n) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam_le
      let r_t : ℝ := (Metric.ediam (t n)).toReal
      have hr_t_nonneg : 0 ≤ r_t := ENNReal.toReal_nonneg
      have hr_t_le : r_t ≤ 1 / 8 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiam_le
        simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)] using this
      let ε : ℝ := (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)
      have hε_pos : 0 < ε := by positivity
      let δ : ℝ := min (1 / 16 : ℝ) ((ε / C) ^ σ⁻¹)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε_pos hC_pos) _)
      have hδ_le_16 : δ ≤ 1 / 16 := min_le_left _ _
      have hδ_rpow : C * δ ^ σ ≤ ε := by
        have h1 : δ ^ σ ≤ ((ε / C) ^ σ⁻¹) ^ σ :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hσ0.le
        rw [← Real.rpow_mul (div_pos hε_pos hC_pos).le, inv_mul_cancel₀ hσ0.ne',
          Real.rpow_one] at h1
        have := mul_le_mul_of_nonneg_left h1 hC_pos.le
        rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
      let ρ : ℝ := 4 * (r_t + δ)
      have hρ_pos : 0 < ρ := by positivity
      have hρ_lt1 : ρ < 1 := by linarith
      obtain ⟨m, hρ_lt, hm_bound⟩ := exists_scale_bound hd hσ0 hσ1 hρ_pos hρ_lt1
      refine ⟨Metric.ball x₀ (r_t + δ), m, Metric.isOpen_ball, ?_, ?_, ?_⟩
      · intro y hy
        rw [Metric.mem_ball]
        have hdist_le : dist y x₀ ≤ r_t := by
          have h1 : edist y x₀ ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hy hx₀
          have h2 := ENNReal.toReal_mono hdiam_ne_top h1
          simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h2
        linarith
      · intro y hy z hz
        rw [Metric.mem_ball] at hy hz
        have htri : dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle y x₀ z
        rw [dist_comm x₀ z] at htri
        linarith
      · have hsubadd : (r_t + δ) ^ σ ≤ r_t ^ σ + δ ^ σ := by
          have hab : 0 < r_t + δ := by positivity
          have ha : r_t / (r_t + δ) ≤ (r_t / (r_t + δ)) ^ σ := by
            by_cases hr0 : r_t = 0
            · simp [hr0, Real.zero_rpow hσ0.ne']
            · have hpos : 0 < r_t / (r_t + δ) :=
                div_pos (lt_of_le_of_ne hr_t_nonneg (Ne.symm hr0)) hab
              have hle1 : r_t / (r_t + δ) ≤ 1 := (div_le_one hab).mpr (by linarith)
              have hle := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hσ1.le
              simpa [Real.rpow_one] using hle
          have hb : δ / (r_t + δ) ≤ (δ / (r_t + δ)) ^ σ := by
            have hpos : 0 < δ / (r_t + δ) := div_pos hδ_pos hab
            have hle1 : δ / (r_t + δ) ≤ 1 := (div_le_one hab).mpr (by linarith)
            have hle := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hσ1.le
            simpa [Real.rpow_one] using hle
          have hsum1 : r_t / (r_t + δ) + δ / (r_t + δ) = 1 := by field_simp [hab.ne']
          have h1 : 1 ≤ (r_t / (r_t + δ)) ^ σ + (δ / (r_t + δ)) ^ σ := by linarith
          rw [Real.div_rpow hr_t_nonneg hab.le, Real.div_rpow hδ_pos.le hab.le] at h1
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hab.le σ)
          rw [one_mul, add_mul, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab σ).ne',
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab σ).ne'] at hmul
          exact hmul
        have hsup_eq : (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal = r_t ^ σ := by
          rw [ciSup_pos hne', ENNReal.toReal_rpow]
        rw [hsup_eq]
        calc ((m : ℝ) + 1) * ((d : ℝ) ^ m)⁻¹
            ≤ C₀ * (4 * (r_t + δ)) ^ σ := hm_bound
          _ = C * (r_t + δ) ^ σ := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]; simp [C, mul_assoc]
          _ ≤ C * (r_t ^ σ + δ ^ σ) := mul_le_mul_of_nonneg_left hsubadd hC_pos.le
          _ = C * r_t ^ σ + C * δ ^ σ := by ring
          _ ≤ C * r_t ^ σ + ε := by linarith
    · let ε : ℝ := (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)
      have hε_pos : 0 < ε := by positivity
      let ρ : ℝ := min (1 / 2 : ℝ) ((ε / C₀) ^ σ⁻¹)
      have hρ_pos : 0 < ρ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε_pos hC₀_pos) _)
      have hρ_lt1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      obtain ⟨m, _, hm_bound⟩ := exists_scale_bound hd hσ0 hσ1 hρ_pos hρ_lt1
      have hρ_rpow : C₀ * ρ ^ σ ≤ ε := by
        have h1 : ρ ^ σ ≤ ((ε / C₀) ^ σ⁻¹) ^ σ :=
          Real.rpow_le_rpow hρ_pos.le (min_le_right _ _) hσ0.le
        rw [← Real.rpow_mul (div_pos hε_pos hC₀_pos).le, inv_mul_cancel₀ hσ0.ne',
          Real.rpow_one] at h1
        have := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
        rwa [mul_div_cancel₀ _ hC₀_pos.ne'] at this
      refine ⟨∅, m, isOpen_empty, by simp [Set.not_nonempty_iff_eq_empty.mp hne],
        by simp, ?_⟩
      have hsup0 : (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal = 0 := by
        simp [hne]
      rw [hsup0, mul_zero, zero_add]
      exact hm_bound.trans hρ_rpow
  choose U m hU_open htU hU_diam hm_le using hopen
  have hBcov : B ⊆ ⋃ n, U n := hcov.trans (Set.iUnion_mono htU)
  obtain ⟨F, hFcov⟩ := hBcomp.elim_finite_subcover U hU_open hBcov
  have hFcov' : B ⊆ ⋃ n ∈ F, U n := by simpa using hFcov
  have h1 := twoScale_covering_bound hd hcop hBne hB F U m hFcov' (fun n _ => hU_diam n)
  have hsum_F :
      ∑ n ∈ F, ((m n : ℝ) + 1) * ((d : ℝ) ^ m n)⁻¹ ≤
        C * ∑ n ∈ F, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal +
        ∑ n ∈ F, (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => hm_le n
  have hterm_le :
      ∑ n ∈ F, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal ≤
        (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal := by
    have hfin : (∑ n ∈ F, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ) ≤
        ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ :=
      sum_le_tsum F
    have hne_i : ∀ n ∈ F, (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ) ≠ ⊤ := fun n _ =>
      ne_top_of_le_ne_top hsum_ne_top (le_tsum (fun n => ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ) n)
    rw [← ENNReal.toReal_sum hne_i]
    exact ENNReal.toReal_mono hsum_ne_top hfin
  have hgeom : ∑ n ∈ F, (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 / 4 := by
    have hsumm : Summable (fun n : ℕ => (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) := by
      have : (fun n : ℕ => (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) =
          fun n => ((1 / 4 : ℝ) * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [pow_succ]; ring
      rw [this]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hle := hsumm.sum_le_tsum F (fun n _ => by positivity)
    have htsum : (∑' n : ℕ, (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) = 1 / 4 := by
      have : (fun n : ℕ => (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) =
          fun n => ((1 / 4 : ℝ) * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [pow_succ]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    linarith
  have hC_lt : C * (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ σ).toReal < 1 / 2 := by
    have : C * c = 1 / 2 := by
      simp only [c]
      field_simp [hC_pos.ne']
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hterm_le hC_pos.le]

/-- Upper bound: the Hausdorff dimension of any subset of `𝕋` is at most `1`. -/
theorem norm_mk_le_abs (z : ℝ) : ‖(z : CircleT)‖ ≤ |z| := by
  by_cases h : |z| ≤ (1 : ℝ) / 2
  · exact le_of_eq ((@AddCircle.norm_coe_eq_abs_iff (1 : ℝ) z one_ne_zero).mpr (by simpa using h))
  · have hle : ‖(z : AddCircle (1 : ℝ))‖ ≤ |(1 : ℝ)| / 2 :=
      @AddCircle.norm_le_half_period (1 : ℝ) (z : AddCircle (1 : ℝ)) one_ne_zero
    simp only [abs_one] at hle
    exact le_trans hle (le_of_lt (lt_of_not_ge h))

theorem dimH_le_one (B : Set CircleT) : dimH B ≤ 1 := by
  have hlip : LipschitzWith 1 ((↑) : ℝ → CircleT) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, ← QuotientAddGroup.mk_sub]
    exact norm_mk_le_abs (x - y)
  have hsurj : Set.range ((↑) : ℝ → CircleT) = Set.univ :=
    Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective
  calc dimH B ≤ dimH (Set.univ : Set CircleT) := dimH_mono (Set.subset_univ B)
    _ = dimH (Set.range ((↑) : ℝ → CircleT)) := by rw [hsurj]
    _ ≤ dimH (Set.univ : Set ℝ) := hlip.dimH_range_le
    _ = 1 := by simp [Real.dimH_univ]

/-- **Hausdorff dimension one for two-scale closed sets.**
Every nonempty closed `B ⊆ 𝕋` obeying `d⁻¹ B ⊆ B ∪ e⁻¹ B` (coprime `d, e ≥ 2`)
has exact Hausdorff dimension `1`. -/
theorem dimH_eq_one_of_twoScale {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    dimH B = 1 := by
  refine le_antisymm (dimH_le_one B) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hσ1 : (σ : ℝ) < 1 := by exact_mod_cast hσ_lt
  have hσ_ne0 : (σ : ℝ) ≠ 0 := by
    intro h0
    have h0' : (σ : ℝ≥0∞) = 0 := by
      have : σ = 0 := NNReal.coe_eq_zero.mp h0
      simp [this]
    rw [h0'] at hσ_gt
    exact not_lt_zero hσ_gt
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := lt_of_le_of_ne σ.coe_nonneg (Ne.symm hσ_ne0)
  have hne : μH[(σ : ℝ)] B ≠ 0 :=
    hausdorffMeasure_ne_zero_of_twoScale hd hcop hBclosed hBne hB hσ_pos hσ1
  have hle : (σ : ℝ≥0∞) ≤ dimH B := le_dimH_of_hausdorffMeasure_ne_zero hne
  exact hσ_gt.not_ge hle

end DleenMath.MultiScale.TwoScaleCovering
