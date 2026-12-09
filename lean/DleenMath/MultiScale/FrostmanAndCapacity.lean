import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.LinearAlgebra.Matrix.Adjugate
import DleenMath.MultiScale.MultiScaleDeepBook

/-!
# Matrix torus rigidity, dyadic Frostman measures, capacities, and entropy dimension

This module completes the metric-measure and matrix-torus results of Paper 02
(`02-multiscale-preimage-rigidity`):

1. **Matrix-valued torus Corollary 1.2:** Full Hausdorff dimension `dimH B = r` on `Torus r`
   for commuting integer endomorphism matrices `A ⊆ M_r(ℤ)` with `gcd(|det M|, d) = 1`.
2. **Dyadic Frostman's lemma (Theorem 1.4(1)):** Every nonempty closed multi-scale survivor
   `B ⊆ CircleT` supports a Borel probability measure `μ` satisfying the polynomial-logarithmic
   ball bound `μ(closedBall x r) ≤ C * polyLogGauge k r`.
3. **Logarithmic and Riesz potentials (Theorem 1.4(1)):** Uniformly bounded `α`-logarithmic
   potential for every `α > 0` (positive logarithmic capacity / non-polarity) and uniformly
   bounded `s`-Riesz potential for every `0 < s < 1`.
4. **Unconditional full Shannon entropy dimension (Theorem 1.5(1)):** Combining the Frostman
   measure with `entropyDimension_tendsto_one_of_polyLog_frostman`.
5. **Vanishing-return consequence (Theorem 1.5(3)):** For any closed Lebesgue-null set `B` and
   any sequence `(m_j)_* μ → λ` weakly, `((m_j)_* μ)(B) → 0`.
-/

namespace DleenMath.MultiScale.FrostmanAndCapacity

open Set Metric MeasureTheory Filter
open DleenMath.MultiScale.TwoScaleCovering DleenMath.MultiScale.TwoScaleLogGauge
open DleenMath.MultiScale.CartierFiveSlot DleenMath.MultiScale.MultiScaleRigidityBook
open DleenMath.MultiScale.MultiScaleDeepBook
open scoped ENNReal NNReal Topology

/-! ## Section 1: Matrix-valued torus Corollary 1.2 -/

section MatrixTorus

/-- An integer `r × r` matrix acts as an additive endomorphism of `Torus r`. -/
def torusMatrixEndo {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) : AddMonoid.End (Torus r) where
  toFun x i := ∑ j : Fin r, M i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

lemma torusMatrixEndo_apply {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (x : Torus r) (i : Fin r) :
    torusMatrixEndo M x i = ∑ j : Fin r, M i j • x j := rfl

lemma torusMatrixEndo_mul {r : ℕ} (M N : Matrix (Fin r) (Fin r) ℤ) (x : Torus r) :
    torusMatrixEndo (M * N) x = torusMatrixEndo M (torusMatrixEndo N x) := by
  ext i
  simp only [torusMatrixEndo_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

lemma torusMatrixEndo_scalar {r : ℕ} (c : ℤ) (x : Torus r) :
    torusMatrixEndo (c • (1 : Matrix (Fin r) (Fin r) ℤ)) x = c • x := by
  ext i
  change ∑ j : Fin r, (c * (1 : Matrix (Fin r) (Fin r) ℤ) i j) • x j = c • x i
  simp [Matrix.one_apply]

lemma torusMatrixEndo_comm_nsmul {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (d : ℕ) (x : Torus r) :
    torusMatrixEndo M (d • x) = d • torusMatrixEndo M x := by
  ext i
  simp only [torusMatrixEndo_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

private lemma zsmul_coprime_inj_circle {d m : ℕ} {c : ℤ} (hcop : Nat.Coprime c.natAbs d)
    {z : CircleT} (hz : (d ^ m) • z = 0) (hcz : c • z = 0) : z = 0 := by
  have habs : c.natAbs • z = 0 := by
    cases Int.natAbs_eq c with
    | inl h =>
      have : (c.natAbs : ℤ) • z = 0 := h ▸ hcz
      simpa [natCast_zsmul] using this
    | inr h =>
      have : (-(c.natAbs : ℤ)) • z = 0 := h ▸ hcz
      rw [neg_smul, neg_eq_zero] at this
      simpa [natCast_zsmul] using this
  exact nsmul_coprime_inj_general hcop.symm (by simpa using hz) (by simpa using habs)

lemma torusMatrixEndo_inj_on_ker {r d m : ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    (hcop : Nat.Coprime M.det.natAbs d) {z : Torus r}
    (hz : (d ^ m) • z = 0) (hMz : torusMatrixEndo M z = 0) : z = 0 := by
  have hdet : M.det • z = 0 := by
    calc M.det • z = torusMatrixEndo (M.det • (1 : Matrix (Fin r) (Fin r) ℤ)) z :=
          (torusMatrixEndo_scalar M.det z).symm
      _ = torusMatrixEndo (M.adjugate * M) z := by rw [Matrix.adjugate_mul]
      _ = torusMatrixEndo M.adjugate (torusMatrixEndo M z) := torusMatrixEndo_mul _ _ z
      _ = 0 := by rw [hMz, map_zero]
  funext i
  exact zsmul_coprime_inj_circle hcop (congrFun hz i) (congrFun hdet i)

private lemma circle_nsmul_mk' (n : ℕ) (t : ℝ) :
    n • (t : CircleT) = (((n : ℝ) * t : ℝ) : CircleT) := by
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

private noncomputable def circleKernelEquiv' (d : ℕ) (hd : 0 < d) :
    Fin d ≃ ((d : AddMonoid.End CircleT).ker) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let f (i : Fin d) : (d : AddMonoid.End CircleT).ker := ⟨dyadicRoot d 0 1
    (Fin.cast (pow_one d).symm i), by
      change d • dyadicRoot d 0 1 _ = 0
      rw [nsmul_dyadicRoot_succ hd, dyadicRoot_zero]
      rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    exact (Fin.cast_injective _ (dyadicRoot_injective hd 0 1 (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    change d • (t : CircleT) = 0 at hx
    rw [circle_nsmul_mk', QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨j, hj⟩ := hx
    have hj' : (j : ℝ) = (d : ℝ) * t := by simpa [zsmul_eq_mul] using hj
    have hrange : (0 : ℝ) ≤ j ∧ (j : ℝ) < d := by
      rw [hj']
      exact ⟨mul_nonneg hd'.le ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hd'⟩
    have hj0 : (0 : ℤ) ≤ j := by exact_mod_cast hrange.1
    have hjd : j < (d : ℤ) := by exact_mod_cast hrange.2
    have hjnat : j.toNat < d := by omega
    refine ⟨⟨j.toNat, hjnat⟩, Subtype.ext (congrArg ((↑) : ℝ → CircleT) ?_)⟩
    change (0 + (j.toNat : ℝ)) / (d : ℝ) ^ 1 = t
    rw [zero_add, pow_one, div_eq_iff hd'.ne']
    exact_mod_cast (show ((j.toNat : ℕ) : ℝ) = t * d by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0, hj', mul_comm])

private def torusKernelEquiv' (r d : ℕ) :
    ((d : AddMonoid.End (Torus r)).ker) ≃
      (Fin r → (d : AddMonoid.End CircleT).ker) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma iterate_nsmul' {H : Type*} [AddCommMonoid H] (d m : ℕ) (x : H) :
    (((d : AddMonoid.End H) : H → H)^[m]) x = (d ^ m) • x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, mul_smul]
    rfl

private lemma nsmul_surj_circle' (d : ℕ) (hd : 0 < d) :
    Function.Surjective (fun x : CircleT => d • x) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  intro x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((u / (d : ℝ) : ℝ) : CircleT), ?_⟩
  change _ • (_ : CircleT) = _
  rw [circle_nsmul_mk']
  congr 1
  field_simp

/-- Matrix-valued multi-scale covering bound on `Torus r` (generalizing
    `torus_multiScale_covering_bound` to commuting integer matrices with `gcd(|det M|, d) = 1`). -/
theorem torus_matrix_multiScale_covering_bound {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {A : Finset (Matrix (Fin r) (Fin r) ℤ)} (hA : A.Nonempty)
    (hcomm : ∀ M ∈ A, ∀ N ∈ A, M * N = N * M)
    (hcop : ∀ M ∈ A, Nat.Coprime M.det.natAbs d)
    {B : Set (Torus r)} (hBne : B.Nonempty)
    (hB : ∀ x : Torus r, d • x ∈ B → ∃ M ∈ A, torusMatrixEndo M x ∈ B)
    {ι : Type*} (s : Finset ι) (J : ι → Set (Torus r)) (m : ι → ℕ)
    (hcov : B ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < ((d : ℝ) ^ m i)⁻¹) :
    (1 : ℝ) ≤ ∑ i ∈ s, (Nat.choose (m i + A.card - 1) (A.card - 1) : ℝ) *
      (((d : ℝ) ^ r) ^ m i)⁻¹ := by
  classical
  let D : AddMonoid.End (Torus r) := d
  have hd0 : 0 < d := by omega
  let e : D.ker ≃ (Fin r → Fin d) :=
    (torusKernelEquiv' r d).trans (Equiv.piCongrRight fun _ => (circleKernelEquiv' d hd0).symm)
  let := Fintype.ofEquiv (Fin r → Fin d) e.symm
  have hcard : Fintype.card D.ker = d ^ r := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hN : 2 ≤ Fintype.card D.ker := by
    rw [hcard]
    exact hd.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hd0 hr)
  let A' : Finset (AddMonoid.End (Torus r)) := A.image torusMatrixEndo
  have hA' : A'.Nonempty := hA.image _
  have hA'_card_le : A'.card ≤ A.card := Finset.card_image_le
  have hsurj : Function.Surjective D := by
    intro x
    choose z hz using fun i => nsmul_surj_circle' d hd0 (x i)
    exact ⟨z, funext hz⟩
  have hsep (n : ℕ) (z : Torus r) (hz : (D^[n]) z = 0) (hne : z ≠ 0) :
      ((d : ℝ) ^ n)⁻¹ ≤ dist 0 z := by
    have hh : ∃ i, z i ≠ 0 := by
      by_contra! hh
      exact hne (funext hh)
    obtain ⟨i, hi⟩ := hh
    have hzi : d ^ n • z i = 0 := by
      rw [show D = (d : AddMonoid.End (Torus r)) from rfl, iterate_nsmul'] at hz
      exact congrFun hz i
    exact (dist_ge_inv_pow_of_nsmul_eq hd0 (Ne.symm hi) (by simp [hzi])).trans
      (dist_le_pi_dist (0 : Torus r) z i)
  have hacomm : ∀ a ∈ A', ∀ x, a (D x) = D (a x) := by
    intro a ha x
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp ha
    exact torusMatrixEndo_comm_nsmul M d x
  have hpair : ∀ a ∈ A', ∀ b ∈ A', ∀ x, a (b x) = b (a x) := by
    intro a ha b hb x
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hb
    rw [← torusMatrixEndo_mul, hcomm M hM N hN, torusMatrixEndo_mul]
  have hinj : ∀ a ∈ A', ∀ n z, (D^[n]) z = 0 → a z = 0 → z = 0 := by
    intro a ha n z hz haz
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp ha
    rw [show D = (d : AddMonoid.End (Torus r)) from rfl, iterate_nsmul'] at hz
    exact torusMatrixEndo_inj_on_ker (hcop M hM) hz haz
  have hB' : ∀ x : Torus r, D x ∈ B → ∃ a ∈ A', a x ∈ B := by
    intro x hx
    obtain ⟨M, hM, hMx⟩ := hB x hx
    exact ⟨torusMatrixEndo M, Finset.mem_image.mpr ⟨M, hM, rfl⟩, hMx⟩
  have hbound := compactGroup_multiScale_covering_bound (G := Torus r) dist_add_right D hsurj hN
    (fun n => ((d : ℝ) ^ n)⁻¹) hsep A' hA' hacomm hpair hinj hBne hB' s J m hcov hdiam
  rw [hcard, Nat.cast_pow] at hbound
  refine hbound.trans (Finset.sum_le_sum fun i _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hA'pos : 1 ≤ A'.card := hA'.card_pos
  have hApos : 1 ≤ A.card := hA.card_pos
  have hchoose_le : Nat.choose (m i + A'.card - 1) (A'.card - 1) ≤
      Nat.choose (m i + A.card - 1) (A.card - 1) := by
    rw [show m i + A'.card - 1 = (A'.card - 1) + m i by omega,
        show m i + A.card - 1 = (A.card - 1) + m i by omega]
    rw [Nat.choose_symm_add, Nat.choose_symm_add]
    exact Nat.choose_le_choose (m i) (by omega)
  exact_mod_cast hchoose_le

private lemma depth_for_diameter' {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ m : ℕ, t < ((d : ℝ) ^ m)⁻¹ ∧ ((d : ℝ) ^ m)⁻¹ ≤ (d : ℝ) * t := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 := zero_lt_one.trans hd1
  have hex : ∃ n : ℕ, t⁻¹ ≤ (d : ℝ) ^ n :=
    ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hd1)) t⁻¹).exists
  let N := Nat.find hex
  have hN : t⁻¹ ≤ (d : ℝ) ^ N := Nat.find_spec hex
  have hN0 : 0 < N := by
    by_contra! hh
    have hzero : N = 0 := by omega
    rw [hzero, pow_zero] at hN
    exact ((one_lt_inv₀ ht).mpr ht1).not_ge hN
  let m := N - 1
  have hmN : m + 1 = N := by dsimp [m]; omega
  have hm : (d : ℝ) ^ m < t⁻¹ := lt_of_not_ge (Nat.find_min hex (by omega : m < N))
  refine ⟨m, (lt_inv_comm₀ ht (pow_pos hd0 m)).2 hm, ?_⟩
  rw [inv_le_iff_one_le_mul₀ (pow_pos hd0 m)]
  have hh := (inv_le_iff_one_le_mul₀ ht).mp hN
  rw [← hmN, pow_succ] at hh
  convert hh using 1
  ring

private lemma choose_add_le_pow_const' (k : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (Nat.choose (m + k) k : ℝ) ≤ C * q ^ m := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have htend : Tendsto (fun m : ℕ => ((m : ℝ) + (k : ℝ)) ^ k * (q⁻¹) ^ m) atTop (nhds 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one k (inv_nonneg.mpr hq0.le) hinv_lt
    have hdom : ∀ᶠ m : ℕ in atTop,
        ((m : ℝ) + (k : ℝ)) ^ k * (q⁻¹) ^ m ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k * (q⁻¹) ^ m) := by
      filter_upwards [eventually_ge_atTop k] with m hm
      have hmk : (m : ℝ) + (k : ℝ) ≤ 2 * (m : ℝ) := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      calc ((m : ℝ) + (k : ℝ)) ^ k * (q⁻¹) ^ m
          ≤ (2 * (m : ℝ)) ^ k * (q⁻¹) ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmk k) (by positivity)
        _ = (2 : ℝ) ^ k * ((m : ℝ) ^ k * (q⁻¹) ^ m) := by rw [mul_pow]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hdom ?_
    simpa using h0.const_mul ((2 : ℝ) ^ k)
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let M0 := (Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun m => ((m : ℝ) + (k : ℝ)) ^ k * (q⁻¹) ^ m)
  refine ⟨max 1 M0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m => ?_⟩
  have hch : (Nat.choose (m + k) k : ℝ) ≤ ((m : ℝ) + (k : ℝ)) ^ k := by
    exact_mod_cast Nat.choose_le_pow (m + k) k
  have hb : ((m : ℝ) + (k : ℝ)) ^ k * (q⁻¹) ^ m ≤ max 1 M0 := by
    by_cases hm : m < N0 + 1
    · exact (Finset.le_sup' (f := fun m => ((m : ℝ) + (k : ℝ)) ^ k * (q⁻¹) ^ m)
        (s := Finset.range (N0 + 1)) (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
    · have hlt1 := hN0 m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
      exact hlt1.le.trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg hq0.le m)
  have hcancel : (q⁻¹) ^ m * q ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
  rw [mul_assoc, hcancel, mul_one] at hmul
  exact hch.trans hmul

private lemma torus_scale_cost' {r d k : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : σ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (Nat.choose (m + k) k : ℝ) *
        (((d : ℝ) ^ r) ^ m)⁻¹ ≤ C * (((d : ℝ) ^ m)⁻¹) ^ σ := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 := zero_lt_one.trans hd1
  let q : ℝ := (d : ℝ) ^ ((r : ℝ) - σ)
  have hq : 1 < q := Real.one_lt_rpow hd1 (sub_pos.mpr hσ)
  obtain ⟨C, hC, hchoose⟩ := choose_add_le_pow_const' k hq
  refine ⟨C, hC, fun m => ?_⟩
  have hpow : q ^ m * (((d : ℝ) ^ r) ^ m)⁻¹ = (((d : ℝ) ^ m)⁻¹) ^ σ := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← pow_mul, ← Real.rpow_natCast (d : ℝ),
      ← Real.rpow_neg hd0.le, ← Real.rpow_add hd0, Real.inv_rpow (pow_nonneg hd0.le _),
      ← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul hd0.le, ← Real.rpow_neg hd0.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (C * q ^ m) * (((d : ℝ) ^ r) ^ m)⁻¹ :=
      mul_le_mul_of_nonneg_right (hchoose m) (by positivity)
    _ = _ := by rw [mul_assoc, hpow]

set_option maxHeartbeats 1000000 in
/-- **Corollary 1.2 (Matrix-valued torus rigidity):** Every nonempty closed subset `B ⊆ Torus r`
    obeying `d⁻¹ B ⊆ ⋃ M ∈ A, M⁻¹ B` for a nonempty finite set `A ⊆ M_r(ℤ)` of commuting integer
    matrices with `gcd(|det M|, d) = 1` has full Hausdorff dimension `dimH B = r`. -/
theorem torus_matrix_multiScale_dimH_eq_rank {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {A : Finset (Matrix (Fin r) (Fin r) ℤ)} (hA : A.Nonempty)
    (hcomm : ∀ M ∈ A, ∀ N ∈ A, M * N = N * M)
    (hcop : ∀ M ∈ A, Nat.Coprime M.det.natAbs d)
    {B : Set (Torus r)} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : Torus r, d • x ∈ B → ∃ M ∈ A, torusMatrixEndo M x ∈ B) :
    dimH B = (r : ℝ≥0∞) := by
  have hle : dimH B ≤ (r : ℝ≥0∞) := by
    have hfull : dimH (univ : Set (Torus r)) = (r : ℝ≥0∞) :=
      torus_multiScale_dimH_eq_rank (r := r) (d := d) hr hd (A := {1})
        (Finset.singleton_nonempty 1) (by simp) isClosed_univ ⟨0, trivial⟩
        (by intro _ _; exact ⟨1, by simp, trivial⟩)
    exact (dimH_mono (subset_univ B)).trans hfull.le
  refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast (zero_le (a := dimH B)).trans_lt hσ_gt
  have hσr : (σ : ℝ) < r := by exact_mod_cast hσ_lt
  have hμne : μH[(σ : ℝ)] B ≠ 0 := by
    classical
    have hd0 : (0 : ℝ) < d := by positivity
    obtain ⟨C, hC, hscale⟩ := torus_scale_cost' (k := A.card - 1) hd hσr
    let K := C * (d : ℝ) ^ (σ : ℝ)
    have hK : 0 < K := mul_pos hC (Real.rpow_pos_of_pos hd0 _)
    let F : ℝ := (4 : ℝ) ^ (σ : ℝ)
    have hF : 0 < F := by dsimp [F]; positivity
    let ε : ℝ := (4 * K * F)⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    intro hzero
    rw [Measure.hausdorffMeasure_apply] at hzero
    have hcost (S : Set (Torus r)) : (⨆ _ : S.Nonempty, ediam S ^ (σ : ℝ)) = ediam S ^ (σ : ℝ) := by
      by_cases hS : S.Nonempty
      · simp [hS]
      · simp [not_nonempty_iff_eq_empty.mp hS, ENNReal.zero_rpow_of_pos hσ0]
    simp_rw [hcost] at hzero
    have hinf : (⨅ (U : ℕ → Set (Torus r)) (_ : B ⊆ ⋃ n, U n)
          (_ : ∀ n, ediam (U n) ≤ ENNReal.ofReal (1 / 8)), ∑' n, ediam (U n) ^ (σ : ℝ)) <
        ENNReal.ofReal ε := by
      exact (le_iSup₂_of_le (ENNReal.ofReal (1 / 8))
        (ENNReal.ofReal_pos.mpr (by norm_num)) le_rfl).trans_lt (hzero ▸ ENNReal.ofReal_pos.mpr hε)
    obtain ⟨U, hcov, hdiam, hsum⟩ := by simpa only [iInf_lt_iff] using hinf
    have hfin n : ediam (U n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
    have hsumFin := ne_top_of_lt (hsum.trans ENNReal.ofReal_lt_top)
    let a (n : ℕ) := diam (U n)
    have ha0 (n : ℕ) : 0 ≤ a n := diam_nonneg
    have ha (n : ℕ) : a n ≤ 1 / 8 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) (hdiam n)
    have hasum : Summable (fun n => a n ^ (σ : ℝ)) := by
      simpa only [a, Metric.diam, ENNReal.toReal_rpow] using ENNReal.summable_toReal hsumFin
    have halt : ∑' n, a n ^ (σ : ℝ) < ε := by
      simp only [a, Metric.diam, ENNReal.toReal_rpow]
      rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hsumFin (le_tsum (fun m => ediam (U m) ^ (σ : ℝ)) n))]
      exact ENNReal.toReal_lt_of_lt_ofReal hsum
    let budget (n : ℕ) : ℝ := (4 * K)⁻¹ * (1 / 2 : ℝ) ^ (n + 1)
    have hbudgetpos (n : ℕ) : 0 < budget n := by dsimp [budget]; positivity
    have hbudget : Summable budget := by
      simpa [budget, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        (summable_geometric_two.mul_left ((4 * K)⁻¹ * (1 / 2)))
    have hbudgetSum : ∑' n, budget n = (4 * K)⁻¹ := by
      simp only [budget, pow_succ, ← mul_assoc, tsum_mul_left, tsum_mul_right, tsum_geometric_two]
      ring
    let R (n : ℕ) := max (2 * a n) (min (1 / 8) ((budget n ^ (1 / (σ : ℝ))) / 2))
    have hR0 (n : ℕ) : 0 < R n := by
      dsimp [R]
      exact (lt_min (by norm_num) (by positivity)).trans_le (le_max_right _ _)
    have hR1 (n : ℕ) : 2 * R n < 1 := by
      have hle' : R n ≤ 1 / 4 := max_le (by linarith [ha n])
        ((min_le_left _ _).trans (by norm_num))
      linarith
    have hRcost (n : ℕ) : (2 * R n) ^ (σ : ℝ) ≤ F * a n ^ (σ : ℝ) + budget n := by
      unfold R
      rcases le_total (2 * a n) (min (1 / 8) ((budget n ^ (1 / (σ : ℝ))) / 2)) with h | h
      · rw [max_eq_right h]
        have hh : 2 * min (1 / 8) ((budget n ^ (1 / (σ : ℝ))) / 2) ≤ budget n ^ (1 / (σ : ℝ)) := by
          linarith [min_le_right (1 / 8 : ℝ) ((budget n ^ (1 / (σ : ℝ))) / 2)]
        have hb : (budget n ^ (1 / (σ : ℝ))) ^ (σ : ℝ) = budget n := by
          rw [← Real.rpow_mul (hbudgetpos n).le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
        calc _ ≤ (budget n ^ (1 / (σ : ℝ))) ^ (σ : ℝ) := Real.rpow_le_rpow (by positivity) hh hσ0.le
          _ = budget n := hb
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h, show 2 * (2 * a n) = 4 * a n by ring,
          Real.mul_rpow (by norm_num) (ha0 n)]
        exact le_add_of_nonneg_right (hbudgetpos n).le
    let V (n : ℕ) := if h : (U n).Nonempty then ball h.some (R n) else ∅
    have hVopen (n : ℕ) : IsOpen (V n) := by
      unfold V; split <;> first | exact isOpen_ball | exact isOpen_empty
    have hsub (n : ℕ) : U n ⊆ V n := by
      intro x hx
      have hne : (U n).Nonempty := ⟨x, hx⟩
      change x ∈ (if h : (U n).Nonempty then ball h.some (R n) else ∅)
      rw [dif_pos hne, mem_ball]
      have hdist := dist_le_diam_of_mem' (hfin n) hx hne.some_mem
      have hl : 2 * a n ≤ R n := le_max_left _ _
      exact (show dist x hne.some ≤ a n from hdist).trans_lt (by linarith [hR0 n])
    obtain ⟨s, hs⟩ := hBclosed.isCompact.elim_finite_subcover V hVopen
      (hcov.trans (iUnion_mono hsub))
    choose m hm hms using fun n => depth_for_diameter' hd (by linarith [hR0 n]) (hR1 n)
    have hVdiam (n : ℕ) (_ : n ∈ s) (x : Torus r) (hx : x ∈ V n)
        (y : Torus r) (hy : y ∈ V n) : dist x y < ((d : ℝ) ^ m n)⁻¹ := by
      by_cases hne : (U n).Nonempty
      · simp only [V, dif_pos hne, mem_ball] at hx hy
        exact ((dist_triangle_right x y hne.some).trans_lt (by linarith)).trans_le (hm n).le
      · simp [V, hne] at hx
    have hcover := torus_matrix_multiScale_covering_bound hr hd hA hcomm hcop hBne hB s V m hs hVdiam
    have hApos := hA.card_pos
    have hterm (n : ℕ) : (Nat.choose (m n + A.card - 1) (A.card - 1) : ℝ) *
        (((d : ℝ) ^ r) ^ m n)⁻¹ ≤ K * (F * a n ^ (σ : ℝ) + budget n) := by
      rw [show m n + A.card - 1 = m n + (A.card - 1) by omega]
      apply (hscale (m n)).trans
      calc C * (((d : ℝ) ^ m n)⁻¹) ^ (σ : ℝ) ≤ C * ((d : ℝ) * (2 * R n)) ^ (σ : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hms n) hσ0.le) hC.le
        _ = K * (2 * R n) ^ (σ : ℝ) := by
            rw [Real.mul_rpow hd0.le (by positivity)]; dsimp [K]; ring
        _ ≤ K * (F * a n ^ (σ : ℝ) + budget n) :=
            mul_le_mul_of_nonneg_left (hRcost n) hK.le
    have htotal : (1 : ℝ) ≤ K * (F * ∑' n, a n ^ (σ : ℝ) + ∑' n, budget n) := by
      calc (1 : ℝ) ≤ ∑ n ∈ s, (Nat.choose (m n + A.card - 1) (A.card - 1) : ℝ) *
              (((d : ℝ) ^ r) ^ m n)⁻¹ := hcover
        _ ≤ ∑ n ∈ s, K * (F * a n ^ (σ : ℝ) + budget n) := Finset.sum_le_sum fun n _ => hterm n
        _ ≤ ∑' n, K * (F * a n ^ (σ : ℝ) + budget n) :=
            ((hasum.mul_left F).add hbudget |>.mul_left K).sum_le_tsum s fun n _ => by
              have := hbudgetpos n; have := ha0 n; positivity
        _ = K * (F * ∑' n, a n ^ (σ : ℝ) + ∑' n, budget n) := by
            rw [tsum_mul_left, Summable.tsum_add (hasum.mul_left F) hbudget, tsum_mul_left]
    have hstrict : K * (F * ∑' n, a n ^ (σ : ℝ) + ∑' n, budget n) < 1 := by
      rw [hbudgetSum]
      have h1 : K * (F * ∑' n, a n ^ (σ : ℝ)) < 1 / 4 := by
        have hlt' : F * ∑' n, a n ^ (σ : ℝ) < F * ε := mul_lt_mul_of_pos_left halt hF
        have hlt'' : K * (F * ∑' n, a n ^ (σ : ℝ)) < K * (F * ε) := mul_lt_mul_of_pos_left hlt' hK
        have hKFe : K * (F * ε) = 1 / 4 := by dsimp [ε]; field_simp [hK.ne', hF.ne']
        linarith
      have h2 : K * (4 * K)⁻¹ = 1 / 4 := by field_simp [hK.ne']
      linarith
    linarith
  exact hσ_gt.not_ge (le_dimH_of_hausdorffMeasure_ne_zero hμne)

end MatrixTorus

/-! ## Section 2: Dyadic Frostman's Lemma on `CircleT` (Theorem 1.4(1)) -/

section DyadicFrostman

/-- Closed dyadic interval `[j / 2^m, (j + 1) / 2^m] ⊆ [0, 1]`. -/
noncomputable def dyadicIcc (m j : ℕ) : Set ℝ :=
  Icc ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)

lemma dyadicIcc_subset_ancestor {m n j : ℕ} (hmn : m ≤ n) :
    dyadicIcc n j ⊆ dyadicIcc m (j / 2 ^ (n - m)) := by
  intro x ⟨hx1, hx2⟩
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2nm : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hlo_nat : (j / 2 ^ (n - m)) * 2 ^ (n - m) ≤ j := Nat.div_mul_le_self j (2 ^ (n - m))
  have hhi_nat : j + 1 ≤ (j / 2 ^ (n - m) + 1) * 2 ^ (n - m) := by
    have hlt := Nat.lt_div_mul_add (a := j) (b := 2 ^ (n - m)) (by positivity)
    rw [Nat.add_mul, one_mul]
    omega
  have hlo_r : ((j / 2 ^ (n - m) : ℕ) : ℝ) * (2 : ℝ) ^ (n - m) ≤ (j : ℝ) := by exact_mod_cast hlo_nat
  have hhi_r : (j : ℝ) + 1 ≤ (((j / 2 ^ (n - m) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by
    exact_mod_cast hhi_nat
  constructor
  · rw [div_le_iff₀ h2m]
    rw [div_le_iff₀ h2n, hpow] at hx1
    nlinarith
  · rw [le_div_iff₀ h2m]
    rw [le_div_iff₀ h2n, hpow] at hx2
    nlinarith

lemma polyLogGauge_pos_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < polyLogGauge k t := by
  rw [polyLogGauge, if_neg ht.not_ge]
  have h1 : 0 < 1 + max 0 (Real.log (1 / t)) := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_left 0 _))
  positivity

lemma polyLogGauge_nonneg' (k : ℕ) (t : ℝ) : 0 ≤ polyLogGauge k t := by
  by_cases ht : t ≤ 0
  · simp [polyLogGauge, ht]
  · rw [polyLogGauge, if_neg ht]
    have h1 : 0 ≤ 1 + max 0 (Real.log (1 / t)) := le_trans zero_le_one (le_add_of_nonneg_right (le_max_left 0 _))
    exact mul_nonneg (le_of_not_ge ht) (pow_nonneg h1 k)

lemma polyLogGauge_le_mul_of_le_mul (k : ℕ) {r s c : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hsc : s ≤ c * r) :
    polyLogGauge k s ≤ c * polyLogGauge k r := by
  have hs : 0 < s := hr.trans_le hrs
  rw [polyLogGauge, if_neg hs.not_ge, polyLogGauge, if_neg hr.not_ge]
  have hlog : Real.log (1 / s) ≤ Real.log (1 / r) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr hrs)
  have hpow : (1 + max 0 (Real.log (1 / s))) ^ k ≤ (1 + max 0 (Real.log (1 / r))) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [max_le_max_left (0 : ℝ) hlog]) k
  calc s * (1 + max 0 (Real.log (1 / s))) ^ k
      ≤ (c * r) * (1 + max 0 (Real.log (1 / r))) ^ k :=
        mul_le_mul hsc hpow (by positivity) (by have := (hr.trans_le hrs).trans_le hsc; positivity)
    _ = c * (r * (1 + max 0 (Real.log (1 / r))) ^ k) := by ring

lemma polyLogGauge_two_mul_le (k : ℕ) {r : ℝ} (hr : 0 < r) :
    polyLogGauge k (2 * r) ≤ 2 * polyLogGauge k r :=
  polyLogGauge_le_mul_of_le_mul k hr (by linarith) le_rfl

/-- Weight of a depth-`m` dyadic interval in the Frostman tree: `h_k(2^{-m})`. -/
noncomputable def frostmanCap (k m : ℕ) : ℝ :=
  polyLogGauge k ((2 : ℝ) ^ m)⁻¹

lemma frostmanCap_pos (k m : ℕ) : 0 < frostmanCap k m :=
  polyLogGauge_pos_of_pos k (by positivity)

lemma frostmanCap_zero (k : ℕ) : frostmanCap k 0 = 1 := by
  simp [frostmanCap, polyLogGauge]

/-- Sum of leaf weights `f : Fin (2^n) → ℝ` inside the depth-`m` dyadic cell `p` (`m ≤ n`). -/
noncomputable def cellMass (n : ℕ) (f : Fin (2 ^ n) → ℝ) (m p : ℕ) : ℝ :=
  ∑ j : Fin (2 ^ n) with j.val / 2 ^ (n - m) = p, f j

/-- One upward pruning step of dyadic Frostman at depth `m`: scale down any depth-`m` cell whose
    total mass exceeds `frostmanCap k m`. -/
noncomputable def pruneAt (k n m : ℕ) (f : Fin (2 ^ n) → ℝ) : Fin (2 ^ n) → ℝ :=
  fun j =>
    let p := j.val / 2 ^ (n - m)
    let S := cellMass n f m p
    if S ≤ frostmanCap k m then f j else f j * (frostmanCap k m / S)

/-- Run upward pruning for `t` steps starting from depth `n` (pruning depths `n - 1, ..., n - t`). -/
noncomputable def frostmanWeights (k n : ℕ) (active : Fin (2 ^ n) → Prop) [DecidablePred active] :
    ℕ → (Fin (2 ^ n) → ℝ)
  | 0 => fun j => if active j then frostmanCap k n else 0
  | t + 1 => pruneAt k n (n - (t + 1)) (frostmanWeights k n active t)

private lemma pruneAt_nonneg {k n m : ℕ} {f : Fin (2 ^ n) → ℝ} (hf : ∀ j, 0 ≤ f j) (j : Fin (2 ^ n)) :
    0 ≤ pruneAt k n m f j := by
  dsimp [pruneAt]
  split_ifs with h
  · exact hf j
  · have hSpos : 0 < cellMass n f m (j.val / 2 ^ (n - m)) :=
      (frostmanCap_pos k m).trans (lt_of_not_ge h)
    have hc := (frostmanCap_pos k m).le
    have hfj := hf j
    positivity

private lemma pruneAt_le {k n m : ℕ} {f : Fin (2 ^ n) → ℝ} (hf : ∀ j, 0 ≤ f j) (j : Fin (2 ^ n)) :
    pruneAt k n m f j ≤ f j := by
  dsimp [pruneAt]
  split_ifs with h
  · exact le_rfl
  · have hSpos : 0 < cellMass n f m (j.val / 2 ^ (n - m)) :=
      (frostmanCap_pos k m).trans (lt_of_not_ge h)
    have hdiv : frostmanCap k m / cellMass n f m (j.val / 2 ^ (n - m)) ≤ 1 :=
      (div_le_one hSpos).mpr (le_of_not_ge h)
    calc f j * (frostmanCap k m / cellMass n f m (j.val / 2 ^ (n - m)))
        ≤ f j * 1 := mul_le_mul_of_nonneg_left hdiv (hf j)
      _ = f j := mul_one _

private lemma pruneAt_eq_zero_of_eq_zero {k n m : ℕ} {f : Fin (2 ^ n) → ℝ} {j : Fin (2 ^ n)}
    (hj : f j = 0) : pruneAt k n m f j = 0 := by
  dsimp [pruneAt]; split_ifs <;> simp [hj]

private lemma cellMass_pruneAt_same (k n m p : ℕ) (f : Fin (2 ^ n) → ℝ) :
    cellMass n (pruneAt k n m f) m p = min (cellMass n f m p) (frostmanCap k m) := by
  by_cases hS : cellMass n f m p ≤ frostmanCap k m
  · rw [min_eq_left hS]
    unfold cellMass
    refine Finset.sum_congr rfl fun j hj => ?_
    have hp : j.val / 2 ^ (n - m) = p := (Finset.mem_filter.mp hj).2
    simp [pruneAt, hp, hS]
  · rw [min_eq_right (le_of_not_ge hS)]
    have hSpos : 0 < cellMass n f m p := (frostmanCap_pos k m).trans (lt_of_not_ge hS)
    have hrew : cellMass n (pruneAt k n m f) m p =
        cellMass n f m p * (frostmanCap k m / cellMass n f m p) := by
      change ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p), pruneAt k n m f j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p), f j) *
          (frostmanCap k m / cellMass n f m p)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hp : j.val / 2 ^ (n - m) = p := (Finset.mem_filter.mp hj).2
      simp only [pruneAt, hp, if_neg hS]
    rw [hrew]
    field_simp [hSpos.ne']

private lemma cellMass_mono {n m p : ℕ} {f g : Fin (2 ^ n) → ℝ} (hfg : ∀ j, f j ≤ g j) :
    cellMass n f m p ≤ cellMass n g m p :=
  Finset.sum_le_sum fun j _ => hfg j

private lemma div_pow_sub_eq_of_le {a m d n : ℕ} (hmd : m ≤ d) (hdn : d ≤ n) :
    (a / 2 ^ (n - d)) / 2 ^ (d - m) = a / 2 ^ (n - m) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, show n - d + (d - m) = n - m by omega]

private lemma frostmanWeights_nonneg (k n : ℕ) (active : Fin (2 ^ n) → Prop) [DecidablePred active] :
    ∀ t j, 0 ≤ frostmanWeights k n active t j
  | 0, j => by dsimp [frostmanWeights]; split_ifs; exact (frostmanCap_pos k n).le; exact le_rfl
  | t + 1, j => pruneAt_nonneg (frostmanWeights_nonneg k n active t) j

private lemma frostmanWeights_zero_of_not_active (k n : ℕ) (active : Fin (2 ^ n) → Prop)
    [DecidablePred active] {j : Fin (2 ^ n)} (hj : ¬ active j) :
    ∀ t, frostmanWeights k n active t j = 0
  | 0 => by simp [frostmanWeights, hj]
  | t + 1 => pruneAt_eq_zero_of_eq_zero (frostmanWeights_zero_of_not_active k n active hj t)

private lemma frostmanWeights_cap (k n : ℕ) (active : Fin (2 ^ n) → Prop) [DecidablePred active] :
    ∀ t, t ≤ n → ∀ m, n - t ≤ m → m ≤ n → ∀ p,
      cellMass n (frostmanWeights k n active t) m p ≤ frostmanCap k m
  | 0, _, m, hm1, hm2, p => by
    have hmn : m = n := by omega
    subst m
    unfold cellMass frostmanWeights
    have hcard : (Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - n) = p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self, pow_zero,
        Nat.div_one] at ha hb
      exact Fin.ext (ha.trans hb.symm)
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - n) = p),
          (if active j then frostmanCap k n else 0)
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - n) = p),
          frostmanCap k n := Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact (frostmanCap_pos k n).le
      _ = ((Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - n) = p)).card : ℝ) *
          frostmanCap k n := by simp
      _ ≤ 1 * frostmanCap k n := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (frostmanCap_pos k n).le
      _ = frostmanCap k n := one_mul _
  | t + 1, ht, m, hm1, hm2, p => by
    by_cases hmeq : m = n - (t + 1)
    · subst hmeq
      rw [frostmanWeights, cellMass_pruneAt_same]
      exact min_le_right _ _
    · have hm' : n - t ≤ m := by omega
      exact (cellMass_mono (pruneAt_le (frostmanWeights_nonneg k n active t))).trans
        (frostmanWeights_cap k n active t (by omega) m hm' hm2 p)

private lemma frostmanWeights_saturated (k n : ℕ) (active : Fin (2 ^ n) → Prop) [DecidablePred active] :
    ∀ t, t ≤ n → ∀ j : Fin (2 ^ n), active j →
      ∃ d : ℕ, n - t ≤ d ∧ d ≤ n ∧
        cellMass n (frostmanWeights k n active t) d (j.val / 2 ^ (n - d)) = frostmanCap k d
  | 0, _, j, hj => by
    refine ⟨n, by omega, le_rfl, ?_⟩
    unfold cellMass frostmanWeights
    have hfilt : Finset.univ.filter (fun i : Fin (2 ^ n) => i.val / 2 ^ (n - n) = j.val / 2 ^ (n - n)) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self, pow_zero,
        Nat.div_one, Finset.mem_singleton, Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton, if_pos hj]
  | t + 1, ht, j, hj => by
    set m := n - (t + 1)
    set p := j.val / 2 ^ (n - m)
    by_cases hS : cellMass n (frostmanWeights k n active t) m p ≤ frostmanCap k m
    · obtain ⟨d, hd1, hd2, hsat⟩ := frostmanWeights_saturated k n active t (by omega) j hj
      refine ⟨d, by omega, hd2, ?_⟩
      rw [← hsat]
      unfold cellMass
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i.val / 2 ^ (n - d) = j.val / 2 ^ (n - d) := (Finset.mem_filter.mp hi).2
      have him : i.val / 2 ^ (n - m) = p := by
        dsimp [p]
        rw [← div_pow_sub_eq_of_le (show m ≤ d by omega) hd2, hid,
            div_pow_sub_eq_of_le (show m ≤ d by omega) hd2]
      simp [frostmanWeights, pruneAt, m, him, hS]
    · refine ⟨m, le_rfl, by omega, ?_⟩
      rw [frostmanWeights, cellMass_pruneAt_same]
      exact min_eq_right (le_of_not_ge hS)

/-- Total mass of the completed depth-`n` dyadic Frostman distribution is bounded below by the
    dyadic covering content `c0` whenever every finite dyadic cover of `K` has cost `≥ c0`. -/
lemma frostmanWeights_total_ge (k n : ℕ) {K : Set ℝ} (hKsub : K ⊆ Icc 0 1)
    {c0 : ℝ}
    (hcov_lb : ∀ (s : Finset (ℕ × ℕ)),
      (∀ dp ∈ s, dp.1 ≤ n) →
      (K ⊆ ⋃ dp ∈ s, dyadicIcc dp.1 dp.2) →
      c0 ≤ ∑ dp ∈ s, frostmanCap k dp.1) :
    let active : Fin (2 ^ n) → Prop := fun j => (K ∩ dyadicIcc n j.val).Nonempty
    haveI : DecidablePred active := Classical.decPred _
    c0 ≤ ∑ j : Fin (2 ^ n), frostmanWeights k n active n j := by
  classical
  intro active
  set f := frostmanWeights k n active n
  have hsat : ∀ j : Fin (2 ^ n), active j →
      ∃ d ≤ n, cellMass n f d (j.val / 2 ^ (n - d)) = frostmanCap k d := by
    intro j hj
    obtain ⟨d, _, hd2, h⟩ := frostmanWeights_saturated k n active n le_rfl j hj
    exact ⟨d, hd2, h⟩
  -- Pick minimal saturated depth for each active leaf.
  let minDepth (j : Fin (2 ^ n)) (hj : active j) : ℕ := Nat.find (hsat j hj)
  let actSet : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun j => active j)
  let maximal : Finset (ℕ × ℕ) :=
    actSet.attach.image fun ⟨j, hj⟩ =>
      let hj' : active j := (Finset.mem_filter.mp hj).2
      let d := minDepth j hj'
      (d, j.val / 2 ^ (n - d))
  have hmax_le : ∀ dp ∈ maximal, dp.1 ≤ n := by
    intro dp hdp
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hdp
    exact (Nat.find_spec (hsat j (Finset.mem_filter.mp hj).2)).1
  have hmax_sat : ∀ dp ∈ maximal, cellMass n f dp.1 dp.2 = frostmanCap k dp.1 := by
    intro dp hdp
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hdp
    exact (Nat.find_spec (hsat j (Finset.mem_filter.mp hj).2)).2
  -- Cover `K` by `maximal`.
  have hmax_cov : K ⊆ ⋃ dp ∈ maximal, dyadicIcc dp.1 dp.2 := by
    intro x hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := hKsub hx
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let jval := min (⌊x * (2 : ℝ) ^ n⌋₊) (2 ^ n - 1)
    have hjlt : jval < 2 ^ n := by
      have : 0 < 2 ^ n := by positivity
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt this Nat.zero_lt_one)
    let j : Fin (2 ^ n) := ⟨jval, hjlt⟩
    have hxj : x ∈ dyadicIcc n j.val := by
      constructor
      · rw [div_le_iff₀ h2n]
        have h1 : (jval : ℝ) ≤ (⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast (show jval ≤ ⌊x * (2 : ℝ) ^ n⌋₊ from Nat.min_le_left _ _)
        exact h1.trans (Nat.floor_le (mul_nonneg hx01.1 h2n.le))
      · rw [le_div_iff₀ h2n]
        by_cases hfl : ⌊x * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n - 1
        · have hjval_eq : jval = ⌊x * (2 : ℝ) ^ n⌋₊ := Nat.min_eq_left hfl
          rw [show j.val = jval from rfl, hjval_eq]
          exact (Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)).le
        · have hjval_eq : jval = 2 ^ n - 1 := Nat.min_eq_right (by omega)
          have h2n1 : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ n := by
            have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
            rw [Nat.cast_sub hpos]; push_cast; ring
          rw [show j.val = jval from rfl, hjval_eq, h2n1]
          nlinarith [hx01.2]
    have hjact : active j := ⟨x, hx, hxj⟩
    have hjmem : j ∈ actSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjact⟩
    let d := minDepth j hjact
    have hdle : d ≤ n := (Nat.find_spec (hsat j hjact)).1
    refine mem_iUnion₂.mpr ⟨(d, j.val / 2 ^ (n - d)), ?_, dyadicIcc_subset_ancestor hdle hxj⟩
    exact Finset.mem_image.mpr ⟨⟨j, hjmem⟩, Finset.mem_attach _ _, rfl⟩
  -- Disjointness of leaf fibers for distinct elements of `maximal`.
  let leafFiber (dp : ℕ × ℕ) : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter (fun i : Fin (2 ^ n) => i.val / 2 ^ (n - dp.1) = dp.2)
  have hdisj : Set.PairwiseDisjoint (maximal : Set (ℕ × ℕ)) leafFiber := by
    intro dp1 hdp1 dp2 hdp2 hne
    change Disjoint (leafFiber dp1) (leafFiber dp2)
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hi1' : i.val / 2 ^ (n - dp1.1) = dp1.2 := (Finset.mem_filter.mp hi1).2
    have hi2' : i.val / 2 ^ (n - dp2.1) = dp2.2 := (Finset.mem_filter.mp hi2).2
    obtain ⟨⟨j1, hj1⟩, _, rfl⟩ := Finset.mem_image.mp hdp1
    obtain ⟨⟨j2, hj2⟩, _, rfl⟩ := Finset.mem_image.mp hdp2
    have hj1' : active j1 := (Finset.mem_filter.mp hj1).2
    have hj2' : active j2 := (Finset.mem_filter.mp hj2).2
    set d1 := minDepth j1 hj1'
    set d2 := minDepth j2 hj2'
    have hi1'' : i.val / 2 ^ (n - d1) = j1.val / 2 ^ (n - d1) := hi1'
    have hi2'' : i.val / 2 ^ (n - d2) = j2.val / 2 ^ (n - d2) := hi2'
    have hd1 : d1 ≤ n := (Nat.find_spec (hsat j1 hj1')).1
    have hd2 : d2 ≤ n := (Nat.find_spec (hsat j2 hj2')).1
    rcases lt_trichotomy d1 d2 with hlt | heq | hgt
    · have hdiv_eq : j2.val / 2 ^ (n - d1) = j1.val / 2 ^ (n - d1) := by
        rw [← div_pow_sub_eq_of_le hlt.le hd2, ← hi2'', div_pow_sub_eq_of_le hlt.le hd2, hi1'']
      have hsat_j2_d1 : d1 ≤ n ∧ cellMass n f d1 (j2.val / 2 ^ (n - d1)) = frostmanCap k d1 :=
        ⟨hd1, hdiv_eq ▸ (Nat.find_spec (hsat j1 hj1')).2⟩
      exact Nat.find_min (hsat j2 hj2') hlt hsat_j2_d1
    · exact hne (Prod.ext heq (by
        change j1.val / 2 ^ (n - d1) = j2.val / 2 ^ (n - d2)
        rw [← hi1'', ← hi2'', heq]))
    · have hdiv_eq : j1.val / 2 ^ (n - d2) = j2.val / 2 ^ (n - d2) := by
        rw [← div_pow_sub_eq_of_le hgt.le hd1, ← hi1'', div_pow_sub_eq_of_le hgt.le hd1, hi2'']
      have hsat_j1_d2 : d2 ≤ n ∧ cellMass n f d2 (j1.val / 2 ^ (n - d2)) = frostmanCap k d2 :=
        ⟨hd2, hdiv_eq ▸ (Nat.find_spec (hsat j2 hj2')).2⟩
      exact Nat.find_min (hsat j1 hj1') hgt hsat_j1_d2
  calc c0 ≤ ∑ dp ∈ maximal, frostmanCap k dp.1 := hcov_lb maximal hmax_le hmax_cov
    _ = ∑ dp ∈ maximal, cellMass n f dp.1 dp.2 :=
        Finset.sum_congr rfl fun dp hdp => (hmax_sat dp hdp).symm
    _ = ∑ dp ∈ maximal, ∑ j ∈ leafFiber dp, f j := rfl
    _ = ∑ j ∈ maximal.biUnion leafFiber, f j := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ j : Fin (2 ^ n), f j :=
        Finset.sum_le_univ_sum_of_nonneg (frostmanWeights_nonneg k n active n)

private lemma dist_circle_mk_le_abs (u v : ℝ) : dist (u : CircleT) (v : CircleT) ≤ |u - v| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact norm_mk_le_abs _

/-- Every finite cover of `B ⊆ CircleT` by dyadic intervals (pushed forward to `CircleT`) obeys
    a uniform positive `polyLogGauge k` content lower bound. -/
lemma multiScale_dyadic_content_lower_bound {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ}
    (hAne : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT}
    (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (s : Finset (ℕ × ℕ)),
      ((QuotientAddGroup.mk ⁻¹' B ∩ Icc (0 : ℝ) 1) ⊆ ⋃ dp ∈ s, dyadicIcc dp.1 dp.2) →
      c0 ≤ ∑ dp ∈ s, frostmanCap (A.card - 1) dp.1 := by
  classical
  let k := A.card - 1
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  let C_dk : ℝ := 4 * (d : ℝ) * ((k : ℝ) + 1 / Real.log (d : ℝ)) ^ k
  have hC_pos : 0 < C_dk := by dsimp [C_dk]; positivity
  refine ⟨min (1 / 2) C_dk⁻¹, lt_min (by norm_num) (inv_pos.mpr hC_pos), fun s hcov => ?_⟩
  by_cases hsmall : ∀ dp ∈ s, 2 ≤ dp.1
  · -- Every dyadic interval has length `2^{-dp.1} ≤ 1/4`, so `2 * 2^{-dp.1} ≤ 1/2 < 1`.
    -- For each `dp ∈ s`, choose `m dp = ⌊log(1 / (2 * 2^{-dp.1})) / log d⌋₊` so `2^{-dp.1} < d^{-(m dp)}`.
    let r (dp : ℕ × ℕ) : ℝ := ((2 : ℝ) ^ dp.1)⁻¹
    have hr_pos (dp : ℕ × ℕ) : 0 < r dp := by dsimp [r]; positivity
    have h2r_le (dp : ℕ × ℕ) (hdp : dp ∈ s) : 2 * r dp ≤ 1 := by
      have h2 : 2 ≤ dp.1 := hsmall dp hdp
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ dp.1 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ dp.1 := pow_le_pow_right₀ (by norm_num) h2
      dsimp [r]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      linarith
    let m (dp : ℕ × ℕ) : ℕ :=
      if dp ∈ s then ⌊Real.log (1 / (2 * r dp)) / Real.log (d : ℝ)⌋₊ else 0
    have hm_spec (dp : ℕ × ℕ) (hdp : dp ∈ s) :
        r dp < ((d : ℝ) ^ m dp)⁻¹ ∧
        (Nat.choose (m dp + k) k : ℝ) * ((d : ℝ) ^ m dp)⁻¹ ≤ C_dk * frostmanCap k dp.1 := by
      have h2r : 0 < 2 * r dp := by have := hr_pos dp; positivity
      have h2r1 : 2 * r dp ≤ 1 := h2r_le dp hdp
      set u := Real.log (1 / (2 * r dp)) / Real.log (d : ℝ)
      have hu : 0 ≤ u := div_nonneg (Real.log_nonneg ((one_le_div h2r).2 h2r1)) hlogd.le
      have hmeq : m dp = ⌊u⌋₊ := if_pos hdp
      have hlo := (le_div_iff₀ hlogd).mp (Nat.floor_le hu : (⌊u⌋₊ : ℝ) ≤ u)
      have hhi := (div_lt_iff₀ hlogd).mp (Nat.lt_floor_add_one u)
      have hpow_lo : (d : ℝ) ^ m dp ≤ 1 / (2 * r dp) := by
        rw [hmeq]
        apply (Real.log_le_log_iff (pow_pos hd0 _) (by positivity)).mp
        rwa [Real.log_pow]
      have hpow_hi : 1 / (2 * r dp) < (d : ℝ) ^ (m dp + 1) := by
        rw [hmeq]
        apply (Real.log_lt_log_iff (by positivity) (pow_pos hd0 _)).mp
        rw [Real.log_pow, Nat.cast_succ]
        exact hhi
      have hlt_inv : r dp < ((d : ℝ) ^ m dp)⁻¹ := by
        have hlt1 : (d : ℝ) ^ m dp < (r dp)⁻¹ := by
          have : 1 / (2 * r dp) < (r dp)⁻¹ := by
            rw [one_div, inv_lt_inv₀ h2r (hr_pos dp)]; linarith [hr_pos dp]
          exact hpow_lo.trans_lt this
        exact (lt_inv_comm₀ (hr_pos dp) (pow_pos hd0 (m dp))).2 hlt1
      have hscale : ((d : ℝ) ^ m dp)⁻¹ ≤ 2 * (d : ℝ) * r dp := by
        have h := (div_lt_iff₀ h2r).mp hpow_hi
        apply (inv_le_iff_one_le_mul₀ (pow_pos hd0 (m dp))).2
        rw [pow_succ] at h
        linarith only [h, show (d : ℝ) ^ m dp * (2 * (d : ℝ) * r dp) = (d : ℝ) ^ m dp * d * (2 * r dp) by ring]
      have hr_le1 : r dp ≤ 1 := by linarith
      have hlogr : 0 ≤ Real.log (1 / r dp) := Real.log_nonneg ((one_le_div (hr_pos dp)).2 hr_le1)
      have hm_le : (m dp : ℝ) ≤ Real.log (1 / r dp) / Real.log (d : ℝ) := by
        rw [hmeq]
        apply (le_div_iff₀ hlogd).2
        exact hlo.trans (Real.log_le_log (by positivity) (one_div_le_one_div_of_le (hr_pos dp) (by linarith [hr_pos dp])))
      have hch : (Nat.choose (m dp + k) k : ℝ) ≤ ((m dp : ℝ) + (k : ℝ)) ^ k := by
        exact_mod_cast Nat.choose_le_pow (m dp + k) k
      have hbase : (m dp : ℝ) + (k : ℝ) ≤ ((k : ℝ) + 1 / Real.log (d : ℝ)) * (1 + Real.log (1 / r dp)) := by
        have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
        have hinv0 : 0 ≤ 1 / Real.log (d : ℝ) := by positivity
        nlinarith [mul_nonneg hk0 hlogr, show Real.log (1 / r dp) / Real.log (d : ℝ) =
          (1 / Real.log (d : ℝ)) * Real.log (1 / r dp) by ring]
      refine ⟨hlt_inv, ?_⟩
      have hcap : frostmanCap k dp.1 = r dp * (1 + Real.log (1 / r dp)) ^ k := by
        simp only [frostmanCap, r, polyLogGauge, if_neg (hr_pos dp).not_ge, max_eq_right hlogr]
      rw [hcap]
      calc (Nat.choose (m dp + k) k : ℝ) * ((d : ℝ) ^ m dp)⁻¹
          ≤ (((k : ℝ) + 1 / Real.log (d : ℝ)) * (1 + Real.log (1 / r dp))) ^ k * (2 * (d : ℝ) * r dp) :=
            mul_le_mul (hch.trans (pow_le_pow_left₀ (by positivity) hbase k)) hscale (by positivity) (by positivity)
        _ = (2 * (d : ℝ) * ((k : ℝ) + 1 / Real.log (d : ℝ)) ^ k) * (r dp * (1 + Real.log (1 / r dp)) ^ k) := by
            rw [mul_pow]; ring
        _ ≤ C_dk * (r dp * (1 + Real.log (1 / r dp)) ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C_dk]
            have : 0 ≤ (d : ℝ) * ((k : ℝ) + 1 / Real.log (d : ℝ)) ^ k := by positivity
            linarith
    -- Push the cover to `CircleT` and apply `torus_multiScale_covering_bound` at `r = 1`.
    let toTorus (x : CircleT) : Torus 1 := fun _ => x
    let B1 : Set (Torus 1) := toTorus '' B
    let J (dp : ℕ × ℕ) : Set (Torus 1) := (fun u : ℝ => toTorus (u : CircleT)) '' dyadicIcc dp.1 dp.2
    have hB1_ne : B1.Nonempty := hBne.image _
    have hB1_surv : ∀ x : Torus 1, d • x ∈ B1 → ∃ a ∈ A, a • x ∈ B1 := by
      rintro x ⟨y, hyB, hyx⟩
      have hdx : d • x 0 = y := (congrFun hyx 0).symm
      obtain ⟨a, ha, hax⟩ := hB (x 0) (hdx.symm ▸ hyB)
      refine ⟨a, ha, a • x 0, hax, funext fun i => ?_⟩
      fin_cases i; rfl
    have hB1_cov : B1 ⊆ ⋃ dp ∈ s, J dp := by
      rintro _ ⟨y, hyB, rfl⟩
      obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico y
      have htK : t ∈ QuotientAddGroup.mk ⁻¹' B ∩ Icc (0 : ℝ) 1 := ⟨hyB, ht.1, ht.2.le⟩
      obtain ⟨dp, hdp, htdp⟩ := mem_iUnion₂.mp (hcov htK)
      exact mem_iUnion₂.mpr ⟨dp, hdp, ⟨t, htdp, rfl⟩⟩
    have hJ_diam : ∀ dp ∈ s, ∀ x ∈ J dp, ∀ y ∈ J dp, dist x y < ((d : ℝ) ^ m dp)⁻¹ := by
      rintro dp hdp _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have hdist : dist (toTorus (u : CircleT)) (toTorus (v : CircleT)) ≤ r dp := by
        rw [dist_pi_le_iff (hr_pos dp).le]
        intro _
        refine (dist_circle_mk_le_abs u v).trans ?_
        have hlen : ((dp.2 : ℝ) + 1) / (2 : ℝ) ^ dp.1 - (dp.2 : ℝ) / (2 : ℝ) ^ dp.1 = r dp := by
          dsimp [r]; field_simp; ring
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      exact hdist.trans_lt (hm_spec dp hdp).1
    have h1 := torus_multiScale_covering_bound (r := 1) (d := d) le_rfl hd hAne hcop hB1_ne hB1_surv
      s J m hB1_cov hJ_diam
    simp only [pow_one] at h1
    have hsum_le : (1 : ℝ) ≤ C_dk * ∑ dp ∈ s, frostmanCap k dp.1 := by
      rw [Finset.mul_sum]
      refine h1.trans (Finset.sum_le_sum fun dp hdp => ?_)
      have hApos := hAne.card_pos
      have hrew : m dp + A.card - 1 = m dp + k := by dsimp [k]; omega
      rw [hrew]
      exact (hm_spec dp hdp).2
    have hge : C_dk⁻¹ ≤ ∑ dp ∈ s, frostmanCap k dp.1 := by
      rw [inv_le_iff_one_le_mul₀ hC_pos]
      linarith
    exact (min_le_right _ _).trans hge
  · -- Some `dp ∈ s` has `dp.1 ≤ 1`, so `frostmanCap k dp.1 ≥ 1/2`.
    push_neg at hsmall
    obtain ⟨dp, hdp, hdp_lt⟩ := hsmall
    have hcap_ge : (1 / 2 : ℝ) ≤ frostmanCap k dp.1 := by
      have hpow : (2 : ℝ) ^ dp.1 ≤ 2 := by
        interval_cases dp.1 <;> norm_num
      have hinv : (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ dp.1)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) hpow
      have hle_g : ((2 : ℝ) ^ dp.1)⁻¹ ≤ polyLogGauge k ((2 : ℝ) ^ dp.1)⁻¹ := by
        have hpos : (0 : ℝ) < ((2 : ℝ) ^ dp.1)⁻¹ := by positivity
        rw [polyLogGauge, if_neg hpos.not_ge]
        simpa using mul_le_mul_of_nonneg_left
          (one_le_pow₀ (le_add_of_nonneg_right (le_max_left 0 _)) (n := k)) hpos.le
      exact hinv.trans hle_g
    calc min (1 / 2) C_dk⁻¹ ≤ 1 / 2 := min_le_left _ _
      _ ≤ frostmanCap k dp.1 := hcap_ge
      _ ≤ ∑ dp' ∈ s, frostmanCap k dp'.1 :=
          Finset.single_le_sum (fun dp' _ => (frostmanCap_pos k dp'.1).le) hdp

/-- An open interval `(a, b)` of length `b - a < 2 * 2^{-m}` meets at most 4 dyadic intervals of depth `m`. -/
private lemma card_dyadic_meeting_open_interval (m : ℕ) (a b : ℝ) (hab : b - a ≤ 2 * ((2 : ℝ) ^ m)⁻¹)
    [DecidablePred (fun p : Fin (2 ^ m) => (Ioo a b ∩ dyadicIcc m p.val).Nonempty)] :
    (Finset.univ.filter (fun p : Fin (2 ^ m) => (Ioo a b ∩ dyadicIcc m p.val).Nonempty)).card ≤ 4 := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let p0 : ℤ := ⌊a * (2 : ℝ) ^ m⌋ - 1
  have hsub : (Finset.univ.filter (fun p : Fin (2 ^ m) => (Ioo a b ∩ dyadicIcc m p.val).Nonempty))
      ⊆ ((Finset.Icc p0 (p0 + 3)).filter (fun z : ℤ => 0 ≤ z ∧ z < (2 ^ m : ℤ))).attach.image
          (fun ⟨z, hz⟩ => ⟨z.toNat, by
            have hz' := (Finset.mem_filter.mp hz).2
            have hzlt : z < ((2 ^ m : ℕ) : ℤ) := by simpa using hz'.2
            omega⟩) := by
    intro p hp
    obtain ⟨x, ⟨hxa, hxb⟩, ⟨hx1, hx2⟩⟩ := (Finset.mem_filter.mp hp).2
    rw [div_le_iff₀ h2m] at hx1
    rw [le_div_iff₀ h2m] at hx2
    have hmul : (b - a) * (2 : ℝ) ^ m ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hab h2m.le
      rw [mul_assoc, inv_mul_cancel₀ h2m.ne', mul_one] at this
      exact this
    have hlo : p0 ≤ (p.val : ℤ) := by
      have h1 : a * (2 : ℝ) ^ m < ((p.val : ℝ) + 1) := lt_of_lt_of_le (mul_lt_mul_of_pos_right hxa h2m) hx2
      have h2 : (⌊a * (2 : ℝ) ^ m⌋ : ℝ) ≤ a * (2 : ℝ) ^ m := Int.floor_le _
      have h3 : (⌊a * (2 : ℝ) ^ m⌋ : ℝ) < (p.val : ℝ) + 1 := h2.trans_lt h1
      have h4 : ⌊a * (2 : ℝ) ^ m⌋ < (p.val : ℤ) + 1 := by exact_mod_cast h3
      dsimp [p0]; omega
    have hhi : (p.val : ℤ) ≤ p0 + 3 := by
      have h1 : (p.val : ℝ) < b * (2 : ℝ) ^ m := hx1.trans_lt (mul_lt_mul_of_pos_right hxb h2m)
      have h2 : b * (2 : ℝ) ^ m ≤ a * (2 : ℝ) ^ m + 2 := by linarith
      have h3 : a * (2 : ℝ) ^ m < (⌊a * (2 : ℝ) ^ m⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h4 : (p.val : ℝ) < (⌊a * (2 : ℝ) ^ m⌋ : ℝ) + 3 := by linarith
      have h5 : (p.val : ℤ) < ⌊a * (2 : ℝ) ^ m⌋ + 3 := by exact_mod_cast h4
      dsimp [p0]; omega
    have hzmem : (p.val : ℤ) ∈ (Finset.Icc p0 (p0 + 3)).filter (fun z : ℤ => 0 ≤ z ∧ z < (2 ^ m : ℤ)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, Int.natCast_nonneg _, ?_⟩
      exact_mod_cast p.isLt
    refine Finset.mem_image.mpr ⟨⟨(p.val : ℤ), hzmem⟩, Finset.mem_attach _ _, ?_⟩
    exact Fin.ext (Int.toNat_natCast p.val)
  calc (Finset.univ.filter (fun p : Fin (2 ^ m) => (Ioo a b ∩ dyadicIcc m p.val).Nonempty)).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc p0 (p0 + 3)).filter (fun z : ℤ => 0 ≤ z ∧ z < (2 ^ m : ℤ))).attach.card :=
        Finset.card_image_le
    _ = ((Finset.Icc p0 (p0 + 3)).filter (fun z : ℤ => 0 ≤ z ∧ z < (2 ^ m : ℤ))).card :=
        Finset.card_attach
    _ ≤ (Finset.Icc p0 (p0 + 3)).card := Finset.card_filter_le _ _
    _ = 4 := by
        rw [Int.card_Icc]
        omega

/-- Preimage of an open ball `ball x r` (`r < 1/2`) in `[0, 1]` is contained in 3 open intervals
    of length `2 r`. -/
private lemma circle_ball_preimage_subset (x : CircleT) {r : ℝ} (hr : r < 1 / 2) :
    ∃ x0 : ℝ, (x0 : CircleT) = x ∧
      (QuotientAddGroup.mk ⁻¹' Metric.ball x r ∩ Icc (0 : ℝ) 1) ⊆
        Ioo (x0 - 1 - r) (x0 - 1 + r) ∪ Ioo (x0 - r) (x0 + r) ∪ Ioo (x0 + 1 - r) (x0 + 1 + r) := by
  obtain ⟨x0, hx0, rfl⟩ := AddCircle.eq_coe_Ico x
  refine ⟨x0, rfl, fun y ⟨hyball, hy01⟩ => ?_⟩
  rw [mem_preimage, Metric.mem_ball] at hyball
  have hdist : dist (y : CircleT) (x0 : CircleT) = ‖((y - x0 : ℝ) : CircleT)‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  rw [hdist, AddCircle.norm_eq' (p := (1 : ℝ)) (by norm_num)] at hyball
  -- `dist (y - x0) (round (y - x0)) < r`, so `|y - x0 - k| < r` for `k = round (y - x0)`.
  set k : ℤ := round (y - x0)
  have hk : |y - x0 - (k : ℝ)| < r := by
    simpa [Real.dist_eq, zsmul_eq_mul, mul_one, k] using hyball
  have hk_range : -1 ≤ k ∧ k ≤ 1 := by
    have hlo : (-2 : ℝ) < (k : ℝ) := by
      have := (abs_lt.mp hk).2
      linarith [hx0.1, hx0.2, hy01.1, hy01.2]
    have hhi : (k : ℝ) < 2 := by
      have := (abs_lt.mp hk).1
      linarith [hx0.1, hx0.2, hy01.1, hy01.2]
    have h1 : (-2 : ℤ) < k := by exact_mod_cast hlo
    have h2 : k < (2 : ℤ) := by exact_mod_cast hhi
    omega
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with h | h | h
  · left; left
    rw [h] at hk; push_cast at hk
    exact ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩
  · left; right
    rw [h] at hk; push_cast at hk
    exact ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩
  · right
    rw [h] at hk; push_cast at hk
    exact ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩

/-- **Theorem 1.4(1) (Dyadic Frostman's Lemma on `CircleT`):**
    Every nonempty closed multi-scale survivor `B ⊆ CircleT` supports a Borel probability measure
    `μ` obeying the polynomial-logarithmic ball bound
    `μ(closedBall x r) ≤ C * polyLogGauge (A.card - 1) r` for every `x : CircleT` and `r > 0`. -/
theorem exists_polyLog_frostman_measure {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ}
    (hAne : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    ∃ (μ : ProbabilityMeasure CircleT) (C : ℝ),
      0 < C ∧
      (μ : Measure CircleT) Bᶜ = 0 ∧
      ∀ (x : CircleT) (r : ℝ), 0 < r →
        (μ : Measure CircleT) (Metric.closedBall x r) ≤
          ENNReal.ofReal (C * polyLogGauge (A.card - 1) r) := by
  classical
  let k := A.card - 1
  obtain ⟨c0, hc0_pos, hcov_lb⟩ := multiScale_dyadic_content_lower_bound hd hAne hcop hBne hB
  let K : Set ℝ := QuotientAddGroup.mk ⁻¹' B ∩ Icc (0 : ℝ) 1
  have hKsub : K ⊆ Icc (0 : ℝ) 1 := inter_subset_right
  -- Build a sequence of discrete probability measures `ν n` supported on `B`.
  let active (n : ℕ) (j : Fin (2 ^ n)) : Prop := (K ∩ dyadicIcc n j.val).Nonempty
  let w (n : ℕ) : Fin (2 ^ n) → ℝ := frostmanWeights k n (active n) n
  let M (n : ℕ) : ℝ := ∑ j : Fin (2 ^ n), w n j
  have hM_ge (n : ℕ) : c0 ≤ M n :=
    frostmanWeights_total_ge k n hKsub (fun s _ hcov => hcov_lb s hcov)
  have hM_pos (n : ℕ) : 0 < M n := hc0_pos.trans_le (hM_ge n)
  -- Pick a representative point `pt n j ∈ B` (in fact `x n j ∈ K ∩ dyadicIcc n j` when active).
  let repR (n : ℕ) (j : Fin (2 ^ n)) : ℝ :=
    if h : active n j then h.some else 0
  have hrepR_mem (n : ℕ) (j : Fin (2 ^ n)) (hj : active n j) :
      repR n j ∈ K ∩ dyadicIcc n j.val := by
    simp only [repR, dif_pos hj]
    exact hj.some_mem
  let pt (n : ℕ) (j : Fin (2 ^ n)) : CircleT := (repR n j : CircleT)
  have hpt_mem (n : ℕ) (j : Fin (2 ^ n)) (hj : active n j) : pt n j ∈ B :=
    (hrepR_mem n j hj).1.1
  -- Define the discrete probability measure `μ_n`.
  let μn_raw (n : ℕ) : Measure CircleT :=
    Measure.sum fun j : Fin (2 ^ n) => ENNReal.ofReal (w n j / M n) • Measure.dirac (pt n j)
  have hμn_apply (n : ℕ) (s : Set CircleT) (hs : MeasurableSet s) :
      μn_raw n s = ∑ j : Fin (2 ^ n), ENNReal.ofReal (w n j / M n) * s.indicator 1 (pt n j) := by
    rw [Measure.sum_apply _ hs, tsum_fintype]
    simp [Measure.dirac_apply' _ hs]
  have hμn_prob (n : ℕ) : IsProbabilityMeasure (μn_raw n) := by
    refine ⟨?_⟩
    rw [hμn_apply n univ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (frostmanWeights_nonneg k n (active n) n j) (hM_pos n).le),
        ← Finset.sum_div, div_self (hM_pos n).ne', ENNReal.ofReal_one]
  let ν (n : ℕ) : ProbabilityMeasure CircleT := ⟨μn_raw n, hμn_prob n⟩
  have hν_B (n : ℕ) : (ν n : Measure CircleT) B = 1 := by
    have hcompl : (ν n : Measure CircleT) Bᶜ = 0 := by
      change μn_raw n Bᶜ = 0
      rw [hμn_apply n Bᶜ hBclosed.measurableSet.compl]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : active n j
      · have : pt n j ∉ Bᶜ := fun h => h (hpt_mem n j hj)
        simp [Set.indicator_of_notMem this]
      · have hw0 : w n j = 0 := frostmanWeights_zero_of_not_active k n (active n) hj n
        simp [hw0]
    have hadd := measure_add_measure_compl (μ := (ν n : Measure CircleT)) hBclosed.measurableSet
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  -- Uniform open-ball bound for `ν n` at all sufficiently large `n`:
  have hν_ball (x : CircleT) (r : ℝ) (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
      ∀ᶠ n : ℕ in atTop, (ν n : Measure CircleT) (Metric.ball x r) ≤
        ENNReal.ofReal ((24 / c0) * polyLogGauge k r) := by
    -- Pick `m` such that `2^{-(m+1)} ≤ r < 2^{-m}` (so `r < 2^{-m} ≤ 2 r`).
    have hex : ∃ m : ℕ, ((2 : ℝ) ^ m)⁻¹ ≤ 2 * r := by
      have hlim : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (nhds 0) := by
        simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 * r))).exists.imp fun m hm => hm.le
    let m := Nat.find hex
    have hm_le : ((2 : ℝ) ^ m)⁻¹ ≤ 2 * r := Nat.find_spec hex
    have hm_gt : r < ((2 : ℝ) ^ m)⁻¹ := by
      by_cases hm0 : m = 0
      · rw [hm0, pow_zero, inv_one]; linarith
      · have hprev : ¬ ((2 : ℝ) ^ (m - 1))⁻¹ ≤ 2 * r := Nat.find_min hex (by omega)
        push_neg at hprev
        have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, mul_inv]
        linarith
    have hcap_le : frostmanCap k m ≤ 2 * polyLogGauge k r :=
      polyLogGauge_le_mul_of_le_mul k hr0 hm_gt.le hm_le
    obtain ⟨x0, _, hpre⟩ := circle_ball_preimage_subset x hrhalf
    -- The set of depth-`m` dyadic cells meeting any of the 3 open intervals has cardinality ≤ 12.
    let I1 := Ioo (x0 - 1 - r) (x0 - 1 + r)
    let I2 := Ioo (x0 - r) (x0 + r)
    let I3 := Ioo (x0 + 1 - r) (x0 + 1 + r)
    let P1 := Finset.univ.filter (fun p : Fin (2 ^ m) => (I1 ∩ dyadicIcc m p.val).Nonempty)
    let P2 := Finset.univ.filter (fun p : Fin (2 ^ m) => (I2 ∩ dyadicIcc m p.val).Nonempty)
    let P3 := Finset.univ.filter (fun p : Fin (2 ^ m) => (I3 ∩ dyadicIcc m p.val).Nonempty)
    let P := P1 ∪ P2 ∪ P3
    have hPcard : P.card ≤ 12 := by
      have hlen : 2 * r ≤ 2 * ((2 : ℝ) ^ m)⁻¹ := by linarith
      have hc1 : P1.card ≤ 4 := card_dyadic_meeting_open_interval m _ _ (by linarith)
      have hc2 : P2.card ≤ 4 := card_dyadic_meeting_open_interval m _ _ (by linarith)
      have hc3 : P3.card ≤ 4 := card_dyadic_meeting_open_interval m _ _ (by linarith)
      calc P.card ≤ (P1 ∪ P2).card + P3.card := Finset.card_union_le _ _
        _ ≤ P1.card + P2.card + P3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 12 := by omega
    filter_upwards [eventually_ge_atTop m] with n hmn
    change μn_raw n (Metric.ball x r) ≤ _
    rw [hμn_apply n (Metric.ball x r) isOpen_ball.measurableSet]
    -- Bound the sum by restricting to active `j` with `pt n j ∈ ball x r`, whose depth-`m` ancestor lies in `P`.
    have hsum_real : ∑ j : Fin (2 ^ n), ENNReal.ofReal (w n j / M n) *
        (Metric.ball x r).indicator 1 (pt n j) ≤
        ENNReal.ofReal ((∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) =>
          ∃ p ∈ P, j.val / 2 ^ (n - m) = p.val), w n j) / M n) := by
      rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        div_nonneg (frostmanWeights_nonneg k n (active n) n j) (hM_pos n).le)]
      calc ∑ j : Fin (2 ^ n), ENNReal.ofReal (w n j / M n) * (Metric.ball x r).indicator 1 (pt n j)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => active n j ∧ pt n j ∈ Metric.ball x r),
              ENNReal.ofReal (w n j / M n) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin (2 ^ n) => active n j ∧ pt n j ∈ Metric.ball x r)]
            have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ¬ (active n j ∧ pt n j ∈ Metric.ball x r)),
                ENNReal.ofReal (w n j / M n) * (Metric.ball x r).indicator 1 (pt n j) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hnot := (Finset.mem_filter.mp hj).2
              by_cases ha : active n j
              · have hnb : pt n j ∉ Metric.ball x r := fun hb => hnot ⟨ha, hb⟩
                simp [Set.indicator_of_notMem hnb]
              · have hw0 : w n j = 0 := frostmanWeights_zero_of_not_active k n (active n) ha n
                simp [hw0]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hb := (Finset.mem_filter.mp hj).2.2
            simp [Set.indicator_of_mem hb]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ∃ p ∈ P, j.val / 2 ^ (n - m) = p.val),
              ENNReal.ofReal (w n j / M n) := by
            refine Finset.sum_le_sum_of_subset fun j hj => ?_
            obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hj).2
            have hrep := hrepR_mem n j ha
            have hp_lt : j.val / 2 ^ (n - m) < 2 ^ m := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hmn]
              exact j.isLt
            let p : Fin (2 ^ m) := ⟨j.val / 2 ^ (n - m), hp_lt⟩
            have hrep_m : repR n j ∈ dyadicIcc m p.val := dyadicIcc_subset_ancestor hmn hrep.2
            have hrep_pre : repR n j ∈ QuotientAddGroup.mk ⁻¹' Metric.ball x r ∩ Icc (0 : ℝ) 1 :=
              ⟨hb, hrep.1.2⟩
            have hpP : p ∈ P := by
              rcases hpre hrep_pre with (h1 | h2) | h3
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨repR n j, h1, hrep_m⟩⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨repR n j, h2, hrep_m⟩⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨repR n j, h3, hrep_m⟩⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨p, hpP, rfl⟩⟩
    refine hsum_real.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsum_P : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ∃ p ∈ P, j.val / 2 ^ (n - m) = p.val), w n j ≤
        ∑ p ∈ P, cellMass n (w n) m p.val := by
      have hbi : Finset.univ.filter (fun j : Fin (2 ^ n) => ∃ p ∈ P, j.val / 2 ^ (n - m) = p.val) =
          P.biUnion (fun p => Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val)) := by
        ext j; simp
      rw [hbi]
      clear hbi
      induction P using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hp]
        have hunion : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val) ∪
            s.biUnion (fun p => Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val)), w n j ≤
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val), w n j) +
            (∑ j ∈ s.biUnion (fun p => Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val)), w n j) := by
          have := Finset.sum_union_inter
            (s₁ := Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val))
            (s₂ := s.biUnion (fun p => Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val)))
            (f := w n)
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val) ∩
              s.biUnion (fun p => Finset.univ.filter (fun j : Fin (2 ^ n) => j.val / 2 ^ (n - m) = p.val)), w n j :=
            Finset.sum_nonneg fun j _ => frostmanWeights_nonneg k n (active n) n j
          linarith
        exact hunion.trans (add_le_add le_rfl ih)
    have hcell_cap (p : Fin (2 ^ m)) : cellMass n (w n) m p.val ≤ frostmanCap k m :=
      frostmanWeights_cap k n (active n) n le_rfl m (by omega) hmn p.val
    have hnum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ∃ p ∈ P, j.val / 2 ^ (n - m) = p.val), w n j ≤
        24 * polyLogGauge k r := by
      calc _ ≤ ∑ p ∈ P, cellMass n (w n) m p.val := hsum_P
        _ ≤ ∑ _p ∈ P, frostmanCap k m := Finset.sum_le_sum fun p _ => hcell_cap p
        _ = (P.card : ℝ) * frostmanCap k m := by simp
        _ ≤ 12 * (2 * polyLogGauge k r) :=
            mul_le_mul (by exact_mod_cast hPcard) hcap_le (frostmanCap_pos k m).le (by norm_num)
        _ = 24 * polyLogGauge k r := by ring
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) => ∃ p ∈ P, j.val / 2 ^ (n - m) = p.val), w n j) / M n
        ≤ (24 * polyLogGauge k r) / c0 :=
          div_le_div₀ (by have := polyLogGauge_nonneg' k r; positivity) hnum_le hc0_pos (hM_ge n)
      _ = (24 / c0) * polyLogGauge k r := by ring
  -- Extract a weak cluster point `μ : ProbabilityMeasure CircleT` by Prokhorov / compactness!
  obtain ⟨μ, hμ_clus⟩ := exists_clusterPt_of_compactSpace (Filter.map ν atTop)
  let L : Filter (ProbabilityMeasure CircleT) := 𝓝 μ ⊓ Filter.map ν atTop
  haveI : L.NeBot := hμ_clus
  have hL_tend : Tendsto (id : ProbabilityMeasure CircleT → ProbabilityMeasure CircleT) L (𝓝 μ) :=
    tendsto_inf_left tendsto_id
  -- `μ` is supported on `B` (since `B` is closed and `ν n B = 1`).
  have hμ_B : (μ : Measure CircleT) B = 1 := by
    have hev : ∀ᶠ ξ : ProbabilityMeasure CircleT in L, (ξ : Measure CircleT) B = 1 :=
      Filter.Eventually.filter_mono inf_le_right (Filter.eventually_map.mpr (Eventually.of_forall hν_B))
    have hlimsup : L.limsup (fun ξ : ProbabilityMeasure CircleT => (ξ : Measure CircleT) B) ≤
        (μ : Measure CircleT) B :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend hBclosed
    have h1 : L.limsup (fun ξ : ProbabilityMeasure CircleT => (ξ : Measure CircleT) B) = 1 :=
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq
    rw [h1] at hlimsup
    exact le_antisymm prob_le_one hlimsup
  have hμ_compl : (μ : Measure CircleT) Bᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := (μ : Measure CircleT)) hBclosed.measurableSet
    rw [hμ_B, measure_univ] at hadd
    by_contra hne
    have hlt : (1 : ℝ≥0∞) < 1 + (μ : Measure CircleT) Bᶜ := ENNReal.lt_add_right (by norm_num) hne
    exact hlt.ne hadd.symm
  -- Portmanteau for open balls gives the Frostman bound on `Metric.ball x r` for `r < 1/2`.
  have hμ_ball (x : CircleT) (r : ℝ) (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
      (μ : Measure CircleT) (Metric.ball x r) ≤ ENNReal.ofReal ((24 / c0) * polyLogGauge k r) := by
    have hliminf : (μ : Measure CircleT) (Metric.ball x r) ≤
        L.liminf (fun ξ : ProbabilityMeasure CircleT => (ξ : Measure CircleT) (Metric.ball x r)) :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL_tend isOpen_ball
    have hev : ∀ᶠ ξ : ProbabilityMeasure CircleT in L, (ξ : Measure CircleT) (Metric.ball x r) ≤
        ENNReal.ofReal ((24 / c0) * polyLogGauge k r) :=
      Filter.Eventually.filter_mono inf_le_right (Filter.eventually_map.mpr (hν_ball x r hr0 hrhalf))
    refine hliminf.trans ?_
    exact liminf_le_of_frequently_le' hev.frequently
  -- Upgrade to `Metric.closedBall x r` for ALL `r > 0`.
  refine ⟨μ, max 8 (48 / c0), by positivity, hμ_compl, fun x r hr0 => ?_⟩
  by_cases hr8 : r < 1 / 4
  · have hsub : Metric.closedBall x r ⊆ Metric.ball x (2 * r) :=
      Metric.closedBall_subset_ball (by linarith)
    calc (μ : Measure CircleT) (Metric.closedBall x r)
        ≤ (μ : Measure CircleT) (Metric.ball x (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal ((24 / c0) * polyLogGauge k (2 * r)) := hμ_ball x (2 * r) (by linarith) (by linarith)
      _ ≤ ENNReal.ofReal ((48 / c0) * polyLogGauge k r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (24 / c0) * polyLogGauge k (2 * r)
              ≤ (24 / c0) * (2 * polyLogGauge k r) :=
                mul_le_mul_of_nonneg_left (polyLogGauge_two_mul_le k hr0) (by positivity)
            _ = (48 / c0) * polyLogGauge k r := by ring
      _ ≤ ENNReal.ofReal (max 8 (48 / c0) * polyLogGauge k r) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (polyLogGauge_nonneg' k r))
  · push_neg at hr8
    have hle_g : r ≤ polyLogGauge k r := by
      rw [polyLogGauge, if_neg hr0.not_ge]
      simpa using mul_le_mul_of_nonneg_left
        (one_le_pow₀ (le_add_of_nonneg_right (le_max_left 0 _)) (n := k)) hr0.le
    calc (μ : Measure CircleT) (Metric.closedBall x r) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (max 8 (48 / c0) * polyLogGauge k r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h8 : (8 : ℝ) ≤ max 8 (48 / c0) := le_max_left _ _
          have h1 : (1 : ℝ) ≤ 8 * polyLogGauge k r := by linarith
          have hg0 : 0 ≤ polyLogGauge k r := polyLogGauge_nonneg' k r
          nlinarith

end DyadicFrostman

/-! ## Section 3: Logarithmic and Riesz Potentials (Theorem 1.4(1)) -/

section Potentials

/-- Any Borel measure on `CircleT` obeying the `h_k`-Frostman ball cap has zero point masses. -/
lemma measure_singleton_eq_zero_of_polyLog_frostman {k : ℕ} {μ : Measure CircleT} {C : ℝ}
    (hC : 0 < C)
    (hcap : ∀ (x : CircleT) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * polyLogGauge k r))
    (x : CircleT) : μ {x} = 0 := by
  have htend : Tendsto (fun n : ℕ => C * polyLogGauge k ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 + (n : ℝ) * Real.log 2) ^ k * ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
      have h0 := tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hdom : ∀ᶠ n : ℕ in atTop,
          (1 + (n : ℝ) * Real.log 2) ^ k * ((2 : ℝ)⁻¹) ^ n ≤
            (1 + Real.log 2) ^ k * ((n : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ n) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hbase : 1 + (n : ℝ) * Real.log 2 ≤ (1 + Real.log 2) * (n : ℝ) := by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
          nlinarith
        calc (1 + (n : ℝ) * Real.log 2) ^ k * ((2 : ℝ)⁻¹) ^ n
            ≤ ((1 + Real.log 2) * (n : ℝ)) ^ k * ((2 : ℝ)⁻¹) ^ n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase k) (by positivity)
          _ = (1 + Real.log 2) ^ k * ((n : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ n) := by rw [mul_pow]; ring
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hdom ?_
      simpa using h0.const_mul ((1 + Real.log 2) ^ k)
    have heq : ∀ n : ℕ, C * polyLogGauge k ((2 : ℝ) ^ n)⁻¹ =
        C * ((1 + (n : ℝ) * Real.log 2) ^ k * ((2 : ℝ)⁻¹) ^ n) := by
      intro n
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
      have hlog : Real.log (1 / ((2 : ℝ) ^ n)⁻¹) = (n : ℝ) * Real.log 2 := by
        rw [one_div, inv_inv, Real.log_pow]
      have hlog0 : 0 ≤ (n : ℝ) * Real.log 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
      rw [polyLogGauge, if_neg hpos.not_ge, hlog, max_eq_right hlog0, inv_pow]
      ring
    simpa only [heq, mul_zero] using (hpow.const_mul C)
  have hle : ∀ n : ℕ, μ {x} ≤ ENNReal.ofReal (C * polyLogGauge k ((2 : ℝ) ^ n)⁻¹) := fun n =>
    (measure_mono (by simp : ({x} : Set CircleT) ⊆ Metric.closedBall x ((2 : ℝ) ^ n)⁻¹)).trans
      (hcap x _ (by positivity))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * polyLogGauge k ((2 : ℝ) ^ n)⁻¹)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp htend
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-- Dyadic-annulus decomposition on `CircleT`: every `y ≠ x` satisfies `dist x y ≤ 1/2`, hence
    lies in some dyadic shell `2^{-(m+1)} < dist x y ≤ 2^{-m}` (`m ≥ 1`). -/
private lemma circle_dist_le_half (x y : CircleT) : dist x y ≤ 1 / 2 := by
  obtain ⟨t, ht, htx⟩ := AddCircle.eq_coe_Ico (x - y)
  rw [dist_eq_norm, ← htx]
  by_cases h : t ≤ 1 / 2
  · exact (norm_mk_le_abs t).trans (by rw [abs_of_nonneg ht.1]; exact h)
  · have heq : (t : CircleT) = ((t - 1 : ℝ) : CircleT) := by
      rw [QuotientAddGroup.eq]
      exact ⟨-1, by simp [zsmul_eq_mul]; ring⟩
    rw [heq]
    refine (norm_mk_le_abs (t - 1)).trans ?_
    rw [abs_of_nonpos (by linarith [ht.2])]; linarith

/-- **Theorem 1.4(1) (Uniformly bounded `α`-logarithmic potential, hence positive logarithmic capacity):**
    For any probability measure `μ` satisfying the `h_k`-Frostman bound and every `α > 0`, the
    `α`-logarithmic potential is uniformly bounded across all `x : CircleT`. -/
theorem logPotential_bdd_of_polyLog_frostman {k : ℕ} {μ : Measure CircleT} {C : ℝ}
    (hC : 0 < C)
    (hcap : ∀ (x : CircleT) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * polyLogGauge k r))
    {α : ℝ} (hα : 0 < α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : CircleT,
      ∫⁻ y : CircleT, ENNReal.ofReal ((max 0 (Real.log (1 / dist x y))) ^ α) ∂μ ≤
        ENNReal.ofReal M := by
  -- Annulus `A m = {y | 2^{-(m+1)} < dist x y ≤ 2^{-m}}` has `log(1 / dist x y) ≤ (m + 1) * log 2`.
  let term (m : ℕ) : ℝ :=
    (((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α * (C * polyLogGauge k ((2 : ℝ) ^ m)⁻¹)
  have hterm_nn (m : ℕ) : 0 ≤ term m := by
    dsimp [term]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) α) (mul_nonneg hC.le (polyLogGauge_nonneg' k _))
  -- Show `term` is summable by dominating with a polynomial times `(1/2)^m`.
  have hterm_sum : Summable term := by
    let p : ℕ := ⌈α⌉₊ + k
    have hp_ge : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdom_sum : Summable (fun m : ℕ =>
        (C * (1 + Real.log 2) ^ p) * (((m + 1 : ℕ) : ℝ) ^ p * ((2 : ℝ)⁻¹) ^ m)) := by
      have hratio : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ p * ((2 : ℝ)⁻¹) ^ m) := by
        have hgeom : Summable (fun m : ℕ => ((m : ℝ) ^ p * ((2 : ℝ)⁻¹) ^ m)) := by
          refine summable_of_ratio_test_tendsto_lt_one (f := fun m : ℕ => ((m : ℝ) ^ p * ((2 : ℝ)⁻¹) ^ m))
            (l := 2⁻¹) (by norm_num)
            (by filter_upwards [eventually_ge_atTop 1] with m hm; exact ne_of_gt (mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < m)) _) (pow_pos (by positivity) _))) ?_
          have hbase : Tendsto (fun m : ℕ => ((m + 1 : ℝ) / (m : ℝ)) ^ p * (2 : ℝ)⁻¹) atTop (nhds ((1 : ℝ) ^ p * (2 : ℝ)⁻¹)) := by
            have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + ((m : ℝ))⁻¹) atTop (nhds 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
            have h1' : Tendsto (fun m : ℕ => (m + 1 : ℝ) / (m : ℝ)) atTop (nhds 1) := by
              refine h1.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with m hm
              have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              field_simp [hm0]
            exact (h1'.pow p).mul tendsto_const_nhds
          simp only [one_pow, one_mul] at hbase
          refine hbase.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              Nat.cast_succ, pow_succ, div_pow]
          field_simp [hm0.ne']
        have hshift := ((summable_nat_add_iff 1).mpr hgeom).mul_left (2 : ℝ)
        refine hshift.congr fun m => ?_
        rw [pow_succ]; push_cast; ring
      exact hratio.mul_left _
    refine Summable.of_nonneg_of_le hterm_nn (fun m => ?_) hdom_sum
    have hlog2_nn : 0 ≤ Real.log 2 := hlog2.le
    have hmp1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos m)
    have h1 : (((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α ≤ ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ ⌈α⌉₊ := by
      have hbase1 : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 + Real.log 2) * ((m + 1 : ℕ) : ℝ) := by nlinarith
      have hge1 : 1 ≤ (1 + Real.log 2) * ((m + 1 : ℕ) : ℝ) := by nlinarith
      calc (((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α
          ≤ ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ α :=
            Real.rpow_le_rpow (by positivity) hbase1 hα.le
        _ ≤ ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ (⌈α⌉₊ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hp_ge
        _ = ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ ⌈α⌉₊ := Real.rpow_natCast _ _
    have h2 : polyLogGauge k ((2 : ℝ) ^ m)⁻¹ ≤ ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ k * ((2 : ℝ)⁻¹) ^ m := by
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
      have hlog : Real.log (1 / ((2 : ℝ) ^ m)⁻¹) = (m : ℝ) * Real.log 2 := by
        rw [one_div, inv_inv, Real.log_pow]
      have hlog0 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hlog2_nn
      rw [polyLogGauge, if_neg hpos.not_ge, hlog, max_eq_right hlog0, inv_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hlog0]) ?_ k) (by positivity)
      push_cast; nlinarith
    dsimp [term]
    calc (((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α * (C * polyLogGauge k ((2 : ℝ) ^ m)⁻¹)
        ≤ ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ ⌈α⌉₊ *
            (C * (((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ k * ((2 : ℝ)⁻¹) ^ m)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hC.le) (mul_nonneg hC.le (polyLogGauge_nonneg' k _)) (by positivity)
      _ = (C * (1 + Real.log 2) ^ p) * (((m + 1 : ℕ) : ℝ) ^ p * ((2 : ℝ)⁻¹) ^ m) := by
          dsimp [p]; rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  refine ⟨∑' m, term m, tsum_nonneg hterm_nn, fun x => ?_⟩
  -- Cover `CircleT \ {x}` by dyadic shells `S m = {y | 2^{-(m+1)} < dist x y ∧ dist x y ≤ 2^{-m}}`.
  let S (m : ℕ) : Set CircleT := {y : CircleT | ((2 : ℝ) ^ (m + 1))⁻¹ < dist x y ∧ dist x y ≤ ((2 : ℝ) ^ m)⁻¹}
  have hS_meas (m : ℕ) : MeasurableSet (S m) := by
    have h1 : MeasurableSet {y : CircleT | ((2 : ℝ) ^ (m + 1))⁻¹ < dist x y} :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet
    have h2 : MeasurableSet {y : CircleT | dist x y ≤ ((2 : ℝ) ^ m)⁻¹} :=
      (isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet
    exact h1.inter h2
  have hcov : (univ : Set CircleT) ⊆ {x} ∪ ⋃ m : ℕ, S m := by
    intro y _
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      have hd_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
      have hd_le1 : dist x y ≤ 1 := (circle_dist_le_half x y).trans (by norm_num)
      have hex : ∃ m : ℕ, ((2 : ℝ) ^ m)⁻¹ < dist x y := by
        have hlim : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (nhds 0) := by
          simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
        exact (hlim.eventually (gt_mem_nhds hd_pos)).exists
      let N := Nat.find hex
      have hN0 : 0 < N := by
        by_contra! h0
        have hN : N = 0 := by omega
        have hlt := Nat.find_spec hex
        rw [show Nat.find hex = 0 from hN, pow_zero, inv_one] at hlt
        linarith
      refine mem_iUnion.mpr ⟨N - 1, ?_, ?_⟩
      · rw [show N - 1 + 1 = N by omega]; exact Nat.find_spec hex
      · exact not_lt.mp (Nat.find_min hex (by omega : N - 1 < N))
  have hf_le : ∀ y : CircleT,
      ENNReal.ofReal ((max 0 (Real.log (1 / dist x y))) ^ α) ≤
        ({x} : Set CircleT).indicator (fun _ => ⊤) y +
          ∑' m : ℕ, (S m).indicator (fun _ => ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α)) y := by
    intro y
    rcases hcov (mem_univ y) with hyx | hyS
    · rw [Set.indicator_of_mem hyx]; exact le_top
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hyS
      have hlog_le : max 0 (Real.log (1 / dist x y)) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        refine max_le (by positivity) ?_
        have hpos : 0 < dist x y := lt_trans (by positivity) hm.1
        calc Real.log (1 / dist x y) ≤ Real.log (1 / ((2 : ℝ) ^ (m + 1))⁻¹) :=
              Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) hm.1.le)
          _ = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by rw [one_div, inv_inv, Real.log_pow]
      have hpow_le : (max 0 (Real.log (1 / dist x y))) ^ α ≤ (((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α :=
        Real.rpow_le_rpow (le_max_left _ _) hlog_le hα.le
      refine le_trans (ENNReal.ofReal_le_ofReal hpow_le) ?_
      refine le_trans ?_ (le_add_left (le_tsum (f := fun m' => _) m))
      rw [Set.indicator_of_mem hm]
  have hsing : ∫⁻ y, ({x} : Set CircleT).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂μ = 0 := by
    rw [lintegral_indicator (measurableSet_singleton x), setLIntegral_const,
        measure_singleton_eq_zero_of_polyLog_frostman hC hcap x, mul_zero]
  calc ∫⁻ y, ENNReal.ofReal ((max 0 (Real.log (1 / dist x y))) ^ α) ∂μ
      ≤ ∫⁻ y, (({x} : Set CircleT).indicator (fun _ => (⊤ : ℝ≥0∞)) y +
          ∑' m : ℕ, (S m).indicator (fun _ => ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α)) y) ∂μ :=
        lintegral_mono hf_le
    _ = (∫⁻ y, ({x} : Set CircleT).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂μ) +
          ∫⁻ y, (∑' m : ℕ, (S m).indicator (fun _ => ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α)) y) ∂μ :=
        lintegral_add_left (measurable_const.indicator (measurableSet_singleton x)) _
    _ = ∑' m : ℕ, ∫⁻ y, (S m).indicator (fun _ => ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α)) y ∂μ := by
        rw [hsing, zero_add, lintegral_tsum (fun m => (measurable_const.indicator (hS_meas m)).aemeasurable)]
    _ = ∑' m : ℕ, ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α) * μ (S m) := by
        refine tsum_congr fun m => ?_
        rw [lintegral_indicator (hS_meas m), setLIntegral_const]
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (term m) := by
        refine tsum_le_tsum fun m => ?_
        have hSsub : S m ⊆ Metric.closedBall x ((2 : ℝ) ^ m)⁻¹ := fun y hy => by
          rw [Metric.mem_closedBall, dist_comm]; exact hy.2
        calc ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α) * μ (S m)
            ≤ ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * Real.log 2) ^ α) *
                ENNReal.ofReal (C * polyLogGauge k ((2 : ℝ) ^ m)⁻¹) :=
              mul_le_mul_right ((measure_mono hSsub).trans (hcap x _ (by positivity))) _
          _ = ENNReal.ofReal (term m) :=
              (ENNReal.ofReal_mul (Real.rpow_nonneg (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity) α)).symm
    _ = ENNReal.ofReal (∑' m, term m) :=
        (ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_sum).symm

/-- **Theorem 1.4(1) (Uniformly bounded `s`-Riesz potential for every `0 < s < 1`):** -/
theorem rieszPotential_bdd_of_polyLog_frostman {k : ℕ} {μ : Measure CircleT} {C : ℝ}
    (hC : 0 < C)
    (hcap : ∀ (x : CircleT) (r : ℝ), 0 < r →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * polyLogGauge k r))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : CircleT,
      ∫⁻ y : CircleT, ENNReal.ofReal ((dist x y)⁻¹ ^ s) ∂μ ≤ ENNReal.ofReal M := by
  let term (m : ℕ) : ℝ := ((2 : ℝ) ^ (m + 1)) ^ s * (C * polyLogGauge k ((2 : ℝ) ^ m)⁻¹)
  have hterm_nn (m : ℕ) : 0 ≤ term m := by
    dsimp [term]; exact mul_nonneg (by positivity) (mul_nonneg hC.le (polyLogGauge_nonneg' k _))
  have hterm_sum : Summable term := by
    let q : ℝ := (2 : ℝ) ^ (s - 1)
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdom_sum : Summable (fun m : ℕ =>
        (C * (2 : ℝ) ^ s * (1 + Real.log 2) ^ k) * (((m + 1 : ℕ) : ℝ) ^ k * q ^ m)) := by
      have hbase : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ k * q ^ m) := by
        have hgeom : Summable (fun m : ℕ => (m : ℝ) ^ k * q ^ m) := by
          refine summable_of_ratio_test_tendsto_lt_one (f := fun m : ℕ => (m : ℝ) ^ k * q ^ m) (l := q) hq_lt
            (by filter_upwards [eventually_ge_atTop 1] with m hm; exact ne_of_gt (mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < m)) _) (pow_pos (by positivity) _))) ?_
          have ht : Tendsto (fun m : ℕ => ((m + 1 : ℝ) / (m : ℝ)) ^ k * q) atTop (nhds ((1 : ℝ) ^ k * q)) := by
            have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + ((m : ℝ))⁻¹) atTop (nhds 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
            have h1' : Tendsto (fun m : ℕ => (m + 1 : ℝ) / (m : ℝ)) atTop (nhds 1) := by
              refine h1.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with m hm
              have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              field_simp [hm0]
            exact (h1'.pow k).mul tendsto_const_nhds
          simp only [one_pow, one_mul] at ht
          refine ht.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              Nat.cast_succ, pow_succ, div_pow]
          field_simp [hm0.ne']
        have hshift := ((summable_nat_add_iff 1).mpr hgeom).mul_left q⁻¹
        refine hshift.congr fun m => ?_
        rw [pow_succ]; push_cast; field_simp [hq_pos.ne']
      exact hbase.mul_left _
    refine Summable.of_nonneg_of_le hterm_nn (fun m => ?_) hdom_sum
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
    have hlog : Real.log (1 / ((2 : ℝ) ^ m)⁻¹) = (m : ℝ) * Real.log 2 := by
      rw [one_div, inv_inv, Real.log_pow]
    have hpow_eq : ((2 : ℝ) ^ (m + 1)) ^ s * ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ) ^ s * q ^ m := by
      dsimp [q]
      rw [← Real.rpow_natCast (2 : ℝ) (m + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (s - 1)) m,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hbase_le : 1 + (m : ℝ) * Real.log 2 ≤ (1 + Real.log 2) * ((m + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    dsimp [term]
    rw [polyLogGauge, if_neg hpos.not_ge, hlog, max_eq_right (by positivity)]
    calc ((2 : ℝ) ^ (m + 1)) ^ s * (C * (((2 : ℝ) ^ m)⁻¹ * (1 + (m : ℝ) * Real.log 2) ^ k))
        = C * (((2 : ℝ) ^ (m + 1)) ^ s * ((2 : ℝ) ^ m)⁻¹) * (1 + (m : ℝ) * Real.log 2) ^ k := by ring
      _ = C * ((2 : ℝ) ^ s * q ^ m) * (1 + (m : ℝ) * Real.log 2) ^ k := by rw [hpow_eq]
      _ ≤ C * ((2 : ℝ) ^ s * q ^ m) * ((1 + Real.log 2) * ((m + 1 : ℕ) : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le k) (by positivity)
      _ = (C * (2 : ℝ) ^ s * (1 + Real.log 2) ^ k) * (((m + 1 : ℕ) : ℝ) ^ k * q ^ m) := by
          rw [mul_pow]; ring
  refine ⟨∑' m, term m, tsum_nonneg hterm_nn, fun x => ?_⟩
  let S (m : ℕ) : Set CircleT := {y : CircleT | ((2 : ℝ) ^ (m + 1))⁻¹ < dist x y ∧ dist x y ≤ ((2 : ℝ) ^ m)⁻¹}
  have hS_meas (m : ℕ) : MeasurableSet (S m) :=
    ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet).inter
      ((isClosed_le (continuous_const.dist continuous_id) continuous_const).measurableSet)
  have hcov : (univ : Set CircleT) ⊆ {x} ∪ ⋃ m : ℕ, S m := by
    intro y _
    by_cases hyx : y = x
    · exact Or.inl hyx
    · right
      have hd_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
      have hd_le1 : dist x y ≤ 1 := (circle_dist_le_half x y).trans (by norm_num)
      have hex : ∃ m : ℕ, ((2 : ℝ) ^ m)⁻¹ < dist x y := by
        have hlim : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (nhds 0) := by
          simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
        exact (hlim.eventually (gt_mem_nhds hd_pos)).exists
      let N := Nat.find hex
      have hN0 : 0 < N := by
        by_contra! h0
        have hN : N = 0 := by omega
        have hlt := Nat.find_spec hex
        rw [show Nat.find hex = 0 from hN, pow_zero, inv_one] at hlt
        linarith
      refine mem_iUnion.mpr ⟨N - 1, ?_, ?_⟩
      · rw [show N - 1 + 1 = N by omega]; exact Nat.find_spec hex
      · exact not_lt.mp (Nat.find_min hex (by omega : N - 1 < N))
  have hf_le : ∀ y : CircleT,
      ENNReal.ofReal ((dist x y)⁻¹ ^ s) ≤
        ({x} : Set CircleT).indicator (fun _ => ⊤) y +
          ∑' m : ℕ, (S m).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ s)) y := by
    intro y
    rcases hcov (mem_univ y) with hyx | hyS
    · rw [Set.indicator_of_mem hyx]; exact le_top
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hyS
      have hinv_le : (dist x y)⁻¹ ≤ (2 : ℝ) ^ (m + 1) := by
        rw [← inv_inv ((2 : ℝ) ^ (m + 1))]
        exact inv_anti₀ (by positivity) hm.1.le
      have hpow_le : (dist x y)⁻¹ ^ s ≤ ((2 : ℝ) ^ (m + 1)) ^ s :=
        Real.rpow_le_rpow (by positivity) hinv_le hs0.le
      refine le_trans (ENNReal.ofReal_le_ofReal hpow_le) ?_
      refine le_trans ?_ (le_add_left (le_tsum (f := fun m' => _) m))
      rw [Set.indicator_of_mem hm]
  have hsing : ∫⁻ y, ({x} : Set CircleT).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂μ = 0 := by
    rw [lintegral_indicator (measurableSet_singleton x), setLIntegral_const,
        measure_singleton_eq_zero_of_polyLog_frostman hC hcap x, mul_zero]
  calc ∫⁻ y, ENNReal.ofReal ((dist x y)⁻¹ ^ s) ∂μ
      ≤ ∫⁻ y, (({x} : Set CircleT).indicator (fun _ => (⊤ : ℝ≥0∞)) y +
          ∑' m : ℕ, (S m).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ s)) y) ∂μ :=
        lintegral_mono hf_le
    _ = (∫⁻ y, ({x} : Set CircleT).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂μ) +
          ∫⁻ y, (∑' m : ℕ, (S m).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ s)) y) ∂μ :=
        lintegral_add_left (measurable_const.indicator (measurableSet_singleton x)) _
    _ = ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ s) * μ (S m) := by
        rw [hsing, zero_add, lintegral_tsum (fun m => (measurable_const.indicator (hS_meas m)).aemeasurable)]
        refine tsum_congr fun m => ?_
        rw [lintegral_indicator (hS_meas m), setLIntegral_const]
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (term m) := by
        refine tsum_le_tsum fun m => ?_
        have hSsub : S m ⊆ Metric.closedBall x ((2 : ℝ) ^ m)⁻¹ := fun y hy => by
          rw [Metric.mem_closedBall, dist_comm]; exact hy.2
        calc ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ s) * μ (S m)
            ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ s) * ENNReal.ofReal (C * polyLogGauge k ((2 : ℝ) ^ m)⁻¹) :=
              mul_le_mul_right ((measure_mono hSsub).trans (hcap x _ (by positivity))) _
          _ = ENNReal.ofReal (term m) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (∑' m, term m) :=
        (ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_sum).symm

end Potentials

/-! ## Section 4: Unconditional Entropy Dimension and Vanishing Return (Theorem 1.5) -/

section EntropyConsequences

/-- Equal-arc partition of `CircleT` into `n` arcs of length `1 / n`. -/
noncomputable def circlePartition (n : ℕ) (j : Fin n) : Set CircleT :=
  ((↑) : ℝ → CircleT) '' Ico ((j.val : ℝ) / (n : ℝ)) (((j.val : ℝ) + 1) / (n : ℝ))

private lemma circlePartition_subset_closedBall {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    circlePartition n j ⊆ Metric.closedBall ((((j.val : ℝ) + 1 / 2) / (n : ℝ) : ℝ) : CircleT) (1 / (n : ℝ)) := by
  rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  rw [Metric.mem_closedBall]
  refine (dist_circle_mk_le_abs t _).trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [abs_le]
  have hhalf : (1 / 2 : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
    apply div_le_div_of_nonneg_right (by norm_num) hn'.le
  have h1 : (j.val : ℝ) / (n : ℝ) - ((j.val : ℝ) + 1 / 2) / (n : ℝ) = -((1 / 2 : ℝ) / (n : ℝ)) := by ring
  have h2 : ((j.val : ℝ) + 1) / (n : ℝ) - ((j.val : ℝ) + 1 / 2) / (n : ℝ) = (1 / 2 : ℝ) / (n : ℝ) := by ring
  constructor <;> linarith

private lemma circlePartition_iUnion {n : ℕ} (hn : 1 ≤ n) :
    (⋃ j : Fin n, circlePartition n j) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : ⌊t * (n : ℝ)⌋₊ < n := by
    have h1 : (⌊t * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) :=
      (Nat.floor_le (mul_nonneg ht.1 hn'.le)).trans_lt (by nlinarith [ht.2])
    exact_mod_cast h1
  refine ⟨⟨⌊t * (n : ℝ)⌋₊, hlt⟩, t, ⟨?_, ?_⟩, rfl⟩
  · rw [div_le_iff₀ hn']; exact Nat.floor_le (mul_nonneg ht.1 hn'.le)
  · rw [lt_div_iff₀ hn']; exact Nat.lt_floor_add_one (t * (n : ℝ))

private lemma circlePartition_pairwise_disjoint {n : ℕ} (hn : 1 ≤ n) :
    Pairwise (fun i j => Disjoint (circlePartition n i) (circlePartition n j)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
  have hu01 : u ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hn'.le).trans hu.1, hu.2.trans_le ?_⟩
    rw [div_le_one hn']
    have : ((i.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    simpa using this
  have hv01 : v ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hn'.le).trans hv.1, hv.2.trans_le ?_⟩
    rw [div_le_one hn']
    have : ((j.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show j.val + 1 ≤ n from j.isLt)
    simpa using this
  have huv : u = v := (AddCircle.coe_eq_coe_iff_of_mem_Ico hu01 hv01).mp heq.symm
  subst huv
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have := hu.2.trans_le (div_le_div_of_nonneg_right h1 hn'.le)
    linarith [hv.1]
  · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
    have := hv.2.trans_le (div_le_div_of_nonneg_right h1 hn'.le)
    linarith [hu.1]

private lemma measurableSet_circlePartition {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    MeasurableSet (circlePartition n j) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    have huniv : circlePartition 1 0 = univ := by
      rw [← circlePartition_iUnion le_rfl]
      ext x; simp [Fin.exists_fin_one]
    rw [huniv]; exact MeasurableSet.univ
  · have hn2 : 2 ≤ n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let a : ℝ := (j.val : ℝ) / (n : ℝ)
    let b : ℝ := ((j.val : ℝ) + 1) / (n : ℝ)
    have hba : b - a < 1 := by
      have hdiff : b - a = 1 / (n : ℝ) := by dsimp [a, b]; ring
      rw [hdiff, div_lt_one hn']
      exact_mod_cast (by omega : 1 < n)
    have heq : circlePartition n j =
        (((↑) : ℝ → CircleT) '' Icc a b) \ {(b : CircleT)} := by
      ext x
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
        refine ⟨⟨t, ⟨ht1, ht2.le⟩, rfl⟩, ?_⟩
        intro htb
        rw [mem_singleton_iff] at htb
        obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp htb
        have hz' : b - t = (z : ℝ) := by
          have h1 : (z : ℝ) = -t + b := by simpa [zsmul_eq_mul] using hz
          linarith
        have hpos : (0 : ℝ) < (z : ℝ) := by linarith
        have hlt1 : (z : ℝ) < 1 := by linarith
        have hz0 : (0 : ℤ) < z := by exact_mod_cast hpos
        have hz1 : z < 1 := by exact_mod_cast hlt1
        omega
      · rintro ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩, hne⟩
        refine ⟨t, ⟨ht1, lt_of_le_of_ne ht2 ?_⟩, rfl⟩
        intro htb; exact hne (mem_singleton_iff.mpr (congrArg ((↑) : ℝ → CircleT) htb))
    rw [heq]
    have hclosed : IsClosed (((↑) : ℝ → CircleT) '' Icc a b) :=
      (isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))).isClosed
    exact hclosed.measurableSet.diff (measurableSet_singleton _)

/-- **Theorem 1.5(1) (Unconditional full Shannon entropy dimension):**
    Every nonempty closed multi-scale survivor `B ⊆ CircleT` supports a Borel probability measure
    `μ` (with `μ Bᶜ = 0`) whose `n`-bin Shannon entropy on `circlePartition n` satisfies
    `H(μ, n) / log n → 1`. -/
theorem multiScale_unconditional_entropyDimension {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ}
    (hAne : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    ∃ μ : ProbabilityMeasure CircleT,
      (μ : Measure CircleT) Bᶜ = 0 ∧
      Tendsto (fun n : ℕ =>
        shannonEntropy (fun j : Fin n => ((μ : Measure CircleT) (circlePartition n j)).toReal) /
          Real.log (n : ℝ))
        atTop (nhds 1) := by
  obtain ⟨μ, C, hC, hsupp, hcap⟩ := exists_polyLog_frostman_measure hd hAne hcop hBclosed hBne hB
  refine ⟨μ, hsupp, ?_⟩
  let k := A.card - 1
  refine entropyDimension_tendsto_one_of_polyLog_frostman k hC
    (fun n j => ((μ : Measure CircleT) (circlePartition n j)).toReal) ?_ ?_ ?_
  · intro n _ j; exact ENNReal.toReal_nonneg
  · intro n hn
    have hn1 : 1 ≤ n := by omega
    have hfin (j : Fin n) : (μ : Measure CircleT) (circlePartition n j) ≠ ⊤ := measure_ne_top _ _
    have hsum_eq : ∑ j : Fin n, (μ : Measure CircleT) (circlePartition n j) = 1 := by
      rw [← measure_biUnion_finset (fun i _ j _ hij => circlePartition_pairwise_disjoint hn1 hij)
        (fun j _ => measurableSet_circlePartition hn1 j)]
      have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin n)), circlePartition n j) = univ := by
        simpa using circlePartition_iUnion hn1
      rw [hunion, measure_univ]
    rw [← ENNReal.toReal_sum (fun j _ => hfin j), hsum_eq, ENNReal.toReal_one]
  · intro n hn j
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsub := circlePartition_subset_closedBall hn1 j
    have hle := (measure_mono hsub).trans (hcap _ (1 / (n : ℝ)) (by positivity))
    have hnn : 0 ≤ C * polyLogGauge k (1 / (n : ℝ)) := mul_nonneg hC.le (polyLogGauge_nonneg' k _)
    have hto := ENNReal.toReal_le_of_le_ofReal hnn hle
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hgauge : polyLogGauge k (1 / (n : ℝ)) = (1 / (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ k := by
      rw [polyLogGauge, if_neg (not_le.mpr (by positivity : (0 : ℝ) < 1 / (n : ℝ))), one_div_one_div,
          max_eq_right hlog_nn]
    rw [hgauge] at hto
    calc ((μ : Measure CircleT) (circlePartition n j)).toReal
        ≤ C * ((1 / (n : ℝ)) * (1 + Real.log (n : ℝ)) ^ k) := hto
      _ = C * (1 + Real.log (n : ℝ)) ^ k / (n : ℝ) := by ring

/-- **Theorem 1.5(3) (Vanishing-return consequence for measure-zero candidates):**
    If `B ⊆ CircleT` is closed with Lebesgue measure `volume B = 0`, and a sequence of pushforwards
    `(m_j)_* μ` converges weakly to `volume` in `ProbabilityMeasure CircleT`, then
    `((m_j)_* μ)(B) → 0` (equivalently `μ(B ∩ m_j⁻¹ B) → 0`). -/
theorem vanishing_return_of_weak_tendsto_null {B : Set CircleT} (hBclosed : IsClosed B)
    {lam0 : ProbabilityMeasure CircleT} (hBnull : (lam0 : Measure CircleT) B = 0)
    {ν : ℕ → ProbabilityMeasure CircleT}
    (htend : Tendsto ν atTop (𝓝 lam0)) :
    Tendsto (fun j : ℕ => (ν j : Measure CircleT) B) atTop (nhds 0) := by
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend hBclosed
  rw [hBnull] at hlimsup
  exact tendsto_of_le_liminf_of_limsup_le bot_le hlimsup

end EntropyConsequences

end DleenMath.MultiScale.FrostmanAndCapacity
