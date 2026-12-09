import Langlands.TwoScaleCovering
import Langlands.CartierFiveSlot
import Langlands.CartierResolvent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Logarithmic-gauge Hausdorff measure, Beurling–Carleson exclusion, absolutely normal numbers, and multi-multiplier rigidity

This module develops four unconditional consequences of the two-scale covering law
(`Langlands/TwoScaleCovering.lean`), with **zero external imports, zero axioms, zero `sorry`,
and zero `native_decide`**:

1. **Multi-multiplier covering law & dimension one** (`multiScale_covering_bound`,
   `mulProducts_card_le_choose`, `dimH_eq_one_of_multiScale`):
   For any integer `d ≥ 2`, any finite nonempty set `A : Finset ℕ` of integers coprime to `d`,
   and any nonempty `B ⊆ 𝕋 = UnitAddCircle` obeying `∀ x, d • x ∈ B → ∃ a ∈ A, a • x ∈ B`,
   every finite cover `B ⊆ ⋃ i ∈ s, J i` with pairwise distances `< d ^ (-m i)` satisfies
   `1 ≤ ∑ i ∈ s, (mulProducts A (m i)).card * d ^ (-m i)`, where
   `(mulProducts A m).card ≤ Nat.choose (m + A.card - 1) (A.card - 1)`.
   Hence every closed nonempty `B` obeys `dimH B = 1`.
2. **Positive logarithmic-gauge Hausdorff content** (`logGauge`, `IsLogGaugeNull`,
   `twoScale_logGauge_cover_lower_bound`, `not_isLogGaugeNull_of_twoScale`):
   For `h(t) = t (1 + log(1/t))` (`0 < t ≤ 1`), every nonempty closed `B ⊆ 𝕋` obeying
   `d⁻¹ B ⊆ B ∪ e⁻¹ B` (`Nat.Coprime d e`, `d ≥ 2`) has strictly positive `h`-content
   (`¬ IsLogGaugeNull B`), and the same holds for every nonempty closed `AntipodalFree` or
   `Symmetric` five-slot survivor `K`.
3. **Unconditional Ahern–Shapiro theorem & Beurling–Carleson exclusion**
   (`isLogGaugeNull_of_beurlingCarleson`, `twoScale_not_subset_countable_beurlingCarleson`,
   `pure_fiveSlotSurvivor_not_subset_countable_beurlingCarleson`,
   `collatz_reachesOne_of_pure_beurlingCarleson`):
   Every Beurling–Carleson set `E ⊆ 𝕋` has `IsLogGaugeNull E`. Consequently, no nonempty closed
   two-scale set `B` or pure five-slot survivor `K` is contained in any countable union of
   Beurling–Carleson sets, yielding an additional Collatz return criterion on `CartierResolvent`.
4. **Unconditional existence of absolutely normal numbers without invariant measures**
   (`isLogGaugeNull_not_absolutelyNormal`, `exists_absolutelyNormal_mem_twoScale`,
   `exists_absolutelyNormal_mem_pure_fiveSlotSurvivor`):
   Every nonempty closed `B ⊆ 𝕋` with `d⁻¹ B ⊆ B ∪ e⁻¹ B` (and every nonempty closed pure
   five-slot survivor `K`) contains an **absolutely normal number** (normal in every integer
   base `b ≥ 2`), and its absolutely normal subset carries full positive `h`-content.
-/

namespace Langlands
namespace TwoScaleLogGauge

open scoped Classical
open MeasureTheory
open Langlands.TwoScaleCovering Langlands.CartierFiveSlot Langlands.CartierResolvent

/-! ## Section 1: Multi-multiplier covering law and `dimH = 1` -/

/-- `m`-fold products of elements of a finite multiplier set `A`. -/
def mulProducts (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | m + 1 => (mulProducts A m).biUnion (fun x => A.image (fun a => a * x))

lemma one_mem_mulProducts_zero (A : Finset ℕ) : 1 ∈ mulProducts A 0 := by
  simp [mulProducts]

lemma mul_mem_mulProducts_succ {A : Finset ℕ} {a x m : ℕ}
    (ha : a ∈ A) (hx : x ∈ mulProducts A m) : a * x ∈ mulProducts A (m + 1) := by
  simp only [mulProducts, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨x, hx, a, ha, rfl⟩

lemma coprime_of_mem_mulProducts {d : ℕ} {A : Finset ℕ}
    (hcop : ∀ a ∈ A, Nat.Coprime d a) :
    ∀ {m x : ℕ}, x ∈ mulProducts A m → Nat.Coprime d x := by
  intro m
  induction m with
  | zero =>
    intro x hx
    simp only [mulProducts, Finset.mem_singleton] at hx
    subst hx
    exact Nat.coprime_one_right d
  | succ m ih =>
    intro x hx
    simp only [mulProducts, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    exact (hcop a ha).mul_right (ih hy)

lemma mulProducts_insert_subset (a : ℕ) (A : Finset ℕ) (m : ℕ) :
    mulProducts (insert a A) m ⊆
      (Finset.range (m + 1)).biUnion
        (fun r => (mulProducts A (m - r)).image (fun y => a ^ r * y)) := by
  induction m with
  | zero =>
    intro x hx
    simp only [mulProducts, Finset.mem_singleton] at hx
    subst hx
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨0, Nat.zero_lt_one, 1, one_mem_mulProducts_zero A, by simp⟩
  | succ m ih =>
    intro x hx
    simp only [mulProducts, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨z, hz, c, hc, rfl⟩
    have hz' := ih hz
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hz' ⊢
    rcases hz' with ⟨r, hr, y, hy, rfl⟩
    rcases Finset.mem_insert.mp hc with rfl | hcA
    · refine ⟨r + 1, by omega, y, ?_, ?_⟩
      · have hsub : m + 1 - (r + 1) = m - r := by omega
        rwa [hsub]
      · rw [pow_succ', mul_assoc]
    · refine ⟨r, by omega, c * y, ?_, ?_⟩
      · have hsub : m + 1 - r = (m - r) + 1 := by omega
        rw [hsub]
        exact mul_mem_mulProducts_succ hcA hy
      · ring

/-- **Stars-and-bars cardinality bound:** for any nonempty `A : Finset ℕ`,
`(mulProducts A m).card ≤ Nat.choose (m + A.card - 1) (A.card - 1)`. -/
theorem mulProducts_card_le_choose (A : Finset ℕ) (hAne : A.Nonempty) (m : ℕ) :
    (mulProducts A m).card ≤ Nat.choose (m + A.card - 1) (A.card - 1) := by
  induction A using Finset.induction_on generalizing m with
  | empty => exact (Finset.not_nonempty_empty hAne).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hs
      calc (mulProducts (insert a s) m).card
          ≤ ((Finset.range (m + 1)).biUnion
              (fun r => (mulProducts s (m - r)).image (fun y => a ^ r * y))).card :=
            Finset.card_le_card (mulProducts_insert_subset a s m)
        _ ≤ ∑ r ∈ Finset.range (m + 1),
              ((mulProducts s (m - r)).image (fun y => a ^ r * y)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ Finset.range (m + 1), (mulProducts s (m - r)).card :=
            Finset.sum_le_sum fun r _ => Finset.card_image_le
        _ ≤ ∑ r ∈ Finset.range (m + 1), Nat.choose ((m - r) + s.card - 1) (s.card - 1) :=
            Finset.sum_le_sum fun r _ => ih hs (m - r)
        _ = ∑ k ∈ Finset.range (m + 1), Nat.choose (k + (s.card - 1)) (s.card - 1) := by
            rw [← Finset.sum_range_reflect]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hlt : r < m + 1 := Finset.mem_range.mp hr
            congr 1; omega
        _ = Nat.choose (m + s.card) s.card := by
            have h := Nat.sum_range_add_choose m (s.card - 1)
            have h1 : s.card - 1 + 1 = s.card := by omega
            have h2 : m + (s.card - 1) + 1 = m + s.card := by omega
            rwa [h1, h2] at h
        _ = Nat.choose (m + (insert a s).card - 1) ((insert a s).card - 1) := by
            rw [hcard]; simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hcard_one : (mulProducts {a} m).card ≤ 1 := by
        induction m with
        | zero => simp [mulProducts]
        | succ m ihm =>
          have hsub : mulProducts {a} (m + 1) ⊆ (mulProducts {a} m).image (fun x => a * x) := by
            intro x hx
            simp only [mulProducts, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨y, hy, c, rfl, rfl⟩
            exact ⟨y, hy, rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ihm)
      simpa using hcard_one

section MultiShift
variable {d : ℕ} (hd : 0 < d) {A : Finset ℕ} {B : Set CircleT}
  (b₀ : ℝ) (hb : (b₀ : CircleT) ∈ B)
  (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B)

/-- Recursive multi-multiplier assignment on the `d^k`-root tree. -/
noncomputable def multiShiftStep :
    ∀ k : ℕ, { c : Fin (d ^ k) → ℕ //
      (∀ t, c t ∈ mulProducts A k) ∧ ∀ t, c t • dyadicRoot d b₀ k t ∈ B }
  | 0 => ⟨fun _ => 1, fun _ => one_mem_mulProducts_zero A, fun t => by
      simpa [dyadicRoot_zero] using hb⟩
  | k + 1 =>
    let prev := multiShiftStep k
    let pick (t : Fin (d ^ (k + 1))) :
        { a : ℕ // a ∈ A ∧ (a * prev.1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩) •
            dyadicRoot d b₀ (k + 1) t ∈ B } := by
      let u : Fin (d ^ k) := ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩
      have hmem : d • (prev.1 u • dyadicRoot d b₀ (k + 1) t) ∈ B := by
        rw [smul_comm, nsmul_dyadicRoot_succ hd b₀ k t]
        exact prev.2.2 u
      exact ⟨Classical.choose (hB _ hmem), (Classical.choose_spec (hB _ hmem)).1, by
        rw [mul_smul]; exact (Classical.choose_spec (hB _ hmem)).2⟩
    ⟨fun t => (pick t).1 * prev.1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩,
     fun t => mul_mem_mulProducts_succ (pick t).2.1 (prev.2.1 _),
     fun t => (pick t).2.2⟩

lemma multiShiftStep_step (k : ℕ) (t : Fin (d ^ (k + 1))) :
    ∃ a ∈ A, (multiShiftStep hd b₀ hb hB (k + 1)).1 t =
      a * (multiShiftStep hd b₀ hb hB k).1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ := by
  dsimp only [multiShiftStep]
  let u : Fin (d ^ k) := ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩
  have hmem : d • ((multiShiftStep hd b₀ hb hB k).1 u • dyadicRoot d b₀ (k + 1) t) ∈ B := by
    rw [smul_comm, nsmul_dyadicRoot_succ hd b₀ k t]
    exact (multiShiftStep hd b₀ hb hB k).2.2 u
  exact ⟨Classical.choose (hB _ hmem), (Classical.choose_spec (hB _ hmem)).1, rfl⟩

lemma multiShiftStep_ancestor_mul_add (k m : ℕ) (t : Fin (d ^ (k + m))) :
    ∃ q ∈ mulProducts A m,
      (multiShiftStep hd b₀ hb hB (k + m)).1 t =
        q * (multiShiftStep hd b₀ hb hB k).1 ⟨t.val % d ^ k, Nat.mod_lt _ (pow_pos hd k)⟩ := by
  induction m with
  | zero =>
    refine ⟨1, one_mem_mulProducts_zero A, ?_⟩
    simp only [one_mul]
    apply congrArg (multiShiftStep hd b₀ hb hB k).1
    exact Fin.ext (Nat.mod_eq_of_lt t.isLt).symm
  | succ m ih =>
    let u : Fin (d ^ (k + m)) := ⟨t.val % d ^ (k + m), Nat.mod_lt _ (pow_pos hd (k + m))⟩
    obtain ⟨q, hq, hrec⟩ := ih u
    obtain ⟨a, haA, haEq⟩ := multiShiftStep_step hd b₀ hb hB (k + m) t
    have hmod : u.val % d ^ k = t.val % d ^ k := by
      change (t.val % d ^ (k + m)) % d ^ k = t.val % d ^ k
      exact Nat.mod_mod_of_dvd t.val (pow_dvd_pow d (Nat.le_add_right k m))
    refine ⟨a * q, mul_mem_mulProducts_succ haA hq, ?_⟩
    change (multiShiftStep hd b₀ hb hB (k + m + 1)).1 t = _
    rw [haEq, hrec, ← mul_assoc]
    apply congrArg (a * q * ·)
    apply congrArg (multiShiftStep hd b₀ hb hB k).1
    exact Fin.ext hmod

lemma multiShiftStep_ancestor_mul {M m : ℕ} (hm : m ≤ M) (t : Fin (d ^ M)) :
    ∃ q ∈ mulProducts A m,
      (multiShiftStep hd b₀ hb hB M).1 t =
        q * (multiShiftStep hd b₀ hb hB (M - m)).1
          ⟨t.val % d ^ (M - m), Nat.mod_lt _ (pow_pos hd (M - m))⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := multiShiftStep_ancestor_mul_add hd b₀ hb hB k m t
  have heq : k + m - m = k := Nat.add_sub_cancel k m
  generalize k + m - m = k' at *
  subst heq
  exact h
end MultiShift

/-- In a `d^m`-torsion subgroup of `𝕋`, multiplication by any coprime `c` is injective. -/
lemma nsmul_coprime_inj_general {d m c : ℕ} (hcop : Nat.Coprime d c)
    {x y : CircleT} (hdm : d ^ m • x = d ^ m • y) (hc : c • x = c • y) :
    x = y := by
  have hcop' : Nat.Coprime (d ^ m) c := hcop.pow_left m
  have hsub1 : d ^ m • (x - y) = 0 := by rw [smul_sub, hdm, sub_self]
  have hsub2 : c • (x - y) = 0 := by rw [smul_sub, hc, sub_self]
  have hbez := Nat.gcd_eq_gcd_ab (d ^ m) c
  rw [hcop'.gcd_eq_one, Nat.cast_one] at hbez
  have h1 : (1 : ℤ) • (x - y) = 0 := by
    calc (1 : ℤ) • (x - y)
        = (((d ^ m : ℕ) : ℤ) * Nat.gcdA (d ^ m) c +
            ((c : ℕ) : ℤ) * Nat.gcdB (d ^ m) c) • (x - y) := by rw [← hbez]
      _ = Nat.gcdA (d ^ m) c • (d ^ m • (x - y)) +
            Nat.gcdB (d ^ m) c • (c • (x - y)) := by
          rw [add_smul, mul_comm ((d ^ m : ℕ) : ℤ), mul_comm ((c : ℕ) : ℤ),
            mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hsub1, hsub2, smul_zero, smul_zero, add_zero]
  rw [one_zsmul] at h1
  exact sub_eq_zero.mp h1

/-- **Multi-multiplier universal covering inequality:**
For any `d ≥ 2`, finite `A : Finset ℕ` with every `a ∈ A` coprime to `d`, and nonempty `B ⊆ 𝕋`
obeying `∀ x, d • x ∈ B → ∃ a ∈ A, a • x ∈ B`, every finite cover `B ⊆ ⋃ i ∈ s, J i` with
pairwise distances `< d ^ (-m i)` satisfies
`1 ≤ ∑ i ∈ s, (mulProducts A (m i)).card * d ^ (-m i)`. -/
theorem multiScale_covering_bound {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ}
    (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT} (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B)
    {ι : Type*} (s : Finset ι) (J : ι → Set CircleT) (m : ι → ℕ)
    (hcov : B ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < ((d : ℝ) ^ m i)⁻¹) :
    (1 : ℝ) ≤ ∑ i ∈ s, ((mulProducts A (m i)).card : ℝ) * ((d : ℝ) ^ m i)⁻¹ := by
  have hd_pos : 0 < d := by omega
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨b₀, rfl⟩ := QuotientAddGroup.mk_surjective b
  let M : ℕ := s.sup m
  let c := (multiShiftStep hd_pos b₀ hb hB M).1
  let p (t : Fin (d ^ M)) : CircleT := c t • dyadicRoot d b₀ M t
  have hp_mem : ∀ t, p t ∈ B := (multiShiftStep hd_pos b₀ hb hB M).2.2
  have hc_cop : ∀ t, Nat.Coprime d (c t) := fun t =>
    coprime_of_mem_mulProducts hcop ((multiShiftStep hd_pos b₀ hb hB M).2.1 t)
  have hcard_le : ∀ i ∈ s,
      (Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)).card ≤
        (mulProducts A (m i)).card * d ^ (M - m i) := by
    intro i hi
    have hmi : m i ≤ M := Finset.le_sup (f := m) hi
    let anc (t : Fin (d ^ M)) : Fin (d ^ (M - m i)) :=
      ⟨t.val % d ^ (M - m i), Nat.mod_lt _ (pow_pos hd_pos _)⟩
    let canc (a : Fin (d ^ (M - m i))) : ℕ := (multiShiftStep hd_pos b₀ hb hB (M - m i)).1 a
    let qval (t : Fin (d ^ M)) : { q : ℕ // q ∈ mulProducts A (m i) } :=
      ⟨Classical.choose (multiShiftStep_ancestor_mul hd_pos b₀ hb hB hmi t),
       (Classical.choose_spec (multiShiftStep_ancestor_mul hd_pos b₀ hb hB hmi t)).1⟩
    have hq_eq : ∀ t : Fin (d ^ M), c t = (qval t).1 * canc (anc t) := fun t =>
      (Classical.choose_spec (multiShiftStep_ancestor_mul hd_pos b₀ hb hB hmi t)).2
    let f (t : Fin (d ^ M)) : Fin (d ^ (M - m i)) × { q : ℕ // q ∈ mulProducts A (m i) } :=
      (anc t, qval t)
    have hinj : Set.InjOn f (Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)) := by
      intro t₁ ht₁ t₂ ht₂ hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
      by_contra hne
      have hanc_eq : anc t₁ = anc t₂ := congrArg Prod.fst hf
      have hq_same : qval t₁ = qval t₂ := congrArg Prod.snd hf
      have hc_eq : c t₁ = c t₂ := by rw [hq_eq t₁, hq_eq t₂, hanc_eq, hq_same]
      have hmod_eq : t₁.val % d ^ (M - m i) = t₂.val % d ^ (M - m i) := congrArg Fin.val hanc_eq
      have hdm : d ^ m i • dyadicRoot d b₀ M t₁ = d ^ m i • dyadicRoot d b₀ M t₂ :=
        nsmul_dyadicRoot_eq_of_mod_eq hd_pos b₀ hmi hmod_eq
      have hp_dm : d ^ m i • p t₁ = d ^ m i • p t₂ := by
        simp only [p, hc_eq]
        rw [smul_comm, smul_comm (d ^ m i), hdm]
      have hp_ne : p t₁ ≠ p t₂ := by
        intro hpeq
        simp only [p, hc_eq] at hpeq
        have hroot := nsmul_coprime_inj_general (hc_cop t₂) hdm hpeq
        exact hne (dyadicRoot_injective hd_pos b₀ M hroot)
      have hdist_ge := dist_ge_inv_pow_of_nsmul_eq hd_pos hp_ne hp_dm
      have hdist_lt := hdiam i hi (p t₁) ht₁ (p t₂) ht₂
      linarith
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hle
    linarith [mul_comm (d ^ (M - m i)) (mulProducts A (m i)).card]
  have huniv : (Finset.univ : Finset (Fin (d ^ M))) ⊆
      s.biUnion (fun i => Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)) := by
    intro t _
    have hmem := hcov (hp_mem t)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i, hi, hti⟩ := hmem
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hti⟩⟩
  have hsum_nat : d ^ M ≤ ∑ i ∈ s, (mulProducts A (m i)).card * d ^ (M - m i) := calc
    d ^ M = (Finset.univ : Finset (Fin (d ^ M))).card := by simp
    _ ≤ (s.biUnion (fun i => Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i))).card :=
      Finset.card_le_card huniv
    _ ≤ ∑ i ∈ s, (Finset.univ.filter (fun t : Fin (d ^ M) => p t ∈ J i)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, (mulProducts A (m i)).card * d ^ (M - m i) := Finset.sum_le_sum hcard_le
  have hsum_real : ((d : ℝ) ^ M) ≤
      ∑ i ∈ s, ((mulProducts A (m i)).card : ℝ) * (d : ℝ) ^ (M - m i) := by
    exact_mod_cast hsum_nat
  have hdM_pos : (0 : ℝ) < (d : ℝ) ^ M := pow_pos (by positivity) M
  rw [← div_self hdM_pos.ne', div_le_iff₀ hdM_pos, Finset.sum_mul]
  refine hsum_real.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hmi : m i ≤ M := Finset.le_sup (f := m) hi
  have hpow : (d : ℝ) ^ M = (d : ℝ) ^ m i * (d : ℝ) ^ (M - m i) := by
    rw [← pow_add, Nat.add_sub_of_le hmi]
  rw [hpow]
  have hd_ne : ((d : ℝ) ^ m i) ≠ 0 := (pow_pos (by positivity) (m i)).ne'
  field_simp [hd_ne]

lemma choose_add_le_pow_const (s : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (Nat.choose (m + s) s : ℝ) ≤ C * q ^ m := by
  have hq_pos : 0 < q := by linarith
  have hchoose_nat : ∀ m s : ℕ, Nat.choose (m + s) s ≤ (m + 1) ^ s := by
    intro m s
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : Nat.choose (m + (s + 1)) (s + 1) * (s + 1) =
          (m + s + 1) * Nat.choose (m + s) s := by
        have := Nat.add_one_mul_choose_eq (m + s) s
        simpa [Nat.add_assoc, Nat.mul_comm] using this.symm
      have h2 : (m + s + 1) ≤ (m + 1) * (s + 1) := by nlinarith
      have h3 : Nat.choose (m + (s + 1)) (s + 1) * (s + 1) ≤ (m + 1) ^ (s + 1) * (s + 1) := by
        calc Nat.choose (m + (s + 1)) (s + 1) * (s + 1)
            = (m + s + 1) * Nat.choose (m + s) s := h1
          _ ≤ ((m + 1) * (s + 1)) * (m + 1) ^ s := Nat.mul_le_mul h2 ih
          _ = (m + 1) ^ (s + 1) * (s + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos s)
  set r : ℝ := q ^ ((1 : ℝ) / ((s + 1 : ℕ) : ℝ))
  have hr1 : 1 < r := Real.one_lt_rpow hq (by positivity)
  let C₁ : ℝ := 1 + (r - 1)⁻¹
  have hC₁_pos : 0 < C₁ := by
    have hinv : 0 < (r - 1)⁻¹ := inv_pos.mpr (by linarith)
    dsimp [C₁]; linarith
  have hC₁ : ∀ m : ℕ, (m : ℝ) + 1 ≤ C₁ * r ^ m := nat_succ_le_const_mul_pow hr1
  refine ⟨C₁ ^ s, pow_pos hC₁_pos s, fun m => ?_⟩
  have hchoose_le : (Nat.choose (m + s) s : ℝ) ≤ ((m : ℝ) + 1) ^ s := by
    exact_mod_cast hchoose_nat m s
  have hr_pow : (r ^ m) ^ s ≤ q ^ m := by
    rw [← pow_mul, ← Real.rpow_natCast r, ← Real.rpow_mul hq_pos.le]
    have hexp : (1 : ℝ) / ((s + 1 : ℕ) : ℝ) * ((m * s : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      have hs_le : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [← Real.rpow_natCast q m]
    exact Real.rpow_le_rpow_of_exponent_le hq.le hexp
  calc (Nat.choose (m + s) s : ℝ)
      ≤ ((m : ℝ) + 1) ^ s := hchoose_le
    _ ≤ (C₁ * r ^ m) ^ s := pow_le_pow_left₀ (by positivity) (hC₁ m) s
    _ = C₁ ^ s * (r ^ m) ^ s := mul_pow C₁ (r ^ m) s
    _ ≤ C₁ ^ s * q ^ m := mul_le_mul_of_nonneg_left hr_pow (pow_pos hC₁_pos s).le

/-- **Full Hausdorff dimension one for multi-multiplier sets:**
Every nonempty closed `B ⊆ 𝕋` obeying `∀ x, d • x ∈ B → ∃ a ∈ A, a • x ∈ B`
(for `d ≥ 2` and finite nonempty `A` coprime to `d`) has `dimH B = 1`. -/
theorem dimH_eq_one_of_multiScale {d : ℕ} (hd : 2 ≤ d) {A : Finset ℕ} (hAne : A.Nonempty)
    (hcop : ∀ a ∈ A, Nat.Coprime d a) {B : Set CircleT} (hBclosed : IsClosed B)
    (hBne : B.Nonempty) (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    dimH B = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  apply le_antisymm (dimH_le_one B)
  have hpos_meas : ∀ σ : ℝ, 0 < σ → σ < 1 → μH[σ] B ≠ 0 := by
    intro σ hσ0 hσ1
    set q : ℝ := (d : ℝ) ^ (1 - σ)
    have hq1 : 1 < q := Real.one_lt_rpow hd1 (by linarith)
    obtain ⟨C, hC_pos, hC⟩ := choose_add_le_pow_const (A.card - 1) hq1
    have hscale : ∀ m : ℕ, ((mulProducts A m).card : ℝ) * ((d : ℝ) ^ m)⁻¹ ≤
        C * ((d : ℝ) ^ m)⁻¹ ^ σ := by
      intro m
      have hsub_eq : m + A.card - 1 = m + (A.card - 1) := by
        have := hAne.card_pos; omega
      have hcard : ((mulProducts A m).card : ℝ) ≤ C * q ^ m := by
        have h1 : ((mulProducts A m).card : ℝ) ≤ (Nat.choose (m + (A.card - 1)) (A.card - 1) : ℝ) := by
          rw [← hsub_eq]; exact_mod_cast mulProducts_card_le_choose A hAne m
        exact h1.trans (hC m)
      have hq_pow : q ^ m * ((d : ℝ) ^ m)⁻¹ = ((d : ℝ) ^ m)⁻¹ ^ σ := by
        dsimp [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, ← Real.rpow_natCast (d : ℝ) m,
          ← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos, ← Real.rpow_mul hd_pos.le]
        congr 1; ring
      calc ((mulProducts A m).card : ℝ) * ((d : ℝ) ^ m)⁻¹
          ≤ (C * q ^ m) * ((d : ℝ) ^ m)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = C * (q ^ m * ((d : ℝ) ^ m)⁻¹) := by ring
        _ = C * ((d : ℝ) ^ m)⁻¹ ^ σ := by rw [hq_pow]
    intro hzero
    set ε : ℝ := (2 * C * (2 * (d : ℝ)) ^ σ)⁻¹
    have hε_pos : 0 < ε := by positivity
    rw [Measure.hausdorffMeasure_apply] at hzero
    have hediam_eq : ∀ E : Set CircleT, (⨆ _ : E.Nonempty, Metric.ediam E ^ σ) = Metric.ediam E ^ σ := by
      intro E
      by_cases hE : E.Nonempty
      · simp [hE]
      · rw [Set.not_nonempty_iff_eq_empty.mp hE, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hσ0]
        simp
    simp_rw [hediam_eq] at hzero
    have hle_zero : ⨅ (t : ℕ → Set CircleT) (_ : B ⊆ ⋃ n, t n),
        ∑' n, (Metric.ediam (t n)) ^ σ = 0 := by
      have h1 : (⨅ (t : ℕ → Set CircleT) (_ : B ⊆ ⋃ n, t n), ∑' n, (Metric.ediam (t n)) ^ σ) ≤
          ⨆ r > (0 : ENNReal), ⨅ (t : ℕ → Set CircleT) (_ : B ⊆ ⋃ n, t n)
            (_ : ∀ n, Metric.ediam (t n) ≤ r), ∑' n, (Metric.ediam (t n)) ^ σ := by
        calc _ ≤ ⨅ (t : ℕ → Set CircleT) (_ : B ⊆ ⋃ n, t n)
              (_ : ∀ n, Metric.ediam (t n) ≤ ⊤), ∑' n, (Metric.ediam (t n)) ^ σ := by
              refine le_iInf fun t => le_iInf fun ht => le_iInf fun _ => ?_
              exact iInf_le_of_le t (iInf_le _ ht)
          _ ≤ _ := le_iSup₂_of_le (⊤ : ENNReal) (by simp) le_rfl
      exact le_antisymm (h1.trans hzero.le) bot_le
    have hlt_eps : ⨅ (t : ℕ → Set CircleT) (_ : B ⊆ ⋃ n, t n),
        ∑' n, (Metric.ediam (t n)) ^ σ < ENNReal.ofReal ε := by
      rw [hle_zero]; exact ENNReal.ofReal_pos.mpr hε_pos
    rw [iInf_lt_iff] at hlt_eps
    obtain ⟨t, ht⟩ := hlt_eps
    rw [iInf_lt_iff] at ht
    obtain ⟨hcov, hsum_lt⟩ := ht
    let δ (n : ℕ) : ℝ := ((ε / (2 : ℝ) ^ (n + 2)) ^ (1 / σ)) / 2
    have hδ_pos : ∀ n, 0 < δ n := fun n => by positivity
    let r (n : ℕ) : ℝ := (Metric.ediam (t n)).toReal + δ n
    have hr_pos : ∀ n, 0 < r n := fun n => add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (hδ_pos n)
    let U (n : ℕ) : Set CircleT :=
      if h : (t n).Nonempty then Metric.ball h.some (r n) else ∅
    have hU_open : ∀ n, IsOpen (U n) := fun n => by
      dsimp [U]; split_ifs; exact Metric.isOpen_ball; exact isOpen_empty
    have ht_sub_U : ∀ n, t n ⊆ U n := by
      intro n x hx
      have hne : (t n).Nonempty := ⟨x, hx⟩
      simp only [U, hne, ↓reduceDIte, Metric.mem_ball]
      have hdiam_fin : Metric.ediam (t n) ≠ ⊤ := by
        intro htop
        have hterm_top : (Metric.ediam (t n)) ^ σ = ⊤ := by
          rw [htop]; exact ENNReal.top_rpow_of_pos hσ0
        have hle_top : (⊤ : ENNReal) ≤ ∑' k, (Metric.ediam (t k)) ^ σ := by
          rw [← hterm_top]; exact le_tsum (fun k => (Metric.ediam (t k)) ^ σ) n
        exact not_lt_of_ge hle_top (hsum_lt.trans_le le_top)
      have hdist : dist x hne.some ≤ (Metric.ediam (t n)).toReal := by
        exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hdiam_fin)
          hx hne.some_mem
      linarith [hδ_pos n]
    obtain ⟨s, hs_cov⟩ := hBclosed.isCompact.elim_finite_subcover U hU_open
      (hcov.trans (Set.iUnion_mono ht_sub_U))
    let m (n : ℕ) : ℕ :=
      if h : 2 * r n < 1 then Nat.floor (-Real.log (2 * r n) / Real.log d) else 0
    have hdiam_U : ∀ n ∈ s, ∀ x ∈ U n, ∀ y ∈ U n, dist x y < ((d : ℝ) ^ m n)⁻¹ := by
      intro n _ x hx y hy
      by_cases hne : (t n).Nonempty
      · simp only [U, hne, ↓reduceDIte, Metric.mem_ball] at hx hy
        have hxy : dist x y < 2 * r n := by
          calc dist x y ≤ dist x hne.some + dist hne.some y := dist_triangle x hne.some y
            _ = dist x hne.some + dist y hne.some := by rw [dist_comm hne.some y]
            _ < r n + r n := add_lt_add hx hy
            _ = 2 * r n := by ring
        by_cases hlt1 : 2 * r n < 1
        · have hm_le : (m n : ℝ) ≤ -Real.log (2 * r n) / Real.log d := by
            simp only [m, hlt1, ↓reduceDIte]
            exact Nat.floor_le
              (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hr_pos n]) hlt1.le))
                (Real.log_pos hd1).le)
          have hlog_le : (m n : ℝ) * Real.log d ≤ -Real.log (2 * r n) :=
            (le_div_iff₀ (Real.log_pos hd1)).mp hm_le
          have hpow_le : (d : ℝ) ^ m n ≤ (2 * r n)⁻¹ := by
            rw [← Real.exp_log (pow_pos hd_pos (m n)), Real.log_pow,
              ← Real.exp_log (inv_pos.mpr (by linarith [hr_pos n])), Real.log_inv]
            exact Real.exp_le_exp.mpr hlog_le
          have hinv_ge : 2 * r n ≤ ((d : ℝ) ^ m n)⁻¹ := by
            rw [le_inv_comm₀ (by linarith [hr_pos n]) (pow_pos hd_pos (m n))]
            exact hpow_le
          exact hxy.trans_le hinv_ge
        · simp only [m, hlt1, ↓reduceDIte, pow_zero, inv_one]
          have hle_half : dist x y ≤ 1 / 2 := by
            rw [dist_eq_norm]
            simpa using @AddCircle.norm_le_half_period (1 : ℝ) (x - y) one_ne_zero
          linarith
      · simp [U, hne] at hx
    have hcov_bound := multiScale_covering_bound hd hcop hBne hB s U m hs_cov hdiam_U
    have hpow_inv_le : ∀ n ∈ s, ((d : ℝ) ^ m n)⁻¹ ≤ (2 * (d : ℝ)) * r n := by
      intro n _
      by_cases hlt1 : 2 * r n < 1
      · have hgt : -Real.log (2 * r n) / Real.log d < (m n : ℝ) + 1 := by
          simp only [m, hlt1, ↓reduceDIte]
          exact Nat.lt_floor_add_one _
        have hlog_lt : -Real.log (2 * r n) < ((m n : ℝ) + 1) * Real.log d :=
          (div_lt_iff₀ (Real.log_pos hd1)).mp hgt
        have hinv_lt : (2 * r n)⁻¹ < (d : ℝ) ^ (m n + 1) := by
          rw [← Real.exp_log (inv_pos.mpr (by linarith [hr_pos n])), Real.log_inv,
            ← Real.exp_log (pow_pos hd_pos (m n + 1)), Real.log_pow]
          push_cast
          exact Real.exp_lt_exp.mpr hlog_lt
        have hle : ((d : ℝ) ^ (m n + 1))⁻¹ ≤ 2 * r n := by
          rw [inv_le_comm₀ (pow_pos hd_pos (m n + 1)) (by linarith [hr_pos n])]
          exact hinv_lt.le
        rw [pow_succ, mul_inv] at hle
        have h2 := mul_le_mul_of_nonneg_right hle hd_pos.le
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        calc ((d : ℝ) ^ m n)⁻¹ = ((d : ℝ) ^ m n)⁻¹ * (d : ℝ)⁻¹ * (d : ℝ) := by field_simp [hd_ne]
          _ ≤ (2 * r n) * (d : ℝ) := h2
          _ = 2 * (d : ℝ) * r n := by ring
      · push Not at hlt1
        simp only [m, show ¬ (2 * r n < 1) by linarith, ↓reduceDIte, pow_zero, inv_one]
        nlinarith [hd1]
    have hsum_le : (1 : ℝ) ≤ C * (2 * (d : ℝ)) ^ σ * ∑ n ∈ s, (r n) ^ σ := by
      calc (1 : ℝ)
          ≤ ∑ n ∈ s, ((mulProducts A (m n)).card : ℝ) * ((d : ℝ) ^ m n)⁻¹ := hcov_bound
        _ ≤ ∑ n ∈ s, C * ((d : ℝ) ^ m n)⁻¹ ^ σ := Finset.sum_le_sum fun n _ => hscale (m n)
        _ ≤ ∑ n ∈ s, C * ((2 * (d : ℝ)) * r n) ^ σ := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (hpow_inv_le n hn) hσ0.le) hC_pos.le
        _ = C * (2 * (d : ℝ)) ^ σ * ∑ n ∈ s, (r n) ^ σ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Real.mul_rpow (by positivity) (hr_pos n).le]; ring
    have hr_rpow_le : ∀ n, (r n) ^ σ ≤ (Metric.ediam (t n)).toReal ^ σ + (δ n) ^ σ := fun n =>
      Real.rpow_add_le_add_rpow ENNReal.toReal_nonneg (hδ_pos n).le hσ0.le hσ1.le
    have hdiam_sum : ∑ n ∈ s, (Metric.ediam (t n)).toReal ^ σ < ε := by
      have hfin : ∑ n ∈ s, (Metric.ediam (t n)) ^ σ < ENNReal.ofReal ε :=
        (ENNReal.sum_le_tsum s).trans_lt hsum_lt
      have hcoe : ENNReal.ofReal (∑ n ∈ s, (Metric.ediam (t n)).toReal ^ σ) =
          ∑ n ∈ s, (Metric.ediam (t n)) ^ σ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun n hn => ?_
        have htop : Metric.ediam (t n) ≠ ⊤ := by
          intro ht
          have h1 : (⊤ : ENNReal) ≤ ∑ k ∈ s, (Metric.ediam (t k)) ^ σ := by
            rw [← ENNReal.top_rpow_of_pos hσ0, ← ht]
            exact Finset.single_le_sum (f := fun k => Metric.ediam (t k) ^ σ) (fun _ _ => bot_le) hn
          exact not_lt_of_ge h1 (hfin.trans_le le_top)
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hσ0.le,
          ENNReal.ofReal_toReal htop]
      rw [← hcoe] at hfin
      exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hfin
    have hδ_sum : ∑ n ∈ s, (δ n) ^ σ ≤ ε / 2 := by
      have hterm : ∀ n, (δ n) ^ σ ≤ ε / (2 : ℝ) ^ (n + 2) := by
        intro n
        have hle : δ n ≤ (ε / (2 : ℝ) ^ (n + 2)) ^ (1 / σ) := by
          dsimp [δ]
          linarith [Real.rpow_pos_of_pos (show 0 < ε / (2 : ℝ) ^ (n + 2) by positivity) (1 / σ)]
        calc (δ n) ^ σ ≤ ((ε / (2 : ℝ) ^ (n + 2)) ^ (1 / σ)) ^ σ :=
              Real.rpow_le_rpow (hδ_pos n).le hle hσ0.le
          _ = ε / (2 : ℝ) ^ (n + 2) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hσ0.ne', Real.rpow_one]
      have hgeom : Summable (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) := by
        have h1 : Summable (fun n : ℕ => (ε / 4) * ((1 / 2 : ℝ) ^ n)) :=
          summable_geometric_two.mul_left (ε / 4)
        refine h1.congr fun n => ?_
        rw [pow_add, one_div, inv_pow]; ring
      have htsum_eq : ∑' n : ℕ, ε / (2 : ℝ) ^ (n + 2) = ε / 2 := by
        have h1 : (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) = fun n => (ε / 4) * (1 / 2 : ℝ) ^ n := by
          ext n; rw [pow_add, one_div, inv_pow]; ring
        rw [h1, tsum_mul_left, tsum_geometric_two]; ring
      calc ∑ n ∈ s, (δ n) ^ σ
          ≤ ∑ n ∈ s, ε / (2 : ℝ) ^ (n + 2) := Finset.sum_le_sum fun n _ => hterm n
        _ ≤ ∑' n : ℕ, ε / (2 : ℝ) ^ (n + 2) := hgeom.sum_le_tsum s (fun _ _ => by positivity)
        _ = ε / 2 := htsum_eq
    have htot : ∑ n ∈ s, (r n) ^ σ < (3 / 2 : ℝ) * ε := by
      have h1 : ∑ n ∈ s, (r n) ^ σ ≤
          (∑ n ∈ s, (Metric.ediam (t n)).toReal ^ σ) + ∑ n ∈ s, (δ n) ^ σ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun n _ => hr_rpow_le n
      linarith
    have hcontra : (1 : ℝ) < (3 / 4 : ℝ) := by
      have hC2_pos : 0 < C * (2 * (d : ℝ)) ^ σ := by positivity
      calc (1 : ℝ) ≤ C * (2 * (d : ℝ)) ^ σ * ∑ n ∈ s, (r n) ^ σ := hsum_le
        _ < C * (2 * (d : ℝ)) ^ σ * ((3 / 2 : ℝ) * ε) :=
            mul_lt_mul_of_pos_left htot hC2_pos
        _ = 3 / 4 := by
            dsimp [ε]
            field_simp [hC2_pos.ne']
            ring
    linarith
  by_contra hlt
  push Not at hlt
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hσ1 : (σ : ℝ) < 1 := by exact_mod_cast hσ_lt
  have hσ_ne0 : (σ : ℝ) ≠ 0 := by
    intro h0
    have h0' : (σ : ENNReal) = 0 := by
      have : σ = 0 := NNReal.coe_eq_zero.mp h0
      simp [this]
    rw [h0'] at hσ_gt
    exact not_lt_zero hσ_gt
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := lt_of_le_of_ne σ.coe_nonneg (Ne.symm hσ_ne0)
  have hne : μH[(σ : ℝ)] B ≠ 0 := hpos_meas (σ : ℝ) hσ_pos hσ1
  have hle : (σ : ENNReal) ≤ dimH B := le_dimH_of_hausdorffMeasure_ne_zero hne
  exact hσ_gt.not_ge hle

/-! ## Section 2: Logarithmic gauge `h(t) = t (1 + log(1/t))` and `IsLogGaugeNull` -/

/-- Concave logarithmic gauge function `h(t) = t (1 + log(1/t))` on `(0, 1]`, extended by `0` on
`(-∞, 0]` and by `t` on `(1, ∞)`. -/
noncomputable def logGauge (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then t * (1 + Real.log (1 / t))
  else t

lemma logGauge_of_nonpos {t : ℝ} (ht : t ≤ 0) : logGauge t = 0 := by
  simp [logGauge, ht]

lemma logGauge_zero : logGauge 0 = 0 := logGauge_of_nonpos le_rfl

lemma logGauge_of_pos_le_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    logGauge t = t * (1 + Real.log (1 / t)) := by
  simp [logGauge, not_le.mpr h0, h1]

lemma logGauge_of_gt_one {t : ℝ} (h1 : 1 < t) : logGauge t = t := by
  simp [logGauge, not_le.mpr (by linarith : 0 < t), not_le.mpr h1]

lemma le_logGauge {t : ℝ} (ht : 0 ≤ t) : t ≤ logGauge t := by
  by_cases h0 : t ≤ 0
  · have : t = 0 := le_antisymm h0 ht
    subst this; simp [logGauge_zero]
  · push Not at h0
    by_cases h1 : t ≤ 1
    · rw [logGauge_of_pos_le_one h0 h1]
      have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div h0).mpr h1)
      nlinarith
    · push Not at h1
      rw [logGauge_of_gt_one h1]

lemma logGauge_nonneg (t : ℝ) : 0 ≤ logGauge t := by
  by_cases ht : 0 ≤ t
  · exact ht.trans (le_logGauge ht)
  · push Not at ht
    rw [logGauge_of_nonpos ht.le]

/-- **Three-line subadditivity of `logGauge`:** `h(a + b) ≤ h(a) + h(b)` for all `a, b ≥ 0`. -/
lemma logGauge_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logGauge (a + b) ≤ logGauge a + logGauge b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [logGauge_zero]
  by_cases hb0 : b = 0
  · subst hb0; simp [logGauge_zero]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hab1 : a + b ≤ 1
  · have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    rw [logGauge_of_pos_le_one (by linarith) hab1,
      logGauge_of_pos_le_one ha_pos ha1,
      logGauge_of_pos_le_one hb_pos hb1]
    have hla : Real.log (1 / (a + b)) ≤ Real.log (1 / a) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le ha_pos (by linarith))
    have hlb : Real.log (1 / (a + b)) ≤ Real.log (1 / b) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hb_pos (by linarith))
    nlinarith
  · push Not at hab1
    rw [logGauge_of_gt_one hab1]
    linarith [le_logGauge ha, le_logGauge hb]

lemma logGauge_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    logGauge (∑ i ∈ s, f i) ≤ ∑ i ∈ s, logGauge (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [logGauge_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (logGauge_add_le hf_a (Finset.sum_nonneg hf_s)).trans
      (add_le_add le_rfl (ih hf_s))

lemma logGauge_mul_two_le {t : ℝ} (ht : 0 ≤ t) : logGauge (2 * t) ≤ 2 * logGauge t := by
  simpa [two_mul] using logGauge_add_le ht ht

lemma logGauge_tendsto_zero : Filter.Tendsto logGauge (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  set δ : ℝ := min (1 / 2) ((ε / 2) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht ⊢
  rw [abs_of_nonneg (logGauge_nonneg t)]
  by_cases ht0 : t ≤ 0
  · rw [logGauge_of_nonpos ht0]; exact hε
  · push Not at ht0
    have ht_lt_δ : t < δ := (le_abs_self t).trans_lt (ht.trans_le (min_le_left _ _))
    have ht1 : t ≤ 1 := by linarith [min_le_left (1 / 2) ((ε / 2) ^ 2)]
    rw [logGauge_of_pos_le_one ht0 ht1]
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hlog_eq : Real.log (1 / t) = 2 * Real.log (1 / Real.sqrt t) := by
      have h1 : 1 / t = (1 / Real.sqrt t) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt ht0.le]
      rw [h1, Real.log_pow]
      norm_num
    have hlog_le : Real.log (1 / Real.sqrt t) ≤ 1 / Real.sqrt t - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos)
    have hmul : t * (1 + Real.log (1 / t)) ≤ 2 * Real.sqrt t - t := by
      rw [hlog_eq]
      have h1 := mul_le_mul_of_nonneg_left hlog_le ht0.le
      have h2 : t * (1 / Real.sqrt t) = Real.sqrt t := by
        rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt ht0.le]
      nlinarith
    have hsq_lt : Real.sqrt t < ε / 2 := by
      have ht_sq : t < (ε / 2) ^ 2 := ht_lt_δ.trans_le (min_le_right _ _)
      have h1 : Real.sqrt t < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt ht0.le ht_sq
      rwa [Real.sqrt_sq (by positivity)] at h1
    linarith

lemma logGauge_tsum_le {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf_sum : Summable f)
    (hg_sum : Summable (fun n => logGauge (f n))) :
    logGauge (∑' n, f n) ≤ ∑' n, logGauge (f n) := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := logGauge (∑' n, f n) - ∑' n, logGauge (f n)
  have hε_pos : 0 < ε := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp logGauge_tendsto_zero ε hε_pos
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    ((hasSum_iff_tendsto_nat_of_nonneg hf_nn _).mp hf_sum.hasSum) δ hδ_pos
  have htail_eq : ∑' n, f n =
      (∑ n ∈ Finset.range N, f n) + ((∑' n, f n) - ∑ n ∈ Finset.range N, f n) := by ring
  have htail_nn : 0 ≤ (∑' n, f n) - ∑ n ∈ Finset.range N, f n :=
    sub_nonneg.mpr (hf_sum.sum_le_tsum (Finset.range N) (fun n _ => hf_nn n))
  have htail_lt : (∑' n, f n) - ∑ n ∈ Finset.range N, f n < δ := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg htail_nn] at h1
    exact h1
  have hlg_tail : logGauge ((∑' n, f n) - ∑ n ∈ Finset.range N, f n) < ε := by
    have h1 := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn]
      exact htail_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (logGauge_nonneg _)] at h1
    exact h1
  have h1 : logGauge (∑' n, f n) ≤
      (∑ n ∈ Finset.range N, logGauge (f n)) +
        logGauge ((∑' n, f n) - ∑ n ∈ Finset.range N, f n) := by
    conv_lhs => rw [htail_eq]
    exact (logGauge_add_le (Finset.sum_nonneg fun n _ => hf_nn n) htail_nn).trans
      (add_le_add (logGauge_finset_sum_le (Finset.range N) (fun n _ => hf_nn n)) le_rfl)
  have h2 : ∑ n ∈ Finset.range N, logGauge (f n) ≤ ∑' n, logGauge (f n) :=
    hg_sum.sum_le_tsum (Finset.range N) (fun n _ => logGauge_nonneg _)
  linarith

/-- A subset `E ⊆ 𝕋` has zero logarithmic-gauge Hausdorff content `ℋ^{t(1 + log(1/t))}(E) = 0`. -/
def IsLogGaugeNull (E : Set CircleT) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (U : ℕ → Set CircleT) (r : ℕ → ℝ),
      (∀ n, 0 ≤ r n) ∧
      (E ⊆ ⋃ n, U n) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dist x y ≤ r n) ∧
      Summable (fun n => logGauge (r n)) ∧
      ∑' n, logGauge (r n) < ε

lemma isLogGaugeNull_mono {E₁ E₂ : Set CircleT} (hsub : E₁ ⊆ E₂) (h₂ : IsLogGaugeNull E₂) :
    IsLogGaugeNull E₁ := by
  intro ε hε
  obtain ⟨U, r, hr, hcov, hdiam, hsum, hlt⟩ := h₂ ε hε
  exact ⟨U, r, hr, hsub.trans hcov, hdiam, hsum, hlt⟩

lemma isLogGaugeNull_empty : IsLogGaugeNull (∅ : Set CircleT) := by
  intro ε hε
  exact ⟨fun _ => ∅, fun _ => 0, fun _ => le_rfl, Set.empty_subset _,
    fun _ _ hx => hx.elim, by simp [logGauge_zero, summable_zero], by simpa [logGauge_zero] using hε⟩

/-- Countable subadditivity of `IsLogGaugeNull`. -/
theorem isLogGaugeNull_iUnion {E : ℕ → Set CircleT} (hE : ∀ k, IsLogGaugeNull (E k)) :
    IsLogGaugeNull (⋃ k, E k) := by
  intro ε hε
  have hchoice : ∀ k : ℕ, ∃ (U : ℕ → Set CircleT) (r : ℕ → ℝ),
      (∀ n, 0 ≤ r n) ∧
      (E k ⊆ ⋃ n, U n) ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dist x y ≤ r n) ∧
      Summable (fun n => logGauge (r n)) ∧
      ∑' n, logGauge (r n) < ε / (2 : ℝ) ^ (k + 2) :=
    fun k => hE k (ε / (2 : ℝ) ^ (k + 2)) (by positivity)
  choose U r hr hcov hdiam hsum hlt using hchoice
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ × ℕ) := ⟨Nat.pairEquiv.symm⟩
  have hgeom : Summable (fun k : ℕ => ε / (2 : ℝ) ^ (k + 2)) := by
    have h1 : Summable (fun k : ℕ => (ε / 4) * ((1 / 2 : ℝ) ^ k)) :=
      summable_geometric_two.mul_left (ε / 4)
    refine h1.congr fun k => ?_
    rw [pow_add, one_div, inv_pow]; ring
  have hprod_sum : Summable (fun p : ℕ × ℕ => logGauge (r p.1 p.2)) := by
    rw [summable_prod_of_nonneg (fun p => logGauge_nonneg (r p.1 p.2))]
    refine ⟨fun k => hsum k, ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun n => logGauge_nonneg _)
      (fun k => (hlt k).le) hgeom
  refine ⟨fun m => U (e m).1 (e m).2, fun m => r (e m).1 (e m).2,
    fun m => hr (e m).1 (e m).2, ?_, fun m => hdiam (e m).1 (e m).2, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    rcases Set.mem_iUnion.mp (hcov k hxk) with ⟨n, hxn⟩
    refine Set.mem_iUnion.mpr ⟨e.symm (k, n), ?_⟩
    simpa [Equiv.apply_symm_apply] using hxn
  · exact (Equiv.summable_iff e).mpr hprod_sum
  · rw [Equiv.tsum_eq e (fun p : ℕ × ℕ => logGauge (r p.1 p.2)), hprod_sum.tsum_prod]
    have htsum_eq : ∑' k : ℕ, ε / (2 : ℝ) ^ (k + 2) = ε / 2 := by
      have h1 : (fun k : ℕ => ε / (2 : ℝ) ^ (k + 2)) = fun k => (ε / 4) * (1 / 2 : ℝ) ^ k := by
        ext k; rw [pow_add, one_div, inv_pow]; ring
      rw [h1, tsum_mul_left, tsum_geometric_two]; ring
    have hle : ∑' k : ℕ, ∑' n : ℕ, logGauge (r k n) ≤ ∑' k : ℕ, ε / (2 : ℝ) ^ (k + 2) := by
      refine Summable.tsum_le_tsum (fun k => (hlt k).le) ?_ hgeom
      exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun n => logGauge_nonneg _)
        (fun k => (hlt k).le) hgeom
    linarith

lemma isLogGaugeNull_image_two_nsmul {K : Set CircleT} (hK : IsLogGaugeNull K) :
    IsLogGaugeNull ((fun x : CircleT => (2 : ℕ) • x) '' K) := by
  intro ε hε
  obtain ⟨U, r, hr, hcov, hdiam, hsum, hlt⟩ := hK (ε / 2) (by linarith)
  have hsum2 : Summable (fun n => logGauge (2 * r n)) :=
    Summable.of_nonneg_of_le (fun n => logGauge_nonneg _)
      (fun n => logGauge_mul_two_le (hr n)) (hsum.mul_left 2)
  refine ⟨fun n => (fun x : CircleT => (2 : ℕ) • x) '' U n, fun n => 2 * r n,
    fun n => by linarith [hr n], ?_, ?_, hsum2, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨n, hxn⟩
    exact Set.mem_iUnion.mpr ⟨n, x, hxn, rfl⟩
  · rintro n _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hlip := lipschitzWith_two_nsmul.dist_le_mul x y
    have hxy := hdiam n x hx y hy
    simpa using hlip.trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  · have hle : ∑' n, logGauge (2 * r n) ≤ ∑' n, 2 * logGauge (r n) :=
      Summable.tsum_le_tsum (fun n => logGauge_mul_two_le (hr n)) hsum2 (hsum.mul_left 2)
    rw [tsum_mul_left] at hle
    linarith

/-- **Explicit positive logarithmic-gauge covering lower bound for two-scale sets:**
Let `d, e ≥ 2` be coprime and `B ⊆ 𝕋` be nonempty closed with `d⁻¹ B ⊆ B ∪ e⁻¹ B`.
Then every countable cover `B ⊆ ⋃ n, U n` with `diam(U n) ≤ r n` (`r n ≥ 0`) obeys
`1 / (2 * d * (1 + 1 / log d)) ≤ ∑' n, logGauge (r n)`. -/
theorem twoScale_logGauge_cover_lower_bound {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    {U : ℕ → Set CircleT} {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hcov : B ⊆ ⋃ n, U n) (hdiam : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, dist x y ≤ r n)
    (hsum : Summable (fun n => logGauge (r n))) :
    (2 * (d : ℝ) * (1 + 1 / Real.log (d : ℝ)))⁻¹ ≤ ∑' n, logGauge (r n) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set C : ℝ := 2 * (d : ℝ) * (1 + 1 / Real.log (d : ℝ))
  have hC_pos : 0 < C := by positivity
  suffices hforall : ∀ ε : ℝ, 0 < ε → (1 : ℝ) ≤ C * (∑' n, logGauge (r n) + ε) by
    have h1 : (1 : ℝ) ≤ C * ∑' n, logGauge (r n) := by
      by_contra hlt
      push Not at hlt
      have hgap : 0 < (1 - C * ∑' n, logGauge (r n)) / (2 * C) := by positivity
      have := hforall _ hgap
      have hne : C ≠ 0 := hC_pos.ne'
      have hmul : C * (∑' n, logGauge (r n) + (1 - C * ∑' n, logGauge (r n)) / (2 * C)) =
          (1 + C * ∑' n, logGauge (r n)) / 2 := by field_simp [hne]; ring
      linarith
    rw [inv_le_iff_one_le_mul₀' hC_pos]
    exact h1
  intro ε hε
  have hδ_ex : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ logGauge δ < ε / (2 : ℝ) ^ (n + 2) := by
    intro n
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp logGauge_tendsto_zero
      (ε / (2 : ℝ) ^ (n + 2)) (by positivity)
    refine ⟨η / 2, by linarith, ?_⟩
    have h1 := hη (x := η / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (logGauge_nonneg _)] at h1
  choose δ hδ_pos hδ_lg using hδ_ex
  let ρ (n : ℕ) : ℝ := r n + δ n
  have hρ_pos : ∀ n, 0 < ρ n := fun n => add_pos_of_nonneg_of_pos (hr n) (hδ_pos n)
  let V (n : ℕ) : Set CircleT :=
    if h : (U n).Nonempty then Metric.ball h.some (ρ n) else ∅
  have hV_open : ∀ n, IsOpen (V n) := fun n => by
    dsimp [V]; split_ifs; exact Metric.isOpen_ball; exact isOpen_empty
  have hU_sub_V : ∀ n, U n ⊆ V n := by
    intro n x hx
    have hne : (U n).Nonempty := ⟨x, hx⟩
    simp only [V, hne, ↓reduceDIte, Metric.mem_ball]
    have hdist := hdiam n x hx hne.some hne.some_mem
    linarith [hδ_pos n]
  obtain ⟨s, hs_cov⟩ := hBclosed.isCompact.elim_finite_subcover V hV_open
    (hcov.trans (Set.iUnion_mono hU_sub_V))
  let m (n : ℕ) : ℕ :=
    if h : 2 * ρ n < 1 then Nat.floor (-Real.log (2 * ρ n) / Real.log d) else 0
  have hdiam_V : ∀ n ∈ s, ∀ x ∈ V n, ∀ y ∈ V n, dist x y < ((d : ℝ) ^ m n)⁻¹ := by
    intro n _ x hx y hy
    by_cases hne : (U n).Nonempty
    · simp only [V, hne, ↓reduceDIte, Metric.mem_ball] at hx hy
      have hxy : dist x y < 2 * ρ n := by
        calc dist x y ≤ dist x hne.some + dist hne.some y := dist_triangle x hne.some y
          _ = dist x hne.some + dist y hne.some := by rw [dist_comm hne.some y]
          _ < ρ n + ρ n := add_lt_add hx hy
          _ = 2 * ρ n := by ring
      by_cases hlt1 : 2 * ρ n < 1
      · have hm_le : (m n : ℝ) ≤ -Real.log (2 * ρ n) / Real.log d := by
          simp only [m, hlt1, ↓reduceDIte]
          exact Nat.floor_le
            (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hρ_pos n]) hlt1.le))
              hlogd_pos.le)
        have hlog_le : (m n : ℝ) * Real.log d ≤ -Real.log (2 * ρ n) :=
          (le_div_iff₀ hlogd_pos).mp hm_le
        have hpow_le : (d : ℝ) ^ m n ≤ (2 * ρ n)⁻¹ := by
          rw [← Real.exp_log (pow_pos hd_pos (m n)), Real.log_pow,
            ← Real.exp_log (inv_pos.mpr (by linarith [hρ_pos n])), Real.log_inv]
          exact Real.exp_le_exp.mpr hlog_le
        have hinv_ge : 2 * ρ n ≤ ((d : ℝ) ^ m n)⁻¹ := by
          rw [le_inv_comm₀ (by linarith [hρ_pos n]) (pow_pos hd_pos (m n))]
          exact hpow_le
        exact hxy.trans_le hinv_ge
      · simp only [m, hlt1, ↓reduceDIte, pow_zero, inv_one]
        have hle_half : dist x y ≤ 1 / 2 := by
          rw [dist_eq_norm]
          simpa using @AddCircle.norm_le_half_period (1 : ℝ) (x - y) one_ne_zero
        linarith
    · simp [V, hne] at hx
  have hcov_bound := twoScale_covering_bound hd hcop hBne hB s V m hs_cov hdiam_V
  have hterm_le : ∀ n ∈ s, ((m n : ℝ) + 1) * ((d : ℝ) ^ m n)⁻¹ ≤ C * logGauge (ρ n) := by
    intro n _
    by_cases hlt1 : 2 * ρ n < 1
    · have hρ1 : ρ n ≤ 1 := by linarith [hρ_pos n]
      have hm_le : (m n : ℝ) ≤ -Real.log (2 * ρ n) / Real.log d := by
        simp only [m, hlt1, ↓reduceDIte]
        exact Nat.floor_le
          (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hρ_pos n]) hlt1.le))
            hlogd_pos.le)
      have hgt : -Real.log (2 * ρ n) / Real.log d < (m n : ℝ) + 1 := by
        simp only [m, hlt1, ↓reduceDIte]
        exact Nat.lt_floor_add_one _
      have hinv_le : ((d : ℝ) ^ m n)⁻¹ ≤ 2 * (d : ℝ) * ρ n := by
        have hlog_lt : -Real.log (2 * ρ n) < ((m n : ℝ) + 1) * Real.log d :=
          (div_lt_iff₀ hlogd_pos).mp hgt
        have hinv_lt : (2 * ρ n)⁻¹ < (d : ℝ) ^ (m n + 1) := by
          rw [← Real.exp_log (inv_pos.mpr (by linarith [hρ_pos n])), Real.log_inv,
            ← Real.exp_log (pow_pos hd_pos (m n + 1)), Real.log_pow]
          push_cast
          exact Real.exp_lt_exp.mpr hlog_lt
        have hle : ((d : ℝ) ^ (m n + 1))⁻¹ ≤ 2 * ρ n := by
          rw [inv_le_comm₀ (pow_pos hd_pos (m n + 1)) (by linarith [hρ_pos n])]
          exact hinv_lt.le
        rw [pow_succ, mul_inv] at hle
        have h2 := mul_le_mul_of_nonneg_right hle hd_pos.le
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        calc ((d : ℝ) ^ m n)⁻¹ = ((d : ℝ) ^ m n)⁻¹ * (d : ℝ)⁻¹ * (d : ℝ) := by field_simp [hd_ne]
          _ ≤ (2 * ρ n) * (d : ℝ) := h2
          _ = 2 * (d : ℝ) * ρ n := by ring
      have hneg_log : -Real.log (2 * ρ n) ≤ Real.log (1 / ρ n) := by
        rw [Real.log_div one_ne_zero (hρ_pos n).ne', Real.log_one, zero_sub]
        have : Real.log (ρ n) ≤ Real.log (2 * ρ n) :=
          Real.log_le_log (hρ_pos n) (by linarith [hρ_pos n])
        linarith
      have hlog_nn : 0 ≤ Real.log (1 / ρ n) := Real.log_nonneg ((one_le_div (hρ_pos n)).mpr hρ1)
      have hm1_le : (m n : ℝ) + 1 ≤ (1 + 1 / Real.log d) * (1 + Real.log (1 / ρ n)) := by
        have h1 : (m n : ℝ) ≤ (1 / Real.log d) * Real.log (1 / ρ n) := by
          rw [one_div_mul_eq_div]
          exact hm_le.trans (div_le_div_of_nonneg_right hneg_log hlogd_pos.le)
        nlinarith [div_pos one_pos hlogd_pos]
      rw [logGauge_of_pos_le_one (hρ_pos n) hρ1]
      dsimp [C]
      calc ((m n : ℝ) + 1) * ((d : ℝ) ^ m n)⁻¹
          ≤ ((1 + 1 / Real.log d) * (1 + Real.log (1 / ρ n))) * (2 * (d : ℝ) * ρ n) :=
            mul_le_mul hm1_le hinv_le (by positivity) (mul_nonneg (by positivity) (by linarith))
        _ = 2 * (d : ℝ) * (1 + 1 / Real.log d) * (ρ n * (1 + Real.log (1 / ρ n))) := by ring
    · push Not at hlt1
      simp only [m, show ¬ (2 * ρ n < 1) by linarith, ↓reduceDIte, Nat.cast_zero, zero_add,
        pow_zero, inv_one, mul_one]
      have h1 : (1 : ℝ) ≤ 2 * ρ n := hlt1
      have h2 : ρ n ≤ logGauge (ρ n) := le_logGauge (hρ_pos n).le
      dsimp [C]
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h3 : (1 : ℝ) ≤ 1 + 1 / Real.log d := by linarith [div_pos one_pos hlogd_pos]
      nlinarith
  have hgeom_sum : ∑ n ∈ s, logGauge (δ n) ≤ ε / 2 := by
    have hgeom : Summable (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) := by
      have h1 : Summable (fun n : ℕ => (ε / 4) * ((1 / 2 : ℝ) ^ n)) :=
        summable_geometric_two.mul_left (ε / 4)
      refine h1.congr fun n => ?_
      rw [pow_add, one_div, inv_pow]; ring
    have htsum_eq : ∑' n : ℕ, ε / (2 : ℝ) ^ (n + 2) = ε / 2 := by
      have h1 : (fun n : ℕ => ε / (2 : ℝ) ^ (n + 2)) = fun n => (ε / 4) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_add, one_div, inv_pow]; ring
      rw [h1, tsum_mul_left, tsum_geometric_two]; ring
    calc ∑ n ∈ s, logGauge (δ n)
        ≤ ∑ n ∈ s, ε / (2 : ℝ) ^ (n + 2) := Finset.sum_le_sum fun n _ => (hδ_lg n).le
      _ ≤ ∑' n : ℕ, ε / (2 : ℝ) ^ (n + 2) := hgeom.sum_le_tsum s (fun _ _ => by positivity)
      _ = ε / 2 := htsum_eq
  have hρ_sum : ∑ n ∈ s, logGauge (ρ n) ≤ ∑' n, logGauge (r n) + ε := by
    calc ∑ n ∈ s, logGauge (ρ n)
        ≤ ∑ n ∈ s, (logGauge (r n) + logGauge (δ n)) :=
          Finset.sum_le_sum fun n _ => logGauge_add_le (hr n) (hδ_pos n).le
      _ = (∑ n ∈ s, logGauge (r n)) + ∑ n ∈ s, logGauge (δ n) := Finset.sum_add_distrib
      _ ≤ (∑' n, logGauge (r n)) + ε / 2 :=
          add_le_add (hsum.sum_le_tsum s (fun _ _ => logGauge_nonneg _)) hgeom_sum
      _ ≤ (∑' n, logGauge (r n)) + ε := by linarith
  calc (1 : ℝ)
      ≤ ∑ n ∈ s, ((m n : ℝ) + 1) * ((d : ℝ) ^ m n)⁻¹ := hcov_bound
    _ ≤ ∑ n ∈ s, C * logGauge (ρ n) := Finset.sum_le_sum hterm_le
    _ = C * ∑ n ∈ s, logGauge (ρ n) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (∑' n, logGauge (r n) + ε) := mul_le_mul_of_nonneg_left hρ_sum hC_pos.le

/-- **Strict positivity of logarithmic-gauge content for two-scale sets:**
Every nonempty closed `B ⊆ 𝕋` obeying `d⁻¹ B ⊆ B ∪ e⁻¹ B` (`Nat.Coprime d e`, `d ≥ 2`)
satisfies `¬ IsLogGaugeNull B`. -/
theorem not_isLogGaugeNull_of_twoScale {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    ¬ IsLogGaugeNull B := by
  intro hnull
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set c₀ : ℝ := (2 * (d : ℝ) * (1 + 1 / Real.log (d : ℝ)))⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨U, r, hr, hcov, hdiam, hsum, hlt⟩ := hnull c₀ hc₀_pos
  have hlb := twoScale_logGauge_cover_lower_bound hd hcop hBclosed hBne hB hr hcov hdiam hsum
  linarith

/-- Every nonempty closed `AntipodalFree` five-slot survivor has positive `logGauge`-content. -/
theorem not_isLogGaugeNull_of_antipodalFree {K : Set CircleT} (hK : IsClosed K)
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) (haf : AntipodalFree K) :
    ¬ IsLogGaugeNull K := by
  intro hnull
  have hBnull := isLogGaugeNull_image_two_nsmul hnull
  have hBclosed : IsClosed ((fun x : CircleT => (2 : ℕ) • x) '' K) :=
    (hK.isCompact.image lipschitzWith_two_nsmul.continuous).isClosed
  have hBne : ((fun x : CircleT => (2 : ℕ) • x) '' K).Nonempty := hKne.image _
  have hB := twoScale_of_antipodalFree hsurv haf
  exact not_isLogGaugeNull_of_twoScale (d := 3) (e := 2) (by decide) (by decide)
    hBclosed hBne hB hBnull

/-- Every nonempty closed `Symmetric` five-slot survivor has positive `logGauge`-content. -/
theorem not_isLogGaugeNull_of_symmetric {K : Set CircleT} (hK : IsClosed K)
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) (hsym : Symmetric K) :
    ¬ IsLogGaugeNull K := by
  intro hnull
  have hBnull := isLogGaugeNull_image_two_nsmul hnull
  have hBclosed : IsClosed ((fun x : CircleT => (2 : ℕ) • x) '' K) :=
    (hK.isCompact.image lipschitzWith_two_nsmul.continuous).isClosed
  have hBne : ((fun x : CircleT => (2 : ℕ) • x) '' K).Nonempty := hKne.image _
  have hB := twoScale_of_symmetric hsurv hsym
  exact not_isLogGaugeNull_of_twoScale (d := 2) (e := 3) (by decide) (by decide)
    hBclosed hBne hB hBnull

/-! ## Section 3: Unconditional Ahern–Shapiro theorem and Beurling–Carleson exclusion -/

/-- Classical Beurling–Carleson set on `𝕋 = ℝ/ℤ`: a closed set `E ⊆ 𝕋` which (after optional
rotation by `x₀ ∈ 𝕋`) lifts to `[0, 1]` with complement decomposing as pairwise disjoint open
intervals `(a_k, b_k) ⊆ (0, 1)` of total length `∑' k, (b_k - a_k) = 1` (Lebesgue-null)
satisfying the Carleson entropy condition `∑' k, logGauge (b_k - a_k) < ∞`. -/
def IsBeurlingCarleson (E : Set CircleT) : Prop :=
  IsClosed E ∧
  ∃ (x₀ : CircleT) (a b : ℕ → ℝ),
    (∀ k, 0 ≤ a k ∧ a k ≤ b k ∧ b k ≤ 1) ∧
    (Pairwise fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (t : CircleT) + x₀ ∈ E → ∀ k, t ∉ Set.Ioo (a k) (b k)) ∧
    HasSum (fun k => b k - a k) 1 ∧
    Summable (fun k => logGauge (b k - a k))

/-- Auxiliary finite-interval removal lemma with strict separation `p.2 < q.1`. -/
lemma complement_of_finset_Ioo (a b : ℕ → ℝ) (N : ℕ)
    (hbounds : ∀ k, 0 ≤ a k ∧ a k ≤ b k ∧ b k ≤ 1)
    (hdisj : Pairwise fun i j => Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) :
    ∃ (L : List (ℝ × ℝ)),
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (L.Pairwise fun p q => p.2 < q.1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ k < N, t ∉ Set.Ioo (a k) (b k)) →
        ∃ p ∈ L, t ∈ Set.Icc p.1 p.2) ∧
      (L.map fun p => p.2 - p.1).sum = 1 - ∑ k ∈ Finset.range N, (b k - a k) := by
  induction N with
  | zero =>
    refine ⟨[(0, 1)], ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; norm_num
    · simp
    · intro t ht _; exact ⟨(0, 1), by simp, ht⟩
    · simp
  | succ N ih =>
    obtain ⟨L, hLb, hLpw, hLcov, hLsum⟩ := ih
    by_cases heq : a N = b N
    · refine ⟨L, hLb, hLpw, ?_, ?_⟩
      · intro t ht hnot
        exact hLcov t ht fun k hk => hnot k (Nat.lt_succ_of_lt hk)
      · rw [Finset.sum_range_succ, heq, sub_self, add_zero]; exact hLsum
    · have hab : a N < b N := lt_of_le_of_ne (hbounds N).2.1 heq
      let cut (p : ℝ × ℝ) : List (ℝ × ℝ) :=
        if p.2 ≤ a N ∨ b N ≤ p.1 then [p]
        else if p.1 ≤ a N then
          if b N ≤ p.2 then [(p.1, a N), (b N, p.2)] else [(p.1, a N)]
        else
          if b N ≤ p.2 then [(b N, p.2)] else []
      let L' : List (ℝ × ℝ) := L.flatMap cut
      have hcut_len : ∀ p : ℝ × ℝ, p.1 ≤ p.2 →
          ((cut p).map fun q => q.2 - q.1).sum =
            (p.2 - p.1) - max 0 (min p.2 (b N) - max p.1 (a N)) := by
        intro p hp
        dsimp [cut]
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h1 | h1
          · have : min p.2 (b N) - max p.1 (a N) ≤ 0 := by
              have := min_le_left p.2 (b N); have := le_max_right p.1 (a N); linarith
            simp [max_eq_left this]
          · have : min p.2 (b N) - max p.1 (a N) ≤ 0 := by
              have := min_le_right p.2 (b N); have := le_max_left p.1 (a N); linarith
            simp [max_eq_left this]
        · rw [min_eq_right h3, max_eq_right h2]
          have : 0 ≤ b N - a N := by linarith
          simp [max_eq_right this]; ring
        · push Not at h1 h3
          rw [min_eq_left h3.le, max_eq_right h2]
          have : 0 ≤ p.2 - a N := by linarith
          simp [max_eq_right this]
        · push Not at h1 h2
          rw [min_eq_right h4, max_eq_left h2.le]
          have : 0 ≤ b N - p.1 := by linarith
          simp [max_eq_right this]
        · push Not at h1 h2 h4
          rw [min_eq_left h4.le, max_eq_left h2.le]
          have : 0 ≤ p.2 - p.1 := by linarith
          simp [max_eq_right this]
      have hoverlap_sum : ∀ (M : List (ℝ × ℝ)) (x y : ℝ), x ≤ y →
          (∀ p ∈ M, p.1 ≤ p.2) →
          (M.Pairwise fun p q => p.2 ≤ q.1) →
          (∀ t ∈ Set.Ioo x y, ∃ p ∈ M, t ∈ Set.Icc p.1 p.2) →
          (M.map fun p => max 0 (min p.2 y - max p.1 x)).sum = y - x := by
        intro M
        induction M with
        | nil =>
          intro x y hxy _ _ hcovM
          by_contra hne
          have hlt : x < y := lt_of_le_of_ne hxy (fun h => hne (by simp [h]))
          obtain ⟨p, hp, _⟩ := hcovM ((x + y) / 2) ⟨by linarith, by linarith⟩
          exact List.not_mem_nil hp
        | cons p M ihM =>
          intro x y hxy hMb hMpw hcovM
          by_cases hxy_eq : x = y
          · subst hxy_eq
            rw [sub_self]
            apply List.sum_eq_zero
            intro v hv
            rcases List.mem_map.mp hv with ⟨q, _, rfl⟩
            apply max_eq_left
            have := min_le_right q.2 x; have := le_max_right q.1 x; linarith
          have hxy_lt : x < y := lt_of_le_of_ne hxy hxy_eq
          simp only [List.map_cons, List.sum_cons]
          have hM_le : ∀ q ∈ M, q.1 ≤ q.2 := fun q hq => hMb q (by simp [hq])
          have hM_pw : M.Pairwise fun q₁ q₂ => q₁.2 ≤ q₂.1 := (List.pairwise_cons.mp hMpw).2
          have hp_le_all : ∀ q ∈ M, p.2 ≤ q.1 := (List.pairwise_cons.mp hMpw).1
          by_cases hpx : p.2 ≤ x
          · have hzero : max 0 (min p.2 y - max p.1 x) = 0 := by
              apply max_eq_left
              have := min_le_left p.2 y; have := le_max_right p.1 x; linarith
            rw [hzero, zero_add]
            refine ihM x y hxy hM_le hM_pw fun t ht => ?_
            obtain ⟨q, hq, htq⟩ := hcovM t ht
            rcases List.mem_cons.mp hq with hqp | hqM
            · rw [hqp] at htq; linarith [ht.1, htq.2]
            · exact ⟨q, hqM, htq⟩
          · push Not at hpx
            have hp1_le : p.1 ≤ x := by
              by_contra hgt
              push Not at hgt
              have hm_lt : x < min p.1 y := lt_min hgt hxy_lt
              have hmid : (x + min p.1 y) / 2 ∈ Set.Ioo x y :=
                ⟨by linarith, by linarith [min_le_right p.1 y]⟩
              obtain ⟨q, hq, htq⟩ := hcovM _ hmid
              rcases List.mem_cons.mp hq with hqp | hqM
              · rw [hqp] at htq; linarith [htq.1, min_le_left p.1 y]
              · have hp_le := hMb p (by simp)
                have := hp_le_all q hqM
                linarith [htq.1, min_le_left p.1 y]
            by_cases hpy : y ≤ p.2
            · have hrest : (M.map fun q => max 0 (min q.2 y - max q.1 x)).sum = 0 := by
                apply List.sum_eq_zero
                intro v hv
                rcases List.mem_map.mp hv with ⟨q, hqM, rfl⟩
                apply max_eq_left
                have h1 : y ≤ q.1 := hpy.trans (hp_le_all q hqM)
                have h2 : min q.2 y ≤ y := min_le_right _ _
                have h3 : q.1 ≤ max q.1 x := le_max_left _ _
                linarith
              rw [hrest, add_zero, min_eq_right hpy, max_eq_right hp1_le, max_eq_right (by linarith)]
            · push Not at hpy
              have hhead : max 0 (min p.2 y - max p.1 x) = p.2 - x := by
                rw [min_eq_left hpy.le, max_eq_right hp1_le, max_eq_right (by linarith)]
              have htail := ihM p.2 y hpy.le hM_le hM_pw fun t ht => by
                obtain ⟨q, hq, htq⟩ := hcovM t ⟨lt_trans hpx ht.1, ht.2⟩
                rcases List.mem_cons.mp hq with hqp | hqM
                · rw [hqp] at htq; linarith [ht.1, htq.2]
                · exact ⟨q, hqM, htq⟩
              have hmap_eq : (M.map fun q => max 0 (min q.2 y - max q.1 x)) =
                  (M.map fun q => max 0 (min q.2 y - max q.1 p.2)) := by
                refine List.map_congr_left fun q hqM => ?_
                have hq_ge : p.2 ≤ q.1 := hp_le_all q hqM
                rw [max_eq_left (hpx.le.trans hq_ge), max_eq_left hq_ge]
              rw [hhead, hmap_eq, htail]; ring
      have hcov_N : ∀ t ∈ Set.Ioo (a N) (b N), ∃ p ∈ L, t ∈ Set.Icc p.1 p.2 := by
        intro t ht
        refine hLcov t ⟨le_trans (hbounds N).1 ht.1.le, le_trans ht.2.le (hbounds N).2.2⟩ ?_
        intro k hk hmem
        exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hk)) hmem ht
      have hsum_ov := hoverlap_sum L (a N) (b N) hab.le (fun p hp => (hLb p hp).2.1)
        (hLpw.imp fun h => h.le) hcov_N
      refine ⟨L', ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_flatMap.mp hq with ⟨p, hpL, hqp⟩
        have hpb := hLb p hpL
        have hNb := hbounds N
        dsimp [cut] at hqp
        split_ifs at hqp with h1 h2 h3 h4 <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
        · subst hqp; exact hpb
        · rcases hqp with rfl | rfl
          · exact ⟨hpb.1, h2, hNb.2.1.trans hNb.2.2⟩
          · exact ⟨hNb.1.trans hNb.2.1, h3, hpb.2.2⟩
        · subst hqp; exact ⟨hpb.1, h2, hNb.2.1.trans hNb.2.2⟩
        · subst hqp; exact ⟨hNb.1.trans hNb.2.1, h4, hpb.2.2⟩
      · have hcut_pw : ∀ p ∈ L, (cut p).Pairwise fun q₁ q₂ => q₁.2 < q₂.1 := by
          intro p _
          dsimp [cut]
          split_ifs <;> simp [hab]
        have hcut_range : ∀ p ∈ L, ∀ q ∈ cut p, p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
          intro p hpL q hq
          have hpb := hLb p hpL
          dsimp [cut] at hq
          split_ifs at hq with h1 h2 h3 h4 <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          · subst hq; exact ⟨le_rfl, le_rfl⟩
          · rcases hq with rfl | rfl
            · exact ⟨le_rfl, by linarith⟩
            · exact ⟨by linarith, le_rfl⟩
          · push Not at h1 h3; subst hq; exact ⟨le_rfl, by linarith⟩
          · push Not at h1 h2; subst hq; exact ⟨by linarith, le_rfl⟩
        rw [List.pairwise_flatMap]
        refine ⟨hcut_pw, hLpw.imp_of_mem fun {p₁ p₂} hp₁ hp₂ h12 q₁ hq₁ q₂ hq₂ => ?_⟩
        exact lt_of_le_of_lt (hcut_range p₁ hp₁ q₁ hq₁).2
          (lt_of_lt_of_le h12 (hcut_range p₂ hp₂ q₂ hq₂).1)
      · intro t ht hnot
        obtain ⟨p, hpL, htp⟩ := hLcov t ht fun k hk => hnot k (Nat.lt_succ_of_lt hk)
        have htN : t ≤ a N ∨ b N ≤ t := by
          by_contra h; push Not at h; exact hnot N (Nat.lt_succ_self N) h
        have hmem_cut : ∃ q ∈ cut p, t ∈ Set.Icc q.1 q.2 := by
          dsimp [cut]
          split_ifs with h1 h2 h3 h4
          · exact ⟨p, by simp, htp⟩
          · rcases htN with hle | hge
            · exact ⟨(p.1, a N), by simp, htp.1, hle⟩
            · exact ⟨(b N, p.2), by simp, hge, htp.2⟩
          · push Not at h1 h3
            rcases htN with hle | hge
            · exact ⟨(p.1, a N), by simp, htp.1, hle⟩
            · linarith [htp.2]
          · push Not at h1 h2
            rcases htN with hle | hge
            · linarith [htp.1]
            · exact ⟨(b N, p.2), by simp, hge, htp.2⟩
          · push Not at h1 h2 h4
            rcases htN with hle | hge <;> linarith [htp.1, htp.2]
        obtain ⟨q, hq, htq⟩ := hmem_cut
        exact ⟨q, List.mem_flatMap.mpr ⟨p, hpL, hq⟩, htq⟩
      · have hflat : (L'.map fun q => q.2 - q.1).sum =
            (L.map fun p => (p.2 - p.1) - max 0 (min p.2 (b N) - max p.1 (a N))).sum := by
          dsimp [L']
          have hgen : ∀ M : List (ℝ × ℝ), (∀ p ∈ M, p.1 ≤ p.2) →
              ((M.flatMap cut).map fun q => q.2 - q.1).sum =
              (M.map fun p => (p.2 - p.1) - max 0 (min p.2 (b N) - max p.1 (a N))).sum := by
            intro M hM
            induction M with
            | nil => simp
            | cons p M ihM =>
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
              rw [hcut_len p (hM p (by simp)), ihM (fun q hq => hM q (by simp [hq]))]
          exact hgen L (fun p hp => (hLb p hp).2.1)
        have hsub_sum : ∀ M : List (ℝ × ℝ), ∀ f g : ℝ × ℝ → ℝ,
            (M.map fun p => f p - g p).sum = (M.map f).sum - (M.map g).sum := by
          intro M f g
          induction M with
          | nil => simp
          | cons p M ihM => simp [ihM]; ring
        rw [hflat, hsub_sum, hLsum, hsum_ov, Finset.sum_range_succ]
        ring

/-- Any finite pairwise-disjoint collection of open subintervals of `[c, d]` has total length `≤ d - c`. -/
lemma sum_disjoint_Ioo_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {c d : ℝ} (hcd : c ≤ d)
    (hsub : ∀ k ∈ s, a k ≤ b k ∧ (a k < b k → c ≤ a k ∧ b k ≤ d))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun k => Set.Ioo (a k) (b k))) :
    ∑ k ∈ s, (b k - a k) ≤ d - c := by
  generalize hn : s.card = n
  induction n generalizing s c d with
  | zero =>
    rw [Finset.card_eq_zero] at hn; subst hn; simp; linarith
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k₀, hk₀, hk₀_min⟩ := s.exists_min_image a hne
    have hcard_er : (s.erase k₀).card = n := by
      rw [Finset.card_erase_of_mem hk₀, hn]; omega
    by_cases hdeg : a k₀ = b k₀
    · rw [← Finset.add_sum_erase s _ hk₀, hdeg, sub_self, zero_add]
      refine ih (s.erase k₀) hcd (fun k hk => hsub k (Finset.mem_of_mem_erase hk))
        (hdisj.subset (Finset.erase_subset k₀ s)) hcard_er
    · have hk₀_lt : a k₀ < b k₀ := lt_of_le_of_ne (hsub k₀ hk₀).1 hdeg
      have hk₀_cd : c ≤ a k₀ ∧ b k₀ ≤ d := (hsub k₀ hk₀).2 hk₀_lt
      rw [← Finset.add_sum_erase s _ hk₀]
      have hrest : ∑ k ∈ s.erase k₀, (b k - a k) ≤ d - b k₀ := by
        refine ih (s.erase k₀) hk₀_cd.2 ?_
          (hdisj.subset (Finset.erase_subset k₀ s)) hcard_er
        intro k hk
        have hks : k ∈ s := Finset.mem_of_mem_erase hk
        have hne_k : k ≠ k₀ := Finset.ne_of_mem_erase hk
        refine ⟨(hsub k hks).1, fun hk_lt => ⟨?_, ((hsub k hks).2 hk_lt).2⟩⟩
        have ha_ge : a k₀ ≤ a k := hk₀_min k hks
        by_contra hlt_bk
        push Not at hlt_bk
        have hmid_lt : a k < min (b k₀) (b k) := lt_min hlt_bk hk_lt
        have hmid : (a k + min (b k₀) (b k)) / 2 ∈
            Set.Ioo (a k₀) (b k₀) ∩ Set.Ioo (a k) (b k) := by
          refine ⟨⟨by linarith, by linarith [min_le_left (b k₀) (b k)]⟩,
            ⟨by linarith, by linarith [min_le_right (b k₀) (b k)]⟩⟩
        exact Set.disjoint_left.mp (hdisj hk₀ hks hne_k.symm) hmid.1 hmid.2
      linarith

/-- **Unconditional Ahern–Shapiro theorem (`IsBeurlingCarleson E → IsLogGaugeNull E`):**
Every Beurling–Carleson set on `𝕋` has zero logarithmic-gauge Hausdorff content. -/
theorem isLogGaugeNull_of_beurlingCarleson {E : Set CircleT} (hBC : IsBeurlingCarleson E) :
    IsLogGaugeNull E := by
  obtain ⟨_, x₀, a, b, hbounds, hdisj, hmiss, hlen_sum, hlg_sum⟩ := hBC
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    ((hasSum_iff_tendsto_nat_of_nonneg (fun k => logGauge_nonneg _) _).mp hlg_sum.hasSum) ε hε
  have htail_lt : (∑' k, logGauge (b k - a k)) - ∑ k ∈ Finset.range N, logGauge (b k - a k) < ε := by
    have h1 := hN N le_rfl
    have hnn : 0 ≤ (∑' k, logGauge (b k - a k)) - ∑ k ∈ Finset.range N, logGauge (b k - a k) :=
      sub_nonneg.mpr (hlg_sum.sum_le_tsum (Finset.range N) fun _ _ => logGauge_nonneg _)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn] at h1
    exact h1
  obtain ⟨L, hLb, hLpw, hLcov, hLsum⟩ := complement_of_finset_Ioo a b N hbounds hdisj
  have hLpw_get : ∀ i j : Fin L.length, i < j → (L[i]).2 < (L[j]).1 := by
    intro i j hij
    exact (List.pairwise_iff_get.mp hLpw) i j hij
  have hL_le : ∀ i : Fin L.length, (L[i]).1 ≤ (L[i]).2 := fun i => (hLb L[i] (List.get_mem L i)).2.1
  -- Every nondegenerate tail interval `(a k, b k)` (`k ≥ N`) lies inside a unique `L[i]`.
  have htail_owner : ∀ k : ℕ, N ≤ k → a k < b k →
      ∃ i : Fin L.length, (L[i]).1 ≤ a k ∧ b k ≤ (L[i]).2 := by
    intro k hk hlt
    have hcov_k : ∀ t ∈ Set.Ioo (a k) (b k), ∃ i : Fin L.length, t ∈ Set.Icc (L[i]).1 (L[i]).2 := by
      intro t ht
      obtain ⟨p, hpL, htp⟩ := hLcov t
        ⟨le_trans (hbounds k).1 ht.1.le, le_trans ht.2.le (hbounds k).2.2⟩
        (fun j hj hmem => Set.disjoint_left.mp (hdisj (by omega : j ≠ k)) hmem ht)
      obtain ⟨i, rfl⟩ := List.get_of_mem hpL
      exact ⟨i, htp⟩
    obtain ⟨i, hmid⟩ := hcov_k ((a k + b k) / 2) ⟨by linarith, by linarith⟩
    refine ⟨i, ?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      by_cases hi0 : i.val = 0
      · have ht_mem : (a k + (L[i]).1) / 2 ∈ Set.Ioo (a k) (b k) :=
          ⟨by linarith, by linarith [hmid.1]⟩
        obtain ⟨j, hj⟩ := hcov_k _ ht_mem
        have hij : i ≤ j := Fin.le_def.mpr (by omega)
        rcases eq_or_lt_of_le hij with rfl | hlt_ij
        · linarith [hj.1]
        · have := hLpw_get i j hlt_ij
          linarith [hL_le i, hj.1]
      · let i' : Fin L.length := ⟨i.val - 1, by omega⟩
        have hi'_lt : i' < i := Fin.lt_def.mpr (by dsimp [i']; omega)
        have hgap : (L[i']).2 < (L[i]).1 := hLpw_get i' i hi'_lt
        let lo := max (a k) (L[i']).2
        have hlo_lt : lo < (L[i]).1 := max_lt hgt hgap
        have ht_mem : (lo + (L[i]).1) / 2 ∈ Set.Ioo (a k) (b k) :=
          ⟨by linarith [le_max_left (a k) (L[i']).2], by linarith [hmid.1]⟩
        obtain ⟨j, hj⟩ := hcov_k _ ht_mem
        by_cases hji : j < i
        · have hji' : j ≤ i' := Fin.le_def.mpr (by dsimp [i']; have := Fin.lt_def.mp hji; omega)
          rcases eq_or_lt_of_le hji' with rfl | hlt_ji'
          · linarith [hj.2, le_max_right (a k) (L[i']).2]
          · have := hLpw_get j i' hlt_ji'
            linarith [hj.2, hL_le i', le_max_right (a k) (L[i']).2]
        · push Not at hji
          rcases eq_or_lt_of_le hji with rfl | hlt_ij
          · linarith [hj.1]
          · have := hLpw_get i j hlt_ij
            linarith [hL_le i, hj.1]
    · by_contra hgt
      push Not at hgt
      by_cases hilast : i.val + 1 = L.length
      · have ht_mem : ((L[i]).2 + b k) / 2 ∈ Set.Ioo (a k) (b k) :=
          ⟨by linarith [hmid.2], by linarith⟩
        obtain ⟨j, hj⟩ := hcov_k _ ht_mem
        have hji : j ≤ i := Fin.le_def.mpr (by have := j.isLt; omega)
        rcases eq_or_lt_of_le hji with rfl | hlt_ji
        · linarith [hj.2]
        · have := hLpw_get j i hlt_ji
          linarith [hL_le i, hj.2]
      · let i' : Fin L.length := ⟨i.val + 1, by have := i.isLt; omega⟩
        have hi_lt' : i < i' := Fin.lt_def.mpr (by dsimp [i']; omega)
        have hgap : (L[i]).2 < (L[i']).1 := hLpw_get i i' hi_lt'
        let hi := min (b k) (L[i']).1
        have hhi_gt : (L[i]).2 < hi := lt_min hgt hgap
        have ht_mem : ((L[i]).2 + hi) / 2 ∈ Set.Ioo (a k) (b k) :=
          ⟨by linarith [hmid.2], by linarith [min_le_left (b k) (L[i']).1]⟩
        obtain ⟨j, hj⟩ := hcov_k _ ht_mem
        by_cases hji : j ≤ i
        · rcases eq_or_lt_of_le hji with rfl | hlt_ji
          · linarith [hj.2]
          · have := hLpw_get j i hlt_ji
            linarith [hL_le i, hj.2]
        · push Not at hji
          have hi'j : i' ≤ j := Fin.le_def.mpr (by dsimp [i']; have := Fin.lt_def.mp hji; omega)
          rcases eq_or_lt_of_le hi'j with rfl | hlt_i'j
          · linarith [hj.1, min_le_right (b k) (L[i']).1]
          · have := hLpw_get i' j hlt_i'j
            linarith [hj.1, hL_le i', min_le_right (b k) (L[i']).1]
  -- Assign every `k` to an owner in `Option (Fin L.length)`.
  let owner (k : ℕ) : Option (Fin L.length) :=
    if h : N ≤ k ∧ a k < b k then some (Classical.choose (htail_owner k h.1 h.2)) else none
  have howner_spec : ∀ k i, owner k = some i →
      N ≤ k ∧ a k < b k ∧ (L[i]).1 ≤ a k ∧ b k ≤ (L[i]).2 := by
    intro k i hown
    by_cases h : N ≤ k ∧ a k < b k
    · dsimp only [owner] at hown
      rw [dif_pos h] at hown
      injection hown with hi
      subst hi
      exact ⟨h.1, h.2, Classical.choose_spec (htail_owner k h.1 h.2)⟩
    · simp [owner, h] at hown
  have hlen_summable : Summable (fun k => b k - a k) := hlen_sum.summable
  have hlen_nn : ∀ k, 0 ≤ b k - a k := fun k => sub_nonneg.mpr (hbounds k).2.1
  -- For each `i : Fin L.length`, the sum of lengths of intervals owned by `i` is `≤ L[i].2 - L[i].1`.
  let len_i (i : Fin L.length) (k : ℕ) : ℝ := if owner k = some i then b k - a k else 0
  have hlen_i_sum : ∀ i : Fin L.length, Summable (len_i i) := fun i =>
    Summable.of_nonneg_of_le (fun k => by dsimp [len_i]; split_ifs; exact hlen_nn k; exact le_rfl)
      (fun k => by dsimp [len_i]; split_ifs; exact le_rfl; exact hlen_nn k) hlen_summable
  have hlen_i_le : ∀ i : Fin L.length, ∑' k, len_i i k ≤ (L[i]).2 - (L[i]).1 := by
    intro i
    refine (hlen_i_sum i).tsum_le_of_sum_le fun s => ?_
    have hfilt : ∑ k ∈ s, len_i i k = ∑ k ∈ s.filter (fun k => owner k = some i), (b k - a k) := by
      dsimp [len_i]; rw [Finset.sum_filter]
    rw [hfilt]
    refine sum_disjoint_Ioo_le _ a b (hL_le i) (fun k hk => ?_) (fun k₁ _ k₂ _ hne => hdisj hne)
    have hown := howner_spec k i (Finset.mem_filter.mp hk).2
    exact ⟨hown.2.1.le, fun _ => ⟨hown.2.2.1, hown.2.2.2⟩⟩
  -- Summing over `i : Fin L.length` equals `1 - ∑_{k < N} (b k - a k) = ∑_i (L[i].2 - L[i].1)`!
  have htail_len_eq : ∑ i : Fin L.length, ∑' k, len_i i k =
      ∑ i : Fin L.length, ((L[i]).2 - (L[i]).1) := by
    rw [← Summable.tsum_finsetSum (fun i _ => hlen_i_sum i)]
    have hpt : ∀ k : ℕ, (∑ i : Fin L.length, len_i i k) = if N ≤ k then b k - a k else 0 := by
      intro k
      by_cases h : N ≤ k ∧ a k < b k
      · set i₀ := Classical.choose (htail_owner k h.1 h.2)
        have hown : owner k = some i₀ := by simp [owner, h, i₀]
        have hsum_ite : ∑ i : Fin L.length, len_i i k =
            ∑ i : Fin L.length, if i = i₀ then b k - a k else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [len_i, hown, Option.some.injEq]
          by_cases heq : i = i₀ <;> simp [heq, Ne.symm]
        rw [hsum_ite, Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ i₀), if_pos h.1]
      · have hown : owner k = none := by simp [owner, h]
        have hzero : ∑ i : Fin L.length, len_i i k = 0 := by
          refine Finset.sum_eq_zero fun i _ => by simp [len_i, hown]
        rw [hzero]
        by_cases hkN : N ≤ k
        · have heq : a k = b k := le_antisymm (hbounds k).2.1 (not_lt.mp fun hlt => h ⟨hkN, hlt⟩)
          simp [hkN, heq]
        · simp [hkN]
    simp_rw [hpt]
    have hsplit_len : (∑ k ∈ Finset.range N, (b k - a k)) +
        ∑' k, (if N ≤ k then b k - a k else 0) = 1 := by
      have h1 : ∀ k : ℕ, (b k - a k) =
          (if k < N then b k - a k else 0) + (if N ≤ k then b k - a k else 0) := by
        intro k; by_cases hk : k < N
        · simp [hk, show ¬ N ≤ k by omega]
        · simp [hk, show N ≤ k by omega]
      have hhead_sum : Summable (fun k => if k < N then b k - a k else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
          rw [Finset.mem_range] at hk; simp [hk]
      have htail_sum : Summable (fun k => if N ≤ k then b k - a k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs; exact hlen_nn k; exact le_rfl)
          (fun k => by split_ifs; exact le_rfl; exact hlen_nn k) hlen_summable
      have hhead_eq : ∑' k, (if k < N then b k - a k else 0) = ∑ k ∈ Finset.range N, (b k - a k) := by
        rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by rw [Finset.mem_range] at hk; simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]
      have htot := hlen_sum.tsum_eq
      rw [← hhead_eq, ← hhead_sum.tsum_add htail_sum]
      simpa only [← h1] using htot
    have hLsum_fin : ∑ i : Fin L.length, ((L[i]).2 - (L[i]).1) = (L.map fun p => p.2 - p.1).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_get (by simp) (fun i _ _ => by simp)
    rw [hLsum_fin, hLsum]
    linarith
  -- Equality holds for every `i : Fin L.length`!
  have hlen_i_eq : ∀ i : Fin L.length, (L[i]).2 - (L[i]).1 = ∑' k, len_i i k := by
    intro i
    by_contra hne
    have hlt : ∑' k, len_i i k < (L[i]).2 - (L[i]).1 := lt_of_le_of_ne (hlen_i_le i) (Ne.symm hne)
    have hstrict : ∑ j : Fin L.length, ∑' k, len_i j k <
        ∑ j : Fin L.length, ((L[j]).2 - (L[j]).1) :=
      Finset.sum_lt_sum (fun j _ => hlen_i_le j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  -- Apply `logGauge_tsum_le` to every `i`!
  have hlg_sum_L : ∑ i : Fin L.length, logGauge ((L[i]).2 - (L[i]).1) < ε := by
    have hlg_i_sum : ∀ i : Fin L.length, Summable (fun k => logGauge (len_i i k)) := fun i =>
      Summable.of_nonneg_of_le (fun k => logGauge_nonneg _) (fun k => by
        dsimp [len_i]; split_ifs
        · exact le_rfl
        · rw [logGauge_zero]; exact logGauge_nonneg _) hlg_sum
    have hstep1 : ∑ i : Fin L.length, logGauge ((L[i]).2 - (L[i]).1) ≤
        ∑ i : Fin L.length, ∑' k, logGauge (len_i i k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hlen_i_eq i]
      exact logGauge_tsum_le (fun k => by dsimp [len_i]; split_ifs; exact hlen_nn k; exact le_rfl)
        (hlen_i_sum i) (hlg_i_sum i)
    rw [← Summable.tsum_finsetSum (fun i _ => hlg_i_sum i)] at hstep1
    have hpt_lg : ∀ k : ℕ, (∑ i : Fin L.length, logGauge (len_i i k)) =
        if N ≤ k then logGauge (b k - a k) else 0 := by
      intro k
      by_cases h : N ≤ k ∧ a k < b k
      · set i₀ := Classical.choose (htail_owner k h.1 h.2)
        have hown : owner k = some i₀ := by simp [owner, h, i₀]
        have hsum_ite : ∑ i : Fin L.length, logGauge (len_i i k) =
            ∑ i : Fin L.length, if i = i₀ then logGauge (b k - a k) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [len_i, hown, Option.some.injEq]
          by_cases heq : i = i₀ <;> simp [heq, Ne.symm, logGauge_zero]
        rw [hsum_ite, Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ i₀), if_pos h.1]
      · have hown : owner k = none := by simp [owner, h]
        have hzero : ∑ i : Fin L.length, logGauge (len_i i k) = 0 := by
          refine Finset.sum_eq_zero fun i _ => by simp [len_i, hown, logGauge_zero]
        rw [hzero]
        by_cases hkN : N ≤ k
        · have heq : a k = b k := le_antisymm (hbounds k).2.1 (not_lt.mp fun hlt => h ⟨hkN, hlt⟩)
          simp [hkN, heq, logGauge_zero]
        · simp [hkN]
    simp_rw [hpt_lg] at hstep1
    have htail_lg_eq : ∑' k, (if N ≤ k then logGauge (b k - a k) else 0) =
        (∑' k, logGauge (b k - a k)) - ∑ k ∈ Finset.range N, logGauge (b k - a k) := by
      have h1 : ∀ k : ℕ, logGauge (b k - a k) =
          (if k < N then logGauge (b k - a k) else 0) +
          (if N ≤ k then logGauge (b k - a k) else 0) := by
        intro k; by_cases hk : k < N
        · simp [hk, show ¬ N ≤ k by omega]
        · simp [hk, show N ≤ k by omega]
      have hhead_sum : Summable (fun k => if k < N then logGauge (b k - a k) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N) fun k hk => by
          rw [Finset.mem_range] at hk; simp [hk]
      have htail_sum : Summable (fun k => if N ≤ k then logGauge (b k - a k) else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs; exact logGauge_nonneg _; exact le_rfl)
          (fun k => by split_ifs; exact le_rfl; exact logGauge_nonneg _) hlg_sum
      have hhead_eq : ∑' k, (if k < N then logGauge (b k - a k) else 0) =
          ∑ k ∈ Finset.range N, logGauge (b k - a k) := by
        rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by rw [Finset.mem_range] at hk; simp [hk])]
        exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]
      have hadd := hhead_sum.tsum_add htail_sum
      have htot : ∑' k, logGauge (b k - a k) =
          (∑ k ∈ Finset.range N, logGauge (b k - a k)) +
          ∑' k, (if N ≤ k then logGauge (b k - a k) else 0) := by
        rw [← hhead_eq, ← hadd]
        exact tsum_congr h1
      linarith
    linarith
  -- Project the finite cover `L` onto `CircleT` via `t ↦ (t : CircleT) + x₀`.
  let U (n : ℕ) : Set CircleT :=
    if h : n < L.length then
      (fun t : ℝ => (t : CircleT) + x₀) '' Set.Icc (L[n]).1 (L[n]).2
    else ∅
  let r (n : ℕ) : ℝ :=
    if h : n < L.length then (L[n]).2 - (L[n]).1 else 0
  refine ⟨U, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [r]; split_ifs with h
    · exact sub_nonneg.mpr (hL_le ⟨n, h⟩)
    · exact le_rfl
  · intro y hy
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y - x₀)
    let t₀ : ℝ := Int.fract t
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have ht₀_eq : (t₀ : CircleT) + x₀ = y := by
      have hmk : (t₀ : CircleT) = (t : CircleT) := by
        change QuotientAddGroup.mk t₀ = QuotientAddGroup.mk t
        rw [QuotientAddGroup.eq]
        refine ⟨⌊t⌋, ?_⟩
        change (⌊t⌋ : ℤ) • (1 : ℝ) = -Int.fract t + t; rw [zsmul_eq_mul, mul_one, Int.fract]; ring
      rw [hmk, ht, sub_add_cancel]
    have hnot : ∀ k < N, t₀ ∉ Set.Ioo (a k) (b k) := fun k _ => hmiss t₀ ht₀_mem (by rwa [ht₀_eq]) k
    obtain ⟨p, hpL, htp⟩ := hLcov t₀ ht₀_mem hnot
    obtain ⟨i, rfl⟩ := List.get_of_mem hpL
    refine Set.mem_iUnion.mpr ⟨i.val, ?_⟩
    simp only [U, i.isLt, ↓reduceDIte]
    exact ⟨t₀, htp, ht₀_eq⟩
  · intro n x hx y hy
    by_cases h : n < L.length
    · simp only [U, r, h, ↓reduceDIte] at hx hy ⊢
      rcases hx with ⟨s, hs, rfl⟩
      rcases hy with ⟨t, ht, rfl⟩
      rw [dist_eq_norm, add_sub_add_right_eq_sub]
      have hsub : (s : CircleT) - (t : CircleT) = ((s - t : ℝ) : CircleT) := by
        exact (QuotientAddGroup.mk_sub _ s t).symm
      rw [hsub]
      calc ‖((s - t : ℝ) : CircleT)‖ ≤ |s - t| := norm_mk_le_abs (s - t)
        _ ≤ (L[n]).2 - (L[n]).1 := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    · simp [U, h] at hx
  · refine summable_of_ne_finset_zero (s := Finset.range L.length) fun n hn => ?_
    rw [Finset.mem_range] at hn
    simp [r, hn, logGauge_zero]
  · rw [tsum_eq_sum (s := Finset.range L.length) (fun n hn => by
      rw [Finset.mem_range] at hn; simp [r, hn, logGauge_zero])]
    have hsum_eq : ∑ n ∈ Finset.range L.length, logGauge (r n) =
        ∑ i : Fin L.length, logGauge ((L[i]).2 - (L[i]).1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => logGauge (r n)) L.length]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [r, i.isLt]
    rw [hsum_eq]
    exact hlg_sum_L

/-- **Beurling–Carleson exclusion for two-scale sets:**
No nonempty closed `B ⊆ 𝕋` obeying `d⁻¹ B ⊆ B ∪ e⁻¹ B` (`Nat.Coprime d e`, `d ≥ 2`)
can be covered by any countable union of Beurling–Carleson sets. -/
theorem twoScale_not_subset_countable_beurlingCarleson {d e : ℕ} (hd : 2 ≤ d)
    (hcop : Nat.Coprime d e) {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B)
    (E : ℕ → Set CircleT) (hBC : ∀ k, IsBeurlingCarleson (E k)) :
    ¬ (B ⊆ ⋃ k, E k) := by
  intro hsub
  exact not_isLogGaugeNull_of_twoScale hd hcop hBclosed hBne hB
    (isLogGaugeNull_mono hsub (isLogGaugeNull_iUnion fun k => isLogGaugeNull_of_beurlingCarleson (hBC k)))

/-- **Beurling–Carleson exclusion for pure five-slot survivors:**
No nonempty closed `AntipodalFree` or `Symmetric` five-slot survivor `K ⊆ 𝕋`
can be covered by any countable union of Beurling–Carleson sets. -/
theorem pure_fiveSlotSurvivor_not_subset_countable_beurlingCarleson {K : Set CircleT}
    (hK : IsClosed K) (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (hpure : AntipodalFree K ∨ Symmetric K)
    (E : ℕ → Set CircleT) (hBC : ∀ k, IsBeurlingCarleson (E k)) :
    ¬ (K ⊆ ⋃ k, E k) := by
  intro hsub
  have hnull : IsLogGaugeNull K :=
    isLogGaugeNull_mono hsub (isLogGaugeNull_iUnion fun k => isLogGaugeNull_of_beurlingCarleson (hBC k))
  rcases hpure with haf | hsym
  · exact not_isLogGaugeNull_of_antipodalFree hK hKne hsurv haf hnull
  · exact not_isLogGaugeNull_of_symmetric hK hKne hsurv hsym hnull

/-- **Collatz return criterion via Beurling–Carleson singular sets:**
If `(I - Q) f = z^n - z` admits a disk-holomorphic solution whose singular set `K = singularAngles f`
is pure (`AntipodalFree` or `Symmetric`) and contained in a countable union of Beurling–Carleson
sets, then `n` reaches `1` under `Collatz.step`. -/
theorem collatz_reachesOne_of_pure_beurlingCarleson {n : ℕ} (hn : 0 < n)
    {f : ℂ → ℂ} (hf : IsCartierSolution f n)
    (hpure : AntipodalFree (singularAngles f) ∨ Symmetric (singularAngles f))
    (E : ℕ → Set CircleT) (hBC : ∀ k, IsBeurlingCarleson (E k))
    (hsub : singularAngles f ⊆ ⋃ k, E k) :
    ∃ j : ℕ, Collatz.step^[j] n = 1 := by
  have hempty : singularAngles f = ∅ := by
    by_contra hne
    have hKne : (singularAngles f).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    exact pure_fiveSlotSurvivor_not_subset_countable_beurlingCarleson
      (isClosed_singularAngles f) hKne (fiveSlotSurvivor_singularAngles hf) hpure E hBC hsub
  have hiff := (collatz_cartier_tfae hn).out 1 2
  exact hiff.mpr ⟨f, hf, hempty⟩

/-! ## Section 4: Unconditional existence of absolutely normal numbers without invariant measures -/

/-- The `k`-th base-`b` digit of a real number `x`. -/
noncomputable def baseDigit (b : ℕ) (x : ℝ) (k : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ k * x)⌋₊

lemma baseDigit_add_int (b : ℕ) (x : ℝ) (m : ℤ) (k : ℕ) :
    baseDigit b (x + (m : ℝ)) k = baseDigit b x k := by
  unfold baseDigit
  have heq : (b : ℝ) ^ k * (x + (m : ℝ)) = (b : ℝ) ^ k * x + (((b : ℤ) ^ k * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [heq, Int.fract_add_intCast]

/-- Base-`b` digit function descended to `𝕋 = UnitAddCircle`. -/
noncomputable def baseDigitT (b : ℕ) (x : CircleT) (k : ℕ) : ℕ :=
  Quotient.liftOn' x (fun t => baseDigit b t k) (by
    intro t₁ t₂ hrel
    rw [QuotientAddGroup.leftRel_apply] at hrel
    rcases hrel with ⟨m, hm⟩
    have h2 : t₂ = t₁ + (m : ℝ) := by
      have : (m : ℝ) = -t₁ + t₂ := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [h2, baseDigit_add_int])

@[simp] lemma baseDigitT_mk (b : ℕ) (t : ℝ) (k : ℕ) :
    baseDigitT b (t : CircleT) k = baseDigit b t k := rfl

/-- Number of occurrences of a finite word `w : List ℕ` starting at positions `k < N`
in the base-`b` expansion of `x ∈ 𝕋`. -/
noncomputable def blockCount (b : ℕ) (w : List ℕ) (x : CircleT) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k =>
    ∀ j : Fin w.length, baseDigitT b x (k + j.val) = w[j]).card

/-- Normality in base `b ≥ 2`: every nonempty word `w` on `{0, ..., b - 1}` occurs with
asymptotic frequency `b ^ (-w.length)`. -/
def IsNormalInBase (b : ℕ) (x : CircleT) : Prop :=
  ∀ w : List ℕ, 0 < w.length → (∀ d ∈ w, d < b) →
    Filter.Tendsto (fun N : ℕ => (blockCount b w x N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (((b : ℝ) ^ w.length)⁻¹))

/-- Absolute normality on `𝕋`: normal in every integer base `b ≥ 2`. -/
def IsAbsolutelyNormal (x : CircleT) : Prop :=
  ∀ b : ℕ, 2 ≤ b → IsNormalInBase b x

/-- Exact digit readout on a base-`b` cylinder `[u / b^K, (u + 1) / b^K)`. -/
lemma baseDigit_of_cylinder {b K u k : ℕ} (hb : 2 ≤ b) (hk : k < K) {t : ℝ}
    (hlo : (u : ℝ) / (b : ℝ) ^ K ≤ t) (hhi : t < ((u + 1 : ℕ) : ℝ) / (b : ℝ) ^ K) :
    baseDigit b t k = (u / b ^ (K - 1 - k)) % b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hK_eq : K = k + (K - k) := by omega
  have hKm_pos : 0 < K - k := by omega
  have hKm_eq : K - k = 1 + (K - 1 - k) := by omega
  -- Multiply by `b^k`: `u / b^(K-k) ≤ b^k * t < (u + 1) / b^(K-k)`.
  have hmul_lo : (u : ℝ) / (b : ℝ) ^ (K - k) ≤ (b : ℝ) ^ k * t := by
    have h1 := mul_le_mul_of_nonneg_left hlo (pow_pos hb_pos k).le
    refine le_trans ?_ h1
    have hpow : (b : ℝ) ^ K = (b : ℝ) ^ k * (b : ℝ) ^ (K - k) := by
      conv_lhs => rw [hK_eq, pow_add]
    rw [hpow]
    have hne : (b : ℝ) ^ k ≠ 0 := (pow_pos hb_pos k).ne'
    have hne2 : (b : ℝ) ^ (K - k) ≠ 0 := (pow_pos hb_pos (K - k)).ne'
    field_simp [hne, hne2]
    exact le_rfl
  have hmul_hi : (b : ℝ) ^ k * t < ((u + 1 : ℕ) : ℝ) / (b : ℝ) ^ (K - k) := by
    have h1 := mul_lt_mul_of_pos_left hhi (pow_pos hb_pos k)
    refine lt_of_lt_of_le h1 ?_
    have hpow : (b : ℝ) ^ K = (b : ℝ) ^ k * (b : ℝ) ^ (K - k) := by
      conv_lhs => rw [hK_eq, pow_add]
    rw [hpow]
    have hne : (b : ℝ) ^ k ≠ 0 := (pow_pos hb_pos k).ne'
    have hne2 : (b : ℝ) ^ (K - k) ≠ 0 := (pow_pos hb_pos (K - k)).ne'
    field_simp [hne, hne2]
    exact le_rfl
  set D := b ^ (K - k)
  have hD_pos : 0 < D := pow_pos (by omega) (K - k)
  set q := u / D
  set rem := u % D
  have hu_eq : u = q * D + rem := by rw [mul_comm]; exact (Nat.div_add_mod u D).symm
  have hrem_lt : rem < D := Nat.mod_lt u hD_pos
  have hq_lo : (q : ℝ) ≤ (b : ℝ) ^ k * t := by
    refine le_trans ?_ hmul_lo
    rw [le_div_iff₀ (by exact_mod_cast hD_pos)]
    exact_mod_cast (by omega : q * D ≤ u)
  have hq_hi : (b : ℝ) ^ k * t < (q : ℝ) + 1 := by
    refine lt_of_lt_of_le hmul_hi ?_
    rw [div_le_iff₀ (by exact_mod_cast hD_pos)]
    have hnat : u + 1 ≤ (q + 1) * D := by nlinarith
    exact_mod_cast hnat
  have hfloor : ⌊(b : ℝ) ^ k * t⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hq_lo, by exact_mod_cast hq_hi⟩
  -- Hence `Int.fract (b^k * t) = b^k * t - q ∈ [rem / D, (rem + 1) / D)`.
  have hfr_lo : (rem : ℝ) / (D : ℝ) ≤ Int.fract ((b : ℝ) ^ k * t) := by
    rw [Int.fract, hfloor, Int.cast_natCast]
    have : (q : ℝ) + (rem : ℝ) / (D : ℝ) = (u : ℝ) / (D : ℝ) := by
      have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have huR : (u : ℝ) = (q : ℝ) * (D : ℝ) + (rem : ℝ) := by exact_mod_cast hu_eq
      field_simp [hD_ne]; linarith
    have : (u : ℝ) / (D : ℝ) ≤ (b : ℝ) ^ k * t := by simpa [D] using hmul_lo
    linarith
  have hfr_hi : Int.fract ((b : ℝ) ^ k * t) < ((rem + 1 : ℕ) : ℝ) / (D : ℝ) := by
    rw [Int.fract, hfloor, Int.cast_natCast]
    have : (q : ℝ) + ((rem + 1 : ℕ) : ℝ) / (D : ℝ) = ((u + 1 : ℕ) : ℝ) / (D : ℝ) := by
      have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      have huR : ((u + 1 : ℕ) : ℝ) = (q : ℝ) * (D : ℝ) + ((rem + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : u + 1 = q * D + (rem + 1))
      field_simp [hD_ne]; linarith
    have : (b : ℝ) ^ k * t < ((u + 1 : ℕ) : ℝ) / (D : ℝ) := by simpa [D] using hmul_hi
    linarith
  -- Multiply by `b`: `rem / b^(K-1-k) ≤ b * fract < (rem + 1) / b^(K-1-k)`.
  set E := b ^ (K - 1 - k)
  have hE_pos : 0 < E := pow_pos (by omega) (K - 1 - k)
  have hD_eq : D = b * E := by
    dsimp [D, E]
    conv_lhs => rw [hKm_eq, pow_add, pow_one]
  set dig := rem / E
  have hdig_eq : dig = (u / E) % b := by
    dsimp [dig, rem]
    rw [hD_eq]
    have hdiv : u / (b * E) = (u / E) / b := by
      rw [mul_comm, Nat.div_div_eq_div_mul]
    have h1 : u % (b * E) = (u / E % b) * E + u % E := by
      have := Nat.div_add_mod u E
      have := Nat.div_add_mod (u / E) b
      have := Nat.div_add_mod u (b * E)
      have hlt1 : u % E < E := Nat.mod_lt u hE_pos
      have hlt2 : u / E % b < b := Nat.mod_lt _ (by omega)
      nlinarith
    rw [h1, add_comm, Nat.add_mul_div_right _ _ hE_pos, Nat.div_eq_of_lt (Nat.mod_lt u hE_pos), zero_add]
  have hbfr_lo : (dig : ℝ) ≤ (b : ℝ) * Int.fract ((b : ℝ) ^ k * t) := by
    have h1 := mul_le_mul_of_nonneg_left hfr_lo hb_pos.le
    refine le_trans ?_ h1
    rw [hD_eq, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hb_pos.ne', le_div_iff₀ (by exact_mod_cast hE_pos)]
    exact_mod_cast Nat.div_mul_le_self rem E
  have hbfr_hi : (b : ℝ) * Int.fract ((b : ℝ) ^ k * t) < (dig : ℝ) + 1 := by
    have h1 := mul_lt_mul_of_pos_left hfr_hi hb_pos
    refine lt_of_lt_of_le h1 ?_
    rw [hD_eq, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hb_pos.ne', div_le_iff₀ (by exact_mod_cast hE_pos)]
    have hnat : rem + 1 ≤ (dig + 1) * E := by
      have h1 := Nat.div_add_mod rem E
      have h2 := Nat.mod_lt rem hE_pos
      dsimp [dig]; nlinarith
    exact_mod_cast hnat
  unfold baseDigit
  rw [← hdig_eq]
  exact Nat.floor_eq_iff (mul_nonneg hb_pos.le (Int.fract_nonneg _)) |>.mpr ⟨hbfr_lo, hbfr_hi⟩

/-- Elementary quadratic upper bound `exp(u) ≤ 1 + u + u^2` for `|u| ≤ 1`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
  have hle := (le_abs_self (Real.exp u - (1 + u))).trans hb
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [hsq] at hle
  norm_num [Nat.factorial] at hle
  nlinarith [sq_nonneg u]

/-- Single-trial Bernoulli MGF bound: for `0 ≤ p ≤ 1` and `|t| ≤ 1`,
`p * exp(t * (1 - p)) + (1 - p) * exp(-t * p) ≤ exp(t ^ 2)`. -/
lemma bernoulli_mgf_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2) := by
  have hu1 : |t * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    nlinarith [abs_nonneg t]
  have hu2 : |-t * p| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg t]
  have h1 := exp_le_one_add_add_sq hu1
  have h2 := exp_le_one_add_add_sq hu2
  have hcomb : p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤
      1 + t ^ 2 * p * (1 - p) := by
    have ha := mul_le_mul_of_nonneg_left h1 hp0
    have hb := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
    nlinarith
  have hpq : p * (1 - p) ≤ 1 := by nlinarith
  have hle : 1 + t ^ 2 * p * (1 - p) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  exact hcomb.trans (hle.trans (by linarith [Real.add_one_le_exp (t ^ 2)]))

/-- Exact product formula for the exponential moment of independent indicators on `Fin M → Fin B`. -/
lemma sum_exp_bernoulli_eq {B : ℕ} (hB : 1 ≤ B) (wCode : Fin B) (M : ℕ) (t : ℝ) :
    ∑ f : Fin M → Fin B,
        Real.exp (t * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * (B : ℝ)⁻¹)) =
      ((B : ℝ) * ((B : ℝ)⁻¹ * Real.exp (t * (1 - (B : ℝ)⁻¹)) +
        (1 - (B : ℝ)⁻¹) * Real.exp (-t * (B : ℝ)⁻¹))) ^ M := by
  set p : ℝ := (B : ℝ)⁻¹
  have hB_ne : (B : ℝ) ≠ 0 := by positivity
  induction M with
  | zero => simp
  | succ M ih =>
    let e : (Fin (M + 1) → Fin B) ≃ Fin B × (Fin M → Fin B) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin B) (g : Fin M → Fin B),
        Real.exp (t * (((Finset.univ.filter fun i : Fin (M + 1) => e.symm (a, g) i = wCode).card : ℝ) -
          ((M + 1 : ℕ) : ℝ) * p)) =
        Real.exp (t * ((if a = wCode then (1 : ℝ) else 0) - p)) *
          Real.exp (t * (((Finset.univ.filter fun i : Fin M => g i = wCode).card : ℝ) -
            (M : ℝ) * p)) := by
      intro a g
      rw [← Real.exp_add]
      congr 1
      have hcard : (Finset.univ.filter fun i : Fin (M + 1) => e.symm (a, g) i = wCode).card =
          (if a = wCode then 1 else 0) +
            (Finset.univ.filter fun i : Fin M => g i = wCode).card := by
        rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
        have h0 : e.symm (a, g) 0 = a := rfl
        have hs : ∀ i : Fin M, e.symm (a, g) i.succ = g i := fun _ => rfl
        have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective M⟩).filter
            fun i : Fin (M + 1) => e.symm (a, g) i = wCode).card =
            (Finset.univ.filter fun i : Fin M => g i = wCode).card := by
          rw [Finset.filter_map, Finset.card_map]
          rfl
        by_cases ha : a = wCode
        · rw [if_pos (h0.trans ha), Finset.card_insert_of_notMem (by simp), if_pos ha, hmap]
          omega
        · rw [if_neg (by rwa [h0]), if_neg ha, zero_add, hmap]
      rw [hcard]
      push_cast
      split_ifs <;> ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ih]
    have hsingle : ∑ a : Fin B, Real.exp (t * ((if a = wCode then (1 : ℝ) else 0) - p)) =
        (B : ℝ) * (p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)) := by
      have hcard_ne : (Finset.univ.erase wCode).card = B - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ wCode), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ wCode)]
      simp only [↓reduceIte]
      have hrest : ∑ a ∈ Finset.univ.erase wCode,
          Real.exp (t * ((if a = wCode then (1 : ℝ) else 0) - p)) =
          ((B - 1 : ℕ) : ℝ) * Real.exp (-t * p) := by
        have hcongr : ∑ a ∈ Finset.univ.erase wCode,
            Real.exp (t * ((if a = wCode then (1 : ℝ) else 0) - p)) =
            ∑ _a ∈ Finset.univ.erase wCode, Real.exp (-t * p) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [if_neg (Finset.ne_of_mem_erase ha)]
          congr 1; ring
        rw [hcongr, Finset.sum_const, hcard_ne, nsmul_eq_mul]
      rw [hrest, Nat.cast_sub hB, Nat.cast_one]
      dsimp [p]
      field_simp [hB_ne]
    rw [hsingle, pow_succ']

/-- **Elementary Finset Chernoff bound:** for `B ≥ 1`, `wCode : Fin B`, `δ > 0`, and `M : ℕ`,
the number of `f : Fin M → Fin B` with `|hits(f) - M/B| ≥ δ * M` is at most
`2 * B^M * exp(-c * M)` where `c = (min 1 (δ / 2)) ^ 2 > 0`. -/
lemma chernoff_fin_count {B : ℕ} (hB : 1 ≤ B) (wCode : Fin B) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((Finset.univ.filter fun f : Fin M → Fin B =>
      δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
        (M : ℝ) * (B : ℝ)⁻¹|).card : ℝ) ≤
      2 * (B : ℝ) ^ M * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ)) := by
  set p : ℝ := (B : ℝ)⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hB)
  set t : ℝ := min 1 (δ / 2)
  have ht_pos : 0 < t := lt_min one_pos (by linarith)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_half : t ≤ δ / 2 := min_le_right _ _
  have hmarkov : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ((Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ sgn * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * p)).card : ℝ) ≤
        (B : ℝ) ^ M * Real.exp (-(t ^ 2) * (M : ℝ)) := by
    intro sgn hsgn
    have hsgn_abs : |sgn * t| ≤ 1 := by
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos ht_pos, ht_le1]
    have hmgf := bernoulli_mgf_le hp0 hp1 hsgn_abs
    have hsum_le : ∑ f : Fin M → Fin B,
        Real.exp ((sgn * t) * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * p)) ≤
        (B : ℝ) ^ M * Real.exp (t ^ 2 * (M : ℝ)) := by
      rw [sum_exp_bernoulli_eq hB wCode M (sgn * t)]
      have hsq : (sgn * t) ^ 2 = t ^ 2 := by rcases hsgn with rfl | rfl <;> ring
      rw [hsq] at hmgf
      have hbase_nn : 0 ≤ (B : ℝ) * (p * Real.exp ((sgn * t) * (1 - p)) +
          (1 - p) * Real.exp (-(sgn * t) * p)) := by positivity
      calc ((B : ℝ) * (p * Real.exp ((sgn * t) * (1 - p)) +
              (1 - p) * Real.exp (-(sgn * t) * p))) ^ M
          ≤ ((B : ℝ) * Real.exp (t ^ 2)) ^ M :=
            pow_le_pow_left₀ hbase_nn (mul_le_mul_of_nonneg_left hmgf (by positivity)) M
        _ = (B : ℝ) ^ M * (Real.exp (t ^ 2)) ^ M := mul_pow _ _ M
        _ = (B : ℝ) ^ M * Real.exp (t ^ 2 * (M : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    let S := Finset.univ.filter fun f : Fin M → Fin B =>
      δ * (M : ℝ) ≤ sgn * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
        (M : ℝ) * p)
    have hlb : (S.card : ℝ) * Real.exp (t * δ * (M : ℝ)) ≤
        ∑ f : Fin M → Fin B,
          Real.exp ((sgn * t) * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
            (M : ℝ) * p)) := by
      calc (S.card : ℝ) * Real.exp (t * δ * (M : ℝ))
          = ∑ _f ∈ S, Real.exp (t * δ * (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ S, Real.exp ((sgn * t) *
              (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) - (M : ℝ) * p)) := by
            refine Finset.sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
            have hf' := (Finset.mem_filter.mp hf).2
            have := mul_le_mul_of_nonneg_left hf' ht_pos.le
            linarith
        _ ≤ ∑ f : Fin M → Fin B, Real.exp ((sgn * t) *
              (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) - (M : ℝ) * p)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hdiv := hlb.trans hsum_le
    have hexp_pos : 0 < Real.exp (t * δ * (M : ℝ)) := Real.exp_pos _
    have h1 : (S.card : ℝ) ≤ (B : ℝ) ^ M * Real.exp ((t ^ 2 - t * δ) * (M : ℝ)) := by
      rw [← le_div_iff₀ hexp_pos, mul_div_assoc, ← Real.exp_sub] at hdiv
      refine hdiv.trans_eq ?_
      congr 2; ring
    have hexp_le : (t ^ 2 - t * δ) * (M : ℝ) ≤ -(t ^ 2) * (M : ℝ) := by
      have : t ^ 2 - t * δ ≤ -(t ^ 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg M)
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))
  -- Split `|X| ≥ δ M` into `X ≥ δ M ∨ -X ≥ δ M`.
  have hsub : (Finset.univ.filter fun f : Fin M → Fin B =>
      δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
        (M : ℝ) * p|) ⊆
      (Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ 1 * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * p)) ∪
      (Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ (-1) * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * p)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp hf.2 with h1 | h2
    · left; exact ⟨Finset.mem_univ f, by linarith⟩
    · right; exact ⟨Finset.mem_univ f, by linarith⟩
  have hcard_le : (((Finset.univ.filter fun f : Fin M → Fin B =>
      δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
        (M : ℝ) * p|).card : ℝ)) ≤
      ((Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ 1 * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * p)).card : ℝ) +
      ((Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ (-1) * (((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * p)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [hmarkov 1 (Or.inl rfl), hmarkov (-1) (Or.inr rfl)]

/-- For a fixed base `b ≥ 2`, valid nonempty word `w` of length `L`, residue `r < L`, and
tolerance `δ > 0`, the limsup set of points whose `r`-aligned disjoint `L`-blocks deviate from
frequency `b^(-L)` by at least `δ` is `IsLogGaugeNull`. -/
lemma isLogGaugeNull_bad_aligned {b : ℕ} (hb : 2 ≤ b) (w : List ℕ) (hwL : 0 < w.length)
    (hw_dig : ∀ d ∈ w, d < b) (r : ℕ) (_hr : r < w.length) {δ : ℝ} (hδ : 0 < δ) :
    IsLogGaugeNull {x : CircleT | ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧
      δ * (M : ℝ) ≤ |(((Finset.range M).filter fun i =>
        ∀ j : Fin w.length, baseDigitT b x (r + i * w.length + j.val) = w[j]).card : ℝ) -
        (M : ℝ) * ((b : ℝ) ^ w.length)⁻¹|} := by
  set L := w.length
  set B := b ^ L
  have hB1 : 1 ≤ B := Nat.one_le_pow L b (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  -- Encode the word `w` as a single integer `wCode < b^L`.
  let encodeList : List ℕ → ℕ := fun ls => ls.foldl (fun acc d => acc * b + d) 0
  have henc_lt : ∀ ls : List ℕ, (∀ d ∈ ls, d < b) → encodeList ls < b ^ ls.length := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil => intro _; simp [encodeList]
    | append_singleton ls d ih =>
      intro hdig
      have hls : encodeList ls < b ^ ls.length := ih fun x hx => hdig x (by simp [hx])
      have hd : d < b := hdig d (by simp)
      dsimp [encodeList] at hls ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, pow_succ]
      nlinarith
  have henc_digit : ∀ (ls : List ℕ), (∀ d ∈ ls, d < b) → ∀ j : Fin ls.length,
      (encodeList ls / b ^ (ls.length - 1 - j.val)) % b = ls[j] := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil => intro _ j; exact Fin.elim0 j
    | append_singleton ls d ih =>
      intro hdig j
      have hd : d < b := hdig d (by simp)
      have hls_dig : ∀ x ∈ ls, x < b := fun x hx => hdig x (by simp [hx])
      have hval : encodeList (ls ++ [d]) = encodeList ls * b + d := by
        simp [encodeList]
      rw [hval]
      by_cases hj : j.val = ls.length
      · have hexp : (ls ++ [d]).length - 1 - j.val = 0 := by simp [hj]
        rw [hexp, pow_zero, Nat.div_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
        simp [hj]
      · have hjlt : j.val < ls.length := by have := j.isLt; simp at this; omega
        have hexp : (ls ++ [d]).length - 1 - j.val = (ls.length - 1 - j.val) + 1 := by simp; omega
        rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul, mul_comm (encodeList ls) b,
          Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd, add_zero]
        have hget : (ls ++ [d])[j] = ls[j.val]'hjlt := List.getElem_append_left hjlt
        rw [hget]
        exact ih hls_dig ⟨j.val, hjlt⟩
  let wCode : Fin B := ⟨encodeList w, henc_lt w hw_dig⟩
  -- For each `M : ℕ`, define the finite set `badCyl M : Finset (Fin (b ^ (r + M * L)))`
  -- of bad cylinders at level `K = r + M * L`.
  let blockOf (M : ℕ) (u : Fin (b ^ (r + M * L))) (i : Fin M) : Fin B :=
    ⟨(u.val / b ^ ((M - 1 - i.val) * L)) % B, Nat.mod_lt _ (pow_pos (by omega) L)⟩
  let badCyl (M : ℕ) : Finset (Fin (b ^ (r + M * L))) :=
    Finset.univ.filter fun u =>
      δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => blockOf M u i = wCode).card : ℝ) -
        (M : ℝ) * (B : ℝ)⁻¹|
  -- Exact bijection `Fin (b ^ (r + M * L)) ≃ Fin (b ^ r) × (Fin M → Fin B)` extracting `blockOf M`.
  have hbad_card : ∀ M : ℕ, ((badCyl M).card : ℝ) ≤
      2 * (b : ℝ) ^ (r + M * L) * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ)) := by
    intro M
    let toPair (u : Fin (b ^ (r + M * L))) : Fin (b ^ r) × (Fin M → Fin B) :=
      (⟨u.val / b ^ (M * L), by
        have hlt : u.val < b ^ r * b ^ (M * L) := by simpa [pow_add] using u.isLt
        exact Nat.div_lt_of_lt_mul (mul_comm (b ^ r) (b ^ (M * L)) ▸ hlt)⟩,
       blockOf M u)
    have htoPair_inj : Function.Injective toPair := by
      -- Prove by induction on `M` that `u < b ^ (r + M * L)` is determined by `u / b^(M*L)` and `blockOf M u`.
      intro u₁ u₂ hpair
      have hhead : u₁.val / b ^ (M * L) = u₂.val / b ^ (M * L) :=
        congrArg (fun p => p.1.val) hpair
      have hblk : ∀ i : Fin M, (u₁.val / b ^ ((M - 1 - i.val) * L)) % B =
          (u₂.val / b ^ ((M - 1 - i.val) * L)) % B := fun i =>
        congrArg (fun p => (p.2 i).val) hpair
      apply Fin.ext
      -- Prove `u₁.val / b ^ ((M - k) * L) = u₂.val / b ^ ((M - k) * L)` by induction on `k ≤ M`.
      have hstep : ∀ k ≤ M, u₁.val / b ^ ((M - k) * L) = u₂.val / b ^ ((M - k) * L) := by
        intro k
        induction k with
        | zero => intro _; simpa using hhead
        | succ k ihk =>
          intro hkM
          have hprev := ihk (by omega)
          have h1 : (M - k) * L = (M - (k + 1)) * L + L := by
            have : M - k = (M - (k + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have hdiv1 : u₁.val / b ^ ((M - (k + 1)) * L) / B = u₁.val / b ^ ((M - k) * L) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, ← h1]
          have hdiv2 : u₂.val / b ^ ((M - (k + 1)) * L) / B = u₂.val / b ^ ((M - k) * L) := by
            rw [Nat.div_div_eq_div_mul, ← pow_add, ← h1]
          have hmod_eq : u₁.val / b ^ ((M - (k + 1)) * L) % B =
              u₂.val / b ^ ((M - (k + 1)) * L) % B := by
            have h := hblk ⟨k, hkM⟩
            have heq : M - 1 - k = M - (k + 1) := by omega
            simpa [heq] using h
          have ha := Nat.div_add_mod (u₁.val / b ^ ((M - (k + 1)) * L)) B
          have hb' := Nat.div_add_mod (u₂.val / b ^ ((M - (k + 1)) * L)) B
          rw [hdiv1, hprev, ← hdiv2] at ha
          omega
      simpa using hstep M le_rfl
    let badF : Finset (Fin M → Fin B) :=
      Finset.univ.filter fun f : Fin M → Fin B =>
        δ * (M : ℝ) ≤ |((Finset.univ.filter fun i : Fin M => f i = wCode).card : ℝ) -
          (M : ℝ) * (B : ℝ)⁻¹|
    have hmaps : Set.MapsTo toPair (badCyl M : Set _)
        ((Finset.univ ×ˢ badF : Finset (Fin (b ^ r) × (Fin M → Fin B))) : Set _) := by
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, badCyl, badF,
        Finset.mem_filter, toPair] at hu ⊢
      exact hu
    have hcard_nat : (badCyl M).card ≤ b ^ r * badF.card := by
      have h1 := Finset.card_le_card_of_injOn toPair hmaps (htoPair_inj.injOn)
      simpa [Finset.card_product, Finset.card_univ, Fintype.card_fin] using h1
    have hch := chernoff_fin_count hB1 wCode M hδ
    have hcard_R : ((badCyl M).card : ℝ) ≤ (b : ℝ) ^ r * (badF.card : ℝ) := by exact_mod_cast hcard_nat
    calc ((badCyl M).card : ℝ)
        ≤ (b : ℝ) ^ r * (badF.card : ℝ) := hcard_R
      _ ≤ (b : ℝ) ^ r * (2 * (B : ℝ) ^ M * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = 2 * (b : ℝ) ^ (r + M * L) * Real.exp (-((min 1 (δ / 2)) ^ 2) * (M : ℝ)) := by
          dsimp [B]; rw [pow_add, mul_comm M L, pow_mul]; push_cast; ring
  -- Show every point `x` whose `M`-block count deviates by `≥ δ M` lies in some cylinder `u ∈ badCyl M`.
  let cylSet (M : ℕ) (u : Fin (b ^ (r + M * L))) : Set CircleT :=
    (fun t : ℝ => (t : CircleT)) ''
      Set.Ico ((u.val : ℝ) / (b : ℝ) ^ (r + M * L)) (((u.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + M * L))
  have hcyl_diam : ∀ (M : ℕ) (u : Fin (b ^ (r + M * L))),
      ∀ x ∈ cylSet M u, ∀ y ∈ cylSet M u, dist x y ≤ ((b : ℝ) ^ (r + M * L))⁻¹ := by
    intro M u x hx y hy
    rcases hx with ⟨s, hs, rfl⟩
    rcases hy with ⟨t, ht, rfl⟩
    rw [dist_eq_norm]
    have hsub : (s : CircleT) - (t : CircleT) = ((s - t : ℝ) : CircleT) :=
      (QuotientAddGroup.mk_sub _ s t).symm
    rw [hsub]
    calc ‖((s - t : ℝ) : CircleT)‖ ≤ |s - t| := norm_mk_le_abs (s - t)
      _ ≤ ((b : ℝ) ^ (r + M * L))⁻¹ := by
        have hdiff : (((u.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ (r + M * L)) -
            ((u.val : ℝ) / (b : ℝ) ^ (r + M * L)) = ((b : ℝ) ^ (r + M * L))⁻¹ := by
          push_cast; rw [← sub_div]; ring_nf
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hmem_badCyl : ∀ (M : ℕ) (x : CircleT),
      δ * (M : ℝ) ≤ |(((Finset.range M).filter fun i =>
        ∀ j : Fin L, baseDigitT b x (r + i * L + j.val) = w[j]).card : ℝ) -
        (M : ℝ) * (B : ℝ)⁻¹| →
      ∃ u ∈ badCyl M, x ∈ cylSet M u := by
    intro M x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    let t₀ : ℝ := Int.fract t
    have ht₀_eq : (t₀ : CircleT) = (t : CircleT) := by
      change QuotientAddGroup.mk t₀ = QuotientAddGroup.mk t
      rw [QuotientAddGroup.eq]
      refine ⟨⌊t⌋, ?_⟩
      change (⌊t⌋ : ℤ) • (1 : ℝ) = -Int.fract t + t; rw [zsmul_eq_mul, mul_one, Int.fract]; ring
    have ht₀_nn : 0 ≤ t₀ := Int.fract_nonneg t
    have ht₀_lt : t₀ < 1 := Int.fract_lt_one t
    set K := r + M * L
    let uval : ℕ := ⌊(b : ℝ) ^ K * t₀⌋₊
    have hu_lt : uval < b ^ K := by
      have h1 : (b : ℝ) ^ K * t₀ < ((b ^ K : ℕ) : ℝ) := by
        push_cast; nlinarith [pow_pos hb_pos K]
      exact (Nat.floor_lt (mul_nonneg (pow_pos hb_pos K).le ht₀_nn)).mpr h1
    let u : Fin (b ^ K) := ⟨uval, hu_lt⟩
    have hu_lo : (uval : ℝ) / (b : ℝ) ^ K ≤ t₀ := by
      rw [div_le_iff₀ (pow_pos hb_pos K), mul_comm]
      exact Nat.floor_le (mul_nonneg (pow_pos hb_pos K).le ht₀_nn)
    have hu_hi : t₀ < ((uval + 1 : ℕ) : ℝ) / (b : ℝ) ^ K := by
      rw [lt_div_iff₀ (pow_pos hb_pos K), mul_comm]
      push_cast
      exact Nat.lt_floor_add_one ((b : ℝ) ^ K * t₀)
    -- Show `blockOf M u i = wCode ↔ ∀ j : Fin L, baseDigitT b (t₀ : CircleT) (r + i * L + j) = w[j]`.
    have hblock_iff : ∀ i : Fin M,
        blockOf M u i = wCode ↔
          ∀ j : Fin L, baseDigitT b (t₀ : CircleT) (r + i.val * L + j.val) = w[j] := by
      intro i
      -- Both sides compare `L` base-`b` digits!
      have hdig : ∀ j : Fin L,
          baseDigitT b (t₀ : CircleT) (r + i.val * L + j.val) =
            ((blockOf M u i).val / b ^ (L - 1 - j.val)) % b := by
        intro j
        rw [baseDigitT_mk]
        have hkj : r + i.val * L + j.val < K := by
          have hi := i.isLt; have hj := j.isLt
          dsimp [K]
          have : (i.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L hi
          nlinarith
        rw [baseDigit_of_cylinder hb hkj hu_lo hu_hi]
        dsimp [blockOf, u]
        have hexp : K - 1 - (r + i.val * L + j.val) = (M - 1 - i.val) * L + (L - 1 - j.val) := by
          have hi := i.isLt; have hj := j.isLt
          dsimp [K]
          have h1 : (M - 1 - i.val) * L + i.val * L + L = M * L := by
            have : (M - 1 - i.val) + i.val + 1 = M := by omega
            calc (M - 1 - i.val) * L + i.val * L + L
                = ((M - 1 - i.val) + i.val + 1) * L := by ring
              _ = M * L := by rw [this]
          omega
        rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
        -- `((x / b^s) % b^L) / b^t % b = (x / b^s / b^t) % b` since `t + 1 ≤ L`!
        set X := uval / b ^ ((M - 1 - i.val) * L)
        set texp := L - 1 - j.val
        have htexp_lt : texp + 1 ≤ L := by omega
        have hB_fac : B = b ^ (L - texp) * b ^ texp := by
          dsimp [B]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hmod_div : (X % B) / b ^ texp % b = (X / b ^ texp) % b := by
          have hE_pos : 0 < b ^ texp := pow_pos (by omega) texp
          have h1 : X % B = ((X / b ^ texp) % b ^ (L - texp)) * b ^ texp + X % b ^ texp := by
            rw [hB_fac]
            have := Nat.div_add_mod X (b ^ texp)
            have := Nat.div_add_mod (X / b ^ texp) (b ^ (L - texp))
            have := Nat.div_add_mod X (b ^ (L - texp) * b ^ texp)
            have hdiv : X / (b ^ (L - texp) * b ^ texp) = (X / b ^ texp) / b ^ (L - texp) := by
              rw [mul_comm (b ^ (L - texp)), ← Nat.div_div_eq_div_mul]
            have hlt1 : X % b ^ texp < b ^ texp := Nat.mod_lt X hE_pos
            have hlt2 : (X / b ^ texp) % b ^ (L - texp) < b ^ (L - texp) :=
              Nat.mod_lt _ (pow_pos (by omega) _)
            nlinarith
          rw [h1, add_comm, Nat.add_mul_div_right _ _ hE_pos, Nat.div_eq_of_lt (Nat.mod_lt X hE_pos), zero_add]
          have hdvd : b ∣ b ^ (L - texp) := dvd_pow_self b (by omega)
          exact Nat.mod_mod_of_dvd (X / b ^ texp) hdvd
        exact hmod_div.symm
      constructor
      · intro hbw j
        rw [hdig j, hbw]
        exact henc_digit w hw_dig j
      · intro hall
        apply Fin.ext
        -- Two numbers `< b^L` with identical base-`b` digits are equal!
        have heq_dig : ∀ j : Fin L,
            ((blockOf M u i).val / b ^ (L - 1 - j.val)) % b =
              (wCode.val / b ^ (L - 1 - j.val)) % b := by
          intro j
          rw [← hdig j, hall j, ← henc_digit w hw_dig j]
        have hstep : ∀ k ≤ L, (blockOf M u i).val / b ^ (L - k) = wCode.val / b ^ (L - k) := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [Nat.sub_zero, Nat.div_eq_of_lt (blockOf M u i).isLt, Nat.div_eq_of_lt wCode.isLt]
          | succ k ihk =>
            intro hkL
            have hprev := ihk (by omega)
            have h1 : L - k = (L - (k + 1)) + 1 := by omega
            have hdiv1 : (blockOf M u i).val / b ^ (L - (k + 1)) / b =
                (blockOf M u i).val / b ^ (L - k) := by
              rw [Nat.div_div_eq_div_mul, ← pow_succ, ← h1]
            have hdiv2 : wCode.val / b ^ (L - (k + 1)) / b = wCode.val / b ^ (L - k) := by
              rw [Nat.div_div_eq_div_mul, ← pow_succ, ← h1]
            have hmod := heq_dig ⟨k, hkL⟩
            have heq' : L - 1 - k = L - (k + 1) := by omega
            rw [heq'] at hmod
            have ha := Nat.div_add_mod ((blockOf M u i).val / b ^ (L - (k + 1))) b
            have hb' := Nat.div_add_mod (wCode.val / b ^ (L - (k + 1))) b
            rw [hdiv1, hprev, ← hdiv2] at ha
            omega
        simpa using hstep L le_rfl
    have hcard_eq : (Finset.univ.filter fun i : Fin M => blockOf M u i = wCode).card =
        ((Finset.range M).filter fun i =>
          ∀ j : Fin L, baseDigitT b (t : CircleT) (r + i * L + j.val) = w[j]).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_range.mpr i.isLt, ?_⟩
        rw [← ht₀_eq]
        exact (hblock_iff i).mp hi.2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hblock_iff ⟨i, hi.1⟩).mpr ?_⟩
        rw [ht₀_eq]
        exact hi.2
    refine ⟨u, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ u, by rwa [hcard_eq]⟩
    · exact ⟨t₀, ⟨hu_lo, hu_hi⟩, ht₀_eq⟩
  -- Now cover the limsup set by all `badCyl M` for `M ≥ M₀`, whose total `logGauge` cost is `< ε`!
  intro ε hε
  set c : ℝ := (min 1 (δ / 2)) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (lt_min one_pos (by linarith))
  -- Prove summability of `M ↦ 2 * (1 + (r + M * L) * log b) * exp(-c * M)`.
  have hcost_sum : Summable (fun M : ℕ =>
      ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹)) := by
    -- Bound `(1 + (r + M * L) * log b) ≤ C₁ * exp((c / 2) * M)` using `Real.add_one_le_exp`.
    have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
    set C₁ : ℝ := 2 * (1 + (r : ℝ) * Real.log (b : ℝ) + (L : ℝ) * Real.log (b : ℝ) * (2 / c))
    have hC₁_pos : 0 < C₁ := by positivity
    have hgeom : Summable (fun M : ℕ => C₁ * (Real.exp (-(c / 2))) ^ M) := by
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left C₁
      rw [Real.exp_lt_one_iff]
      linarith
    refine Summable.of_nonneg_of_le (fun M => mul_nonneg (Nat.cast_nonneg _) (logGauge_nonneg _))
      (fun M => ?_) hgeom
    have hpow_pos : 0 < (b : ℝ) ^ (r + M * L) := pow_pos hb_pos _
    have hinv_le1 : ((b : ℝ) ^ (r + M * L))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)))
    rw [logGauge_of_pos_le_one (inv_pos.mpr hpow_pos) hinv_le1, one_div, inv_inv, Real.log_pow]
    have hbc := hbad_card M
    have hlin : (1 + ((r + M * L : ℕ) : ℝ) * Real.log (b : ℝ)) ≤
        (C₁ / 2) * Real.exp ((c / 2) * (M : ℝ)) := by
      have hexp_ge : 1 + (c / 2) * (M : ℝ) ≤ Real.exp ((c / 2) * (M : ℝ)) := by
        linarith [Real.add_one_le_exp ((c / 2) * (M : ℝ))]
      have hM_le : (M : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * (M : ℝ)) := by
        have h1 : (c / 2) * (M : ℝ) ≤ Real.exp ((c / 2) * (M : ℝ)) := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / c)
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have hcancel : (2 / c) * ((c / 2) * (M : ℝ)) = (M : ℝ) := by field_simp [hc_ne]
        linarith
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((c / 2) * (M : ℝ)) := by linarith [show 0 ≤ (c / 2) * (M : ℝ) by positivity]
      have hML : (M : ℝ) * (L : ℝ) * Real.log (b : ℝ) ≤
          (L : ℝ) * Real.log (b : ℝ) * (2 / c) * Real.exp ((c / 2) * (M : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hM_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hlogb_nn)
        linarith
      have hr_le : (r : ℝ) * Real.log (b : ℝ) ≤
          (r : ℝ) * Real.log (b : ℝ) * Real.exp ((c / 2) * (M : ℝ)) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hlogb_nn]
      dsimp [C₁]
      push_cast
      linarith
    have hmul : ((badCyl M).card : ℝ) * (((b : ℝ) ^ (r + M * L))⁻¹ *
        (1 + ((r + M * L : ℕ) : ℝ) * Real.log (b : ℝ))) ≤
        (2 * Real.exp (-c * (M : ℝ))) * ((C₁ / 2) * Real.exp ((c / 2) * (M : ℝ))) := by
      have h1 : ((badCyl M).card : ℝ) * ((b : ℝ) ^ (r + M * L))⁻¹ ≤ 2 * Real.exp (-c * (M : ℝ)) := by
        have h2 := mul_le_mul_of_nonneg_right hbc (inv_pos.mpr hpow_pos).le
        have hne : (b : ℝ) ^ (r + M * L) ≠ 0 := hpow_pos.ne'
        calc ((badCyl M).card : ℝ) * ((b : ℝ) ^ (r + M * L))⁻¹
            ≤ 2 * (b : ℝ) ^ (r + M * L) * Real.exp (-c * (M : ℝ)) * ((b : ℝ) ^ (r + M * L))⁻¹ := h2
          _ = 2 * Real.exp (-c * (M : ℝ)) := by field_simp [hne]
      calc ((badCyl M).card : ℝ) * (((b : ℝ) ^ (r + M * L))⁻¹ *
              (1 + ((r + M * L : ℕ) : ℝ) * Real.log (b : ℝ)))
          = (((badCyl M).card : ℝ) * ((b : ℝ) ^ (r + M * L))⁻¹) *
              (1 + ((r + M * L : ℕ) : ℝ) * Real.log (b : ℝ)) := by ring
        _ ≤ (2 * Real.exp (-c * (M : ℝ))) * ((C₁ / 2) * Real.exp ((c / 2) * (M : ℝ))) :=
            mul_le_mul h1 hlin (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    rw [← Real.exp_nat_mul]
    have hexp_comb : Real.exp (-c * (M : ℝ)) * Real.exp ((c / 2) * (M : ℝ)) =
        Real.exp ((M : ℝ) * -(c / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * Real.exp (-c * (M : ℝ)) * (C₁ / 2 * Real.exp (c / 2 * (M : ℝ)))
        = C₁ * (Real.exp (-c * (M : ℝ)) * Real.exp (c / 2 * (M : ℝ))) := by ring
      _ = C₁ * Real.exp ((M : ℝ) * -(c / 2)) := by rw [hexp_comb]
  -- Choose `M₀` so the tail `∑_{M ≥ M₀} cost M < ε`.
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
    ((hasSum_iff_tendsto_nat_of_nonneg (fun M => mul_nonneg (Nat.cast_nonneg _) (logGauge_nonneg _)) _).mp
      hcost_sum.hasSum) ε hε
  have htail_lt : (∑' M, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹)) -
      ∑ M ∈ Finset.range M₀, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) < ε := by
    have h1 := hM₀ M₀ le_rfl
    have hnn : 0 ≤ (∑' M, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹)) -
        ∑ M ∈ Finset.range M₀, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) :=
      sub_nonneg.mpr (hcost_sum.sum_le_tsum (Finset.range M₀) fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (logGauge_nonneg _))
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn] at h1
    exact h1
  -- Enumerate all `(M, u)` with `M ≥ M₀` and `u ∈ badCyl M` via `Nat.pairEquiv`.
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ × ℕ) := ⟨Nat.pairEquiv.symm⟩
  let U (n : ℕ) : Set CircleT :=
    let M := (e n).1
    let idx := (e n).2
    if h : M₀ ≤ M then
      if hlt : idx < b ^ (r + M * L) then
        if ⟨idx, hlt⟩ ∈ badCyl M then cylSet M ⟨idx, hlt⟩ else ∅
      else ∅
    else ∅
  let rad (n : ℕ) : ℝ :=
    let M := (e n).1
    let idx := (e n).2
    if h : M₀ ≤ M then
      if hlt : idx < b ^ (r + M * L) then
        if ⟨idx, hlt⟩ ∈ badCyl M then ((b : ℝ) ^ (r + M * L))⁻¹ else 0
      else 0
    else 0
  have hpair_sum : ∀ M : ℕ,
      HasSum (fun idx : ℕ => logGauge (rad (e.symm (M, idx))))
        (if M₀ ≤ M then ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0) := by
    intro M
    by_cases hM : M₀ ≤ M
    · rw [if_pos hM]
      have hfin : ∑ idx ∈ Finset.range (b ^ (r + M * L)),
          logGauge (rad (e.symm (M, idx))) =
          ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) := by
        rw [← Fin.sum_univ_eq_sum_range (fun idx => logGauge (rad (e.symm (M, idx)))) _]
        have hterm : ∀ u : Fin (b ^ (r + M * L)),
            logGauge (rad (e.symm (M, u.val))) =
              if u ∈ badCyl M then logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0 := by
          intro u
          dsimp [rad]
          rw [Equiv.apply_symm_apply]
          simp only [hM, u.isLt, ↓reduceDIte]
          by_cases hu : u ∈ badCyl M
          · simp [hu]
          · simp [hu, logGauge_zero]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : Finset.univ.filter (fun u : Fin (b ^ (r + M * L)) => u ∈ badCyl M) = badCyl M := by
          ext u; simp
        rw [hfilt]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero fun idx hidx => by
        rw [Finset.mem_range] at hidx
        dsimp [rad]
        rw [Equiv.apply_symm_apply]
        simp [hM, hidx, logGauge_zero]
    · rw [if_neg hM]
      have hzero : (fun idx : ℕ => logGauge (rad (e.symm (M, idx)))) = fun _ => 0 := by
        ext idx
        dsimp [rad]
        rw [Equiv.apply_symm_apply]
        simp [hM, logGauge_zero]
      rw [hzero]
      exact hasSum_zero
  have htail_cost_sum : Summable (fun M : ℕ =>
      if M₀ ≤ M then ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0) :=
    Summable.of_nonneg_of_le (fun M => by split_ifs; exact mul_nonneg (Nat.cast_nonneg _) (logGauge_nonneg _); exact le_rfl)
      (fun M => by split_ifs; exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (logGauge_nonneg _)) hcost_sum
  have hprod_sum : Summable (fun p : ℕ × ℕ => logGauge (rad (e.symm p))) := by
    rw [summable_prod_of_nonneg (fun p => logGauge_nonneg _)]
    refine ⟨fun M => (hpair_sum M).summable, ?_⟩
    exact htail_cost_sum.congr fun M => ((hpair_sum M).tsum_eq).symm
  refine ⟨U, rad, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [rad]
    split_ifs <;> positivity
  · intro x hx
    obtain ⟨M, hM, hdev⟩ := hx M₀
    obtain ⟨u, hu_bad, hx_cyl⟩ := hmem_badCyl M x (by simpa [L, B] using hdev)
    refine Set.mem_iUnion.mpr ⟨e.symm (M, u.val), ?_⟩
    dsimp [U]
    rw [Equiv.apply_symm_apply]
    simp only [hM, u.isLt, ↓reduceDIte, hu_bad, ↓reduceIte]
    exact hx_cyl
  · intro n x hx y hy
    dsimp [U, rad] at hx hy ⊢
    split_ifs at hx hy ⊢ with h1 h2 h3
    · exact hcyl_diam _ _ x hx y hy
    · exact hx.elim
    · exact hx.elim
    · exact hx.elim
  · exact (Equiv.summable_iff e.symm).mp (hprod_sum : Summable ((fun n => logGauge (rad n)) ∘ e.symm))
  · rw [← Equiv.tsum_eq e.symm (fun n => logGauge (rad n)), hprod_sum.tsum_prod]
    have htsum_eq : ∑' M : ℕ, ∑' idx : ℕ, logGauge (rad (e.symm (M, idx))) =
        ∑' M : ℕ, if M₀ ≤ M then ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0 :=
      tsum_congr fun M => (hpair_sum M).tsum_eq
    rw [htsum_eq]
    have hsplit : (∑ M ∈ Finset.range M₀, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹)) +
        ∑' M : ℕ, (if M₀ ≤ M then ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0) =
        ∑' M : ℕ, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) := by
      have hhead_sum : Summable (fun M : ℕ =>
          if M < M₀ then ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range M₀) fun M hM => by
          rw [Finset.mem_range] at hM; simp [hM]
      have hhead_eq : ∑' M : ℕ, (if M < M₀ then ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) else 0) =
          ∑ M ∈ Finset.range M₀, ((badCyl M).card : ℝ) * logGauge (((b : ℝ) ^ (r + M * L))⁻¹) := by
        rw [tsum_eq_sum (s := Finset.range M₀) (fun M hM => by rw [Finset.mem_range] at hM; simp [hM])]
        exact Finset.sum_congr rfl fun M hM => by rw [if_pos (Finset.mem_range.mp hM)]
      rw [← hhead_eq, ← hhead_sum.tsum_add htail_cost_sum]
      refine tsum_congr fun M => ?_
      by_cases hM : M < M₀
      · simp [hM, show ¬ M₀ ≤ M by omega]
      · simp [hM, show M₀ ≤ M by omega]
    linarith

/-- For a fixed base `b ≥ 2` and valid nonempty word `w`, the set of points failing to have
asymptotic block frequency `b ^ (-w.length)` for `w` is `IsLogGaugeNull`. -/
lemma isLogGaugeNull_not_word_normal {b : ℕ} (hb : 2 ≤ b) (w : List ℕ) (hwL : 0 < w.length)
    (hw_dig : ∀ d ∈ w, d < b) :
    IsLogGaugeNull {x : CircleT |
      ¬ Filter.Tendsto (fun N : ℕ => (blockCount b w x N : ℝ) / (N : ℝ))
          Filter.atTop (nhds (((b : ℝ) ^ w.length)⁻¹))} := by
  set L := w.length
  set p : ℝ := ((b : ℝ) ^ L)⁻¹
  -- Cover by `⋃ m : ℕ, ⋃ r : Fin L, BadAligned(b, w, r, 1 / (4 * (m + 1)))`.
  have hsub : {x : CircleT |
      ¬ Filter.Tendsto (fun N : ℕ => (blockCount b w x N : ℝ) / (N : ℝ)) Filter.atTop (nhds p)} ⊆
      ⋃ m : ℕ, ⋃ r : Fin L,
        {x : CircleT | ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧
          (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ) ≤
            |(((Finset.range M).filter fun i =>
              ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) -
              (M : ℝ) * p|} := by
    intro x hx
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hx
    push Not at hx
    obtain ⟨ε, hε_pos, hinf⟩ := hx
    -- Pick `m : ℕ` so `1 / (m + 1) ≤ ε`.
    set m : ℕ := Nat.ceil (1 / ε)
    have hm_le : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ε := by
      have h1 : 1 / ε ≤ ((m + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (1 / ε)
        push_cast; linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
      rwa [mul_one_div_cancel hε_pos.ne'] at h2
    -- By pigeonhole over the `L` residue classes `r : Fin L`, some `r` fails for infinitely many `M`!
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnone
    have hfin_r : ∀ r : Fin L, ∃ M₀ : ℕ, ∀ M ≥ M₀,
        |(((Finset.range M).filter fun i =>
          ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) - (M : ℝ) * p| <
          (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ) := by
      intro r
      have h := hnone m r
      push Not at h
      exact h
    choose M₀ hM₀ using hfin_r
    let Mmax : ℕ := Finset.univ.sup M₀
    let N₀ : ℕ := max (Mmax * L + L) (4 * L * (m + 1) + 1)
    obtain ⟨N, hN_ge, hN_dev⟩ := hinf N₀
    set M : ℕ := N / L
    have hM_ge : ∀ r : Fin L, M₀ r ≤ M := fun r => by
      have h1 : M₀ r ≤ Mmax := Finset.le_sup (f := M₀) (Finset.mem_univ r)
      have h2 : Mmax * L ≤ N := by
        have := le_trans (le_max_left _ _) hN_ge; omega
      exact h1.trans ((Nat.le_div_iff_mul_le hwL).mpr h2)
    have hML_le : M * L ≤ N := Nat.div_mul_le_self N L
    have hN_lt : N < (M + 1) * L := by
      have h1 := Nat.div_add_mod N L
      have h2 := Nat.mod_lt N hwL
      dsimp [M]; nlinarith
    -- Decompose `blockCount b w x N` into `r < L` aligned counts of length `M` plus remainder `< L`.
    have hdecomp : |(blockCount b w x N : ℝ) -
        ∑ r : Fin L, (((Finset.range M).filter fun i =>
          ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)| ≤ (L : ℝ) := by
      let S_all := (Finset.range N).filter fun k =>
        ∀ j : Fin L, baseDigitT b x (k + j.val) = w[j]
      let S_main := (Finset.range (M * L)).filter fun k =>
        ∀ j : Fin L, baseDigitT b x (k + j.val) = w[j]
      have hmain_eq : (S_main.card : ℝ) = ∑ r : Fin L, (((Finset.range M).filter fun i =>
          ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) := by
        have hnat : S_main.card = ∑ r : Fin L, ((Finset.range M).filter fun i =>
            ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card := by
          have hbi : S_main = Finset.univ.biUnion (fun r : Fin L =>
              ((Finset.range M).filter fun i =>
                ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).image
                (fun i => r.val + i * L)) := by
            ext k
            simp only [S_main, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hk, hdig⟩
              refine ⟨⟨k % L, Nat.mod_lt k hwL⟩, k / L, ⟨?_, ?_⟩, ?_⟩
              · exact (Nat.div_lt_iff_lt_mul hwL).mpr hk
              · intro j
                have hkeq : k % L + k / L * L = k := by
                  rw [mul_comm, add_comm]; exact Nat.div_add_mod k L
                rw [hkeq]; exact hdig j
              · rw [mul_comm, add_comm]; exact Nat.div_add_mod k L
            · rintro ⟨r, i, ⟨hi, hdig⟩, rfl⟩
              refine ⟨?_, hdig⟩
              have hr := r.isLt
              nlinarith
          rw [hbi, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun r _ => Finset.card_image_of_injective _ ?_
            intro i₁ i₂ heq
            have : i₁ * L = i₂ * L := Nat.add_left_cancel heq
            exact Nat.eq_of_mul_eq_mul_right hwL this
          · intro r₁ _ r₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro k hk₁ hk₂
            rcases Finset.mem_image.mp hk₁ with ⟨i₁, _, rfl⟩
            rcases Finset.mem_image.mp hk₂ with ⟨i₂, _, heq⟩
            apply hne; apply Fin.ext
            have h1 := congrArg (· % L) heq
            simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₁.isLt,
              Nat.mod_eq_of_lt r₂.isLt] at h1
            exact h1.symm
        exact_mod_cast hnat
      have hsub : S_main ⊆ S_all := Finset.filter_subset_filter _ (Finset.range_mono hML_le)
      have hdiff_le : S_all.card - S_main.card ≤ L := by
        have h1 : S_all \ S_main ⊆ Finset.Ico (M * L) N := by
          intro k hk
          rw [Finset.mem_sdiff] at hk
          have hk1 := (Finset.mem_filter.mp hk.1).1
          rw [Finset.mem_range] at hk1
          have hk2 : ¬ k < M * L := fun hlt =>
            hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hk.1).2⟩)
          exact Finset.mem_Ico.mpr ⟨by omega, hk1⟩
        have h2 : (S_all \ S_main).card ≤ (Finset.Ico (M * L) N).card := Finset.card_le_card h1
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Ico] at h2
        have hN_sub : N - M * L ≤ L := by
          have : (M + 1) * L = M * L + L := by ring
          omega
        omega
      have hcard_ge : S_main.card ≤ S_all.card := Finset.card_le_card hsub
      rw [← hmain_eq]
      change |(S_all.card : ℝ) - (S_main.card : ℝ)| ≤ (L : ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hcard_ge))]
      have : ((S_all.card - S_main.card : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiff_le
      rwa [Nat.cast_sub hcard_ge] at this
    -- Triangle inequality contradicts `ε ≤ |blockCount / N - p|`.
    have hsum_dev : |∑ r : Fin L, ((((Finset.range M).filter fun i =>
        ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) - (M : ℝ) * p)| <
        (L : ℝ) * ((1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ)) := by
      calc |∑ r : Fin L, ((((Finset.range M).filter fun i =>
              ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) - (M : ℝ) * p)|
          ≤ ∑ r : Fin L, |(((Finset.range M).filter fun i =>
              ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) - (M : ℝ) * p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _r : Fin L, (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hwL⟩⟩) ?_
            intro r _
            exact hM₀ r M (hM_ge r)
        _ = (L : ℝ) * ((1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_dev
    have hML_diff : |(M : ℝ) * (L : ℝ) * p - (N : ℝ) * p| ≤ (L : ℝ) := by
      have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)))
      have hp0 : 0 ≤ p := by positivity
      have hN_sub : 0 ≤ (N : ℝ) - (M : ℝ) * (L : ℝ) := by
        have : (M : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hML_le
        linarith
      have hN_le : (N : ℝ) - (M : ℝ) * (L : ℝ) ≤ (L : ℝ) := by
        have : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast hN_lt.le
        push_cast at this; linarith
      rw [show (M : ℝ) * (L : ℝ) * p - (N : ℝ) * p = -(((N : ℝ) - (M : ℝ) * (L : ℝ)) * p) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg hN_sub hp0)]
      nlinarith
    have htotal : |(blockCount b w x N : ℝ) - (N : ℝ) * p| <
        2 * (L : ℝ) + (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (N : ℝ) := by
      have hML_R : (L : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
        rw [mul_comm]; exact_mod_cast hML_le
      have htri1 : |(blockCount b w x N : ℝ) - (N : ℝ) * p| ≤
          |(blockCount b w x N : ℝ) - ∑ r : Fin L, (((Finset.range M).filter fun i =>
            ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)| +
          |(∑ r : Fin L, (((Finset.range M).filter fun i =>
            ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)) -
            (L : ℝ) * ((M : ℝ) * p)| +
          |(M : ℝ) * (L : ℝ) * p - (N : ℝ) * p| := by
        have h1 := abs_add_le
          ((blockCount b w x N : ℝ) - ∑ r : Fin L, (((Finset.range M).filter fun i =>
            ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ))
          ((∑ r : Fin L, (((Finset.range M).filter fun i =>
            ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)) -
            (L : ℝ) * ((M : ℝ) * p))
        have h2 := abs_add_le
          ((blockCount b w x N : ℝ) - (L : ℝ) * ((M : ℝ) * p))
          ((M : ℝ) * (L : ℝ) * p - (N : ℝ) * p)
        have heq1 : (blockCount b w x N : ℝ) - (N : ℝ) * p =
            ((blockCount b w x N : ℝ) - (L : ℝ) * ((M : ℝ) * p)) +
            ((M : ℝ) * (L : ℝ) * p - (N : ℝ) * p) := by ring
        have heq2 : (blockCount b w x N : ℝ) - (L : ℝ) * ((M : ℝ) * p) =
            ((blockCount b w x N : ℝ) - ∑ r : Fin L, (((Finset.range M).filter fun i =>
              ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)) +
            ((∑ r : Fin L, (((Finset.range M).filter fun i =>
              ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)) -
              (L : ℝ) * ((M : ℝ) * p)) := by ring
        calc |(blockCount b w x N : ℝ) - (N : ℝ) * p|
            = |((blockCount b w x N : ℝ) - (L : ℝ) * ((M : ℝ) * p)) +
                ((M : ℝ) * (L : ℝ) * p - (N : ℝ) * p)| := congrArg abs heq1
          _ ≤ |(blockCount b w x N : ℝ) - (L : ℝ) * ((M : ℝ) * p)| +
                |(M : ℝ) * (L : ℝ) * p - (N : ℝ) * p| := h2
          _ = |((blockCount b w x N : ℝ) - ∑ r : Fin L, (((Finset.range M).filter fun i =>
                ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)) +
                ((∑ r : Fin L, (((Finset.range M).filter fun i =>
                ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ)) -
                (L : ℝ) * ((M : ℝ) * p))| +
                |(M : ℝ) * (L : ℝ) * p - (N : ℝ) * p| := by rw [heq2]
          _ ≤ _ := add_le_add h1 le_rfl
      have hterm2 : (L : ℝ) * ((1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ)) ≤
          (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (N : ℝ) := by
        have : (L : ℝ) * ((1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ)) =
            (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ((L : ℝ) * (M : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hML_R (by positivity)
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := by
        have := le_trans (le_max_right _ _) hN_ge; omega
      exact_mod_cast this
    have h2L : 2 * (L : ℝ) < (1 / (2 * ((m + 1 : ℕ) : ℝ))) * (N : ℝ) := by
      have hN4 : 4 * L * (m + 1) + 1 ≤ N := le_trans (le_max_right _ _) hN_ge
      have hN4R : ((4 * L * (m + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
      push_cast at hN4R ⊢
      nlinarith
    have hdev_lt : |(blockCount b w x N : ℝ) / (N : ℝ) - p| < ε := by
      have heq : |(blockCount b w x N : ℝ) / (N : ℝ) - p| =
          |(blockCount b w x N : ℝ) - (N : ℝ) * p| / (N : ℝ) := by
        rw [show (blockCount b w x N : ℝ) / (N : ℝ) - p =
            ((blockCount b w x N : ℝ) - (N : ℝ) * p) / (N : ℝ) by field_simp [hN_pos.ne'],
          abs_div, abs_of_pos hN_pos]
      rw [heq, div_lt_iff₀ hN_pos]
      have h1 : (1 / (2 * ((m + 1 : ℕ) : ℝ))) * (N : ℝ) +
          (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (N : ℝ) ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (N : ℝ) := by
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have : (1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (4 * ((m + 1 : ℕ) : ℝ))) =
            3 / (4 * ((m + 1 : ℕ) : ℝ)) := by field_simp [hm_pos.ne']; ring
        have h34 : 3 / (4 * ((m + 1 : ℕ) : ℝ)) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
        nlinarith
      have h2 : (1 / ((m + 1 : ℕ) : ℝ)) * (N : ℝ) ≤ ε * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hm_le hN_pos.le
      linarith
    rw [Real.dist_eq] at hN_dev
    linarith
  refine isLogGaugeNull_mono hsub (isLogGaugeNull_iUnion fun m => ?_)
  -- Convert finite union over `Fin L` into countable union over `ℕ`.
  have hfin_sub : (⋃ r : Fin L, {x : CircleT | ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧
      (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ) ≤
        |(((Finset.range M).filter fun i =>
          ∀ j : Fin L, baseDigitT b x (r.val + i * L + j.val) = w[j]).card : ℝ) -
          (M : ℝ) * p|}) ⊆
      ⋃ r : ℕ, if hr : r < L then
        {x : CircleT | ∀ M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧
          (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (M : ℝ) ≤
            |(((Finset.range M).filter fun i =>
              ∀ j : Fin L, baseDigitT b x (r + i * L + j.val) = w[j]).card : ℝ) -
              (M : ℝ) * p|}
      else ∅ := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨r, hxr⟩
    refine Set.mem_iUnion.mpr ⟨r.val, ?_⟩
    simpa [r.isLt] using hxr
  refine isLogGaugeNull_mono hfin_sub (isLogGaugeNull_iUnion fun r => ?_)
  by_cases hr : r < L
  · simp only [hr, ↓reduceDIte]
    exact isLogGaugeNull_bad_aligned hb w hwL hw_dig r hr (by positivity)
  · simp only [hr, ↓reduceDIte]
    exact isLogGaugeNull_empty

/-- **The set of non-absolutely-normal points on `𝕋` has zero logarithmic-gauge content:**
`IsLogGaugeNull {x : CircleT | ¬ IsAbsolutelyNormal x}`. -/
theorem isLogGaugeNull_not_absolutelyNormal :
    IsLogGaugeNull {x : CircleT | ¬ IsAbsolutelyNormal x} := by
  -- Reindex countable pairs `(b, w) : ℕ × List ℕ` via `Encodable`.
  let P := ℕ × List ℕ
  let dec : ℕ → Option P := Encodable.decode
  have hsub : {x : CircleT | ¬ IsAbsolutelyNormal x} ⊆
      ⋃ n : ℕ, match dec n with
        | none => ∅
        | some (b, w) =>
            if h : 2 ≤ b ∧ 0 < w.length ∧ ∀ d ∈ w, d < b then
              {x : CircleT |
                ¬ Filter.Tendsto (fun N : ℕ => (blockCount b w x N : ℝ) / (N : ℝ))
                    Filter.atTop (nhds (((b : ℝ) ^ w.length)⁻¹))}
            else ∅ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, IsAbsolutelyNormal, IsNormalInBase] at hx
    push Not at hx
    obtain ⟨b, hb, w, hwL, hw_dig, hnt⟩ := hx
    refine Set.mem_iUnion.mpr ⟨Encodable.encode (b, w), ?_⟩
    simp only [dec, Encodable.encodek]
    have hcond : 2 ≤ b ∧ 0 < w.length ∧ ∀ d ∈ w, d < b := ⟨hb, hwL, hw_dig⟩
    rw [dif_pos hcond]
    exact hnt
  refine isLogGaugeNull_mono hsub (isLogGaugeNull_iUnion fun n => ?_)
  cases h : dec n with
  | none => exact isLogGaugeNull_empty
  | some bw =>
    rcases bw with ⟨b, w⟩
    dsimp only
    by_cases hcond : 2 ≤ b ∧ 0 < w.length ∧ ∀ d ∈ w, d < b
    · rw [dif_pos hcond]
      exact isLogGaugeNull_not_word_normal hcond.1 w hcond.2.1 hcond.2.2
    · rw [dif_neg hcond]
      exact isLogGaugeNull_empty

/-- **Unconditional existence of absolutely normal numbers in every two-scale set (no invariant
measure required!):**
For any coprime `d, e ≥ 2` and any nonempty closed `B ⊆ 𝕋` obeying `d⁻¹ B ⊆ B ∪ e⁻¹ B`,
the subset `B ∩ {x | IsAbsolutelyNormal x}` has strictly positive `logGauge`-content, and in
particular `∃ x ∈ B, IsAbsolutelyNormal x`. -/
theorem not_isLogGaugeNull_inter_absolutelyNormal_of_twoScale {d e : ℕ} (hd : 2 ≤ d)
    (hcop : Nat.Coprime d e) {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    ¬ IsLogGaugeNull (B ∩ {x : CircleT | IsAbsolutelyNormal x}) := by
  intro hnull
  have hcov : B ⊆ ⋃ k : ℕ, if k = 0 then (B ∩ {x | IsAbsolutelyNormal x})
      else {x | ¬ IsAbsolutelyNormal x} := by
    intro x hx
    by_cases hn : IsAbsolutelyNormal x
    · exact Set.mem_iUnion.mpr ⟨0, by simp [hx, hn]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [hn]⟩
  have hBnull : IsLogGaugeNull B := by
    refine isLogGaugeNull_mono hcov (isLogGaugeNull_iUnion fun k => ?_)
    by_cases hk : k = 0
    · simpa [hk] using hnull
    · simpa [hk] using isLogGaugeNull_not_absolutelyNormal
  exact not_isLogGaugeNull_of_twoScale hd hcop hBclosed hBne hB hBnull

theorem exists_absolutelyNormal_mem_twoScale {d e : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime d e)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → x ∈ B ∨ e • x ∈ B) :
    ∃ x ∈ B, IsAbsolutelyNormal x := by
  by_contra hnone
  push Not at hnone
  have hempty : B ∩ {x : CircleT | IsAbsolutelyNormal x} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxB, hxn⟩
    exact hnone x hxB hxn
  exact not_isLogGaugeNull_inter_absolutelyNormal_of_twoScale hd hcop hBclosed hBne hB
    (hempty ▸ isLogGaugeNull_empty)

/-- **Unconditional existence of absolutely normal numbers in every pure five-slot survivor:**
Every nonempty closed `AntipodalFree` or `Symmetric` five-slot survivor `K ⊆ 𝕋` contains an
absolutely normal number (and `K ∩ {x | IsAbsolutelyNormal x}` has positive `logGauge`-content). -/
theorem exists_absolutelyNormal_mem_pure_fiveSlotSurvivor {K : Set CircleT}
    (hK : IsClosed K) (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (hpure : AntipodalFree K ∨ Symmetric K) :
    ∃ x ∈ K, IsAbsolutelyNormal x := by
  by_contra hnone
  push Not at hnone
  have hsub : K ⊆ {x : CircleT | ¬ IsAbsolutelyNormal x} := fun x hx => hnone x hx
  have hnull : IsLogGaugeNull K := isLogGaugeNull_mono hsub isLogGaugeNull_not_absolutelyNormal
  rcases hpure with haf | hsym
  · exact not_isLogGaugeNull_of_antipodalFree hK hKne hsurv haf hnull
  · exact not_isLogGaugeNull_of_symmetric hK hKne hsurv hsym hnull

end TwoScaleLogGauge
end Langlands
