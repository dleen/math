import DleenMath.MultiScale.TwoScaleCovering
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Perfect
import Mathlib.Order.Zorn

/-!
# Five-slot circle survivors: minimal perfect sets, Hausdorff dimension, and sharp arc obstructions

On the unit circle `𝕋 = ℝ / ℤ` (`CircleT := UnitAddCircle`), the five-slot rule
for the characteristic-zero Collatz Cartier resolvent forbids any `w ∈ 𝕋` from
hitting `K` in exactly one of the five slots
`2w, w, w + 1/2, 3w, 3w + 1/2`.

This module establishes the complete set-level theory without transfinite
ordinals and without external imports:

* **Theorem A (Zero-ordinal Zorn minimal survivor theorem):**
  - `not_nonempty_finite_fiveSlotSurvivor`: no nonempty finite survivor exists
    (pure `v₂`/`v₃` torsion-order descent).
  - `exists_minimal_perfect_fiveSlotSurvivor` (and `..._reflectionInvariant`):
    every nonempty closed survivor contains a minimal closed survivor, which is
    necessarily **perfect**.
  - `subset_of_diff_countable` / `not_countable_fiveSlotSurvivor`: no nonempty
    countable closed survivor exists, and a closed remainder containing all but
    countably many points of `K` must contain the entire minimal survivor `K₀`.
* **Theorem C applied (Full Hausdorff dimension one for both pure classes):**
  - `dimH_eq_one_of_antipodalFree`: every nonempty closed antipodal-free
    survivor has `dimH K = 1` (via `(d, e) = (3, 2)`).
  - `dimH_eq_one_of_symmetric`: every nonempty closed symmetric survivor
    (`K + 1/2 = K`) has `dimH K = 1` (via `(d, e) = (2, 3)`, upgrading prior
    lower box dimension to full Hausdorff dimension).
* **Theorem B (Arc and gap exclusions + sharpness):**
  - `not_subset_closedArc_quarter`: no nonempty closed survivor fits in a
    closed arc shorter than `1/4` turn (`90°`).
  - `reflectionInvariant_antipodalFree_gap`: every nonempty closed
    reflection-invariant (`-K = K`) antipodal-free survivor satisfies `0 ∈ K`
    and meets the closed `24°` arc `[7/15, 8/15]` (`‖x - 1/2‖ ≤ 1/30`), proved
    via the single witness `t = 7/18 + s/3`.
  - `not_subset_closedArc_half_of_reflectionInvariant` &
    `closedArc_half_fiveSlotSurvivor`: no nonempty closed reflection-invariant
    survivor fits in any closed arc shorter than `1/2` turn (`180°`), while
    every closed semicircle survives (sharp).

No `sorry`, no new axioms, no `native_decide`.
-/

namespace DleenMath.MultiScale.CartierFiveSlot

open Set Metric Topology Filter MeasureTheory DleenMath.MultiScale.TwoScaleCovering
open scoped ENNReal NNReal

/-- The antipodal half-turn `1/2 ∈ 𝕋 = ℝ / ℤ`. -/
noncomputable def half : CircleT := ((1 / 2 : ℝ) : CircleT)

theorem half_add_half : half + half = 0 := by
  unfold half
  rw [← QuotientAddGroup.mk_add]
  have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = (1 : ℤ) := by norm_num
  rw [h1, QuotientAddGroup.eq_zero_iff]
  exact ⟨1, by simp⟩

theorem two_nsmul_half : 2 • half = 0 := by
  rw [two_nsmul, half_add_half]

theorem three_nsmul_half : 3 • half = half := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul_half, one_nsmul, zero_add]

theorem neg_half : -half = half := by
  rw [neg_eq_iff_add_eq_zero, half_add_half]

theorem half_ne_zero : half ≠ 0 := by
  intro h
  unfold half at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have h2z : 2 * k = 1 := by exact_mod_cast h2
  omega

theorem add_half_invol (x : CircleT) : x + half + half = x := by
  rw [add_assoc, half_add_half, add_zero]

theorem two_nsmul_add_half (x : CircleT) : 2 • (x + half) = 2 • x := by
  rw [smul_add, two_nsmul_half, add_zero]

theorem two_three_smul (w : CircleT) : 2 • (3 • w) = 3 • (2 • w) := by
  rw [← mul_smul, ← mul_smul, mul_comm]

theorem exists_two_nsmul (x : CircleT) : ∃ w : CircleT, 2 • w = x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((t / 2 : ℝ) : CircleT), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  congr 1
  ring

theorem two_nsmul_eq_iff {w₁ w₂ : CircleT} :
    2 • w₁ = 2 • w₂ ↔ w₁ = w₂ ∨ w₁ = w₂ + half := by
  constructor
  · intro h
    have hsub : 2 • (w₁ - w₂) = 0 := by rw [smul_sub, h, sub_self]
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (w₁ - w₂)
    rw [← ht, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff] at hsub
    obtain ⟨k, hk⟩ := hsub
    simp only [zsmul_eq_mul, mul_one] at hk
    have ht_eq : t = (k : ℝ) / 2 := by push_cast at hk; linarith
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      have h0 : w₁ - w₂ = 0 := by
        rw [← ht, ht_eq, QuotientAddGroup.eq_zero_iff]
        refine ⟨m, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_add]
        ring
      exact sub_eq_zero.mp h0
    · right
      have hhalf : w₁ - w₂ = half := by
        rw [← ht, ht_eq, half, QuotientAddGroup.eq]
        refine ⟨-m, ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_one]
        ring
      rw [← hhalf]
      abel
  · rintro (rfl | rfl)
    · rfl
    · exact two_nsmul_add_half w₂

/-- The five slots of the Cartier functional identity on `𝕋 = ℝ / ℤ`. -/
noncomputable def slot : Fin 5 → CircleT → CircleT
  | 0, w => 2 • w
  | 1, w => w
  | 2, w => w + half
  | 3, w => 3 • w
  | 4, w => 3 • w + half

theorem continuous_slot (i : Fin 5) : Continuous (slot i) := by
  fin_cases i
  · exact (by fun_prop : Continuous (fun z : CircleT => 2 • z))
  · exact continuous_id
  · exact continuous_id.add continuous_const
  · exact (by fun_prop : Continuous (fun z : CircleT => 3 • z))
  · exact ((by fun_prop : Continuous (fun z : CircleT => 3 • z))).add continuous_const

theorem slot_neg (i : Fin 5) (w : CircleT) : slot i (-w) = -slot i w := by
  fin_cases i
  · simp [slot]
  · simp [slot]
  · simp [slot, neg_half, add_comm]
  · simp [slot]
  · simp [slot, neg_half, add_comm]

/-- Each slot map is locally injective: distinct points within distance `< 1/6`
have distinct images. -/
theorem slot_inj_of_dist_lt (i : Fin 5) {w₁ w₂ : CircleT} (h : dist w₁ w₂ < 1 / 6)
    (heq : slot i w₁ = slot i w₂) : w₁ = w₂ := by
  by_contra hne
  have h1 : (1 : ℝ) / 6 ≤ dist w₁ w₂ := by
    fin_cases i
    · have := dist_ge_inv_pow_of_nsmul_eq (d := 2) (m := 1) (by omega) hne
        (by simpa [slot] using heq)
      norm_num at this; linarith
    · exact absurd heq hne
    · exact absurd (add_right_cancel heq) hne
    · have := dist_ge_inv_pow_of_nsmul_eq (d := 3) (m := 1) (by omega) hne
        (by simpa [slot] using heq)
      norm_num at this; linarith
    · have heq' : 3 • w₁ = 3 • w₂ := add_right_cancel heq
      have := dist_ge_inv_pow_of_nsmul_eq (d := 3) (m := 1) (by omega) hne
        (by simpa using heq')
      norm_num at this; linarith
  linarith

/-- Each slot map lifts convergent sequences locally. -/
theorem exists_lift_tendsto (i : Fin 5) {w : CircleT} {y : ℕ → CircleT}
    (hy : Tendsto y atTop (𝓝 (slot i w))) :
    ∃ x : ℕ → CircleT, Tendsto x atTop (𝓝 w) ∧ ∀ n, slot i (x n) = y n := by
  have hnorm_tend : Tendsto (fun n => y n - slot i w) atTop (𝓝 0) := by
    simpa [sub_self] using hy.sub (tendsto_const_nhds (x := slot i w))
  have hlift : ∀ n, ∃ r : ℝ, (r : CircleT) = y n - slot i w ∧ |r| = ‖y n - slot i w‖ := by
    intro n
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y n - slot i w)
    refine ⟨t - (round t : ℝ), ?_, ?_⟩
    · have hround : (((round t : ℤ) : ℝ) : CircleT) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨round t, by simp⟩
      rw [QuotientAddGroup.mk_sub, hround, sub_zero, ht]
    · rw [← ht, UnitAddCircle.norm_eq]
  choose r hr_mk hr_abs using hlift
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun n => ‖y n - slot i w‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hnorm_tend
    simpa [Real.norm_eq_abs, hr_abs] using h0
  fin_cases i
  · refine ⟨fun n => w + ((r n / 2 : ℝ) : CircleT), ?_, fun n => ?_⟩
    · have hhalf : Tendsto (fun n => ((r n / 2 : ℝ) : CircleT)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => r n / 2) atTop (𝓝 (0 / 2)) := hr_tend.div_const 2
        rw [zero_div] at h1
        exact (QuotientAddGroup.continuous_mk.tendsto 0).comp h1
      simpa [add_zero] using tendsto_const_nhds.add hhalf
    · simp only [slot, smul_add, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have : ((2 : ℕ) : ℝ) * (r n / 2) = r n := by push_cast; ring
      rw [this, hr_mk]; change 2 • w + (y n - 2 • w) = y n; abel
  · refine ⟨y, hy, fun _ => rfl⟩
  · refine ⟨fun n => y n + half, ?_, fun n => ?_⟩
    · have := hy.add (tendsto_const_nhds (x := half))
      simpa [slot, add_half_invol] using this
    · simp [slot, add_half_invol]
  · refine ⟨fun n => w + ((r n / 3 : ℝ) : CircleT), ?_, fun n => ?_⟩
    · have hthird : Tendsto (fun n => ((r n / 3 : ℝ) : CircleT)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => r n / 3) atTop (𝓝 (0 / 3)) := hr_tend.div_const 3
        rw [zero_div] at h1
        exact (QuotientAddGroup.continuous_mk.tendsto 0).comp h1
      simpa [add_zero] using tendsto_const_nhds.add hthird
    · simp only [slot, smul_add, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have : ((3 : ℕ) : ℝ) * (r n / 3) = r n := by push_cast; ring
      rw [this, hr_mk]; change 3 • w + (y n - 3 • w) = y n; abel
  · refine ⟨fun n => w + ((r n / 3 : ℝ) : CircleT), ?_, fun n => ?_⟩
    · have hthird : Tendsto (fun n => ((r n / 3 : ℝ) : CircleT)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => r n / 3) atTop (𝓝 (0 / 3)) := hr_tend.div_const 3
        rw [zero_div] at h1
        exact (QuotientAddGroup.continuous_mk.tendsto 0).comp h1
      simpa [add_zero] using tendsto_const_nhds.add hthird
    · simp only [slot, smul_add, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have : ((3 : ℕ) : ℝ) * (r n / 3) = r n := by push_cast; ring
      rw [this, hr_mk]; change 3 • w + (y n - (3 • w + half)) + half = y n; abel

/-- A set `K ⊆ 𝕋` is a **five-slot survivor** if no `w ∈ 𝕋` has a lone slot in `K`. -/
def FiveSlotSurvivor (K : Set CircleT) : Prop :=
  ∀ w : CircleT, ∀ i : Fin 5, slot i w ∈ K → ∃ j : Fin 5, j ≠ i ∧ slot j w ∈ K

/-- `K` contains no antipodal pair `{x, x + 1/2}`. -/
def AntipodalFree (K : Set CircleT) : Prop :=
  ∀ x ∈ K, x + half ∉ K

/-- `K` is invariant under the half-turn `x ↦ x + 1/2`. -/
def Symmetric (K : Set CircleT) : Prop :=
  ∀ x, x ∈ K ↔ x + half ∈ K

/-- `K` is invariant under complex conjugation `x ↦ -x` on `𝕋`. -/
def ReflectionInvariant (K : Set CircleT) : Prop :=
  ∀ x, x ∈ K ↔ -x ∈ K

/-- The closed arc `[a, a + L] mod 1` on `𝕋`. -/
def closedArc (a L : ℝ) : Set CircleT :=
  ((↑) : ℝ → CircleT) '' Set.Icc a (a + L)

theorem isClosed_closedArc (a L : ℝ) : IsClosed (closedArc a L) :=
  (isCompact_Icc.image QuotientAddGroup.continuous_mk).isClosed

/-! ## Theorem A: Finite exclusion and zero-ordinal Zorn minimal perfect survivors -/

theorem isOfFinAddOrder_of_finite_fiveSlot {F : Set CircleT} (hF : F.Finite)
    (hsurv : FiveSlotSurvivor F) {α : CircleT} (hα : α ∈ F) :
    IsOfFinAddOrder α := by
  have hstep : ∀ x ∈ F, ∃ y ∈ F, ∃ c : ℕ, (c = 1 ∨ c = 3) ∧ 2 • y = c • x := by
    intro x hx
    obtain ⟨w, hw⟩ := exists_two_nsmul x
    have h0 : slot 0 w ∈ F := by simpa [slot, hw] using hx
    obtain ⟨j, hne, hj⟩ := hsurv w 0 h0
    fin_cases j
    · exact absurd rfl hne
    · exact ⟨w, hj, 1, Or.inl rfl, by simpa using hw⟩
    · exact ⟨w + half, hj, 1, Or.inl rfl, by rw [two_nsmul_add_half, one_nsmul, hw]⟩
    · exact ⟨3 • w, hj, 3, Or.inr rfl, by rw [two_three_smul, hw]⟩
    · exact ⟨3 • w + half, hj, 3, Or.inr rfl, by rw [two_nsmul_add_half, two_three_smul, hw]⟩
  have hseq : ∃ (seq : ℕ → CircleT) (b : ℕ → ℕ),
      seq 0 = α ∧ b 0 = 0 ∧ (∀ n, seq n ∈ F) ∧
      (∀ n, ∃ δ ≤ 1, b (n + 1) = b n + δ ∧ 2 • seq (n + 1) = 3 ^ δ • seq n) := by
    have hnext : ∀ x : {x // x ∈ F}, ∃ y : {x // x ∈ F}, ∃ δ ≤ 1, 2 • y.1 = 3 ^ δ • x.1 := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy, c, hc | hc, heq⟩ := hstep x hx
      · exact ⟨⟨y, hy⟩, 0, by omega, by simpa [hc] using heq⟩
      · exact ⟨⟨y, hy⟩, 1, by omega, by simpa [hc] using heq⟩
    choose f δ hδ_le hδ_eq using hnext
    let s : ℕ → {x // x ∈ F} := Nat.rec ⟨α, hα⟩ (fun _ x => f x)
    let b : ℕ → ℕ := Nat.rec 0 (fun n acc => acc + δ (s n))
    refine ⟨fun n => (s n).1, b, rfl, rfl, fun n => (s n).2, fun n => ?_⟩
    exact ⟨δ (s n), hδ_le (s n), rfl, hδ_eq (s n)⟩
  obtain ⟨seq, b, hseq0, hb0, hmem, hrec⟩ := hseq
  have hpow : ∀ n, 2 ^ n • seq n = 3 ^ b n • α := by
    intro n
    induction n with
    | zero => simp [hseq0, hb0]
    | succ n ih =>
      obtain ⟨δ, _, hb', hstep'⟩ := hrec n
      calc 2 ^ (n + 1) • seq (n + 1)
          = 2 ^ n • (2 • seq (n + 1)) := by rw [pow_succ, mul_smul]
        _ = 2 ^ n • (3 ^ δ • seq n) := by rw [hstep']
        _ = 3 ^ δ • (2 ^ n • seq n) := smul_comm _ _ _
        _ = 3 ^ δ • (3 ^ b n • α) := by rw [ih]
        _ = 3 ^ b (n + 1) • α := by rw [← mul_smul, ← pow_add, hb', add_comm]
  have hdiff_add : ∀ i k, 2 ^ k • seq (i + k) = 3 ^ (b (i + k) - b i) • seq i := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨δ, _, hb', hstep'⟩ := hrec (i + k)
      have hmono : b i ≤ b (i + k) := by
        clear ih hstep' hb'
        induction k with
        | zero => exact le_refl _
        | succ k ihk =>
          obtain ⟨δ', _, hb'', _⟩ := hrec (i + k)
          have hstep_b : b (i + (k + 1)) = b (i + k) + δ' := by simpa [Nat.add_assoc] using hb''
          omega
      have hb_eq : b (i + (k + 1)) = b (i + k) + δ := by simpa [Nat.add_assoc] using hb'
      have hsub : b (i + (k + 1)) - b i = (b (i + k) - b i) + δ := by omega
      have hstep'' : 2 • seq (i + (k + 1)) = 3 ^ δ • seq (i + k) := by
        simpa [Nat.add_assoc] using hstep'
      calc 2 ^ (k + 1) • seq (i + (k + 1))
          = 2 ^ k • (2 • seq (i + (k + 1))) := by rw [pow_succ, mul_smul]
        _ = 2 ^ k • (3 ^ δ • seq (i + k)) := by rw [hstep'']
        _ = 3 ^ δ • (2 ^ k • seq (i + k)) := smul_comm _ _ _
        _ = 3 ^ δ • (3 ^ (b (i + k) - b i) • seq i) := by rw [ih]
        _ = 3 ^ (b (i + (k + 1)) - b i) • seq i := by
            rw [← mul_smul, ← pow_add, hsub, add_comm]
  have hdiff : ∀ i j, i ≤ j → 2 ^ (j - i) • seq j = 3 ^ (b j - b i) • seq i := by
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    simpa [Nat.add_sub_cancel_left] using hdiff_add i k
  have hnotinj : ¬ Function.Injective seq := by
    intro hinj
    have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hinj
    exact hinf (hF.subset (by rintro _ ⟨n, rfl⟩; exact hmem n))
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hij : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  have hcyc : 2 ^ (j - i) • seq j = 3 ^ (b j - b i) • seq j := by
    have := hdiff i j hij.le
    rwa [hij_eq] at this
  set u := 2 ^ (j - i)
  set v := 3 ^ (b j - b i)
  have huv : u ≠ v := by
    intro heq
    have heven : Even u := Even.pow_of_ne_zero even_two (by omega)
    have hodd : Odd v := Odd.pow (by decide : Odd 3)
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  let m : ℕ := if u < v then v - u else u - v
  have hm_pos : 0 < m := by simp only [m]; split_ifs <;> omega
  have hm_seq : m • seq j = 0 := by
    simp only [m]
    split_ifs with hlt
    · have : (v - u) • seq j + u • seq j = u • seq j := by
        rw [← add_smul, Nat.sub_add_cancel hlt.le, hcyc]
      exact add_right_cancel (this.trans (zero_add _).symm)
    · have hle : v ≤ u := le_of_not_gt hlt
      have : (u - v) • seq j + v • seq j = v • seq j := by
        rw [← add_smul, Nat.sub_add_cancel hle, ← hcyc]
      exact add_right_cancel (this.trans (zero_add _).symm)
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨m * 3 ^ b j, Nat.mul_pos hm_pos (pow_pos (by omega) _), ?_⟩
  rw [mul_smul, ← hpow j, smul_comm, hm_seq, smul_zero]

theorem addOrderOf_half : addOrderOf half = 2 := by
  rw [addOrderOf_eq_iff (by omega : 0 < 2)]
  refine ⟨two_nsmul_half, fun m hm hpos => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  simpa using half_ne_zero

theorem addOrderOf_add_half_of_odd {x : CircleT} (hfin : IsOfFinAddOrder x)
    (hodd : Odd (addOrderOf x)) : addOrderOf (x + half) = 2 * addOrderOf x := by
  have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr hfin
  rw [addOrderOf_eq_iff (by omega : 0 < 2 * addOrderOf x)]
  refine ⟨?_, fun m hm hmpos hzero => ?_⟩
  · rw [smul_add, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, zero_add,
      mul_comm 2 (addOrderOf x), mul_smul, two_nsmul_half, smul_zero]
  · have h2m : (2 * m) • x = 0 := by
      have h1 : (2 * m) • (x + half) = 0 := by rw [mul_smul, hzero, smul_zero]
      rw [smul_add, mul_comm 2 m, mul_smul m 2 half, two_nsmul_half, smul_zero, add_zero,
        mul_comm m 2] at h1
      exact h1
    have hdvd : addOrderOf x ∣ 2 * m := addOrderOf_dvd_of_nsmul_eq_zero h2m
    have hdvd_m : addOrderOf x ∣ m := hodd.coprime_two_right.dvd_of_dvd_mul_left hdvd
    obtain ⟨q, rfl⟩ := hdvd_m
    have hq1 : q = 1 := by
      have hlt : addOrderOf x * q < addOrderOf x * 2 := by linarith
      have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmpos; omega
      omega
    rw [hq1, mul_one, smul_add, addOrderOf_nsmul_eq_zero, zero_add] at hzero
    obtain ⟨k, hk⟩ := hodd
    rw [hk, add_nsmul, one_nsmul, mul_comm 2 k, mul_smul, two_nsmul_half, smul_zero, zero_add] at hzero
    exact half_ne_zero hzero

theorem addOrderOf_add_half_of_four_dvd {x : CircleT} (hfin : IsOfFinAddOrder x)
    (h4 : 4 ∣ addOrderOf x) : addOrderOf (x + half) = addOrderOf x := by
  have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr hfin
  have h2 : 2 ∣ addOrderOf x := dvd_trans (by decide : 2 ∣ 4) h4
  rw [addOrderOf_eq_iff hpos]
  refine ⟨?_, fun m hm hmpos hzero => ?_⟩
  · obtain ⟨k, hk⟩ := h2
    rw [smul_add, addOrderOf_nsmul_eq_zero, zero_add, hk, mul_comm 2 k, mul_smul,
      two_nsmul_half, smul_zero]
  · have h2m : (2 * m) • x = 0 := by
      have : (2 * m) • (x + half) = 0 := by rw [mul_smul, hzero, smul_zero]
      rw [smul_add, mul_comm 2 m, mul_smul m 2 half, two_nsmul_half, smul_zero, add_zero, mul_comm m 2] at this
      exact this
    have hdvd : addOrderOf x ∣ 2 * m := addOrderOf_dvd_of_nsmul_eq_zero h2m
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have hlt : addOrderOf x * q < addOrderOf x * 2 := by rw [← hq]; omega
      have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
      have hq_pos : 0 < q :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
      omega
    rw [hq1, mul_one] at hq
    have hm_even : Even m := by
      obtain ⟨r, hr⟩ := h4
      exact ⟨r, by omega⟩
    obtain ⟨r, rfl⟩ := hm_even
    rw [smul_add, ← two_mul, mul_comm 2 r, mul_smul r 2 half, two_nsmul_half, smul_zero, add_zero] at hzero
    have := addOrderOf_dvd_of_nsmul_eq_zero hzero
    have : addOrderOf x ≤ r * 2 := Nat.le_of_dvd (by omega) this
    omega

theorem addOrderOf_of_two_nsmul_even {w α : CircleT} (hfin : IsOfFinAddOrder α)
    (heven : Even (addOrderOf α)) (hw : 2 • w = α) :
    addOrderOf w = 2 * addOrderOf α := by
  have hpos : 0 < addOrderOf α := addOrderOf_pos_iff.mpr hfin
  rw [addOrderOf_eq_iff (by omega : 0 < 2 * addOrderOf α)]
  refine ⟨?_, fun m hm hmpos hzero => ?_⟩
  · rw [mul_comm, mul_smul, hw, addOrderOf_nsmul_eq_zero]
  · have hmα : m • α = 0 := by rw [← hw, smul_comm, hzero, smul_zero]
    have hdvd : addOrderOf α ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hmα
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : q = 1 := by
      have hlt : addOrderOf α * q < addOrderOf α * 2 := by rw [← hq]; omega
      have hq_lt2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
      have hq_pos : 0 < q :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
      omega
    rw [hq1, mul_one] at hq
    subst hq
    obtain ⟨k, hk⟩ := heven
    have hk_eq : k • α = 0 := by
      rw [← hw, ← mul_smul, mul_comm k 2, two_mul]
      simpa [hk] using hzero
    have := addOrderOf_dvd_of_nsmul_eq_zero hk_eq
    have hk_pos : 0 < k := by omega
    have := Nat.le_of_dvd hk_pos this
    omega

theorem exists_three_preimage_triple_order {α : CircleT} (hfin : IsOfFinAddOrder α) :
    ∃ w : CircleT, 3 • w = α ∧ addOrderOf w = 3 * addOrderOf α := by
  set d := addOrderOf α
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr hfin
  have hda : d • α = 0 := addOrderOf_nsmul_eq_zero α
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective α
  have ht_int : (((d : ℝ) * t : ℝ) : CircleT) = 0 := by
    rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul, ht, hda]
  rw [QuotientAddGroup.eq_zero_iff] at ht_int
  obtain ⟨k, hk⟩ := ht_int
  simp only [zsmul_eq_mul, mul_one] at hk
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have ht_eq : t = (k : ℝ) / (d : ℝ) := by
    rw [eq_div_iff hd_ne]; linarith
  have hcop_kd : Int.gcd k d = 1 := by
    set g := Int.gcd k d
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => by
      have : (d : ℤ) = 0 := Int.eq_zero_of_gcd_eq_zero_right h
      omega
    have hgd : g ∣ d := Int.ofNat_dvd.mp (Int.gcd_dvd_right k d)
    have hgk : (g : ℤ) ∣ k := Int.gcd_dvd_left k d
    obtain ⟨k', hk'⟩ := hgk
    have hzero : (d / g) • α = 0 := by
      rw [← ht, ht_eq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff]
      refine ⟨k', ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      have hdg : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hgd
      have hkr : (k : ℝ) = (g : ℝ) * (k' : ℝ) := by exact_mod_cast hk'
      rw [hkr, ← hdg]
      have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hdg_ne : ((d / g : ℕ) : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hdg; exact hd_ne hdg.symm
      field_simp [hg_ne, hdg_ne]
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hzero
    have hle : d ≤ d / g := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hd_pos hgd) hg_pos) hdvd
    have hmul : d * g ≤ d := by
      have := Nat.mul_le_mul_right g hle
      rwa [Nat.div_mul_cancel hgd] at this
    nlinarith
  have hc_exists : ∃ c : ℤ, ¬ ((3 : ℤ) ∣ k + c * (d : ℤ)) := by
    by_cases h3k : (3 : ℤ) ∣ k
    · by_cases h3d : (3 : ℤ) ∣ (d : ℤ)
      · exfalso
        have : (3 : ℕ) ∣ Int.gcd k d := by
          have := Int.dvd_gcd h3k h3d
          exact_mod_cast this
        rw [hcop_kd] at this
        omega
      · refine ⟨1, fun h => h3d ?_⟩
        have : (3 : ℤ) ∣ (k + 1 * (d : ℤ)) - k := dvd_sub h h3k
        simpa using this
    · exact ⟨0, by simp [h3k]⟩
  obtain ⟨c, hc3⟩ := hc_exists
  let k₁ : ℤ := k + c * (d : ℤ)
  have hcop_k1 : Int.gcd k₁ (3 * d : ℕ) = 1 := by
    have hcop_d : Int.gcd k₁ d = 1 := by
      have : Int.gcd (k + c * (d : ℤ)) d = Int.gcd k d := by
        have := Int.gcd_mul_left_add_left (d : ℤ) k c; rw [add_comm, mul_comm c (d : ℤ)]; exact this
      rw [this, hcop_kd]
    have hcop_3 : Int.gcd k₁ 3 = 1 := by
      have hp : Nat.Prime 3 := by decide
      have hdiv : Int.gcd k₁ 3 ∣ 3 := Int.ofNat_dvd.mp (Int.gcd_dvd_right k₁ 3)
      rcases (Nat.dvd_prime hp).mp hdiv with h1 | h3
      · exact h1
      · exfalso
        have : (3 : ℤ) ∣ k₁ := by
          have := Int.gcd_dvd_left k₁ 3
          rwa [h3] at this
        exact hc3 this
    have hmul := Nat.Coprime.mul_right (show Nat.Coprime k₁.natAbs 3 from hcop_3)
      (show Nat.Coprime k₁.natAbs d from hcop_d)
    change Nat.gcd k₁.natAbs (3 * d) = 1
    exact hmul
  let w : CircleT := (((k₁ : ℝ) / ((3 * d : ℕ) : ℝ) : ℝ) : CircleT)
  refine ⟨w, ?_, ?_⟩
  · simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, ← ht, ht_eq, QuotientAddGroup.eq]
    refine ⟨-c, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat, k₁,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp [hd_ne]
    ring
  · rw [addOrderOf_eq_iff (by omega : 0 < 3 * d)]
    refine ⟨?_, fun m hm hmpos hzero => ?_⟩
    · simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff]
      refine ⟨k₁, ?_⟩
      simp only [zsmul_eq_mul, mul_one]
      have h3d_ne : ((3 * d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 3 * d ≠ 0)
      field_simp [h3d_ne]
    · simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq_zero_iff] at hzero
      obtain ⟨z, hz⟩ := hzero
      simp only [zsmul_eq_mul, mul_one] at hz
      have h3d_ne : ((3 * d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 3 * d ≠ 0)
      have heq : (m : ℝ) * (k₁ : ℝ) = (z : ℝ) * ((3 * d : ℕ) : ℝ) := by
        have := (div_eq_iff h3d_ne).mp (by
          linarith [show (m : ℝ) * ((k₁ : ℝ) / ((3 * d : ℕ) : ℝ)) =
            ((m : ℝ) * (k₁ : ℝ)) / ((3 * d : ℕ) : ℝ) by ring] :
          ((m : ℝ) * (k₁ : ℝ)) / ((3 * d : ℕ) : ℝ) = (z : ℝ))
        linarith
      have heqZ : (m : ℤ) * k₁ = z * ((3 * d : ℕ) : ℤ) := by exact_mod_cast heq
      have hdvd : ((3 * d : ℕ) : ℤ) ∣ (m : ℤ) * k₁ := ⟨z, by linarith⟩
      have hcopZ : IsCoprime ((3 * d : ℕ) : ℤ) k₁ := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact hcop_k1
      have hdvd_m : ((3 * d : ℕ) : ℤ) ∣ (m : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
      have hdvd_nat : 3 * d ∣ m := Int.ofNat_dvd.mp hdvd_m
      have := Nat.le_of_dvd hmpos hdvd_nat
      omega

/-- **Theorem A1 (No nonempty finite five-slot survivor).** -/
theorem not_nonempty_finite_fiveSlotSurvivor {F : Set CircleT} (hF : F.Finite)
    (hsurv : FiveSlotSurvivor F) : F = ∅ := by
  by_contra hne
  have hne' : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hfin : ∀ x ∈ F, IsOfFinAddOrder x := fun x hx =>
    isOfFinAddOrder_of_finite_fiveSlot hF hsurv hx
  have hodd : ∀ x ∈ F, Odd (addOrderOf x) := by
    by_contra hnotodd
    push Not at hnotodd
    let s : Finset CircleT := hF.toFinset
    have hs_ne : s.Nonempty := by
      obtain ⟨x, hx⟩ := hne'
      exact ⟨x, hF.mem_toFinset.mpr hx⟩
    obtain ⟨α, hαs, hαmax⟩ := s.exists_max_image (fun x => padicValNat 2 (addOrderOf x)) hs_ne
    have hα : α ∈ F := hF.mem_toFinset.mp hαs
    have hv2_pos : 0 < padicValNat 2 (addOrderOf α) := by
      obtain ⟨y, hy, hy_even⟩ := hnotodd
      have hy_pos : 0 < addOrderOf y := addOrderOf_pos_iff.mpr (hfin y hy)
      have hy_dvd : 2 ∣ addOrderOf y := even_iff_two_dvd.mp hy_even
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hy_v2 : 1 ≤ padicValNat 2 (addOrderOf y) := by
        rw [Nat.padicValNat_def]; exact one_le_multiplicity_of_dvd hy_pos.ne' hy_dvd
      have := hαmax y (hF.mem_toFinset.mpr hy)
      omega
    have hα_pos : 0 < addOrderOf α := addOrderOf_pos_iff.mpr (hfin α hα)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2dvd : 2 ∣ addOrderOf α := by
      have : 2 ^ padicValNat 2 (addOrderOf α) ∣ addOrderOf α := by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 (addOrderOf α)
      exact dvd_trans (dvd_pow_self 2 hv2_pos.ne') this
    have hα_even : Even (addOrderOf α) := even_iff_two_dvd.mpr h2dvd
    obtain ⟨w, hw⟩ := exists_two_nsmul α
    have hw_ord : addOrderOf w = 2 * addOrderOf α :=
      addOrderOf_of_two_nsmul_even (hfin α hα) hα_even hw
    have hw_fin : IsOfFinAddOrder w := addOrderOf_pos_iff.mp (by omega)
    have h4w : 4 ∣ addOrderOf w := by
      obtain ⟨k, hk⟩ := h2dvd
      exact ⟨k, by omega⟩
    have hv2_w : padicValNat 2 (addOrderOf w) = padicValNat 2 (addOrderOf α) + 1 := by
      rw [hw_ord, Nat.padicValNat_def, Nat.padicValNat_def,
        Nat.multiplicity_mul (by decide) hα_pos.ne', Nat.multiplicity_self (by decide), add_comm]
    have h3w_ord : addOrderOf (3 • w) = addOrderOf w / Nat.gcd (addOrderOf w) 3 := by
      have hpos : 0 < addOrderOf w / Nat.gcd (addOrderOf w) 3 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_right _ (by decide))
      rw [addOrderOf_eq_iff hpos]
      refine ⟨?_, fun m hm hmpos hzero => ?_⟩
      · rw [← mul_smul]
        have hdvd : addOrderOf w ∣ addOrderOf w / Nat.gcd (addOrderOf w) 3 * 3 := by
          have h1 : addOrderOf w = addOrderOf w / Nat.gcd (addOrderOf w) 3 * Nat.gcd (addOrderOf w) 3 :=
            (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
          obtain ⟨q, hq⟩ := Nat.gcd_dvd_right (addOrderOf w) 3
          refine ⟨q, ?_⟩
          calc addOrderOf w / Nat.gcd (addOrderOf w) 3 * 3
              = addOrderOf w / Nat.gcd (addOrderOf w) 3 * (Nat.gcd (addOrderOf w) 3 * q) := by
                  congr 1
            _ = addOrderOf w * q := by rw [← mul_assoc, ← h1]
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
      · rw [← mul_smul] at hzero
        have hdvd : addOrderOf w ∣ m * 3 := addOrderOf_dvd_of_nsmul_eq_zero hzero
        have hcop : Nat.Coprime (addOrderOf w / Nat.gcd (addOrderOf w) 3) (3 / Nat.gcd (addOrderOf w) 3) :=
          Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by decide))
        have hg_pos : 0 < Nat.gcd (addOrderOf w) 3 := Nat.gcd_pos_of_pos_right _ (by decide)
        have hdvd' : addOrderOf w / Nat.gcd (addOrderOf w) 3 ∣ m * (3 / Nat.gcd (addOrderOf w) 3) := by
          rw [← Nat.mul_dvd_mul_iff_right hg_pos, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
            mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
          exact hdvd
        have := Nat.le_of_dvd hmpos (hcop.dvd_of_dvd_mul_right hdvd')
        omega
    have hv2_3w : padicValNat 2 (addOrderOf (3 • w)) = padicValNat 2 (addOrderOf α) + 1 := by
      have hg_dvd3 : Nat.gcd (addOrderOf w) 3 ∣ 3 := Nat.gcd_dvd_right _ 3
      have hg_pos : 0 < Nat.gcd (addOrderOf w) 3 := Nat.gcd_pos_of_pos_right _ (by decide)
      have hg_v2 : padicValNat 2 (Nat.gcd (addOrderOf w) 3) = 0 := by
        rw [Nat.padicValNat_def]
        apply multiplicity_eq_zero_of_not_dvd
        intro h2g
        have := dvd_trans h2g hg_dvd3
        omega
      have hmul : addOrderOf (3 • w) * Nat.gcd (addOrderOf w) 3 = addOrderOf w := by
        rw [h3w_ord]
        exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have h3w_pos : 0 < addOrderOf (3 • w) := by
        by_contra h0; push Not at h0
        have : addOrderOf (3 • w) = 0 := by omega
        rw [this, zero_mul] at hmul; omega
      have := congrArg (padicValNat 2) hmul
      rw [Nat.padicValNat_def, Nat.multiplicity_mul h3w_pos.ne' hg_pos.ne',
        ← Nat.padicValNat_def, ← Nat.padicValNat_def, hg_v2, add_zero, hv2_w] at this
      exact this
    have h4_3w : 4 ∣ addOrderOf (3 • w) := by
      have h2sq : 2 ^ 2 ∣ 2 ^ padicValNat 2 (addOrderOf (3 • w)) :=
        Nat.pow_dvd_pow 2 (by omega)
      have hdv : 2 ^ padicValNat 2 (addOrderOf (3 • w)) ∣ addOrderOf (3 • w) := by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _
      exact dvd_trans h2sq hdv
    have h3w_fin : IsOfFinAddOrder (3 • w) := by
      rw [← addOrderOf_pos_iff]
      by_contra h0; push Not at h0
      have h0' : addOrderOf (3 • w) = 0 := by omega
      rw [h0', Nat.padicValNat_def, multiplicity_zero_right] at hv2_3w; omega
    have h0 : slot 0 w ∈ F := by simpa [slot, hw] using hα
    obtain ⟨j, hjne, hjmem⟩ := hsurv w 0 h0
    have hj_le : padicValNat 2 (addOrderOf (slot j w)) ≤ padicValNat 2 (addOrderOf α) :=
      hαmax (slot j w) (hF.mem_toFinset.mpr hjmem)
    fin_cases j
    · exact absurd rfl hjne
    · simp only [slot] at hj_le; omega
    · simp only [slot, addOrderOf_add_half_of_four_dvd hw_fin h4w] at hj_le; omega
    · simp only [slot] at hj_le; omega
    · simp only [slot, addOrderOf_add_half_of_four_dvd h3w_fin h4_3w] at hj_le; omega
  let s : Finset CircleT := hF.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne'
    exact ⟨x, hF.mem_toFinset.mpr hx⟩
  obtain ⟨α, hαs, hαmax⟩ := s.exists_max_image (fun x => padicValNat 3 (addOrderOf x)) hs_ne
  have hα : α ∈ F := hF.mem_toFinset.mp hαs
  have hα_odd : Odd (addOrderOf α) := hodd α hα
  have hα_pos : 0 < addOrderOf α := addOrderOf_pos_iff.mpr (hfin α hα)
  obtain ⟨w, hw3, hw_ord⟩ := exists_three_preimage_triple_order (hfin α hα)
  have hw_odd : Odd (addOrderOf w) := by
    rw [hw_ord]
    exact (by decide : Odd 3).mul hα_odd
  have hw_fin : IsOfFinAddOrder w := addOrderOf_pos_iff.mp (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hv3_w : padicValNat 3 (addOrderOf w) = padicValNat 3 (addOrderOf α) + 1 := by
    rw [hw_ord, Nat.padicValNat_def, Nat.padicValNat_def,
      Nat.multiplicity_mul (by decide) hα_pos.ne', Nat.multiplicity_self (by decide), add_comm]
  have h2w_ord : addOrderOf (2 • w) = addOrderOf w := by
    rw [addOrderOf_eq_iff (by omega : 0 < addOrderOf w)]
    refine ⟨by rw [← mul_smul, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero],
      fun m hm hmpos hzero => ?_⟩
    rw [← mul_smul] at hzero
    have hdvd : addOrderOf w ∣ m * 2 := addOrderOf_dvd_of_nsmul_eq_zero hzero
    have := Nat.le_of_dvd hmpos (hw_odd.coprime_two_right.dvd_of_dvd_mul_right hdvd)
    omega
  have h3mem : slot 3 w ∈ F := by simpa [slot, hw3] using hα
  obtain ⟨j, hjne, hjmem⟩ := hsurv w 3 h3mem
  fin_cases j
  · have hle := hαmax (slot 0 w) (hF.mem_toFinset.mpr hjmem)
    simp only [slot, h2w_ord] at hle; omega
  · have hle := hαmax (slot 1 w) (hF.mem_toFinset.mpr hjmem)
    simp only [slot] at hle; omega
  · have hodd_j := hodd (slot 2 w) hjmem
    simp only [slot, addOrderOf_add_half_of_odd hw_fin hw_odd] at hodd_j
    exact (Nat.not_even_iff_odd.mpr hodd_j) (even_two_mul _)
  · exact absurd rfl hjne
  · have hodd_j := hodd (slot 4 w) hjmem
    simp only [slot, hw3, addOrderOf_add_half_of_odd (hfin α hα) hα_odd] at hodd_j
    exact (Nat.not_even_iff_odd.mpr hodd_j) (even_two_mul _)

/-- The derived set `{x ∈ K | AccPt x (𝓟 K)}`. -/
def derivedSet (K : Set CircleT) : Set CircleT :=
  {x ∈ K | AccPt x (𝓟 K)}

theorem derivedSet_subset (K : Set CircleT) : derivedSet K ⊆ K :=
  fun _ hx => hx.1

theorem isClosed_derivedSet {K : Set CircleT} (hK : IsClosed K) : IsClosed (derivedSet K) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hxK : x ∈ K
  · have hnotacc : ¬ AccPt x (𝓟 K) := fun h => hx ⟨hxK, h⟩
    rw [accPt_iff_frequently, Filter.not_frequently] at hnotacc
    rw [Metric.eventually_nhds_iff] at hnotacc
    obtain ⟨ε, hε, hball⟩ := hnotacc
    refine ⟨ε, hε, fun y hy hderiv => ?_⟩
    by_cases hyx : y = x
    · exact hx (hyx ▸ hderiv)
    · exact hball (by simpa [dist_comm] using hy) ⟨hyx, hderiv.1⟩
  · have hopen : IsOpen Kᶜ := hK.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxK
    exact ⟨ε, hε, fun y hy hd => hball hy hd.1⟩

theorem reflectionInvariant_derivedSet {K : Set CircleT} (hrefl : ReflectionInvariant K) :
    ReflectionInvariant (derivedSet K) := by
  have h1 : ∀ {x : CircleT}, x ∈ derivedSet K → -x ∈ derivedSet K := by
    intro x hx
    refine ⟨(hrefl x).mp hx.1, ?_⟩
    have hx2 : AccPt x (𝓟 K) := hx.2
    rw [accPt_iff_frequently] at hx2 ⊢
    rw [Filter.frequently_iff] at hx2 ⊢
    intro U hU
    have hU' : Neg.neg ⁻¹' U ∈ 𝓝 x :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨y, hyU', hyne, hyK⟩ := hx2 hU'
    exact ⟨-y, hyU', fun h => hyne (neg_inj.mp h), (hrefl y).mp hyK⟩
  intro x
  exact ⟨h1, fun h => by simpa using h1 h⟩

theorem fiveSlotSurvivor_derivedSet {K : Set CircleT} (hK : IsClosed K)
    (hsurv : FiveSlotSurvivor K) : FiveSlotSurvivor (derivedSet K) := by
  intro w i hi
  have hacc : AccPt (slot i w) (𝓟 K) := hi.2
  rw [accPt_iff_frequently] at hacc
  have hex : ∀ n : ℕ, ∃ y ∈ K, y ≠ slot i w ∧ dist y (slot i w) < (1 : ℝ) / (n + 1) := by
    intro n
    have hnb : Metric.ball (slot i w) ((1 : ℝ) / (n + 1)) ∈ 𝓝 (slot i w) :=
      Metric.ball_mem_nhds _ (by positivity)
    obtain ⟨y, hyball, hyne, hyK⟩ := Filter.frequently_iff.mp hacc hnb
    exact ⟨y, hyK, hyne, Metric.mem_ball.mp hyball⟩
  choose y hyK hyne hydist using hex
  have hy_tend : Tendsto y atTop (𝓝 (slot i w)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn => lt_of_lt_of_le (hydist n) (by
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have := one_div_le_one_div_of_le (by positivity) hle
      linarith)⟩
  obtain ⟨x, hx_tend, hslot_x⟩ := exists_lift_tendsto i hy_tend
  have hx_ne : ∀ n, x n ≠ w := fun n heq => hyne n (by rw [← hslot_x n, heq])
  have hpick : ∀ n, ∃ j : Fin 5, j ≠ i ∧ slot j (x n) ∈ K := fun n =>
    hsurv (x n) i (by rw [hslot_x n]; exact hyK n)
  choose j hjne hjmem using hpick
  have hinf : ∃ j₀ : Fin 5, ∀ N : ℕ, ∃ n ≥ N, j n = j₀ := by
    by_contra hall
    push Not at hall
    choose B hB using hall
    let M := (Finset.univ : Finset (Fin 5)).sup B
    have hle : B (j M) ≤ M := Finset.le_sup (Finset.mem_univ (j M))
    exact hB (j M) M hle rfl
  obtain ⟨j₀, hj₀_inf⟩ := hinf
  obtain ⟨n₀, _, hn₀⟩ := hj₀_inf 0
  have hj₀_ne : j₀ ≠ i := hn₀ ▸ hjne n₀
  refine ⟨j₀, hj₀_ne, ?_⟩
  have hslot_tend : Tendsto (fun n => slot j₀ (x n)) atTop (𝓝 (slot j₀ w)) :=
    ((continuous_slot j₀).tendsto w).comp hx_tend
  have hacc_j₀ : AccPt (slot j₀ w) (𝓟 K) := by
    rw [accPt_iff_frequently, Filter.frequently_iff]
    intro U hU
    have hmem_U : ∀ᶠ n in atTop, slot j₀ (x n) ∈ U := hslot_tend.eventually hU
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_tend (1 / 6) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hmem_U
    obtain ⟨n, hn, hjn⟩ := hj₀_inf (max N₁ N₂)
    have hdist_lt : dist (x n) w < 1 / 6 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hne_slot : slot j₀ (x n) ≠ slot j₀ w := fun heq =>
      hx_ne n (slot_inj_of_dist_lt j₀ hdist_lt heq)
    have hmem_K : slot j₀ (x n) ∈ K := hjn ▸ hjmem n
    exact ⟨slot j₀ (x n), hN₂ n (le_trans (le_max_right _ _) hn), hne_slot, hmem_K⟩
  have hmem_j₀ : slot j₀ w ∈ K := by
    have : slot j₀ w ∈ closure K := mem_closure_iff_clusterPt.mpr hacc_j₀.clusterPt
    rwa [hK.closure_eq] at this
  exact ⟨hmem_j₀, hacc_j₀⟩

/-- Chain intersection preserves closed nonempty five-slot survivors (and reflection invariance). -/
theorem sInter_chain_fiveSlot {c : Set (Set CircleT)} (hc_ne : c.Nonempty)
    (hchain : IsChain (· ⊆ ·) c)
    (hclosed : ∀ S ∈ c, IsClosed S)
    (hnonempty : ∀ S ∈ c, S.Nonempty)
    (hsurv : ∀ S ∈ c, FiveSlotSurvivor S) :
    (⋂₀ c).Nonempty ∧ IsClosed (⋂₀ c) ∧ FiveSlotSurvivor (⋂₀ c) := by
  have hdir : DirectedOn (· ⊇ ·) c := fun a ha b hb => by
    rcases hchain.total ha hb with h | h
    · exact ⟨a, ha, Subset.rfl, h⟩
    · exact ⟨b, hb, h, Subset.rfl⟩
  have : Nonempty c := hc_ne.to_subtype
  have hne : (⋂₀ c).Nonempty :=
    IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir hnonempty
      (fun S hS => (hclosed S hS).isCompact) hclosed
  have hcl : IsClosed (⋂₀ c) := isClosed_sInter hclosed
  refine ⟨hne, hcl, ?_⟩
  intro w i hi
  by_contra hnone
  push Not at hnone
  -- For each `j ≠ i`, pick `S j ∈ c` with `slot j w ∉ S j`.
  have hmiss : ∀ j : Fin 5, j ≠ i → ∃ S ∈ c, slot j w ∉ S := fun j hj => by
    have := hnone j hj
    rw [Set.mem_sInter] at this
    push Not at this
    exact this
  -- Choose the smallest among these 4 chain members; it misses every `j ≠ i` while containing `slot i w`.
  obtain ⟨S₀, hS₀c⟩ := hc_ne
  let pick (j : Fin 5) : Set CircleT :=
    if h : j ≠ i then Classical.choose (hmiss j h) else S₀
  have hpick_c : ∀ j : Fin 5, pick j ∈ c := fun j => by
    simp only [pick]
    split_ifs with h
    · exact (Classical.choose_spec (hmiss j h)).1
    · exact hS₀c
  have hpick_miss : ∀ j : Fin 5, j ≠ i → slot j w ∉ pick j := fun j hj => by
    simp only [pick, dif_pos hj]
    exact (Classical.choose_spec (hmiss j hj)).2
  -- Find a lower bound `S* ∈ c` of the finite family `{pick j | j : Fin 5}` in the chain.
  have hlb : ∃ Sstar ∈ c, ∀ j : Fin 5, Sstar ⊆ pick j := by
    have hfin_lb : ∀ (s : Finset (Fin 5)), s.Nonempty → ∃ Sstar ∈ c, ∀ j ∈ s, Sstar ⊆ pick j := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a t ha ih _
      by_cases ht : t.Nonempty
      · obtain ⟨S₁, hS₁c, hS₁sub⟩ := ih ht
        rcases hchain.total (hpick_c a) hS₁c with hle | hle
        · refine ⟨pick a, hpick_c a, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjt
          · exact Subset.rfl
          · exact hle.trans (hS₁sub j hjt)
        · refine ⟨S₁, hS₁c, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjt
          · exact hle
          · exact hS₁sub j hjt
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        exact ⟨pick a, hpick_c a, by simp⟩
    obtain ⟨Sstar, hSc, hsub⟩ := hfin_lb Finset.univ Finset.univ_nonempty
    exact ⟨Sstar, hSc, fun j => hsub j (Finset.mem_univ j)⟩
  obtain ⟨Sstar, hSc, hsub⟩ := hlb
  have hi_star : slot i w ∈ Sstar := hi Sstar hSc
  obtain ⟨j, hjne, hj_star⟩ := hsurv Sstar hSc w i hi_star
  exact hpick_miss j hjne (hsub j hj_star)

/-- **Theorem A2 (Zero-ordinal Zorn minimal perfect survivor theorem).**
Every nonempty closed five-slot survivor `K` contains a minimal nonempty closed
five-slot survivor `K₀ ⊆ K`, which is necessarily **perfect**. -/
theorem exists_minimal_perfect_fiveSlotSurvivor {K : Set CircleT}
    (hK : IsClosed K) (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) :
    ∃ K₀ ⊆ K, K₀.Nonempty ∧ IsClosed K₀ ∧ Perfect K₀ ∧ FiveSlotSurvivor K₀ := by
  let 𝒮 : Set (Set CircleT) :=
    {S | S ⊆ K ∧ S.Nonempty ∧ IsClosed S ∧ FiveSlotSurvivor S}
  have hKmem : K ∈ 𝒮 := ⟨Subset.rfl, hKne, hK, hsurv⟩
  have hzorn : ∃ K₀ ∈ 𝒮, ∀ S ∈ 𝒮, S ⊆ K₀ → S = K₀ := by
    have hchain_lb : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
        ∃ lb ∈ 𝒮, ∀ S ∈ c, lb ⊆ S := by
      intro c hc hchain hcne
      obtain ⟨hne, hcl, hsurv_c⟩ := sInter_chain_fiveSlot hcne hchain
        (fun S hS => (hc hS).2.2.1) (fun S hS => (hc hS).2.1) (fun S hS => (hc hS).2.2.2)
      obtain ⟨S₀, hS₀c⟩ := hcne
      have hsubK : ⋂₀ c ⊆ K := (Set.sInter_subset_of_mem hS₀c).trans (hc hS₀c).1
      exact ⟨⋂₀ c, ⟨hsubK, hne, hcl, hsurv_c⟩, fun S hS => Set.sInter_subset_of_mem hS⟩
    obtain ⟨K₀, _, hK₀min⟩ := zorn_superset_nonempty 𝒮 hchain_lb K hKmem
    exact ⟨K₀, hK₀min.prop, fun S hS hle => Set.Subset.antisymm hle (hK₀min.le_of_le hS hle)⟩
  obtain ⟨K₀, ⟨hsubK, hK₀ne, hK₀cl, hK₀surv⟩, hmin⟩ := hzorn
  refine ⟨K₀, hsubK, hK₀ne, hK₀cl, ?_, hK₀surv⟩
  -- Show `derivedSet K₀ = K₀` by minimality + finite exclusion (Theorem A1).
  by_cases hder_ne : (derivedSet K₀).Nonempty
  · have hder_mem : derivedSet K₀ ∈ 𝒮 :=
      ⟨(derivedSet_subset K₀).trans hsubK, hder_ne, isClosed_derivedSet hK₀cl,
       fiveSlotSurvivor_derivedSet hK₀cl hK₀surv⟩
    have hder_eq : derivedSet K₀ = K₀ := hmin (derivedSet K₀) hder_mem (derivedSet_subset K₀)
    refine ⟨hK₀cl, fun x hx => ?_⟩
    rw [← hder_eq] at hx
    exact hx.2
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hder_ne
    -- Every point of `K₀` is isolated, so compact `K₀` is finite!
    have hopen_pt : ∀ x ∈ K₀, ∃ r > 0, Metric.ball x r ∩ K₀ = {x} := by
      intro x hx
      have hnot : x ∉ derivedSet K₀ := by rw [hder_ne]; simp
      have hnotacc : ¬ AccPt x (𝓟 K₀) := fun h => hnot ⟨hx, h⟩
      rw [accPt_iff_frequently, Filter.not_frequently, Metric.eventually_nhds_iff] at hnotacc
      obtain ⟨r, hr, hball⟩ := hnotacc
      refine ⟨r, hr, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨Metric.mem_ball_self hr, hx⟩, ?_⟩⟩
      intro y ⟨hyb, hyK⟩
      by_contra hne
      exact hball (by simpa [dist_comm] using hyb) ⟨hne, hyK⟩
    choose r hr hball using hopen_pt
    have hcov : K₀ ⊆ ⋃ x : {x // x ∈ K₀}, Metric.ball x.1 (r x.1 x.2) := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr x hx)⟩
    obtain ⟨F, hFcov⟩ := hK₀cl.isCompact.elim_finite_subcover
      (fun x : {x // x ∈ K₀} => Metric.ball x.1 (r x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hK₀_fin : K₀.Finite := by
      refine (F.image Subtype.val).finite_toSet.subset ?_
      intro x hx
      have hx' := hFcov hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨y, hyF, hxy⟩ := hx'
      have hx_eq : x = y.1 := Set.mem_singleton_iff.mp (hball y.1 y.2 ▸ ⟨hxy, hx⟩)
      rw [hx_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hyF)
    exact hK₀ne.ne_empty (not_nonempty_finite_fiveSlotSurvivor hK₀_fin hK₀surv)

/-- Reflection-invariant variant of Theorem A2: if `ReflectionInvariant K`,
the minimal perfect survivor `K₀ ⊆ K` also satisfies `ReflectionInvariant K₀`. -/
theorem exists_minimal_perfect_reflectionInvariant {K : Set CircleT}
    (hK : IsClosed K) (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (hrefl : ReflectionInvariant K) :
    ∃ K₀ ⊆ K, K₀.Nonempty ∧ IsClosed K₀ ∧ Perfect K₀ ∧ FiveSlotSurvivor K₀ ∧
      ReflectionInvariant K₀ := by
  let 𝒮 : Set (Set CircleT) :=
    {S | S ⊆ K ∧ S.Nonempty ∧ IsClosed S ∧ FiveSlotSurvivor S ∧ ReflectionInvariant S}
  have hKmem : K ∈ 𝒮 := ⟨Subset.rfl, hKne, hK, hsurv, hrefl⟩
  have hzorn : ∃ K₀ ∈ 𝒮, ∀ S ∈ 𝒮, S ⊆ K₀ → S = K₀ := by
    have hchain_lb : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
        ∃ lb ∈ 𝒮, ∀ S ∈ c, lb ⊆ S := by
      intro c hc hchain hcne
      obtain ⟨hne, hcl, hsurv_c⟩ := sInter_chain_fiveSlot hcne hchain
        (fun S hS => (hc hS).2.2.1) (fun S hS => (hc hS).2.1) (fun S hS => (hc hS).2.2.2.1)
      obtain ⟨S₀, hS₀c⟩ := hcne
      have hsubK : ⋂₀ c ⊆ K := (Set.sInter_subset_of_mem hS₀c).trans (hc hS₀c).1
      have hrefl_c : ReflectionInvariant (⋂₀ c) := fun x => by
        simp only [Set.mem_sInter]
        exact ⟨fun h S hS => ((hc hS).2.2.2.2 x).mp (h S hS),
               fun h S hS => ((hc hS).2.2.2.2 x).mpr (h S hS)⟩
      exact ⟨⋂₀ c, ⟨hsubK, hne, hcl, hsurv_c, hrefl_c⟩, fun S hS => Set.sInter_subset_of_mem hS⟩
    obtain ⟨K₀, _, hK₀min⟩ := zorn_superset_nonempty 𝒮 hchain_lb K hKmem
    exact ⟨K₀, hK₀min.prop, fun S hS hle => Set.Subset.antisymm hle (hK₀min.le_of_le hS hle)⟩
  obtain ⟨K₀, ⟨hsubK, hK₀ne, hK₀cl, hK₀surv, hK₀refl⟩, hmin⟩ := hzorn
  refine ⟨K₀, hsubK, hK₀ne, hK₀cl, ?_, hK₀surv, hK₀refl⟩
  by_cases hder_ne : (derivedSet K₀).Nonempty
  · have hder_mem : derivedSet K₀ ∈ 𝒮 :=
      ⟨(derivedSet_subset K₀).trans hsubK, hder_ne, isClosed_derivedSet hK₀cl,
       fiveSlotSurvivor_derivedSet hK₀cl hK₀surv, reflectionInvariant_derivedSet hK₀refl⟩
    have hder_eq : derivedSet K₀ = K₀ := hmin (derivedSet K₀) hder_mem (derivedSet_subset K₀)
    refine ⟨hK₀cl, fun x hx => ?_⟩
    rw [← hder_eq] at hx
    exact hx.2
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at hder_ne
    have hopen_pt : ∀ x ∈ K₀, ∃ r > 0, Metric.ball x r ∩ K₀ = {x} := by
      intro x hx
      have hnot : x ∉ derivedSet K₀ := by rw [hder_ne]; simp
      have hnotacc : ¬ AccPt x (𝓟 K₀) := fun h => hnot ⟨hx, h⟩
      rw [accPt_iff_frequently, Filter.not_frequently, Metric.eventually_nhds_iff] at hnotacc
      obtain ⟨r, hr, hball⟩ := hnotacc
      refine ⟨r, hr, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨Metric.mem_ball_self hr, hx⟩, ?_⟩⟩
      intro y ⟨hyb, hyK⟩
      by_contra hne
      exact hball (by simpa [dist_comm] using hyb) ⟨hne, hyK⟩
    choose r hr hball using hopen_pt
    have hcov : K₀ ⊆ ⋃ x : {x // x ∈ K₀}, Metric.ball x.1 (r x.1 x.2) := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr x hx)⟩
    obtain ⟨F, hFcov⟩ := hK₀cl.isCompact.elim_finite_subcover
      (fun x : {x // x ∈ K₀} => Metric.ball x.1 (r x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hK₀_fin : K₀.Finite := by
      refine (F.image Subtype.val).finite_toSet.subset ?_
      intro x hx
      have hx' := hFcov hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨y, hyF, hxy⟩ := hx'
      have hx_eq : x = y.1 := Set.mem_singleton_iff.mp (hball y.1 y.2 ▸ ⟨hxy, hx⟩)
      rw [hx_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hyF)
    exact hK₀ne.ne_empty (not_nonempty_finite_fiveSlotSurvivor hK₀_fin hK₀surv)

/-- Baire-category removal of countable remainders: if `K₀` is closed and perfect,
`A` is closed, and `(K₀ \ A).Countable`, then `K₀ ⊆ A`. -/
theorem perfect_subset_of_diff_countable {K₀ A : Set CircleT}
    (hK₀ : IsClosed K₀) (hperf : Perfect K₀) (hA : IsClosed A)
    (hcnt : (K₀ \ A).Countable) : K₀ ⊆ A := by
  -- Work in the compact metric (hence Baire) subspace `K₀`.
  have : CompleteSpace K₀ := hK₀.completeSpace_coe
  by_contra hnsub
  rw [Set.not_subset] at hnsub
  obtain ⟨x₀, hx₀K, hx₀nA⟩ := hnsub
  let U : Set K₀ := {y : K₀ | y.1 ∉ A}
  have hUopen : IsOpen U := isOpen_induced hA.isOpen_compl
  have hUne : U.Nonempty := ⟨⟨x₀, hx₀K⟩, hx₀nA⟩
  have hUcnt : U.Countable := by
    have hsub : Subtype.val '' U ⊆ K₀ \ A := by
      rintro _ ⟨⟨y, hyK⟩, hyU, rfl⟩
      exact ⟨hyK, hyU⟩
    have hpre : U ⊆ Subtype.val ⁻¹' (K₀ \ A) := fun y hy => ⟨y.2, hy⟩
    exact (hcnt.preimage Subtype.val_injective).mono hpre
  have : Countable U := hUcnt.to_subtype
  -- For each `y ∈ U`, `({y} : Set K₀)ᶜ` is open and dense in `K₀` since `K₀` is perfect.
  have hopen_compl : ∀ y : U, IsOpen (({y.1} : Set K₀)ᶜ) := fun _ => isClosed_singleton.isOpen_compl
  have hdense_compl : ∀ y : U, Dense (({y.1} : Set K₀)ᶜ) := by
    intro y
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨z, hzV⟩ := hVne
    by_cases hzy : z = y.1
    · subst hzy
      rw [isOpen_induced_iff] at hV
      obtain ⟨W, hWopen, hWV⟩ := hV
      have hyW : y.1.1 ∈ W := by
        have : y.1 ∈ Subtype.val ⁻¹' W := hWV.symm ▸ hzV
        exact this
      have hacc : AccPt y.1.1 (𝓟 K₀) := hperf.acc y.1.1 y.1.2
      rw [accPt_iff_frequently] at hacc
      obtain ⟨w, hwW, hwne, hwK⟩ := Filter.frequently_iff.mp hacc (hWopen.mem_nhds hyW)
      refine ⟨⟨w, hwK⟩, ?_, fun heq => hwne (congrArg Subtype.val heq)⟩
      rw [← hWV]
      exact hwW
    · exact ⟨z, hzV, hzy⟩
  have hdense_inter : Dense (⋂ y : U, ({y.1} : Set K₀)ᶜ) :=
    dense_iInter_of_isOpen hopen_compl hdense_compl
  obtain ⟨z, hzU, hz_inter⟩ := dense_iff_inter_open.mp hdense_inter U hUopen hUne
  have hz_mem : z ∈ ({z} : Set K₀)ᶜ := (Set.mem_iInter.mp hz_inter : ∀ y : U, z ∈ ({y.1} : Set K₀)ᶜ) ⟨z, hzU⟩
  exact hz_mem rfl

/-- **Theorem A3 (No nonempty countable closed five-slot survivor).** -/
theorem not_countable_fiveSlotSurvivor {K : Set CircleT} (hK : IsClosed K)
    (hsurv : FiveSlotSurvivor K) (hcnt : K.Countable) : K = ∅ := by
  by_contra hne
  obtain ⟨K₀, hsub, hK₀ne, hK₀cl, hperf, _⟩ :=
    exists_minimal_perfect_fiveSlotSurvivor hK (Set.nonempty_iff_ne_empty.mpr hne) hsurv
  have hcnt0 : (K₀ \ ∅).Countable := by simpa using hcnt.mono hsub
  have hsub0 : K₀ ⊆ ∅ := perfect_subset_of_diff_countable hK₀cl hperf isClosed_empty hcnt0
  obtain ⟨x, hx⟩ := hK₀ne
  exact hsub0 hx

/-! ## Theorem C applied: Full Hausdorff dimension one for both pure classes -/

/-- For an antipodal-free survivor `K`, `B = 2K` satisfies `3⁻¹ B ⊆ B ∪ 2⁻¹ B`. -/
theorem twoScale_of_antipodalFree {K : Set CircleT} (hsurv : FiveSlotSurvivor K)
    (haf : AntipodalFree K) :
    ∀ x : CircleT, 3 • x ∈ (fun z : CircleT => 2 • z) '' K →
      x ∈ (fun z : CircleT => 2 • z) '' K ∨ 2 • x ∈ (fun z : CircleT => 2 • z) '' K := by
  intro x ⟨y, hyK, hy3x⟩
  obtain ⟨w, hw⟩ := exists_two_nsmul x
  have h3w : 2 • (3 • w) = 2 • y := by dsimp only at hy3x; rw [two_three_smul, hw, ← hy3x]
  rcases two_nsmul_eq_iff.mp h3w with h3eq | h3eq
  · -- `slot 3 w = y ∈ K`, so `slot 4 w = y + half ∉ K` by antipodal-freeness.
    have h3mem : slot 3 w ∈ K := by simpa [slot, h3eq] using hyK
    obtain ⟨j, hjne, hjmem⟩ := hsurv w 3 h3mem
    fin_cases j
    · right; exact ⟨x, by simpa [slot, hw] using hjmem, rfl⟩
    · left; exact ⟨w, hjmem, hw⟩
    · left; exact ⟨w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, hw]⟩
    · exact absurd rfl hjne
    · exfalso; simp only [slot, h3eq] at hjmem; exact haf y hyK hjmem
  · -- `slot 4 w = 3 • w + half = y ∈ K`, so `slot 3 w = y + half ∉ K`.
    have h4eq : 3 • w + half = y := by rw [h3eq, add_half_invol]
    have h4mem : slot 4 w ∈ K := by simpa [slot, h4eq] using hyK
    obtain ⟨j, hjne, hjmem⟩ := hsurv w 4 h4mem
    fin_cases j
    · right; exact ⟨x, by simpa [slot, hw] using hjmem, rfl⟩
    · left; exact ⟨w, hjmem, hw⟩
    · left; exact ⟨w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, hw]⟩
    · exfalso; simp only [slot, h3eq] at hjmem; exact haf y hyK hjmem
    · exact absurd rfl hjne

/-- For a symmetric survivor `K` (`K + 1/2 = K`), `B = 2K` satisfies `2⁻¹ B ⊆ B ∪ 3⁻¹ B`. -/
theorem twoScale_of_symmetric {K : Set CircleT} (hsurv : FiveSlotSurvivor K)
    (hsym : Symmetric K) :
    ∀ x : CircleT, 2 • x ∈ (fun z : CircleT => 2 • z) '' K →
      x ∈ (fun z : CircleT => 2 • z) '' K ∨ 3 • x ∈ (fun z : CircleT => 2 • z) '' K := by
  intro x ⟨y, hyK, hy2x⟩
  dsimp only at hy2x
  have hxK : x ∈ K := by
    rcases two_nsmul_eq_iff.mp hy2x.symm with rfl | rfl
    · exact hyK
    · exact (hsym y).mp hyK
  obtain ⟨w, hw⟩ := exists_two_nsmul x
  have h0mem : slot 0 w ∈ K := by simpa [slot, hw] using hxK
  obtain ⟨j, hjne, hjmem⟩ := hsurv w 0 h0mem
  fin_cases j
  · exact absurd rfl hjne
  · left; exact ⟨w, hjmem, hw⟩
  · left; exact ⟨w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, hw]⟩
  · right; exact ⟨3 • w, hjmem, by dsimp only; rw [two_three_smul, hw]⟩
  · right; exact ⟨3 • w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, two_three_smul, hw]⟩

theorem lipschitzWith_two_nsmul : LipschitzWith 2 (fun z : CircleT => 2 • z) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, ← smul_sub, two_nsmul]
  calc ‖(x - y) + (x - y)‖ ≤ ‖x - y‖ + ‖x - y‖ := norm_add_le _ _
    _ = 2 * ‖x - y‖ := by ring

/-- **Theorem C (Antipodal-free Hausdorff dimension one).** -/
theorem dimH_eq_one_of_antipodalFree {K : Set CircleT} (hK : IsClosed K)
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) (haf : AntipodalFree K) :
    dimH K = 1 := by
  let B := (fun z : CircleT => 2 • z) '' K
  have hBcl : IsClosed B := (hK.isCompact.image ((by fun_prop : Continuous (fun z : CircleT => 2 • z)))).isClosed
  have hBne : B.Nonempty := hKne.image _
  have hdimB : dimH B = 1 :=
    dimH_eq_one_of_twoScale (d := 3) (e := 2) (by omega) (by decide) hBcl hBne
      (twoScale_of_antipodalFree hsurv haf)
  refine le_antisymm (dimH_le_one K) ?_
  calc (1 : ℝ≥0∞) = dimH B := hdimB.symm
    _ ≤ dimH K := lipschitzWith_two_nsmul.dimH_image_le K

/-- **Theorem C (Symmetric Hausdorff dimension one — upgrading lower box dimension!).** -/
theorem dimH_eq_one_of_symmetric {K : Set CircleT} (hK : IsClosed K)
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) (hsym : Symmetric K) :
    dimH K = 1 := by
  let B := (fun z : CircleT => 2 • z) '' K
  have hBcl : IsClosed B := (hK.isCompact.image ((by fun_prop : Continuous (fun z : CircleT => 2 • z)))).isClosed
  have hBne : B.Nonempty := hKne.image _
  have hdimB : dimH B = 1 :=
    dimH_eq_one_of_twoScale (d := 2) (e := 3) (by omega) (by decide) hBcl hBne
      (twoScale_of_symmetric hsurv hsym)
  refine le_antisymm (dimH_le_one K) ?_
  calc (1 : ℝ≥0∞) = dimH B := hdimB.symm
    _ ≤ dimH K := lipschitzWith_two_nsmul.dimH_image_le K

/-! ## Theorem B: Quarter-circle, brand-new `1/15`-gap (`24°`) theorem, and sharp `180°` semicircle -/

/-- Exact norm of `((t : ℝ) : 𝕋)` when `|t| ≤ 1/2`. -/
theorem norm_mk_eq_abs_of_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖(t : CircleT)‖ = |t| :=
  (@AddCircle.norm_coe_eq_abs_iff (1 : ℝ) t one_ne_zero).mpr (by simpa using ht)

theorem antipodalFree_of_subset_closedArc {K : Set CircleT} {a L : ℝ} (hL : L < 1 / 2)
    (hsub : K ⊆ closedArc a L) : AntipodalFree K := by
  intro x hx hxh
  obtain ⟨t₁, ht₁, rfl⟩ := hsub hx
  obtain ⟨t₂, ht₂, hmk⟩ := hsub hxh
  have hdiff : ((t₂ - t₁ - 1 / 2 : ℝ) : CircleT) = 0 := by
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, ← half, hmk]
    abel
  rw [QuotientAddGroup.eq_zero_iff] at hdiff
  obtain ⟨k, hk⟩ := hdiff
  simp only [zsmul_eq_mul, mul_one] at hk
  have h1 : |t₂ - t₁| ≤ L := by
    rw [abs_le]
    exact ⟨by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2], by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]⟩
  have h2 : |(k : ℝ) + 1 / 2| = |t₂ - t₁| := by congr 1; linarith
  have h3 : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
    rcases le_or_gt (0 : ℤ) k with hk0 | hk0
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hk0)
      rw [abs_of_neg (by linarith)]; linarith
  linarith

/-- Open-set rules (R1), (R2), (R3) for antipodal-free five-slot survivors. -/
theorem antipodalFree_R1 {K : Set CircleT} (hsurv : FiveSlotSurvivor K) (haf : AntipodalFree K)
    {x : CircleT} (hxV : x ∉ K) (hxU : x ∉ (fun z : CircleT => 2 • z) '' K) :
    3 • x ∉ (fun z : CircleT => 2 • z) '' K := by
  intro ⟨y, hyK, hy3x⟩
  obtain ⟨w, hw⟩ := exists_two_nsmul x
  have h3w : 2 • (3 • w) = 2 • y := by dsimp only at hy3x; rw [two_three_smul, hw, ← hy3x]
  have hw_notK : w ∉ K := fun h => hxU ⟨w, h, hw⟩
  have hwh_notK : w + half ∉ K := fun h => hxU ⟨w + half, h, by dsimp only; rw [two_nsmul_add_half, hw]⟩
  rcases two_nsmul_eq_iff.mp h3w with h3eq | h3eq
  · have h3mem : slot 3 w ∈ K := by simpa [slot, h3eq] using hyK
    obtain ⟨j, hjne, hjmem⟩ := hsurv w 3 h3mem
    fin_cases j
    · exact hxV (by simpa [slot, hw] using hjmem)
    · exact hw_notK hjmem
    · exact hwh_notK hjmem
    · exact absurd rfl hjne
    · simp only [slot, h3eq] at hjmem; exact haf y hyK hjmem
  · have h4eq : 3 • w + half = y := by rw [h3eq, add_half_invol]
    have h4mem : slot 4 w ∈ K := by simpa [slot, h4eq] using hyK
    obtain ⟨j, hjne, hjmem⟩ := hsurv w 4 h4mem
    fin_cases j
    · exact hxV (by simpa [slot, hw] using hjmem)
    · exact hw_notK hjmem
    · exact hwh_notK hjmem
    · simp only [slot, h3eq] at hjmem; exact haf y hyK hjmem
    · exact absurd rfl hjne

theorem antipodalFree_R2 {K : Set CircleT} (hsurv : FiveSlotSurvivor K) (haf : AntipodalFree K)
    {x : CircleT} (hxV : x ∉ K) (h3xU : 3 • x ∉ (fun z : CircleT => 2 • z) '' K) :
    x ∉ (fun z : CircleT => 2 • z) '' K := by
  intro ⟨w, hwK, hw⟩
  dsimp only at hw
  have h3w_notK : 3 • w ∉ K := fun h => h3xU ⟨3 • w, h, by dsimp only; rw [two_three_smul, hw]⟩
  have h3wh_notK : 3 • w + half ∉ K := fun h =>
    h3xU ⟨3 • w + half, h, by dsimp only; rw [two_nsmul_add_half, two_three_smul, hw]⟩
  have h1mem : slot 1 w ∈ K := hwK
  obtain ⟨j, hjne, hjmem⟩ := hsurv w 1 h1mem
  fin_cases j
  · exact hxV (by simpa [slot, hw] using hjmem)
  · exact absurd rfl hjne
  · exact haf w hwK hjmem
  · exact h3w_notK hjmem
  · exact h3wh_notK hjmem

theorem fiveSlot_R3 {K : Set CircleT} (hsurv : FiveSlotSurvivor K)
    {x : CircleT} (hxU : x ∉ (fun z : CircleT => 2 • z) '' K)
    (h3xU : 3 • x ∉ (fun z : CircleT => 2 • z) '' K) : x ∉ K := by
  intro hxK
  obtain ⟨w, hw⟩ := exists_two_nsmul x
  have h0mem : slot 0 w ∈ K := by simpa [slot, hw] using hxK
  obtain ⟨j, hjne, hjmem⟩ := hsurv w 0 h0mem
  fin_cases j
  · exact absurd rfl hjne
  · exact hxU ⟨w, hjmem, hw⟩
  · exact hxU ⟨w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, hw]⟩
  · exact h3xU ⟨3 • w, hjmem, by dsimp only; rw [two_three_smul, hw]⟩
  · exact h3xU ⟨3 • w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, two_three_smul, hw]⟩

/-- No nonempty closed antipodal-free five-slot survivor can have `(0, 1) ⊆ U = (2K)ᶜ`. -/
theorem antipodalFree_not_Ioo_subset_U {K : Set CircleT}
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) :
    ¬ ∀ t : ℝ, 0 < t → t < 1 → ((t : ℝ) : CircleT) ∉ (fun z : CircleT => 2 • z) '' K := by
  intro hU
  have hBsub : (fun z : CircleT => 2 • z) '' K ⊆ {0} := by
    intro y hy
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective y
    let t' := t - Int.floor t
    have ht'0 : 0 ≤ t' := Int.fract_nonneg t
    have ht'1 : t' < 1 := Int.fract_lt_one t
    have hmk : (t' : CircleT) = y := by
      have hfl : (((Int.floor t : ℤ) : ℝ) : CircleT) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨Int.floor t, by simp⟩
      rw [← ht]
      simp only [t', QuotientAddGroup.mk_sub, hfl, sub_zero]
    by_cases h0 : t' = 0
    · rw [← hmk, h0]; simp
    · exfalso
      exact hU t' (lt_of_le_of_ne ht'0 (Ne.symm h0)) ht'1 (hmk ▸ hy)
  have hKsub : K ⊆ {0, half} := by
    intro x hx
    have h2x : 2 • x = 0 := Set.mem_singleton_iff.mp (hBsub ⟨x, hx, rfl⟩)
    rcases two_nsmul_eq_iff.mp (h2x.trans (smul_zero 2).symm) with rfl | h
    · simp
    · simp [h]
  have hKfin : K.Finite := (Set.finite_singleton (0 : CircleT)).union (Set.finite_singleton half)
    |>.subset hKsub
  exact hKne.ne_empty (not_nonempty_finite_fiveSlotSurvivor hKfin hsurv)

/-- For any nonempty closed antipodal-free survivor, `(0, δ)` cannot lie in `U = (2K)ᶜ`,
hence `0 ∈ 2K` and exclusively `0 ∈ K` or `half ∈ K`. -/
theorem antipodalFree_zero_mem_twoImage {K : Set CircleT} (hK : IsClosed K)
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K) (haf : AntipodalFree K) :
    (0 : CircleT) ∈ (fun z : CircleT => 2 • z) '' K := by
  let B := (fun z : CircleT => 2 • z) '' K
  have hBcl : IsClosed B := (hK.isCompact.image ((by fun_prop : Continuous (fun z : CircleT => 2 • z)))).isClosed
  by_contra h0
  -- Since `Bᶜ` is open and `0 ∈ Bᶜ`, some `(0, δ) ⊆ Bᶜ`.
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hBcl.isOpen_compl 0 h0
  let S : Set ℝ := {ρ | 0 < ρ ∧ ρ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < ρ → ((t : ℝ) : CircleT) ∉ B}
  have hSne : S.Nonempty := by
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), le_trans (min_le_right _ _) (by norm_num),
      fun t ht0 htlt => ?_⟩
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hle : |t| ≤ 1 / 2 := by
      rw [abs_of_pos ht0]
      exact le_of_lt (lt_of_lt_of_le htlt (min_le_right _ _))
    rw [norm_mk_eq_abs_of_le_half hle, abs_of_pos ht0]
    exact lt_of_lt_of_le htlt (min_le_left _ _)
  have hSbdd : BddAbove S := ⟨1, fun _ h => h.2.1⟩
  let r := sSup S
  have hr_pos : 0 < r := lt_of_lt_of_le hSne.choose_spec.1 (le_csSup hSbdd hSne.choose_spec)
  have hr_le1 : r ≤ 1 := csSup_le hSne (fun _ h => h.2.1)
  have hU_r : ∀ t : ℝ, 0 < t → t < r → ((t : ℝ) : CircleT) ∉ B := by
    intro t ht0 htr
    obtain ⟨ρ, hρS, htρ⟩ := exists_lt_of_lt_csSup hSne htr
    exact hρS.2.2 t ht0 htρ
  by_cases hr1 : r = 1
  · rw [hr1] at hU_r
    exact antipodalFree_not_Ioo_subset_U hKne hsurv hU_r
  · have hr_lt1 : r < 1 := lt_of_le_of_ne hr_le1 hr1
    -- Expand `(0, r)` to `(0, min 1 (3r/2))` via (R1)!
    have hmem : min 1 (3 * r / 2) ∈ S := by
      refine ⟨lt_min (by norm_num) (by linarith), min_le_left _ _, fun t ht0 htlt => ?_⟩
      let u := t / 3
      have hu0 : 0 < u := by simp only [u]; linarith
      have hu_lt : u < r / 2 := by
        have : t < 3 * r / 2 := lt_of_lt_of_le htlt (min_le_right _ _)
        simp only [u]; linarith
      have huU : ((u : ℝ) : CircleT) ∉ B := hU_r u hu0 (by linarith)
      have h2uU : (2 • ((u : ℝ) : CircleT)) ∉ B := by
        have heq : 2 • ((u : ℝ) : CircleT) = ((2 * u : ℝ) : CircleT) := by
          rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; push_cast; rfl
        rw [heq]
        exact hU_r (2 * u) (by linarith) (by linarith)
      have huV : ((u : ℝ) : CircleT) ∉ K := fun h => h2uU ⟨((u : ℝ) : CircleT), h, rfl⟩
      have h3uU := antipodalFree_R1 hsurv haf huV huU
      have h3eq : 3 • ((u : ℝ) : CircleT) = ((t : ℝ) : CircleT) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
        congr 1; simp only [u]; push_cast; ring
      rwa [h3eq] at h3uU
    have hle := le_csSup hSbdd hmem
    have hlt : r < min 1 (3 * r / 2) := lt_min hr_lt1 (by linarith)
    linarith

/-- **Theorem B2 (Brand-new `1/15`-gap / `24°` theorem for reflection-invariant antipodal-free survivors).**
Every nonempty closed reflection-invariant antipodal-free five-slot survivor `K ⊆ 𝕋`
satisfies `0 ∈ K` AND meets the closed `24°` arc `[7/15, 8/15]` (`‖x - 1/2‖ ≤ 1/30`). -/
theorem reflectionInvariant_antipodalFree_gap {K : Set CircleT} (hK : IsClosed K)
    (hKne : K.Nonempty) (hsurv : FiveSlotSurvivor K)
    (hrefl : ReflectionInvariant K) (haf : AntipodalFree K) :
    (0 : CircleT) ∈ K ∧ ∃ x ∈ K, ‖x - half‖ ≤ 1 / 30 := by
  let B := (fun z : CircleT => 2 • z) '' K
  have hBcl : IsClosed B := (hK.isCompact.image ((by fun_prop : Continuous (fun z : CircleT => 2 • z)))).isClosed
  have hBrefl : ReflectionInvariant B := fun y => by
    constructor
    · rintro ⟨z, hzK, rfl⟩; exact ⟨-z, (hrefl z).mp hzK, by simp [smul_neg]⟩
    · rintro ⟨z, hzK, hzeq⟩; dsimp only at hzeq; exact ⟨-z, (hrefl z).mp hzK, by dsimp only; rw [smul_neg, hzeq, neg_neg]⟩
  -- Step 1: `half ∉ B` (otherwise `1/4` or `3/4 ∈ K`, giving an antipodal pair by reflection).
  have hhalf_U : half ∉ B := by
    intro ⟨z, hzK, hz2⟩
    dsimp only at hz2
    have hneg_mem : -z ∈ K := (hrefl z).mp hzK
    have h2eq : 2 • (-z) = 2 • z := by rw [smul_neg, hz2, neg_half]
    rcases two_nsmul_eq_iff.mp h2eq with h | h
    · -- `-z = z` ⇒ `2 • z = 0`, contradicting `2 • z = half ≠ 0`!
      have : 2 • z = 0 := by rw [two_nsmul, ← neg_eq_iff_add_eq_zero]; exact h
      exact half_ne_zero (hz2.symm.trans this)
    · exact haf z hzK (h ▸ hneg_mem)
  -- Step 2: `half ∉ K` in ONE line (at `w = 1/4`, all 4 other slots double to `half ∉ B`!).
  have hhalf_V : half ∉ K := by
    intro hhalfK
    let w : CircleT := ((1 / 4 : ℝ) : CircleT)
    have h2w : 2 • w = half := by
      simp only [w, half, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      congr 1; push_cast; norm_num
    have h0mem : slot 0 w ∈ K := by simpa [slot, h2w] using hhalfK
    obtain ⟨j, hjne, hjmem⟩ := hsurv w 0 h0mem
    fin_cases j
    · exact absurd rfl hjne
    · exact hhalf_U ⟨w, hjmem, h2w⟩
    · exact hhalf_U ⟨w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, h2w]⟩
    · exact hhalf_U ⟨3 • w, hjmem, by dsimp only; rw [two_three_smul, h2w, three_nsmul_half]⟩
    · exact hhalf_U ⟨3 • w + half, hjmem, by dsimp only; rw [two_nsmul_add_half, two_three_smul, h2w, three_nsmul_half]⟩
  -- Step 3: `0 ∈ B` and `half ∉ K` force `0 ∈ K`.
  have h0K : (0 : CircleT) ∈ K := by
    obtain ⟨z, hzK, hz2⟩ := antipodalFree_zero_mem_twoImage hK hKne hsurv haf
    rcases two_nsmul_eq_iff.mp (hz2.trans (smul_zero 2).symm) with rfl | h
    · exact hzK
    · rw [zero_add] at h; exact absurd (h ▸ hzK) hhalf_V
  refine ⟨h0K, ?_⟩
  -- Step 4: Suppose for contradiction that every `x ∈ K` has `‖x - half‖ > 1/30`.
  by_contra hfar
  push Not at hfar
  -- Attain `s = min_{x ∈ K} ‖x - half‖` and `r = min_{y ∈ B} ‖y - half‖`.
  have hcont : Continuous (fun z : CircleT => ‖z - half‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.isCompact.exists_isMinOn hKne hcont.continuousOn
  obtain ⟨y₀, hy₀B, hy₀min⟩ := hBcl.isCompact.exists_isMinOn (hKne.image _) hcont.continuousOn
  set s := ‖x₀ - half‖
  set r := ‖y₀ - half‖
  have hs_gt : (1 : ℝ) / 30 < s := hfar x₀ hx₀K
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hhalf_U (h ▸ hy₀B)))
  have hs_le_half : s ≤ 1 / 2 := by
    have := @AddCircle.norm_le_half_period (1 : ℝ) (x₀ - half) one_ne_zero
    simpa using this
  have hr_le_half : r ≤ 1 / 2 := by
    have := @AddCircle.norm_le_half_period (1 : ℝ) (y₀ - half) one_ne_zero
    simpa using this
  -- Membership tests in `V = Kᶜ` and `U = Bᶜ` via distance to `half`.
  have hV_of_lt : ∀ t : ℝ, |t - 1 / 2| < s → ((t : ℝ) : CircleT) ∉ K := by
    intro t ht htK
    have hnorm : ‖((t : ℝ) : CircleT) - half‖ = |t - 1 / 2| := by
      rw [half, ← QuotientAddGroup.mk_sub]
      exact norm_mk_eq_abs_of_le_half (by linarith)
    have hle : s ≤ ‖((t : ℝ) : CircleT) - half‖ := hx₀min htK
    linarith
  have hU_of_lt : ∀ t : ℝ, |t - 1 / 2| < r → ((t : ℝ) : CircleT) ∉ B := by
    intro t ht htB
    have hnorm : ‖((t : ℝ) : CircleT) - half‖ = |t - 1 / 2| := by
      rw [half, ← QuotientAddGroup.mk_sub]
      exact norm_mk_eq_abs_of_le_half (by linarith)
    have hle : r ≤ ‖((t : ℝ) : CircleT) - half‖ := hy₀min htB
    linarith
  -- Step 4a: `3 * (1/2 + δ) = 1/2 + 3δ` in `𝕋`, so `(R1)` triples the `U`-gap around `half`.
  have htriple : ∀ δ : ℝ, 3 • (((1 / 2 + δ : ℝ) : CircleT)) = ((1 / 2 + 3 * δ : ℝ) : CircleT) := by
    intro δ
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
    refine ⟨-1, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one]
    push_cast; ring
  have hU_3min : ∀ t : ℝ, |t - 1 / 2| < 3 * min s r → ((t : ℝ) : CircleT) ∉ B := by
    intro t ht
    let δ := (t - 1 / 2) / 3
    have hδ : |δ| < min s r := by
      have : |t - 1 / 2| = 3 * |δ| := by
        simp only [δ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
      linarith
    have huV : ((1 / 2 + δ : ℝ) : CircleT) ∉ K :=
      hV_of_lt (1 / 2 + δ) (by simpa [add_sub_cancel_left] using lt_of_lt_of_le hδ (min_le_left _ _))
    have huU : ((1 / 2 + δ : ℝ) : CircleT) ∉ B :=
      hU_of_lt (1 / 2 + δ) (by simpa [add_sub_cancel_left] using lt_of_lt_of_le hδ (min_le_right _ _))
    have h3 := antipodalFree_R1 hsurv haf huV huU
    rw [htriple δ] at h3
    have hteq : 1 / 2 + 3 * δ = t := by simp only [δ]; ring
    rwa [hteq] at h3
  -- From `hU_3min`, `3 * min s r < 1/2` (otherwise `(0, 1) ⊆ U`, contradicting `antipodalFree_not_Ioo_subset_U`).
  have h3min_lt : 3 * min s r < 1 / 2 := by
    by_contra hge
    push Not at hge
    apply antipodalFree_not_Ioo_subset_U hKne hsurv
    intro t ht0 ht1
    apply hU_3min t
    rw [abs_lt]
    constructor <;> linarith
  -- Also `r ≥ 3 * min s r`!
  have hr_ge_3min : 3 * min s r ≤ r := by
    by_contra hlt
    push Not at hlt
    -- `y₀ ∈ B` has `‖y₀ - half‖ = r < 3 * min s r < 1/2`, so `y₀ = (1/2 ± r : 𝕋) ∈ U`, contradiction!
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y₀ - half)
    let t' := t - (round t : ℝ)
    have hmk : (t' : CircleT) = y₀ - half := by
      have hround : (((round t : ℤ) : ℝ) : CircleT) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨round t, by simp⟩
      rw [QuotientAddGroup.mk_sub, hround, sub_zero, ht]
    have habs : |t'| = r := by dsimp only [r, t']; rw [← ht, UnitAddCircle.norm_eq]
    have hy₀_eq : ((1 / 2 + t' : ℝ) : CircleT) = y₀ := by
      rw [QuotientAddGroup.mk_add, ← half, hmk]; abel
    exact hU_3min (1 / 2 + t') (by simpa [add_sub_cancel_left, habs] using hlt) (hy₀_eq.symm ▸ hy₀B)
  -- Since `r > 0`, `r ≥ 3 * min s r` forces `s < r`, `3 * s ≤ r`, and `s < 1/6`!
  have hs_lt_r : s < r := by
    by_contra hge; push Not at hge
    have : min s r = r := min_eq_right hge
    rw [this] at hr_ge_3min; linarith
  have h3s_le_r : 3 * s ≤ r := by
    rwa [min_eq_left hs_lt_r.le] at hr_ge_3min
  have hs_lt_sixth : s < 1 / 6 := by
    rw [min_eq_left hs_lt_r.le] at h3min_lt; linarith
  -- Step 4b: `(1/2 + s : 𝕋) ∈ K` (by reflection invariance and `‖x₀ - half‖ = s`), so `(1/2 + 3s : 𝕋) ∈ B` by (R3)!
  have hhalf_add_s_K : ((1 / 2 + s : ℝ) : CircleT) ∈ K := by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x₀ - half)
    let t' := t - (round t : ℝ)
    have hmk : (t' : CircleT) = x₀ - half := by
      have hround : (((round t : ℤ) : ℝ) : CircleT) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨round t, by simp⟩
      rw [QuotientAddGroup.mk_sub, hround, sub_zero, ht]
    have habs : |t'| = s := by dsimp only [s, t']; rw [← ht, UnitAddCircle.norm_eq]
    have hx₀_eq : ((1 / 2 + t' : ℝ) : CircleT) = x₀ := by
      rw [QuotientAddGroup.mk_add, ← half, hmk]; abel
    rcases abs_cases t' with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · have ht' : t' = s := by linarith
      rw [← ht', hx₀_eq]; exact hx₀K
    · have ht' : t' = -s := by linarith
      have hnegK : -x₀ ∈ K := (hrefl x₀).mp hx₀K
      have hneg_eq : ((1 / 2 + s : ℝ) : CircleT) = -x₀ := by
        rw [← hx₀_eq, ht', QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, neg_add,
          ← half, neg_half, ← QuotientAddGroup.mk_neg, neg_neg]
      rwa [hneg_eq]
  have hhalf_add_3s_B : ((1 / 2 + 3 * s : ℝ) : CircleT) ∈ B := by
    by_contra hU3s
    have hUs : ((1 / 2 + s : ℝ) : CircleT) ∉ B :=
      hU_of_lt (1 / 2 + s) (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have h3eq := htriple s
    exact fiveSlot_R3 hsurv hUs (h3eq ▸ hU3s) hhalf_add_s_K
  -- Step 4c: The Book witness `t = 7/18 + s/3` drives `(1/2 + 3s : 𝕋) ∈ U`, contradiction!
  have hU_of_3s : ∀ u : ℝ, |u - 1 / 2| < 3 * s → ((u : ℝ) : CircleT) ∉ B :=
    fun u hu => hU_of_lt u (lt_of_lt_of_le hu h3s_le_r)
  let t : ℝ := 7 / 18 + s / 3
  -- (i) `t ∈ U`
  have ht_U : ((t : ℝ) : CircleT) ∉ B := by
    apply hU_of_3s t
    simp only [t]; rw [abs_lt]; constructor <;> linarith
  -- (ii) `2 • (-2t) = 4/9 - 4s/3 ∈ U` ⇒ `-2t ∈ V`
  have h2neg2t_U : (2 • ((2 / 9 - 2 * s / 3 : ℝ) : CircleT)) ∉ B := by
    have heq : 2 • ((2 / 9 - 2 * s / 3 : ℝ) : CircleT) = ((4 / 9 - 4 * s / 3 : ℝ) : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
    rw [heq]
    apply hU_of_3s
    rw [abs_lt]; constructor <;> linarith
  have hneg2t_V : ((2 / 9 - 2 * s / 3 : ℝ) : CircleT) ∉ K :=
    fun h => h2neg2t_U ⟨_, h, rfl⟩
  -- (iii) `3 • (-2t) = 2/3 - 2s ∈ U`
  have h3neg2t_U : (3 • ((2 / 9 - 2 * s / 3 : ℝ) : CircleT)) ∉ B := by
    have heq : 3 • ((2 / 9 - 2 * s / 3 : ℝ) : CircleT) = ((2 / 3 - 2 * s : ℝ) : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
    rw [heq]
    apply hU_of_3s
    rw [abs_lt]; constructor <;> linarith
  -- By (R2), `-2t ∈ U`, hence by reflection `2t ∈ U`, hence `t ∈ V`!
  have hneg2t_U : ((2 / 9 - 2 * s / 3 : ℝ) : CircleT) ∉ B :=
    antipodalFree_R2 hsurv haf hneg2t_V h3neg2t_U
  have h2t_U : (2 • ((t : ℝ) : CircleT)) ∉ B := by
    have heq : 2 • ((t : ℝ) : CircleT) = -((2 / 9 - 2 * s / 3 : ℝ) : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
      refine ⟨-1, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one, t]
      push_cast; ring
    rw [heq]
    intro hmem
    exact hneg2t_U ((hBrefl _).mpr hmem)
  have ht_V : ((t : ℝ) : CircleT) ∉ K := fun h => h2t_U ⟨_, h, rfl⟩
  -- (iv) By (R1) at `t ∈ V ∩ U`, `3 • t = 1/6 + s ∈ U`!
  have h3t_U : ((1 / 6 + s : ℝ) : CircleT) ∉ B := by
    have heq : 3 • ((t : ℝ) : CircleT) = ((1 / 6 + s : ℝ) : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
      refine ⟨-1, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one, t]
      push_cast; ring
    rw [← heq]
    exact antipodalFree_R1 hsurv haf ht_V ht_U
  -- (v) `2 • (1/6 + s) = 1/3 + 2s ∈ U` ⇒ `1/6 + s ∈ V`!
  have h6t_U : (2 • ((1 / 6 + s : ℝ) : CircleT)) ∉ B := by
    have heq : 2 • ((1 / 6 + s : ℝ) : CircleT) = ((1 / 3 + 2 * s : ℝ) : CircleT) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
    rw [heq]
    apply hU_of_3s
    rw [abs_lt]; constructor <;> linarith
  have h3t_V : ((1 / 6 + s : ℝ) : CircleT) ∉ K := fun h => h6t_U ⟨_, h, rfl⟩
  -- (vi) By (R1) at `1/6 + s ∈ V ∩ U`, `3 • (1/6 + s) = 1/2 + 3s ∈ U` — contradiction!
  have h9t_U := antipodalFree_R1 hsurv haf h3t_V h3t_U
  have h9eq : 3 • ((1 / 6 + s : ℝ) : CircleT) = ((1 / 2 + 3 * s : ℝ) : CircleT) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; push_cast; ring
  rw [h9eq] at h9t_U
  exact h9t_U hhalf_add_3s_B

/-- **Theorem B3 (Sharp reflection-invariant semicircle obstruction).**
No nonempty closed reflection-invariant five-slot survivor fits in any closed
arc shorter than `1/2` turn (`180°`). -/
theorem not_subset_closedArc_half_of_reflectionInvariant {K : Set CircleT} (hK : IsClosed K)
    (hsurv : FiveSlotSurvivor K) (hrefl : ReflectionInvariant K)
    {a L : ℝ} (hL : L < 1 / 2) (hsub : K ⊆ closedArc a L) : K = ∅ := by
  by_contra hne
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have haf : AntipodalFree K := antipodalFree_of_subset_closedArc hL hsub
  obtain ⟨h0K, x, hxK, hx_dist⟩ := reflectionInvariant_antipodalFree_gap hK hKne hsurv hrefl haf
  -- Since `0 ∈ K ⊆ closedArc a L` and `L < 1/2`, shift the arc so `0 ∈ [a', a' + L]`.
  obtain ⟨t₀, ht₀, ht₀0⟩ := hsub h0K
  rw [QuotientAddGroup.eq_zero_iff] at ht₀0
  obtain ⟨k₀, hk₀⟩ := ht₀0
  simp only [zsmul_eq_mul, mul_one] at hk₀
  -- Every `y ∈ K` lifts to `u ∈ [a - k₀, a - k₀ + L]` containing `0`, AND `-y ∈ K` lifts too!
  obtain ⟨t₁, ht₁, ht₁x⟩ := hsub hxK
  obtain ⟨t₂, ht₂, ht₂nx⟩ := hsub ((hrefl x).mp hxK)
  -- Check `‖x‖ = |t₁ - k₀|`: actually `t₁ - t₀` and `t₂ - t₀` lie in `[-L, L]`!
  -- Moreover `(t₁ - t₀) + (t₂ - t₀) ∈ ℤ` since `x + (-x) = 0`!
  -- Since `|(t₁ - t₀) + (t₂ - t₀)| ≤ 2L < 1`, we MUST have `(t₁ - t₀) + (t₂ - t₀) = 0`!
  have hsum_zero : ((t₁ - t₀ + (t₂ - t₀) : ℝ) : CircleT) = 0 := by
    have ht0_mk : (t₀ : CircleT) = 0 := by
      rw [← hk₀]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨k₀, by simp⟩
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub,
      ht0_mk, sub_zero, sub_zero, ht₁x, ht₂nx, add_neg_cancel]
  rw [QuotientAddGroup.eq_zero_iff] at hsum_zero
  obtain ⟨m, hm⟩ := hsum_zero
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1_le : |t₁ - t₀| ≤ L := by
    rw [abs_le]; exact ⟨by linarith [ht₀.1, ht₀.2, ht₁.1, ht₁.2], by linarith [ht₀.1, ht₀.2, ht₁.1, ht₁.2]⟩
  have h2_le : |t₂ - t₀| ≤ L := by
    rw [abs_le]; exact ⟨by linarith [ht₀.1, ht₀.2, ht₂.1, ht₂.2], by linarith [ht₀.1, ht₀.2, ht₂.1, ht₂.2]⟩
  have hm0 : m = 0 := by
    have habs : |(m : ℝ)| < 1 := by
      have : |(t₁ - t₀) + (t₂ - t₀)| ≤ |t₁ - t₀| + |t₂ - t₀| := abs_add_le _ _
      rw [← hm] at this; linarith
    have habsZ : |m| < 1 := by exact_mod_cast habs
    exact abs_lt.mp habsZ |> fun ⟨h1, h2⟩ => by omega
  rw [hm0, Int.cast_zero] at hm
  -- So `t₂ - t₀ = -(t₁ - t₀)`, and BOTH `t₁, t₂ ∈ [a, a + L]`, hence `|t₁ - t₂| = 2 |t₁ - t₀| ≤ L`!
  have h2dist : 2 * |t₁ - t₀| ≤ L := by
    have hdiff : t₁ - t₂ = 2 * (t₁ - t₀) := by linarith
    have hle : |t₁ - t₂| ≤ L := by
      rw [abs_le]; exact ⟨by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2], by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]⟩
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    exact hle
  -- Thus `‖x‖ ≤ |t₁ - t₀| ≤ L / 2 < 1/4`, so `‖x - half‖ ≥ ‖half‖ - ‖x‖ > 1/2 - 1/4 = 1/4 > 1/30`!
  have hx_norm : ‖x‖ ≤ L / 2 := by
    have ht0_mk : (t₀ : CircleT) = 0 := by
      rw [← hk₀]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨k₀, by simp⟩
    have hx_eq : ((t₁ - t₀ : ℝ) : CircleT) = x := by
      rw [QuotientAddGroup.mk_sub, ht0_mk, sub_zero, ht₁x]
    rw [← hx_eq]
    exact (norm_mk_le_abs (t₁ - t₀)).trans (by linarith)
  have hhalf_norm : ‖half‖ = 1 / 2 := by
    have := @AddCircle.norm_half_period_eq (1 : ℝ)
    simpa [half] using this
  have htri : ‖half‖ ≤ ‖x‖ + ‖x - half‖ := by
    calc ‖half‖ = ‖x - (x - half)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - half‖ := norm_sub_le _ _
  linarith

/-- **Sharpness witness for Theorem B3:** EVERY closed semicircle `[a, a + 1/2]`
is a nonempty closed five-slot survivor. -/
theorem closedArc_half_fiveSlotSurvivor (a : ℝ) :
    FiveSlotSurvivor (closedArc a (1 / 2)) := by
  -- Every antipodal pair `{z, z + half}` meets `closedArc a (1/2)`.
  have hpair : ∀ z : CircleT, z ∈ closedArc a (1 / 2) ∨ z + half ∈ closedArc a (1 / 2) := by
    intro z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    let u := t - a - Int.floor (t - a)
    have hu0 : 0 ≤ u := Int.fract_nonneg (t - a)
    have hu1 : u < 1 := Int.fract_lt_one (t - a)
    by_cases hle : u ≤ 1 / 2
    · left
      refine ⟨a + u, ⟨by linarith, by linarith⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      refine ⟨Int.floor (t - a), ?_⟩
      simp only [zsmul_eq_mul, mul_one, u]; ring
    · right
      refine ⟨a + u - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [half, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
      refine ⟨Int.floor (t - a) + 1, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_one, u]; ring
  -- Since BOTH `{slot 1 w, slot 2 w}` and `{slot 3 w, slot 4 w}` are antipodal pairs,
  -- at least two distinct slots always lie in `closedArc a (1/2)`!
  intro w i _
  rcases hpair w with h1 | h2 <;> rcases hpair (3 • w) with h3 | h4
  · fin_cases i
    · exact ⟨1, by decide, h1⟩
    · exact ⟨3, by decide, h3⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨1, by decide, h1⟩
  · fin_cases i
    · exact ⟨1, by decide, h1⟩
    · exact ⟨4, by decide, h4⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨1, by decide, h1⟩
  · fin_cases i
    · exact ⟨2, by decide, h2⟩
    · exact ⟨2, by decide, h2⟩
    · exact ⟨3, by decide, h3⟩
    · exact ⟨2, by decide, h2⟩
    · exact ⟨2, by decide, h2⟩
  · fin_cases i
    · exact ⟨2, by decide, h2⟩
    · exact ⟨2, by decide, h2⟩
    · exact ⟨4, by decide, h4⟩
    · exact ⟨2, by decide, h2⟩
    · exact ⟨2, by decide, h2⟩

theorem reflectionInvariant_closedArc_centered (c : ℝ) :
    ReflectionInvariant (closedArc (-c) (2 * c)) := by
  have h1 : ∀ {x : CircleT}, x ∈ closedArc (-c) (2 * c) → -x ∈ closedArc (-c) (2 * c) := by
    rintro x ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [QuotientAddGroup.mk_neg]⟩
  intro x
  exact ⟨h1, fun h => by simpa using h1 h⟩

/-- One step of the quarter-circle contraction: if a nonempty closed five-slot
survivor `K` lies in `closedArc a L` with `L < 1/4`, then `1/6 ≤ L` AND
`K ⊆ closedArc a' (3 * L - 1 / 2)` for some `a'`. -/
theorem quarterCircle_shrink {K : Set CircleT} (hKne : K.Nonempty)
    (hsurv : FiveSlotSurvivor K) {a L : ℝ} (hL : L < 1 / 4) (hsub : K ⊆ closedArc a L) :
    1 / 6 ≤ L ∧ ∃ a' : ℝ, K ⊆ closedArc a' (3 * L - 1 / 2) := by
  have haf : AntipodalFree K := antipodalFree_of_subset_closedArc (by linarith) hsub
  have hL0 : 0 ≤ L := by
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := hsub hx
    linarith
  -- For any `x ∈ K`, lifting `x = (t : 𝕋)` with `t ∈ [a, a + L]`, examine the 3 cube roots.
  have hpoint : ∀ x ∈ K, x ∈ closedArc (3 * a) (3 * L - 1 / 2) ∨
      x ∈ closedArc (3 * a + 1 / 2) (3 * L - 1 / 2) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hsub hx
    let w (k : Fin 3) : CircleT := (((t + (k.val : ℝ)) / 3 : ℝ) : CircleT)
    -- For each `k : Fin 3`, `slot 3 (w k) = (t : 𝕋) ∈ K` and `slot 4 (w k) ∉ K` (antipodal-free).
    have hhit : ∀ k : Fin 3, w k ∈ K ∨ w k + half ∈ K ∨ 2 • w k ∈ K := by
      intro k
      have h3w : 3 • w k = (t : CircleT) := by
        simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
        refine ⟨-(k.val : ℤ), ?_⟩
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]; push_cast; ring
      have h3mem : slot 3 (w k) ∈ K := by simpa [slot, h3w] using hx
      obtain ⟨j, hjne, hjmem⟩ := hsurv (w k) 3 h3mem
      fin_cases j
      · exact Or.inr (Or.inr hjmem)
      · exact Or.inl hjmem
      · exact Or.inr (Or.inl hjmem)
      · exact absurd rfl hjne
      · exfalso; simp only [slot, h3w] at hjmem; exact haf _ hx hjmem
    -- Any two points of `K` have distance `≤ L < 1/3`, while `w k₁ - w k₂` has norm `1/3` for `k₁ ≠ k₂`.
    have hdist_K : ∀ y₁ ∈ K, ∀ y₂ ∈ K, dist y₁ y₂ ≤ L := by
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨u₁, hu₁, rfl⟩ := hsub hy₁
      obtain ⟨u₂, hu₂, rfl⟩ := hsub hy₂
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      refine (norm_mk_le_abs (u₁ - u₂)).trans ?_
      rw [abs_le]; exact ⟨by linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2], by linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]⟩
    have hdiff_third : ∀ {k₁ k₂ : Fin 3}, k₁ ≠ k₂ → (1 : ℝ) / 3 ≤ dist (w k₁) (w k₂) := by
      intro k₁ k₂ hne
      have hne_w : w k₁ ≠ w k₂ := by
        intro heq
        have h3 : (((((k₁.val : ℝ) - (k₂.val : ℝ)) / 3 : ℝ)) : CircleT) = 0 := by
          have hsub : w k₁ - w k₂ = 0 := sub_eq_zero.mpr heq
          rw [show ((((k₁.val : ℝ) - (k₂.val : ℝ)) / 3 : ℝ) : CircleT) = w k₁ - w k₂ by
            simp only [w, ← QuotientAddGroup.mk_sub]; congr 1; ring]
          exact hsub
        rw [QuotientAddGroup.eq_zero_iff] at h3
        obtain ⟨z, hz⟩ := h3
        simp only [zsmul_eq_mul, mul_one] at hz
        have h3z : (k₁.val : ℤ) - (k₂.val : ℤ) = 3 * z := by
          have : ((k₁.val : ℝ) - (k₂.val : ℝ)) = 3 * (z : ℝ) := by linarith
          exact_mod_cast this
        have hk1 := k₁.isLt; have hk2 := k₂.isLt
        have : k₁.val = k₂.val := by omega
        exact hne (Fin.ext this)
      have h3eq : 3 ^ 1 • w k₁ = 3 ^ 1 • w k₂ := by
        have h1 : ∀ k : Fin 3, 3 • w k = (t : CircleT) := fun k => by
          simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
          exact ⟨-(k.val : ℤ), by simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]; push_cast; ring⟩
        simp [h1]
      simpa using dist_ge_inv_pow_of_nsmul_eq (d := 3) (m := 1) (by omega) hne_w h3eq
    -- Each of the 3 predicates `w k ∈ K`, `w k + half ∈ K`, `2 • w k ∈ K` holds for AT MOST ONE `k`.
    have huniq1 : ∀ k₁ k₂ : Fin 3, w k₁ ∈ K → w k₂ ∈ K → k₁ = k₂ := by
      intro k₁ k₂ h1 h2; by_contra hne
      linarith [hdist_K _ h1 _ h2, hdiff_third hne]
    have huniq2 : ∀ k₁ k₂ : Fin 3, w k₁ + half ∈ K → w k₂ + half ∈ K → k₁ = k₂ := by
      intro k₁ k₂ h1 h2; by_contra hne
      have hd : dist (w k₁ + half) (w k₂ + half) = dist (w k₁) (w k₂) := by
        simp [dist_eq_norm]
      linarith [hdist_K _ h1 _ h2, hdiff_third hne]
    have huniq3 : ∀ k₁ k₂ : Fin 3, 2 • w k₁ ∈ K → 2 • w k₂ ∈ K → k₁ = k₂ := by
      intro k₁ k₂ h1 h2; by_contra hne
      have hne2 : 2 • w k₁ ≠ 2 • w k₂ := by
        intro heq
        rcases two_nsmul_eq_iff.mp heq with heq' | heq'
        · linarith [hdiff_third hne, show dist (w k₁) (w k₂) = 0 by simp [heq']]
        · have h3eq : 3 • w k₁ = 3 • w k₂ := by
            have h' : ∀ k : Fin 3, 3 • w k = (t : CircleT) := fun k => by
              simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
              exact ⟨-(k.val : ℤ), by simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]; push_cast; ring⟩
            rw [h', h']
          rw [heq', smul_add, three_nsmul_half] at h3eq
          exact half_ne_zero (add_left_cancel (h3eq.trans (add_zero _).symm))
      have h3eq : 3 ^ 1 • (2 • w k₁) = 3 ^ 1 • (2 • w k₂) := by
        have h' : ∀ k : Fin 3, 3 • w k = (t : CircleT) := fun k => by
          simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
          exact ⟨-(k.val : ℤ), by simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]; push_cast; ring⟩
        simp only [pow_one, smul_comm 3 2, h']
      have := dist_ge_inv_pow_of_nsmul_eq (d := 3) (m := 1) (by omega) hne2 h3eq
      norm_num at this
      linarith [hdist_K _ h1 _ h2]
    -- Since there are 3 values of `k : Fin 3` and each of the 3 branches hits at most one `k`,
    -- both branch 1 and branch 2 MUST be hit!
    have hex1 : ∃ k₁ : Fin 3, w k₁ ∈ K := by
      by_contra hnone; push Not at hnone
      -- All 3 values of `k` must fall into the remaining 2 branches, pigeonhole!
      rcases hhit 0 with h0 | h0 | h0; · exact hnone 0 h0
      all_goals rcases hhit 1 with h1 | h1 | h1; · exact hnone 1 h1
      all_goals rcases hhit 2 with h2 | h2 | h2; · exact hnone 2 h2
      · exact absurd (huniq2 0 1 h0 h1) (by decide)
      · exact absurd (huniq2 0 1 h0 h1) (by decide)
      · exact absurd (huniq2 0 2 h0 h2) (by decide)
      · exact absurd (huniq3 1 2 h1 h2) (by decide)
      · exact absurd (huniq2 1 2 h1 h2) (by decide)
      · exact absurd (huniq3 0 2 h0 h2) (by decide)
      · exact absurd (huniq3 0 1 h0 h1) (by decide)
      · exact absurd (huniq3 0 1 h0 h1) (by decide)
    have hex2 : ∃ k₂ : Fin 3, w k₂ + half ∈ K := by
      by_contra hnone; push Not at hnone
      rcases hhit 0 with h0 | h0 | h0
      · rcases hhit 1 with h1 | h1 | h1
        · exact absurd (huniq1 0 1 h0 h1) (by decide)
        · exact hnone 1 h1
        · rcases hhit 2 with h2 | h2 | h2
          · exact absurd (huniq1 0 2 h0 h2) (by decide)
          · exact hnone 2 h2
          · exact absurd (huniq3 1 2 h1 h2) (by decide)
      · exact hnone 0 h0
      · rcases hhit 1 with h1 | h1 | h1
        · rcases hhit 2 with h2 | h2 | h2
          · exact absurd (huniq1 1 2 h1 h2) (by decide)
          · exact hnone 2 h2
          · exact absurd (huniq3 0 2 h0 h2) (by decide)
        · exact hnone 1 h1
        · exact absurd (huniq3 0 1 h0 h1) (by decide)
    obtain ⟨k₁, hk₁⟩ := hex1
    obtain ⟨k₂, hk₂⟩ := hex2
    have hk12 : k₁ ≠ k₂ := fun h => haf _ hk₁ (h ▸ hk₂)
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := hsub hk₁
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := hsub hk₂
    -- `u₁ - u₂ ≡ (k₁ - k₂)/3 - 1/2 (mod 1)`, which is `± 1/6 (mod 1)`.
    -- Since `|u₁ - u₂| ≤ L < 1/4`, we get `|u₁ - u₂| = 1/6`!
    have hdiff_eq : ((u₁ - u₂ : ℝ) : CircleT) = ((((k₁.val : ℝ) - (k₂.val : ℝ)) / 3 - 1 / 2 : ℝ) : CircleT) := by
      rw [QuotientAddGroup.mk_sub, hu₁_eq, hu₂_eq]
      simp only [w, half, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
      congr 1; ring
    have hdiff_abs : |u₁ - u₂| = 1 / 6 := by
      have hle_half : |u₁ - u₂| ≤ 1 / 2 := by
        rw [abs_le]; exact ⟨by linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2], by linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]⟩
      have h1 := norm_mk_eq_abs_of_le_half hle_half
      rw [hdiff_eq] at h1
      fin_cases k₁ <;> fin_cases k₂
      · exact absurd rfl hk12
      · have : (((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 3 - 1 / 2 = (-1 : ℤ) + (1 / 6 : ℝ) := by norm_num
        rw [this, QuotientAddGroup.mk_add] at h1
        have h0 : (((-1 : ℤ) : ℝ) : CircleT) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨-1, by simp⟩
        rw [h0, zero_add, norm_mk_eq_abs_of_le_half (by norm_num)] at h1
        norm_num at h1; linarith
      · have : (((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / 3 - 1 / 2 = (-1 : ℤ) + (-1 / 6 : ℝ) := by norm_num
        rw [this, QuotientAddGroup.mk_add] at h1
        have h0 : (((-1 : ℤ) : ℝ) : CircleT) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨-1, by simp⟩
        rw [h0, zero_add, norm_mk_eq_abs_of_le_half (by norm_num)] at h1
        norm_num at h1; linarith
      · have : (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / 3 - 1 / 2 = (-1 / 6 : ℝ) := by norm_num
        rw [this, norm_mk_eq_abs_of_le_half (by norm_num)] at h1
        norm_num at h1; linarith
      · exact absurd rfl hk12
      · have : (((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / 3 - 1 / 2 = (-1 : ℤ) + (1 / 6 : ℝ) := by norm_num
        rw [this, QuotientAddGroup.mk_add] at h1
        have h0 : (((-1 : ℤ) : ℝ) : CircleT) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨-1, by simp⟩
        rw [h0, zero_add, norm_mk_eq_abs_of_le_half (by norm_num)] at h1
        norm_num at h1; linarith
      · have : (((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / 3 - 1 / 2 = (1 / 6 : ℝ) := by norm_num
        rw [this, norm_mk_eq_abs_of_le_half (by norm_num)] at h1
        norm_num at h1; linarith
      · have : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 3 - 1 / 2 = (-1 / 6 : ℝ) := by norm_num
        rw [this, norm_mk_eq_abs_of_le_half (by norm_num)] at h1
        norm_num at h1; linarith
      · exact absurd rfl hk12
    -- Split on `u₁ ≤ u₂` vs `u₂ ≤ u₁`: the smaller lies in `[a, a + L - 1/6]`!
    have h3w_eq : ∀ k : Fin 3, 3 • w k = (t : CircleT) := fun k => by
      simp only [w, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, QuotientAddGroup.eq]
      exact ⟨-(k.val : ℤ), by simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]; push_cast; ring⟩
    rcases le_or_gt u₁ u₂ with hle | hgt
    · -- `u₁ = u₂ - 1/6 ∈ [a, a + L - 1/6]`, so `3 * u₁ ∈ [3a, 3a + 3L - 1/2]` and `(3 * u₁ : 𝕋) = (t : 𝕋)`!
      have hu₁_hi : u₁ ≤ a + L - 1 / 6 := by
        rw [abs_of_nonpos (by linarith)] at hdiff_abs; linarith [hu₂.2]
      left
      refine ⟨3 * u₁, ⟨by linarith [hu₁.1], by linarith⟩, ?_⟩
      have : ((3 * u₁ : ℝ) : CircleT) = 3 • ((u₁ : ℝ) : CircleT) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; norm_num
      rw [this, hu₁_eq, h3w_eq k₁]
    · -- `u₂ = u₁ - 1/6 ∈ [a, a + L - 1/6]`, so `3 * u₂ + 1/2 ∈ [3a + 1/2, 3a + 1/2 + 3L - 1/2]`!
      have hu₂_hi : u₂ ≤ a + L - 1 / 6 := by
        rw [abs_of_pos (by linarith)] at hdiff_abs; linarith [hu₁.2]
      right
      refine ⟨3 * u₂ + 1 / 2, ⟨by linarith [hu₂.1], by linarith⟩, ?_⟩
      have : ((3 * u₂ + 1 / 2 : ℝ) : CircleT) = 3 • ((u₂ : ℝ) : CircleT) + half := by
        rw [QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, ← half]; norm_num
      rw [this, hu₂_eq, smul_add, three_nsmul_half, add_half_invol, h3w_eq k₂]
  -- Deduce `1/6 ≤ L` from nonemptiness of `K` and `hpoint`!
  have hsixth : 1 / 6 ≤ L := by
    obtain ⟨x, hx⟩ := hKne
    rcases hpoint x hx with ⟨u, ⟨hu1, hu2⟩, _⟩ | ⟨u, ⟨hu1, hu2⟩, _⟩ <;> linarith
  refine ⟨hsixth, ?_⟩
  -- Since `closedArc a L` has diameter `≤ L`, while the two antipodal arcs have mutual distance
  -- `≥ 1/2 - (3L - 1/2) = 1 - 3L > L`, `K` must lie inside ONE of the two arcs!
  by_cases h1 : K ⊆ closedArc (3 * a) (3 * L - 1 / 2)
  · exact ⟨3 * a, h1⟩
  · refine ⟨3 * a + 1 / 2, fun y hy => ?_⟩
    rcases hpoint y hy with hy1 | hy2
    · exfalso
      rw [Set.not_subset] at h1
      obtain ⟨x, hxK, hx1⟩ := h1
      have hx2 : x ∈ closedArc (3 * a + 1 / 2) (3 * L - 1 / 2) := (hpoint x hxK).resolve_left hx1
      -- Compare `dist x y ≤ L` (both in `closedArc a L`) against `dist x y ≥ 1 - 3L > L`!
      obtain ⟨r₁, hr₁, rfl⟩ := hsub hy
      obtain ⟨r₂, hr₂, rfl⟩ := hsub hxK
      obtain ⟨u₁, hu₁, hu₁_eq⟩ := hy1
      obtain ⟨u₂, hu₂, hu₂_eq⟩ := hx2
      have hdist_le : ‖((r₂ : ℝ) : CircleT) - ((r₁ : ℝ) : CircleT)‖ ≤ L := by
        rw [← QuotientAddGroup.mk_sub]
        refine (norm_mk_le_abs (r₂ - r₁)).trans ?_
        rw [abs_le]; exact ⟨by linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2], by linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]⟩
      have hmk_eq : ((u₂ - u₁ : ℝ) : CircleT) = ((r₂ : ℝ) : CircleT) - ((r₁ : ℝ) : CircleT) := by
        rw [QuotientAddGroup.mk_sub, hu₂_eq, hu₁_eq]
      -- `u₂ - u₁ ∈ [1/2 - (3L - 1/2), 1/2 + (3L - 1/2)] = [1 - 3L, 3L]`, and `1 - 3L > 1/4`, `3L < 3/4`!
      have hlo : 1 - 3 * L ≤ u₂ - u₁ := by linarith [hu₁.2, hu₂.1]
      have hhi : u₂ - u₁ ≤ 3 * L := by linarith [hu₁.1, hu₂.2]
      have hdist_ge : 1 - 3 * L ≤ ‖((u₂ - u₁ : ℝ) : CircleT)‖ := by
        by_cases hmid : u₂ - u₁ ≤ 1 / 2
        · have habs : |u₂ - u₁| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith)]; exact hmid
          rw [norm_mk_eq_abs_of_le_half habs, abs_of_nonneg (by linarith)]; exact hlo
        · have heq : ((u₂ - u₁ : ℝ) : CircleT) = ((u₂ - u₁ - 1 : ℝ) : CircleT) := by
            rw [QuotientAddGroup.eq]; exact ⟨-1, by simp; ring⟩
          rw [heq]
          have habs : |u₂ - u₁ - 1| ≤ 1 / 2 := by rw [abs_of_neg (by linarith)]; linarith
          rw [norm_mk_eq_abs_of_le_half habs, abs_of_neg (by linarith)]; linarith
      rw [hmk_eq] at hdist_ge
      linarith
    · exact hy2

/-- **Theorem B1 (Open quarter-circle exclusion for arbitrary five-slot survivors).**
No nonempty closed five-slot survivor fits in any closed arc shorter than `1/4` turn (`90°`). -/
theorem not_subset_closedArc_quarter {K : Set CircleT}
    (hsurv : FiveSlotSurvivor K) {a L : ℝ} (hL : L < 1 / 4) (hsub : K ⊆ closedArc a L) :
    K = ∅ := by
  by_contra hne
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  -- Iterating `quarterCircle_shrink` `n` times triples `1/4 - L` at every step!
  have hiter : ∀ n : ℕ, ∃ a_n L_n : ℝ,
      L_n < 1 / 4 ∧ 1 / 4 - L_n = 3 ^ n * (1 / 4 - L) ∧ K ⊆ closedArc a_n L_n := by
    intro n
    induction n with
    | zero => exact ⟨a, L, hL, by simp, hsub⟩
    | succ n ih =>
      obtain ⟨a_n, L_n, hLn, hgap, hsub_n⟩ := ih
      obtain ⟨_, a', hsub'⟩ := quarterCircle_shrink hKne hsurv hLn hsub_n
      refine ⟨a', 3 * L_n - 1 / 2, by linarith, ?_, hsub'⟩
      rw [pow_succ']
      linarith
  have hpos : 0 < 1 / 4 - L := by linarith
  have htend : Tendsto (fun n : ℕ => (3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp htend) ((1 / 4) / (1 / 4 - L))).exists
  obtain ⟨a_n, L_n, hLn, hgap, hsub_n⟩ := hiter n
  obtain ⟨hsixth, _⟩ := quarterCircle_shrink hKne hsurv hLn hsub_n
  have hmul : (1 / 4 : ℝ) ≤ (3 : ℝ) ^ n * (1 / 4 - L) := by
    have := (div_le_iff₀ hpos).mp hn
    linarith
  linarith

end DleenMath.MultiScale.CartierFiveSlot
