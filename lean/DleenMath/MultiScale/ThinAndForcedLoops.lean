import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import DleenMath.MultiScale.MultiScaleDeepBook
import DleenMath.MultiScale.ForwardCoreAndThin

/-!
# Thin-survivor binomial bounds and forced-loop nesting obstructions (Paper 02)

This module formalizes:
1. **The function-field model `FFSeries := ℕ → ZMod 2`** with `D_ff` (left shift),
   `E_ff = 1 + D_ff`, prefix cylinders, and Haar probability measure `ffHaar`.
2. **Theorem 3.2 (`thm:thin` counting bound):** Every nonempty closed two-scale survivor `B`
   whose overlap `B ∩ (B + κ)` is countable satisfies `N_n(B) ≥ Nat.choose n (n / 2)`, proved for
   **both** `(2, 3)` on `CircleT` and `(shift, 1 + shift)` on `FFSeries`.
3. **Theorem 4.2 (`thm:loops`):** Forced-edge reachability, forced return loop full-cylinder
   filling, and the pure-kernel `decide` certificate for the depth-7 `S7` witness proving
   `ffHaar B ≥ 35 / 128` for every nonempty closed sub-survivor `B ⊆ Cyl(S7)`.
-/

namespace DleenMath.MultiScale.ThinAndForcedLoops

open Set MeasureTheory Filter
open DleenMath.MultiScale.TwoScaleCovering DleenMath.MultiScale.TwoScaleLogGauge
open DleenMath.MultiScale.CartierFiveSlot DleenMath.MultiScale.MultiScaleRigidityBook
open DleenMath.MultiScale.MultiScaleDeepBook DleenMath.MultiScale.ForwardCoreAndThin
open scoped ENNReal NNReal Topology

/-! ## Section 1: Abstract binomial thin-survivor bound (Theorem 3.2) -/

section AbstractThin

variable {G : Type*} [AddCommGroup G]

/-- Under a 2-to-1 surjective endomorphism `D` with `ker D = {0, κ}` and commuting `E` with
    `E κ = κ`, injective on `ker D^n` and with finite fibres, any uncountable survivor `B` with
    countable overlap `B ∩ (B + κ)` contains at least `Nat.choose n j` distinct points in a single
    `D^n`-fibre for every `j ≤ n`. -/
theorem thin_survivor_fibre_card_ge_choose
    (D E : AddMonoid.End G) (hD_surj : Function.Surjective D)
    (hcomm : ∀ x, D (E x) = E (D x))
    {κ : G} (hκ_ne : κ ≠ 0) (hκ_ker : D κ = 0)
    (hker2 : ∀ z, D z = 0 → z = 0 ∨ z = κ)
    (hEκ : E κ = κ)
    (hE_inj_ker : ∀ m z, (D^[m]) z = 0 → E z = 0 → z = 0)
    (hE_fin : ∀ y : G, (E ⁻¹' {y}).Finite)
    {B : Set G} (hB_unc : ¬ B.Countable)
    (hB_surv : ∀ x, D x ∈ B → x ∈ B ∨ E x ∈ B)
    (hB_thin : (B ∩ ((· + κ) '' B)).Countable)
    (n j : ℕ) (hjn : j ≤ n) :
    ∃ (z0 : G) (S : Finset G), (S : Set G) ⊆ B ∧ (∀ y ∈ S, (D^[n]) y = z0) ∧ S.card = Nat.choose n j := by
  classical
  have hcomm_iter (m : ℕ) (x : G) : (D^[m]) (E x) = E ((D^[m]) x) :=
    (show Function.Commute D E from hcomm).iterate_left m x
  have hcomm_iter2 (m k : ℕ) (x : G) : (D^[m]) ((E^[k]) x) = (E^[k]) ((D^[m]) x) :=
    (show Function.Commute (D^[m]) E from hcomm_iter m).iterate_right k x
  have hE_iter_fin (k : ℕ) (y : G) : ((E^[k]) ⁻¹' {y}).Finite := by
    induction k generalizing y with
    | zero => simpa using finite_singleton y
    | succ k ih =>
      have heq : (E^[k + 1]) ⁻¹' {y} = ⋃ z ∈ (E ⁻¹' {y}), (E^[k]) ⁻¹' {z} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop, Function.iterate_succ_apply']
        exact ⟨fun hx => ⟨(E^[k]) x, hx, rfl⟩, fun ⟨z, hz, hxz⟩ => hxz ▸ hz⟩
      rw [heq]
      exact (hE_fin y).biUnion fun z _ => ih z
  have hE_iter_preimage_countable (k : ℕ) {S : Set G} (hS : S.Countable) :
      ((E^[k]) ⁻¹' S).Countable := by
    have heq : (E^[k]) ⁻¹' S = ⋃ y ∈ S, (E^[k]) ⁻¹' {y} := by ext x; simp
    rw [heq]
    exact hS.biUnion fun y _ => (hE_iter_fin k y).countable
  let A0 : Set G := D '' (B ∩ ((· + κ) '' B))
  let Z : Set G := A0 ∪ E ⁻¹' A0
  have hA0_cnt : A0.Countable := hB_thin.image D
  have hZ_cnt : Z.Countable := hA0_cnt.union (by simpa using hE_iter_preimage_countable 1 hA0_cnt)
  let Bad : Set G := ⋃ (i : ℕ) (k : ℕ), (E^[k]) ⁻¹' ((D^[i]) '' Z)
  have hBad_cnt : Bad.Countable :=
    countable_iUnion fun i => countable_iUnion fun k =>
      hE_iter_preimage_countable k (hZ_cnt.image (D^[i]))
  have hdiff_ne : (B \ Bad).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, diff_eq_empty] at hemp
    exact hB_unc (hBad_cnt.mono hemp)
  obtain ⟨y0, hy0B, hy0Bad⟩ := hdiff_ne
  have hnotZ_step : ∀ y ∈ B, y ∉ Z → ∃! x : G, D x = y ∧ x ∈ B := by
    intro y hyB hyZ
    obtain ⟨x, rfl⟩ := hD_surj y
    have hD_xκ : D (x + κ) = D x := by rw [map_add, hκ_ker, add_zero]
    have hnot_both_B : ¬ (x ∈ B ∧ x + κ ∈ B) := by
      rintro ⟨hxB, hxκB⟩
      have hmemA0 : D x ∈ A0 := ⟨x + κ, ⟨hxκB, ⟨x, hxB, rfl⟩⟩, hD_xκ⟩
      exact hyZ (Or.inl hmemA0)
    have hnot_both_EB : ¬ (E x ∈ B ∧ E (x + κ) ∈ B) := by
      rintro ⟨hExB, hExκB⟩
      have hExκ : E (x + κ) = E x + κ := by rw [map_add, hEκ]
      rw [hExκ] at hExκB
      have hmemA0 : E (D x) ∈ A0 := ⟨E x + κ, ⟨hExκB, ⟨E x, hExB, rfl⟩⟩, by
        rw [map_add, hκ_ker, add_zero, hcomm]⟩
      exact hyZ (Or.inr hmemA0)
    have h1 := hB_surv x hyB
    have h2 := hB_surv (x + κ) (hD_xκ ▸ hyB)
    have huniq : ∀ x' : G, D x' = D x → x' = x ∨ x' = x + κ := by
      intro x' hx'
      have hker : D (x' - x) = 0 := by rw [map_sub, hx', sub_self]
      rcases hker2 _ hker with h0 | hκ'
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (by rw [← hκ']; abel)
    by_cases hxB : x ∈ B
    · refine ⟨x, ⟨rfl, hxB⟩, fun x' ⟨hx'D, hx'B⟩ => ?_⟩
      rcases huniq x' hx'D with rfl | rfl
      · rfl
      · exact absurd ⟨hxB, hx'B⟩ hnot_both_B
    · have hxκB : x + κ ∈ B := by
        have hExB : E x ∈ B := h1.resolve_left hxB
        by_contra hnot
        exact hnot_both_EB ⟨hExB, h2.resolve_left hnot⟩
      refine ⟨x + κ, ⟨hD_xκ, hxκB⟩, fun x' ⟨hx'D, hx'B⟩ => ?_⟩
      rcases huniq x' hx'D with rfl | rfl
      · exact absurd hx'B hxB
      · rfl
  have hnotZ_rep : ∀ y ∈ B, y ∉ Z → ∃! x : G, D x = y ∧ E x ∈ B ∧ x ∉ B := by
    intro y hyB hyZ
    obtain ⟨x0, ⟨hx0D, hx0B⟩, hx0uniq⟩ := hnotZ_step y hyB hyZ
    have hD_x0κ : D (x0 + κ) = y := by rw [map_add, hx0D, hκ_ker, add_zero]
    have hx0κ_notB : x0 + κ ∉ B := by
      intro hmem
      exact hκ_ne (by
        have heq := hx0uniq (x0 + κ) ⟨hD_x0κ, hmem⟩
        have : κ = (x0 + κ) - x0 := by abel
        rw [this, heq, sub_self])
    have hE_x0κ : E (x0 + κ) ∈ B := (hB_surv (x0 + κ) (hD_x0κ ▸ hyB)).resolve_left hx0κ_notB
    refine ⟨x0 + κ, ⟨hD_x0κ, hE_x0κ, hx0κ_notB⟩, fun x' ⟨hx'D, _, hx'notB⟩ => ?_⟩
    have hker : D (x' - x0) = 0 := by rw [map_sub, hx'D, hx0D, sub_self]
    rcases hker2 _ hker with h0 | hκ'
    · exact absurd (sub_eq_zero.mp h0 ▸ hx0B) hx'notB
    · rw [← hκ']; abel
  have hE_iter_inj_ker (k m : ℕ) (z : G) (hz : (D^[m]) z = 0) (hEz : (E^[k]) z = 0) : z = 0 := by
    induction k generalizing z with
    | zero => simpa using hEz
    | succ k ih =>
      apply hE_inj_ker m z hz
      apply ih (E z)
      · rw [hcomm_iter, hz, map_zero]
      · simpa [Function.iterate_succ_apply] using hEz
  let wt {m : ℕ} (w : Fin m → Bool) : ℕ := (Finset.univ.filter (fun i : Fin m => w i = true)).card
  have htree : ∀ m : ℕ, ∃ u : (Fin m → Bool) → G,
      (∀ w, (D^[m]) (u w) = y0) ∧
      (∀ w, (E^[wt w]) (u w) ∈ B) ∧
      Function.Injective u := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => y0, fun _ => rfl, fun w => by
        have hw : wt w = 0 := by simp [wt]
        rw [hw]; exact hy0B, fun w1 w2 _ => funext fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨u, huD, huB, huInj⟩ := ih
      have hy_notZ (w : Fin m → Bool) : (E^[wt w]) (u w) ∉ Z := by
        intro hyZ
        have hmemBad : y0 ∈ Bad := by
          refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨wt w, ?_⟩⟩
          change (E^[wt w]) y0 ∈ (D^[m]) '' Z
          exact ⟨(E^[wt w]) (u w), hyZ, by rw [hcomm_iter2, huD w]⟩
        exact hy0Bad hmemBad
      have hlift_fibre (w : Fin m → Bool) :
          ∃ v0 v1 : G,
            D v0 = u w ∧ D v1 = u w ∧ v0 ≠ v1 ∧
            (E^[wt w]) v0 ∈ B ∧ (E^[wt w + 1]) v1 ∈ B := by
        let y := (E^[wt w]) (u w)
        have hyB : y ∈ B := huB w
        have hyZ : y ∉ Z := hy_notZ w
        obtain ⟨x0, ⟨hx0D, hx0B⟩, _⟩ := hnotZ_step y hyB hyZ
        obtain ⟨x1, ⟨hx1D, hx1EB, hx1notB⟩, _⟩ := hnotZ_rep y hyB hyZ
        obtain ⟨r0, hr0⟩ := hD_surj (u w)
        have hDr0 : D ((E^[wt w]) r0) = y := by change (D^[1]) ((E^[wt w]) r0) = (E^[wt w]) (u w); rw [hcomm_iter2 1 (wt w)]; exact congrArg (E^[wt w]) hr0
        have hE_map_fibre : ∀ x, D x = y → x = (E^[wt w]) r0 ∨ x = (E^[wt w]) (r0 + κ) := by
          intro x hxD
          have hker : D (x - (E^[wt w]) r0) = 0 := by rw [map_sub, hxD, hDr0, sub_self]
          have hEκ_iter : (E^[wt w]) κ = κ := by
            clear * - hEκ
            induction (wt w) with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply', ihk, hEκ]
          have hE_add : (E^[wt w]) (r0 + κ) = (E^[wt w]) r0 + κ := by
            have hadd : ∀ k a b, (E^[k]) (a + b) = (E^[k]) a + (E^[k]) b := by
              intro k; induction k with
              | zero => intros; rfl
              | succ k ihk => intros a b; simp [Function.iterate_succ_apply', ihk]
            rw [hadd, hEκ_iter]
          rcases hker2 _ hker with h0 | hκ'
          · exact Or.inl (sub_eq_zero.mp h0)
          · exact Or.inr (by rw [hE_add, ← hκ']; abel)
        have hx0_ne_x1 : x0 ≠ x1 := fun heq => hx1notB (heq ▸ hx0B)
        have hr0_ne : r0 ≠ r0 + κ := fun heq => hκ_ne (by
          have : κ = (r0 + κ) - r0 := by abel
          rw [this, ← heq, sub_self])
        have hD_r0κ : D (r0 + κ) = u w := by rw [map_add, hr0, hκ_ker, add_zero]
        rcases hE_map_fibre x0 hx0D with h0 | h0 <;> rcases hE_map_fibre x1 hx1D with h1 | h1
        · exact absurd (h0.trans h1.symm) hx0_ne_x1
        · refine ⟨r0, r0 + κ, hr0, hD_r0κ, hr0_ne, h0 ▸ hx0B, ?_⟩
          rw [Function.iterate_succ_apply', ← h1]; exact hx1EB
        · refine ⟨r0 + κ, r0, hD_r0κ, hr0, hr0_ne.symm, h0 ▸ hx0B, ?_⟩
          rw [Function.iterate_succ_apply', ← h1]; exact hx1EB
        · exact absurd (h0.trans h1.symm) hx0_ne_x1
      choose v0 v1 hv0D hv1D hv_ne hv0B hv1B using hlift_fibre
      let u' (w : Fin (m + 1) → Bool) : G :=
        if w (Fin.last m) then v1 (Fin.init w) else v0 (Fin.init w)
      have hwt_succ (w : Fin (m + 1) → Bool) :
          wt w = wt (Fin.init w) + if w (Fin.last m) then 1 else 0 := by
        dsimp [wt]
        have huniv : (Finset.univ : Finset (Fin (m + 1))) =
            insert (Fin.last m) (Finset.image (Fin.castSucc : Fin m → Fin (m + 1)) Finset.univ) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
          exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        have hcard : (Finset.filter (fun i : Fin (m + 1) => w i = true)
            (Finset.image (Fin.castSucc : Fin m → Fin (m + 1)) Finset.univ)).card =
            (Finset.filter (fun i : Fin m => Fin.init w i = true) Finset.univ).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.castSucc_injective m)]
          rfl
        rw [huniv, Finset.filter_insert]
        cases hlast : w (Fin.last m)
        · rw [if_neg (by simp), hcard]; simp
        · rw [if_pos rfl, Finset.card_insert_of_notMem (by simp), hcard]; simp
      refine ⟨u', ?_, ?_, ?_⟩
      · intro w
        rw [Function.iterate_succ_apply]
        dsimp [u']
        split_ifs
        · rw [hv1D, huD]
        · rw [hv0D, huD]
      · intro w
        rw [hwt_succ]
        dsimp [u']
        split_ifs with hlast
        · exact hv1B (Fin.init w)
        · simpa using hv0B (Fin.init w)
      · intro w1 w2 heq
        have hD_eq : D (u' w1) = D (u' w2) := congrArg D heq
        have hDu (w : Fin (m + 1) → Bool) : D (u' w) = u (Fin.init w) := by
          dsimp [u']; split_ifs <;> simp [hv0D, hv1D]
        rw [hDu, hDu] at hD_eq
        have hinit : Fin.init w1 = Fin.init w2 := huInj hD_eq
        have hlast : w1 (Fin.last m) = w2 (Fin.last m) := by
          by_contra hne
          dsimp [u'] at heq
          rw [hinit] at heq
          cases h1 : w1 (Fin.last m) <;> cases h2 : w2 (Fin.last m)
          · exact hne (h1.trans h2.symm)
          · simp [h1, h2] at heq; exact hv_ne _ heq
          · simp [h1, h2] at heq; exact hv_ne _ heq.symm
          · exact hne (h1.trans h2.symm)
        ext i
        refine Fin.lastCases hlast (fun k => congrFun hinit k) i
  obtain ⟨u, huD, huB, huInj⟩ := htree n
  let Wj : Finset (Fin n → Bool) := Finset.univ.filter (fun w : Fin n → Bool => wt w = j)
  have hWj_card : Wj.card = Nat.choose n j := by
    let e : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun w => Finset.univ.filter (fun i => w i = true)
        invFun := fun s i => decide (i ∈ s)
        left_inv := fun w => funext fun i => by by_cases h : w i = true <;> simp [h]
        right_inv := fun s => by ext i; simp }
    have hbij : Wj.card = (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_bij (fun w _ => e w) (fun w hw => ?_) (fun w1 _ w2 _ h => e.injective h) (fun s hs => ?_)
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
      · refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
        change (e (e.symm s)).card = j
        rw [e.apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hs).2
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let f : (Fin n → Bool) → G := fun w => (E^[j]) (u w)
  have hf_inj : Set.InjOn f (Wj : Set (Fin n → Bool)) := by
    intro w1 _ w2 _ hfeq
    have hdiff_ker : (D^[n]) (u w1 - u w2) = 0 := by
      have hsub : ∀ m a b, (D^[m]) (a - b) = (D^[m]) a - (D^[m]) b := by
        intro m; induction m with
        | zero => intros; rfl
        | succ m ihm => intros a b; simp [Function.iterate_succ_apply, ihm]
      rw [hsub, huD w1, huD w2, sub_self]
    have hdiff_E : (E^[j]) (u w1 - u w2) = 0 := by
      have hsub : ∀ k a b, (E^[k]) (a - b) = (E^[k]) a - (E^[k]) b := by
        intro k; induction k with
        | zero => intros; rfl
        | succ k ihk => intros a b; simp [Function.iterate_succ_apply, ihk]
      dsimp [f] at hfeq
      rw [hsub, hfeq, sub_self]
    exact huInj (sub_eq_zero.mp (hE_iter_inj_ker j n _ hdiff_ker hdiff_E))
  refine ⟨(E^[j]) y0, Wj.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hwt : wt w = j := (Finset.mem_filter.mp hw).2
    dsimp [f]
    rw [← hwt]
    exact huB w
  · intro y hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
    dsimp [f]
    rw [hcomm_iter2, huD w]
  · rw [Finset.card_image_of_injOn hf_inj, hWj_card]

end AbstractThin

/-! ## Section 2: Circle thin-survivor binomial bound (Theorem 3.2 on `CircleT`) -/

section CircleThin

/-- Depth-`n` dyadic half-open arc `[m / 2^n, (m + 1) / 2^n)` on `CircleT`. -/
noncomputable def circleDyadicCell (n : ℕ) (m : Fin (2 ^ n)) : Set CircleT :=
  ((↑) : ℝ → CircleT) '' Ico ((m.val : ℝ) / (2 : ℝ) ^ n) (((m.val : ℝ) + 1) / (2 : ℝ) ^ n)

/-- Number of depth-`n` dyadic cells meeting `B ⊆ CircleT`. -/
noncomputable def circleCellCount (B : Set CircleT) (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun m : Fin (2 ^ n) => (B ∩ circleDyadicCell n m).Nonempty)
  (Finset.univ.filter (fun m : Fin (2 ^ n) => (B ∩ circleDyadicCell n m).Nonempty)).card

private lemma circle_nsmul_mk'' (n : ℕ) (t : ℝ) :
    n • (t : CircleT) = (((n : ℝ) * t : ℝ) : CircleT) := by
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

/-- **Theorem 3.2 (Circle case):** If `B ⊆ CircleT` is a nonempty closed `(2, 3)`-survivor whose
    overlap `B ∩ (B + 1/2)` is countable, then `N_n(B) ≥ Nat.choose n (n / 2)` for every `n`. -/
theorem circle_thin_survivor_cell_count_ge_choose {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, 2 • x ∈ B → x ∈ B ∨ 3 • x ∈ B)
    (hB_thin : (B ∩ ((· + (((1 / 2 : ℝ) : CircleT))) '' B)).Countable)
    (n : ℕ) :
    Nat.choose n (n / 2) ≤ circleCellCount B n := by
  classical
  let D : AddMonoid.End CircleT := 2
  let E : AddMonoid.End CircleT := 3
  let κ : CircleT := ((1 / 2 : ℝ) : CircleT)
  have hB_unc : ¬ B.Countable := by
    intro hcnt
    have hnot : ¬ IsPolyLogGaugeNull 1 B := by
      have h := not_isPolyLogGaugeNull_of_multiScale (d := 2) le_rfl (A := {1, 3})
        (by simp) (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide)
        hBclosed hBne (by
          intro x hx
          rcases hB x hx with h1 | h3
          · exact ⟨1, by simp, by simpa using h1⟩
          · exact ⟨3, by simp, h3⟩)
      simpa using h
    exact hnot (isPolyLogGaugeNull_countable 1 hcnt)
  have hD_surj : Function.Surjective D := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((t / 2 : ℝ) : CircleT), ?_⟩
    change 2 • ((t / 2 : ℝ) : CircleT) = (t : CircleT)
    rw [circle_nsmul_mk'']; congr 1; ring
  have hκ_ne : κ ≠ 0 := by
    intro h0
    have h0' : ((1 / 2 : ℝ) : CircleT) = ((0 : ℝ) : CircleT) := h0
    obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp h0'
    have hz' : (z : ℝ) = -(1 / 2 : ℝ) := by simpa [zsmul_eq_mul] using hz
    have h1 : (-1 : ℝ) < (z : ℝ) := by linarith
    have h2 : (z : ℝ) < 0 := by linarith
    have hz1 : (-1 : ℤ) < z := by exact_mod_cast h1
    have hz2 : z < 0 := by exact_mod_cast h2
    omega
  have hκ_ker : D κ = 0 := by
    change 2 • ((1 / 2 : ℝ) : CircleT) = ((0 : ℝ) : CircleT)
    rw [circle_nsmul_mk'', QuotientAddGroup.eq]
    exact ⟨-1, by norm_num⟩
  have hker2 : ∀ z : CircleT, D z = 0 → z = 0 ∨ z = κ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico z
    have hz' : (((2 : ℝ) * t : ℝ) : CircleT) = ((0 : ℝ) : CircleT) := by
      have := circle_nsmul_mk'' 2 t
      norm_num at this
      rw [← this]; exact hz
    obtain ⟨k0, hk0⟩ := QuotientAddGroup.eq.mp hz'
    set k : ℤ := -k0
    have hk' : (k : ℝ) = 2 * t := by
      have : (k0 : ℝ) = -(2 * t) := by simpa [zsmul_eq_mul] using hk0
      dsimp [k]; push_cast; linarith
    have hk0_le : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith [ht.1])
    have hk2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith [ht.2])
    rcases (show k = 0 ∨ k = 1 by omega) with hkeq | hkeq
    · left
      rw [hkeq] at hk'
      have ht0 : t = 0 := by norm_num at hk'; linarith
      rw [ht0]; rfl
    · right
      rw [hkeq] at hk'
      have hth : t = 1 / 2 := by norm_num at hk'; linarith
      rw [hth]
  have hEκ : E κ = κ := by
    change 3 • ((1 / 2 : ℝ) : CircleT) = ((1 / 2 : ℝ) : CircleT)
    rw [circle_nsmul_mk'', QuotientAddGroup.eq]
    exact ⟨-1, by norm_num⟩
  have hE_inj_ker : ∀ m (z : CircleT), (D^[m]) z = 0 → E z = 0 → z = 0 := by
    intro m z hz hEz
    have hz' : (2 ^ m) • z = 0 := by
      clear * - hz
      induction m generalizing z with
      | zero => simpa using hz
      | succ m ihm =>
        rw [Function.iterate_succ_apply] at hz
        have := ihm (2 • z) hz
        rwa [← mul_smul, ← pow_succ] at this
    have hEz' : (3 : ℕ) • z = 0 := hEz
    exact nsmul_coprime_inj_general (by decide : Nat.Coprime 2 3) (by simpa using hz') (by simpa using hEz')
  have hE_fin : ∀ y : CircleT, (E ⁻¹' {y}).Finite := by
    intro y
    obtain ⟨y0, hy0, rfl⟩ := AddCircle.eq_coe_Ico y
    have hsub : E ⁻¹' {(y0 : CircleT)} ⊆
        (fun k : Fin 3 => (((y0 + (k.val : ℝ)) / 3 : ℝ) : CircleT)) '' univ := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
      change 3 • (t : CircleT) = (y0 : CircleT) at hx
      rw [circle_nsmul_mk'', QuotientAddGroup.eq] at hx
      obtain ⟨k, hk⟩ := hx
      have hk' : (k : ℝ) = y0 - 3 * t := by
        have : (k : ℝ) = -(3 * t) + y0 := by simpa [zsmul_eq_mul] using hk
        linarith
      have hlo : (-1 : ℝ) < ((-k : ℤ) : ℝ) := by push_cast; linarith [ht.1, hy0.2]
      have hhi : ((-k : ℤ) : ℝ) < 3 := by push_cast; linarith [ht.2, hy0.1]
      have hloZ : (-1 : ℤ) < -k := by exact_mod_cast hlo
      have hhiZ : -k < 3 := by exact_mod_cast hhi
      have hnat : (-k).toNat < 3 := by omega
      refine ⟨⟨(-k).toNat, hnat⟩, trivial, congrArg ((↑) : ℝ → CircleT) ?_⟩
      have hcast : (((-k).toNat : ℕ) : ℝ) = (-k : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast at hcast
      linarith
    exact (Set.finite_univ.image _).subset hsub
  obtain ⟨z0, S, hSB, hSD, hScard⟩ := thin_survivor_fibre_card_ge_choose D E hD_surj
    (fun x => smul_comm 2 3 x) hκ_ne hκ_ker hker2 hEκ hE_inj_ker hE_fin hB_unc hB hB_thin
    n (n / 2) (Nat.div_le_self n 2)
  have hcell_of_y (y : CircleT) : ∃ m : Fin (2 ^ n), y ∈ circleDyadicCell n m := by
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico y
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlt : ⌊t * (2 : ℝ) ^ n⌋₊ < 2 ^ n := by
      have h1 : (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
        push_cast; exact (Nat.floor_le (mul_nonneg ht.1 h2n.le)).trans_lt (by nlinarith [ht.2])
      exact_mod_cast h1
    refine ⟨⟨⌊t * (2 : ℝ) ^ n⌋₊, hlt⟩, t, ⟨?_, ?_⟩, rfl⟩
    · rw [div_le_iff₀ h2n]; exact Nat.floor_le (mul_nonneg ht.1 h2n.le)
    · rw [lt_div_iff₀ h2n]; exact Nat.lt_floor_add_one _
  choose cellOf hcellOf using hcell_of_y
  have hcellOf_inj : Set.InjOn cellOf (S : Set CircleT) := by
    intro y1 hy1 y2 hy2 hceq
    have h1 := hcellOf y1
    have h2 := hceq ▸ hcellOf y2
    obtain ⟨t1, ht1, rfl⟩ := h1
    obtain ⟨t2, ht2, rfl⟩ := h2
    have hdist : dist (t1 : CircleT) (t2 : CircleT) < ((2 : ℝ) ^ n)⁻¹ := by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have habs : |t1 - t2| < ((2 : ℝ) ^ n)⁻¹ := by
        rw [abs_lt]
        have hlen : (((cellOf (t1 : CircleT)).val : ℝ) + 1) / (2 : ℝ) ^ n -
            ((cellOf (t1 : CircleT)).val : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
          field_simp; ring
        constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
      exact (show dist (t1 : CircleT) (t2 : CircleT) ≤ |t1 - t2| by rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]; exact norm_mk_le_abs _).trans_lt habs
    by_contra hne
    have hpow_eq : (2 ^ n) • (t1 : CircleT) = (2 ^ n) • (t2 : CircleT) := by
      have hiter : ∀ m (x : CircleT), (D^[m]) x = (2 ^ m) • x := by
        intro m; induction m with
        | zero => intro x; simp
        | succ m ihm => intro x; rw [Function.iterate_succ_apply, ihm, pow_succ, mul_smul]; rfl
      rw [← hiter n (t1 : CircleT), ← hiter n (t2 : CircleT),
          hSD _ (Finset.mem_coe.mp hy1), hSD _ (Finset.mem_coe.mp hy2)]
    have hge : ((2 : ℝ) ^ n)⁻¹ ≤ dist (t1 : CircleT) (t2 : CircleT) :=
      dist_ge_inv_pow_of_nsmul_eq (by decide : 0 < 2) hne hpow_eq
    linarith
  rw [← hScard]
  unfold circleCellCount
  refine Finset.card_le_card_of_injOn cellOf ?_ hcellOf_inj
  intro y hy
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hSB hy, hcellOf y⟩⟩)

end CircleThin

/-! ## Section 3: Function-field model `FFSeries = ℕ → ZMod 2` -/

section FunctionField

/-- Formal power series over `𝔽₂` represented by their coefficient sequence `ℕ → ZMod 2`. -/
abbrev FFSeries := ℕ → ZMod 2

/-- Left shift `D_ff (∑ c_i z^i) = ∑ c_{i+1} z^i`. -/
def D_ff : AddMonoid.End FFSeries where
  toFun f i := f (i + 1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Repair operator `E_ff = 1 + D_ff`. -/
def E_ff : AddMonoid.End FFSeries where
  toFun f i := f i + f (i + 1)
  map_zero' := by ext i; simp
  map_add' f g := by ext i; dsimp; ring

@[simp] lemma D_ff_apply (f : FFSeries) (i : ℕ) : D_ff f i = f (i + 1) := rfl
@[simp] lemma E_ff_apply (f : FFSeries) (i : ℕ) : E_ff f i = f i + f (i + 1) := rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The unique nonzero element `κ_ff = 1` of `ker D_ff`. -/
def κ_ff : FFSeries := fun i => if i = 0 then 1 else 0

lemma D_ff_comm_E_ff (f : FFSeries) : D_ff (E_ff f) = E_ff (D_ff f) := rfl

lemma D_ff_iter (m : ℕ) (f : FFSeries) (i : ℕ) : (D_ff^[m]) f i = f (i + m) := by
  induction m generalizing f i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change f (i + m + 1) = f (i + (m + 1))
    rw [Nat.add_assoc]

/-- Raw lift `a + z * f` in `𝔽₂[[z]]`. -/
def ffLift (a : ZMod 2) (f : FFSeries) : FFSeries
  | 0 => a
  | i + 1 => f i

lemma D_ff_ffLift (a : ZMod 2) (f : FFSeries) : D_ff (ffLift a f) = f := rfl

lemma D_ff_surj : Function.Surjective D_ff := fun f => ⟨ffLift 0 f, rfl⟩

lemma κ_ff_ne_zero : κ_ff ≠ 0 := fun h => by
  have := congrFun h 0
  simp [κ_ff] at this

lemma D_ff_κ_ff : D_ff κ_ff = 0 := by ext i; simp [κ_ff]

lemma D_ff_ker_eq (z : FFSeries) (hz : D_ff z = 0) : z = 0 ∨ z = κ_ff := by
  have htail (i : ℕ) : z (i + 1) = 0 := congrFun hz i
  rcases zmod2_eq_zero_or_one (z 0) with h0 | h0
  · left; ext i; cases i with | zero => exact h0 | succ i => exact htail i
  · right; ext i; cases i with | zero => exact h0 | succ i => exact htail i

lemma E_ff_κ_ff : E_ff κ_ff = κ_ff := by
  ext i; cases i <;> simp [κ_ff]

lemma E_ff_inj_on_ker (m : ℕ) (z : FFSeries) (hz : (D_ff^[m]) z = 0) (hEz : E_ff z = 0) : z = 0 := by
  have htail : ∀ i, m ≤ i → z i = 0 := by
    intro i hi
    have := congrFun hz (i - m)
    rw [D_ff_iter, Nat.sub_add_cancel hi] at this
    exact this
  ext i
  have hstep : ∀ k, z (k + 1) = z k := by
    intro k
    have h := congrFun hEz k
    change z k + z (k + 1) = 0 at h
    have h2 : z k + z k = 0 := CharTwo.add_self_eq_zero (z k)
    calc z (k + 1) = (z k + z k) + z (k + 1) := by rw [h2, zero_add]
      _ = z k + (z k + z (k + 1)) := by ring
      _ = z k := by rw [h, add_zero]
  have hconst : ∀ d, z (i + d) = z i := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc, hstep, ih]
  rw [← hconst m]
  exact htail (i + m) (Nat.le_add_left m i)

private def ePreimageRec (y : FFSeries) (c : ZMod 2) : ℕ → ZMod 2
  | 0 => c
  | k + 1 => ePreimageRec y c k + y k

lemma E_ff_fibre_finite (y : FFSeries) : (E_ff ⁻¹' {y}).Finite := by
  have hsub : E_ff ⁻¹' {y} ⊆ (fun c : ZMod 2 => ePreimageRec y c) '' univ := by
    intro f hf
    refine ⟨f 0, trivial, ?_⟩
    ext i
    induction i with
    | zero => rfl
    | succ k ih =>
      have h := congrFun hf k
      change f k + f (k + 1) = y k at h
      have h2 : f k + f k = 0 := CharTwo.add_self_eq_zero (f k)
      dsimp only at ih ⊢
      change ePreimageRec y (f 0) k + y k = f (k + 1)
      rw [ih, ← h, ← add_assoc, h2, zero_add]
  exact (Set.finite_univ.image _).subset hsub

/-- Depth-`n` prefix of `f : FFSeries` encoded as a `Nat < 2^n`, with `f 0` as MSB. -/
def ffPrefix (n : ℕ) (f : FFSeries) : ℕ :=
  ∑ i ∈ Finset.range n, (f i).val * 2 ^ (n - 1 - i)

lemma ffPrefix_succ (n : ℕ) (f : FFSeries) :
    ffPrefix (n + 1) f = (f 0).val * 2 ^ n + ffPrefix n (D_ff f) := by
  unfold ffPrefix
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_cancel, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.mp hi
  rw [show n - (i + 1) = n - 1 - i by omega]; rfl

lemma ffPrefix_lt (n : ℕ) (f : FFSeries) : ffPrefix n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [ffPrefix]
  | succ n ih =>
    rw [ffPrefix_succ]
    have hlt := ih (D_ff f)
    have hf0 : (f 0).val < 2 := (f 0).val_lt
    rw [pow_succ, mul_comm (2 ^ n) 2]
    have : (f 0).val ≤ 1 := by omega
    nlinarith

lemma ffPrefix_eq_iff (n : ℕ) (f g : FFSeries) :
    ffPrefix n f = ffPrefix n g ↔ ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp [ffPrefix]
  | succ n ih =>
    rw [ffPrefix_succ n f, ffPrefix_succ n g]
    constructor
    · intro heq
      have hltf := ffPrefix_lt n (D_ff f)
      have hltg := ffPrefix_lt n (D_ff g)
      have hf0 : (f 0).val = (g 0).val := by
        have h1 : ((f 0).val * 2 ^ n + ffPrefix n (D_ff f)) / 2 ^ n = (f 0).val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hltf, zero_add]
        have h2 : ((g 0).val * 2 ^ n + ffPrefix n (D_ff g)) / 2 ^ n = (g 0).val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hltg, zero_add]
        rw [← h1, heq, h2]
      have htail : ffPrefix n (D_ff f) = ffPrefix n (D_ff g) := by
        rw [hf0] at heq; omega
      have htail' := (ih (D_ff f) (D_ff g)).mp htail
      intro i hi
      cases i with
      | zero => exact ZMod.val_injective 2 hf0
      | succ k => exact htail' k (by omega)
    · intro hall
      have h0 : f 0 = g 0 := hall 0 (Nat.zero_lt_succ n)
      have ht : ffPrefix n (D_ff f) = ffPrefix n (D_ff g) :=
        (ih (D_ff f) (D_ff g)).mpr fun k hk => hall (k + 1) (by omega)
      rw [h0, ht]

/-- Depth-`n` prefix cylinder in `FFSeries`. -/
def ffCyl (n v : ℕ) : Set FFSeries := {f : FFSeries | ffPrefix n f = v}

/-- Union of depth-`n` prefix cylinders for a list of prefix integers. -/
def ffCylUnion (n : ℕ) (S : List ℕ) : Set FFSeries := {f : FFSeries | ffPrefix n f ∈ S}

/-- Number of depth-`n` prefix cylinders meeting `B ⊆ FFSeries`. -/
noncomputable def ffCellCount (B : Set FFSeries) (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun v : Fin (2 ^ n) => (B ∩ ffCyl n v.val).Nonempty)
  (Finset.univ.filter (fun v : Fin (2 ^ n) => (B ∩ ffCyl n v.val).Nonempty)).card

/-- Uniform coin-flip probability measure on `ZMod 2`. -/
noncomputable def uniformZMod2 : Measure (ZMod 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure uniformZMod2 := by
  refine ⟨?_⟩
  simp [uniformZMod2, Measure.dirac_apply' _ MeasurableSet.univ, ENNReal.inv_two_add_inv_two]

/-- Haar (infinite product) probability measure on `FFSeries = ℕ → ZMod 2`. -/
noncomputable def ffHaar : Measure FFSeries :=
  Measure.infinitePi (fun _ : ℕ => uniformZMod2)

lemma ffCyl_measurable (n v : ℕ) : MeasurableSet (ffCyl n v) := by
  have hopen : IsOpen (ffCyl n v) := by
    rw [isOpen_iff_forall_mem_open]
    intro f hf
    refine ⟨{g : FFSeries | ∀ i : Fin n, g i.val = f i.val}, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      change ffPrefix n g = v
      rw [← hf, ffPrefix_eq_iff]
      intro i hi
      exact hg ⟨i, hi⟩
    · have heq : {g : FFSeries | ∀ i : Fin n, g i.val = f i.val} =
          ⋂ i : Fin n, (fun g : FFSeries => g i.val) ⁻¹' {f i.val} := by
        ext g; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_discrete _).preimage (continuous_apply i.val)
  exact hopen.measurableSet

/-- Extract bit `i` (MSB = `i = 0`) of an `n`-bit integer `v` as an element of `ZMod 2`. -/
def bitAt (n v i : ℕ) : ZMod 2 :=
  if (v >>> (n - 1 - i)) % 2 = 1 then 1 else 0

/-- Construct the series with depth-`n` prefix `v` (for `v < 2^n`) and tail `u`. -/
def ffJoin (n v : ℕ) (u : FFSeries) : FFSeries :=
  fun i => if i < n then bitAt n v i else u (i - n)

lemma ffPrefix_ffJoin {n v : ℕ} (hv : v < 2 ^ n) (u : FFSeries) :
    ffPrefix n (ffJoin n v u) = v := by
  induction n generalizing v u with
  | zero =>
    simp only [pow_zero] at hv
    simp [ffPrefix]; omega
  | succ n ih =>
    rw [ffPrefix_succ]
    have hbit0 : (ffJoin (n + 1) v u 0).val = v / 2 ^ n := by
      simp only [ffJoin, Nat.zero_lt_succ, ↓reduceIte, bitAt, Nat.add_sub_cancel, Nat.sub_zero,
        Nat.shiftRight_eq_div_pow]
      have hdiv_lt : v / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hv
      have hcases : v / 2 ^ n = 0 ∨ v / 2 ^ n = 1 := by
        generalize v / 2 ^ n = q at hdiv_lt
        omega
      rcases hcases with h | h
      · simp [h]
      · simp [h]; rfl
    have htail_eq : ffPrefix n (D_ff (ffJoin (n + 1) v u)) = ffPrefix n (ffJoin n (v % 2 ^ n) u) := by
      rw [ffPrefix_eq_iff]
      intro i hi
      simp only [D_ff_apply, ffJoin, show i + 1 < n + 1 by omega,
        hi, ↓reduceIte, bitAt, Nat.add_sub_cancel, Nat.shiftRight_eq_div_pow]
      have hsub : n - (i + 1) = n - 1 - i := by omega
      rw [hsub]
      have hmod_bit : (v / 2 ^ (n - 1 - i)) % 2 = ((v % 2 ^ n) / 2 ^ (n - 1 - i)) % 2 := by
        have hpow : 2 ^ n = 2 ^ (n - 1 - i) * 2 ^ (i + 1) := by
          rw [← pow_add]; congr 1; omega
        have h1 : v = (v / 2 ^ n) * 2 ^ n + v % 2 ^ n := (Nat.div_add_mod' v (2 ^ n)).symm
        have hdiv_eq : v / 2 ^ (n - 1 - i) = (v / 2 ^ n) * 2 ^ (i + 1) + (v % 2 ^ n) / 2 ^ (n - 1 - i) := by
          have ha : v = (v % 2 ^ n) + 2 ^ (n - 1 - i) * ((v / 2 ^ n) * 2 ^ (i + 1)) := by
            calc v = (v / 2 ^ n) * 2 ^ n + v % 2 ^ n := h1
              _ = (v / 2 ^ n) * (2 ^ (n - 1 - i) * 2 ^ (i + 1)) + v % 2 ^ n := by rw [hpow]
              _ = (v % 2 ^ n) + 2 ^ (n - 1 - i) * ((v / 2 ^ n) * 2 ^ (i + 1)) := by ring
          conv_lhs => rw [ha]
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
        have h2 : (v / 2 ^ n) * 2 ^ (i + 1) = ((v / 2 ^ n) * 2 ^ i) * 2 := by rw [pow_succ]; ring
        rw [hdiv_eq, h2, Nat.add_comm, Nat.add_mul_mod_self_right]
      rw [hmod_bit]
    rw [hbit0, htail_eq, ih (Nat.mod_lt v (by positivity)) u]
    exact Nat.div_add_mod' v (2 ^ n)

lemma ffHaar_ffCyl {n v : ℕ} (hv : v < 2 ^ n) :
    ffHaar (ffCyl n v) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have heq : ffCyl n v = Set.pi (Finset.range n : Set ℕ) (fun i => {bitAt n v i}) := by
    ext f
    simp only [ffCyl, mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
    constructor
    · intro h i hi
      have h' : ffPrefix n f = ffPrefix n (ffJoin n v 0) := h.trans (ffPrefix_ffJoin hv 0).symm
      simpa [ffJoin, hi] using (ffPrefix_eq_iff n f (ffJoin n v 0)).mp h' i hi
    · intro h
      rw [← ffPrefix_ffJoin hv 0, ffPrefix_eq_iff]
      intro i hi
      simpa [ffJoin, hi] using h i hi
  rw [heq, ffHaar, Measure.infinitePi_pi (μ := fun _ : ℕ => uniformZMod2) (fun i _ => measurableSet_singleton _)]
  have hsingle (i : ℕ) : uniformZMod2 {bitAt n v i} = (2 : ℝ≥0∞)⁻¹ := by
    rcases zmod2_eq_zero_or_one (bitAt n v i) with h | h <;>
      simp [uniformZMod2, h, Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [hsingle, ENNReal.inv_pow]

private def rLeaf (b0 : FFSeries) (n : ℕ) (t : Fin n → ZMod 2) : FFSeries :=
  fun i => if h : i < n then t ⟨i, h⟩ else b0 (i - n)

private lemma D_ff_rLeaf (b0 : FFSeries) (n : ℕ) (t : Fin (n + 1) → ZMod 2) :
    D_ff (rLeaf b0 (n + 1) t) = rLeaf b0 n (fun i => t i.succ) := by
  ext i
  simp only [D_ff_apply, rLeaf]
  by_cases hi : i < n
  · have hi1 : i + 1 < n + 1 := by omega
    rw [dif_pos hi1, dif_pos hi]; rfl
  · have hi1 : ¬ i + 1 < n + 1 := by omega
    rw [dif_neg hi1, dif_neg hi]
    congr 1; omega

private noncomputable def repairCnt (B : Set FFSeries) (b0 : FFSeries) : (n : ℕ) → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n + 1, t =>
    letI := Classical.propDecidable
    let prev := repairCnt B b0 n (fun i => t i.succ)
    if (E_ff^[prev]) (rLeaf b0 (n + 1) t) ∈ B then prev else prev + 1

/-- Ancestor-factorization finite cylinder covering bound in `FFSeries`. -/
theorem ff_survivor_cylinder_covering_bound {B : Set FFSeries} (hBne : B.Nonempty)
    (hB : ∀ x : FFSeries, D_ff x ∈ B → x ∈ B ∨ E_ff x ∈ B)
    {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℕ)
    (hcov : B ⊆ ⋃ j ∈ s, ffCyl (m j) (v j)) :
    (1 : ℝ) ≤ ∑ j ∈ s, ((m j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m j))⁻¹ := by
  classical
  obtain ⟨b0, hb0⟩ := hBne
  set M := s.sup m
  have hcomm_iter (k : ℕ) (x : FFSeries) : D_ff ((E_ff^[k]) x) = (E_ff^[k]) (D_ff x) :=
    (show Function.Commute D_ff E_ff from D_ff_comm_E_ff).iterate_right k x
  have hmemB : ∀ (n : ℕ) (t : Fin n → ZMod 2), (E_ff^[repairCnt B b0 n t]) (rLeaf b0 n t) ∈ B := by
    intro n
    induction n with
    | zero => intro t; have h0 : rLeaf b0 0 t = b0 := by ext i; simp [rLeaf]
              simpa [repairCnt, h0] using hb0
    | succ n ih =>
      intro t
      unfold repairCnt
      set prev := repairCnt B b0 n (fun i => t i.succ)
      by_cases h1 : (E_ff^[prev]) (rLeaf b0 (n + 1) t) ∈ B
      · rw [if_pos h1]; exact h1
      · rw [if_neg h1, Function.iterate_succ_apply']
        have hD : D_ff ((E_ff^[prev]) (rLeaf b0 (n + 1) t)) ∈ B := by
          rw [hcomm_iter, D_ff_rLeaf]
          exact ih (fun i => t i.succ)
        exact (hB _ hD).resolve_left h1
  have hdecomp_add : ∀ (k r : ℕ) (t : Fin (r + k) → ZMod 2),
      ∃ q ≤ k, repairCnt B b0 (r + k) t = q + repairCnt B b0 r (fun i => t ⟨i.val + k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro r t
      exact ⟨0, le_rfl, by simp⟩
    | succ k ih =>
      intro r t
      let t' : Fin (r + k) → ZMod 2 := fun i => t i.succ
      obtain ⟨q, hq, hrec⟩ := ih r t'
      have ht_eq : (fun i : Fin r => t' ⟨i.val + k, by omega⟩) =
          (fun i : Fin r => t ⟨i.val + (k + 1), by omega⟩) := by
        funext i; dsimp [t']; congr 1
      have hstep : repairCnt B b0 (r + (k + 1)) t = repairCnt B b0 (r + k) t' ∨
          repairCnt B b0 (r + (k + 1)) t = repairCnt B b0 (r + k) t' + 1 := by
        change repairCnt B b0 ((r + k) + 1) t = repairCnt B b0 (r + k) t' ∨
          repairCnt B b0 ((r + k) + 1) t = repairCnt B b0 (r + k) t' + 1
        simp only [repairCnt, t']
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hstep with h1 | h1
      · refine ⟨q, by omega, ?_⟩
        rw [h1, hrec, ht_eq]
      · refine ⟨q + 1, by omega, ?_⟩
        rw [h1, hrec, ht_eq]; omega
  have hdecomp (k n : ℕ) (hk : k ≤ n) :
      ∀ (t : Fin n → ZMod 2),
        ∃ q ≤ k, repairCnt B b0 n t = q + repairCnt B b0 (n - k) (fun i => t ⟨i.val + k, by omega⟩) := by
    have haux : ∀ (r : ℕ) (hr : r + k = n) (t : Fin n → ZMod 2),
        ∃ q ≤ k, repairCnt B b0 n t = q + repairCnt B b0 r (fun i => t ⟨i.val + k, by omega⟩) := by
      intro r hr
      subst hr
      exact hdecomp_add k r
    exact haux (n - k) (Nat.sub_add_cancel hk)
  -- Helper: iterated `E_ff` is injective on `ker (D_ff^[k])`.
  have hE_iter_inj_ker (c k : ℕ) (z : FFSeries) (hz : (D_ff^[k]) z = 0) (hEz : (E_ff^[c]) z = 0) : z = 0 := by
    induction c generalizing z with
    | zero => simpa using hEz
    | succ c ihc =>
      apply E_ff_inj_on_ker k z hz
      apply ihc (E_ff z)
      · have hcomm_k : (D_ff^[k]) (E_ff z) = E_ff ((D_ff^[k]) z) :=
          (show Function.Commute D_ff E_ff from D_ff_comm_E_ff).iterate_left k z
        rw [hcomm_k, hz, map_zero]
      · simpa [Function.iterate_succ_apply] using hEz
  -- Bound the number of leaves landing in each cylinder `j ∈ s`.
  let fiber (j : ι) : Finset (Fin M → ZMod 2) :=
    Finset.univ.filter fun t => (E_ff^[repairCnt B b0 M t]) (rLeaf b0 M t) ∈ ffCyl (m j) (v j)
  have hcard (j : ι) (hj : j ∈ s) :
      (fiber j).card ≤ (m j + 1) * 2 ^ (M - m j) := by
    have hmj : m j ≤ M := Finset.le_sup hj
    choose qOf hqOf_le hqOf_eq using fun t : Fin M → ZMod 2 => hdecomp (m j) M hmj t
    let enc (t : Fin M → ZMod 2) : (Fin (M - m j) → ZMod 2) × Fin (m j + 1) :=
      (fun i => t ⟨i.val + m j, by omega⟩, ⟨qOf t, Nat.lt_succ_of_le (hqOf_le t)⟩)
    have henc_inj : Set.InjOn enc (fiber j : Set (Fin M → ZMod 2)) := by
      intro t1 ht1 t2 ht2 heq
      have hsuf : (fun i : Fin (M - m j) => t1 ⟨i.val + m j, by omega⟩) =
          (fun i : Fin (M - m j) => t2 ⟨i.val + m j, by omega⟩) := congrArg Prod.fst heq
      have hqeq : qOf t1 = qOf t2 := congrArg (fun p => p.2.val) heq
      have hceq : repairCnt B b0 M t1 = repairCnt B b0 M t2 := by
        rw [hqOf_eq t1, hqOf_eq t2, hqeq, hsuf]
      -- `rLeaf b0 M t1 - rLeaf b0 M t2` lies in `ker (D_ff^[m j])`.
      have hker : (D_ff^[m j]) (rLeaf b0 M t1 - rLeaf b0 M t2) = 0 := by
        ext i
        rw [D_ff_iter]
        change rLeaf b0 M t1 (i + m j) - rLeaf b0 M t2 (i + m j) = 0
        dsimp [rLeaf]
        by_cases hi : i + m j < M
        · rw [dif_pos hi, dif_pos hi]
          have h1 := congrFun hsuf ⟨i, by omega⟩
          simp [h1]
        · rw [dif_neg hi, dif_neg hi, sub_self]
      -- `(E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t1 - rLeaf b0 M t2)` has zero `m j`-prefix AND lies in `ker (D_ff^[m j])`!
      have hE_diff : (E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t1 - rLeaf b0 M t2) = 0 := by
        have hsub : ∀ c a b, (E_ff^[c]) (a - b) = (E_ff^[c]) a - (E_ff^[c]) b := by
          intro c; induction c with
          | zero => intros; rfl
          | succ c ihc => intros a b; simp [Function.iterate_succ_apply, ihc]
        have hkerE : (D_ff^[m j]) ((E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t1 - rLeaf b0 M t2)) = 0 := by
          have hcomm_iter2 : (D_ff^[m j]) ((E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t1 - rLeaf b0 M t2)) =
              (E_ff^[repairCnt B b0 M t1]) ((D_ff^[m j]) (rLeaf b0 M t1 - rLeaf b0 M t2)) :=
            ((show Function.Commute D_ff E_ff from D_ff_comm_E_ff).iterate_left (m j)).iterate_right _ _
          rw [hcomm_iter2, hker]
          clear * -
          induction (repairCnt B b0 M t1) with
          | zero => rfl
          | succ c ihc => rw [Function.iterate_succ_apply', ihc, map_zero]
        have hpref1 : ffPrefix (m j) ((E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t1)) = v j :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp ht1)).2
        have hpref2 : ffPrefix (m j) ((E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t2)) = v j := by
          rw [hceq]
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp ht2)).2
        have hagree := (ffPrefix_eq_iff (m j) _ _).mp (hpref1.trans hpref2.symm)
        rw [hsub]
        ext i
        by_cases hi : i < m j
        · change (E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t1) i - (E_ff^[repairCnt B b0 M t1]) (rLeaf b0 M t2) i = 0
          rw [hagree i hi, sub_self]
        · have hk := congrFun hkerE (i - m j)
          rw [D_ff_iter, Nat.sub_add_cancel (by omega), hsub] at hk
          exact hk
      have hleaf_eq : rLeaf b0 M t1 = rLeaf b0 M t2 :=
        sub_eq_zero.mp (hE_iter_inj_ker (repairCnt B b0 M t1) (m j) _ hker hE_diff)
      ext i
      have hi := congrFun hleaf_eq i.val
      simpa [rLeaf, i.isLt] using hi
    have hcard_le := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) henc_inj
    simpa [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_comm] using hcard_le
  have hcover_all : (Finset.univ : Finset (Fin M → ZMod 2)) ⊆ s.biUnion fiber := by
    intro t _
    obtain ⟨j, hj, htj⟩ := mem_iUnion₂.mp (hcov (hmemB M t))
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩⟩
  have hsum_nat : 2 ^ M ≤ ∑ j ∈ s, (m j + 1) * 2 ^ (M - m j) := by
    have hcard_univ : (Finset.univ : Finset (Fin M → ZMod 2)).card = 2 ^ M := by
      simp [Fintype.card_fun, ZMod.card]
    rw [← hcard_univ]
    exact (Finset.card_le_card hcover_all).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard))
  have hsum_real : (2 : ℝ) ^ M ≤ ∑ j ∈ s, ((m j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (M - m j) := by
    exact_mod_cast hsum_nat
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [← div_self h2M.ne', div_le_iff₀ h2M, Finset.sum_mul]
  refine hsum_real.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
  have hmj : m j ≤ M := Finset.le_sup hj
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (m j) * (2 : ℝ) ^ (M - m j) := by
    rw [← pow_add, Nat.add_sub_of_le hmj]
  rw [hpow]
  field_simp

/-- Every nonempty closed survivor in `FFSeries` is uncountable. -/
theorem ff_survivor_uncountable {B : Set FFSeries} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : FFSeries, D_ff x ∈ B → x ∈ B ∨ E_ff x ∈ B) :
    ¬ B.Countable := by
  intro hcnt
  obtain ⟨b, hb⟩ := hcnt.exists_eq_range hBne
  let m (j : ℕ) : ℕ := j + 6
  let U (j : ℕ) : Set FFSeries := ffCyl (m j) (ffPrefix (m j) (b j))
  have hUopen (j : ℕ) : IsOpen (U j) := by
    have heq : U j = ⋂ i : Fin (m j), (fun g : FFSeries => g i.val) ⁻¹' {b j i.val} := by
      ext g
      simp only [U, ffCyl, mem_setOf_eq, ffPrefix_eq_iff, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
    rw [heq]
    exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.val)
  have hBcov : B ⊆ ⋃ j, U j := by
    intro x hx
    rw [hb] at hx
    obtain ⟨j, rfl⟩ := hx
    exact mem_iUnion.mpr ⟨j, rfl⟩
  obtain ⟨s, hs⟩ := hBclosed.isCompact.elim_finite_subcover U hUopen hBcov
  have hlb := ff_survivor_cylinder_covering_bound hBne hB s m (fun j => ffPrefix (m j) (b j)) hs
  -- Exact telescoping upper bound: `∑ j < N, (j + 7) / 2^(j + 6) = (16 - (2 * N + 16) / 2^N) / 64 < 1/4`!
  have hsum_range : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ((m j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m j))⁻¹ =
        (16 - ((2 * N + 16 : ℕ) : ℝ) / (2 : ℝ) ^ N) / 64 := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [m]
      rw [pow_add, pow_succ]
      push_cast
      have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h2N]
      ring
  set N := s.sup id + 1
  have hs_sub : s ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hub : ∑ j ∈ s, ((m j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m j))⁻¹ < 1 := by
    calc ∑ j ∈ s, ((m j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m j))⁻¹
        ≤ ∑ j ∈ Finset.range N, ((m j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (m j))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => by positivity
      _ = (16 - ((2 * N + 16 : ℕ) : ℝ) / (2 : ℝ) ^ N) / 64 := hsum_range N
      _ < 1 := by
          have hpos : (0 : ℝ) ≤ ((2 * N + 16 : ℕ) : ℝ) / (2 : ℝ) ^ N := by positivity
          linarith
  linarith

/-- **Theorem 3.2 (Function-field case):** If `B ⊆ FFSeries` is a nonempty closed `(D_ff, E_ff)`-survivor
    whose overlap `B ∩ (B + κ_ff)` is countable, then `N_n(B) ≥ Nat.choose n (n / 2)` for every `n`. -/
theorem ff_thin_survivor_cell_count_ge_choose {B : Set FFSeries}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : FFSeries, D_ff x ∈ B → x ∈ B ∨ E_ff x ∈ B)
    (hB_thin : (B ∩ ((· + κ_ff) '' B)).Countable)
    (n : ℕ) :
    Nat.choose n (n / 2) ≤ ffCellCount B n := by
  classical
  have hB_unc : ¬ B.Countable := ff_survivor_uncountable hBclosed hBne hB
  obtain ⟨z0, S, hSB, hSD, hScard⟩ := thin_survivor_fibre_card_ge_choose D_ff E_ff D_ff_surj
    D_ff_comm_E_ff κ_ff_ne_zero D_ff_κ_ff D_ff_ker_eq E_ff_κ_ff E_ff_inj_on_ker E_ff_fibre_finite
    hB_unc hB hB_thin n (n / 2) (Nat.div_le_self n 2)
  let cellOf (y : FFSeries) : Fin (2 ^ n) := ⟨ffPrefix n y, ffPrefix_lt n y⟩
  have hcellOf_inj : Set.InjOn cellOf (S : Set FFSeries) := by
    intro y1 hy1 y2 hy2 hceq
    have hpref : ffPrefix n y1 = ffPrefix n y2 := congrArg Fin.val hceq
    have hlt := (ffPrefix_eq_iff n y1 y2).mp hpref
    ext i
    by_cases hi : i < n
    · exact hlt i hi
    · have h1 := congrFun (hSD y1 (Finset.mem_coe.mp hy1)) (i - n)
      have h2 := congrFun (hSD y2 (Finset.mem_coe.mp hy2)) (i - n)
      rw [D_ff_iter, Nat.sub_add_cancel (by omega)] at h1 h2
      exact h1.trans h2.symm
  rw [← hScard]
  unfold ffCellCount
  refine Finset.card_le_card_of_injOn cellOf ?_ hcellOf_inj
  intro y hy
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hSB hy, rfl⟩⟩)

end FunctionField

/-! ## Section 4: Forced-loop nesting obstruction (Theorem 4.2) and `S7` certificate -/

section ForcedLoops

/-- Direct (`r = false`) or repaired (`r = true`) prefix transition on `n`-bit MSB-first integers. -/
def ffChoiceNat (n y : ℕ) (a r : Bool) : ℕ :=
  let x := ((if a then 1 else 0) <<< (n - 1)) ||| (y >>> 1)
  if r then x ^^^ y else x

/-- Corresponding step on full power series `FFSeries`. -/
def ffStep (a r : Bool) (y : FFSeries) : FFSeries :=
  let x := ffLift (if a then 1 else 0) y
  if r then E_ff x else x

lemma ffPrefix_testBit (m : ℕ) (f : FFSeries) (k : ℕ) :
    (ffPrefix m f).testBit k = decide (k < m ∧ f (m - 1 - k) = 1) := by
  induction m generalizing f k with
  | zero => simp [ffPrefix]
  | succ m ih =>
    rw [ffPrefix_succ, Nat.testBit_eq_decide_div_mod_eq]
    have hlt := ffPrefix_lt m (D_ff f)
    by_cases hkm : k < m
    · have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm.le]
      have hdiv : ((f 0).val * 2 ^ m + ffPrefix m (D_ff f)) / 2 ^ k =
          (f 0).val * 2 ^ (m - k) + ffPrefix m (D_ff f) / 2 ^ k := by
        have ha : (f 0).val * 2 ^ m + ffPrefix m (D_ff f) =
            ffPrefix m (D_ff f) + 2 ^ k * ((f 0).val * 2 ^ (m - k)) := by rw [hpow]; ring
        rw [ha, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
      have hmk1 : 1 ≤ m - k := by omega
      have hmod : ((f 0).val * 2 ^ (m - k) + ffPrefix m (D_ff f) / 2 ^ k) % 2 =
          (ffPrefix m (D_ff f) / 2 ^ k) % 2 := by
        have heven : 2 ∣ (f 0).val * 2 ^ (m - k) := by
          rw [show m - k = (m - k - 1) + 1 by omega, pow_succ]
          exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
        obtain ⟨c, hc⟩ := heven
        rw [hc, Nat.mul_add_mod]
      rw [hdiv, hmod, ← Nat.testBit_eq_decide_div_mod_eq, ih (D_ff f) k]
      have hsub : m - k = (m - 1 - k) + 1 := by omega
      simp only [Nat.add_sub_cancel, hkm, show k < m + 1 by omega, true_and, hsub, D_ff_apply]
    · by_cases hkeq : k = m
      · subst hkeq
        have hdiv : ((f 0).val * 2 ^ k + ffPrefix k (D_ff f)) / 2 ^ k = (f 0).val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
        rcases zmod2_eq_zero_or_one (f 0) with h0 | h0
        · simp [h0]
        · simp [h0]; rfl
      · have hgt : m + 1 ≤ k := by omega
        have hsum_lt : (f 0).val * 2 ^ m + ffPrefix m (D_ff f) < 2 ^ k := by
          have hf0 : (f 0).val ≤ 1 := by have := (f 0).val_lt; omega
          have h1 : (f 0).val * 2 ^ m ≤ 2 ^ m := by
            simpa using Nat.mul_le_mul_right (2 ^ m) hf0
          have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgt
          rw [pow_succ, mul_comm (2 ^ m) 2] at h2
          omega
        rw [Nat.div_eq_of_lt hsum_lt]
        simp [show ¬ k < m + 1 by omega]

lemma ffPrefix_ffStep {n : ℕ} (hn : 1 ≤ n) (a r : Bool) (y : FFSeries) :
    ffPrefix n (ffStep a r y) = ffChoiceNat n (ffPrefix n y) a r := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [ffPrefix_testBit]
  have hdirect : ∀ k, ((((if a then 1 else 0) <<< (n - 1)) ||| (ffPrefix n y >>> 1))).testBit k =
      decide (k < n ∧ ffLift (if a then 1 else 0) y (n - 1 - k) = 1) := by
    intro k
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ffPrefix_testBit]
    by_cases hkn : k < n
    · by_cases htop : k = n - 1
      · subst htop
        have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self _
        have hnotlt : ¬ 1 + (n - 1) < n := by omega
        simp [hkn, hnotlt, hsub, ffLift]
        cases a <;> decide
      · have hlt : k < n - 1 := by omega
        have hnotge : ¬ n - 1 ≤ k := by omega
        have hsucc : 1 + k < n := by omega
        have hsub : n - 1 - k = (n - 1 - (1 + k)) + 1 := by omega
        rw [decide_eq_false hnotge, Bool.false_and, Bool.false_or, hsub]
        simp [hkn, hsucc, ffLift]
    · have hge : n - 1 ≤ k := by omega
      have hpos : 0 < k - (n - 1) := by omega
      have hnotlt : ¬ 1 + k < n := by omega
      have hbit0 : ((if a then 1 else 0) : ℕ).testBit (k - (n - 1)) = false := by
        cases a
        · simp
        · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
          decide
      simp [hkn, hge, hnotlt, hbit0]
  cases r
  · simp only [ffStep, ffChoiceNat, Bool.false_eq_true, ↓reduceIte]
    exact (hdirect k).symm
  · simp only [ffStep, ffChoiceNat, ↓reduceIte, Nat.testBit_xor, hdirect k, ffPrefix_testBit]
    by_cases hkn : k < n
    · simp only [hkn, true_and]
      change decide (ffLift (if a then 1 else 0) y (n - 1 - k) +
          ffLift (if a then 1 else 0) y (n - 1 - k + 1) = 1) =
        (decide (ffLift (if a then 1 else 0) y (n - 1 - k) = 1) ^^ decide (y (n - 1 - k) = 1))
      have hlift_succ : ffLift (if a then 1 else 0) y (n - 1 - k + 1) = y (n - 1 - k) := rfl
      rw [hlift_succ]
      rcases zmod2_eq_zero_or_one (ffLift (if a then 1 else 0) y (n - 1 - k)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (y (n - 1 - k)) with h2 | h2 <;>
        simp [h1, h2]
    · simp [hkn]

/-- Apply a list of encoded steps (`0=(F,F), 1=(F,T), 2=(T,F), 3=(T,T)`) to `FFSeries`. -/
def decodeStep (code : ℕ) : Bool × Bool :=
  (code / 2 % 2 = 1, code % 2 = 1)

def applyStepList : List ℕ → FFSeries → FFSeries
  | [], y => y
  | c :: cs, y =>
    let (a, r) := decodeStep c
    applyStepList cs (ffStep a r y)

def applyStepListNat (n : ℕ) : List ℕ → ℕ → ℕ
  | [], y => y
  | c :: cs, y =>
    let (a, r) := decodeStep c
    applyStepListNat n cs (ffChoiceNat n y a r)

def directCount : List ℕ → ℕ
  | [] => 0
  | c :: cs => (if (decodeStep c).2 then 0 else 1) + directCount cs

def repairCount : List ℕ → ℕ
  | [] => 0
  | c :: cs => (if (decodeStep c).2 then 1 else 0) + repairCount cs

/-- Check whether step `code` at depth-`n` prefix `v` is forced in `S`:
    the chosen branch lands in `S`, and the opposite branch leaves `S`. -/
def isForcedStep (n : ℕ) (S : List ℕ) (v : ℕ) (code : ℕ) : Bool :=
  let (a, r) := decodeStep code
  S.contains (ffChoiceNat n v a r) && !(S.contains (ffChoiceNat n v a (!r)))

/-- Check that every step of `path` is forced at depth `n` (with optional `h` tail bits tracked in `y`). -/
def checkForcedPath (n h : ℕ) (S : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: cs, y =>
    let (a, r) := decodeStep c
    isForcedStep n S (y >>> h) c && checkForcedPath n h S cs (ffChoiceNat (n + h) y a r)

/-- Tail map `ffTail n f k = f (n + k)`. -/
def ffTail (n : ℕ) (f : FFSeries) : FFSeries := fun k => f (n + k)

/-- Zero-shifted right shift `z * u`. -/
def ffShiftZ : AddMonoid.End FFSeries where
  toFun u := fun k => match k with | 0 => 0 | k + 1 => u k
  map_zero' := by ext k; cases k <;> rfl
  map_add' _ _ := by ext k; cases k <;> rfl

/-- Linear map `(1 + z) * u` on tails. -/
def ffOnePlusZ : AddMonoid.End FFSeries where
  toFun u := fun k => match k with | 0 => u 0 | k + 1 => u k + u (k + 1)
  map_zero' := by ext k; cases k <;> simp
  map_add' _ _ := by ext k; cases k <;> (dsimp; try ring)

/-- Explicit inverse `(1 + z)^{-1}` on `FFSeries`. -/
def ffOnePlusZInv (u : FFSeries) : FFSeries
  | 0 => u 0
  | k + 1 => ffOnePlusZInv u k + u (k + 1)

lemma ffOnePlusZ_ffOnePlusZInv (u : FFSeries) : ffOnePlusZ (ffOnePlusZInv u) = u := by
  ext k
  cases k with
  | zero => rfl
  | succ k =>
    change ffOnePlusZInv u k + (ffOnePlusZInv u k + u (k + 1)) = u (k + 1)
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

@[simp] lemma ffShiftZ_zero (u : FFSeries) : ffShiftZ u 0 = 0 := rfl
@[simp] lemma ffShiftZ_succ (u : FFSeries) (k : ℕ) : ffShiftZ u (k + 1) = u k := rfl
@[simp] lemma ffOnePlusZ_zero (u : FFSeries) : ffOnePlusZ u 0 = u 0 := rfl
@[simp] lemma ffOnePlusZ_succ (u : FFSeries) (k : ℕ) : ffOnePlusZ u (k + 1) = u k + u (k + 1) := rfl

lemma ffShiftZ_comm_ffOnePlusZ (u : FFSeries) :
    ffShiftZ (ffOnePlusZ u) = ffOnePlusZ (ffShiftZ u) := by
  ext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp
    | succ k => rfl

/-- Embedding a tail at index `n`. -/
def ffShiftPow (n : ℕ) (u : FFSeries) : FFSeries :=
  fun i => if i < n then 0 else u (i - n)

lemma ffTail_ffShiftPow (n : ℕ) (u : FFSeries) : ffTail n (ffShiftPow n u) = u := by
  ext k
  simp [ffTail, ffShiftPow]

lemma ffStep_sub (a r : Bool) (y1 y2 : FFSeries) :
    ffStep a r y1 - ffStep a r y2 = ffStep false r (y1 - y2) := by
  ext i
  cases r <;> cases i <;> simp [ffStep, ffLift] <;> try ring

lemma ffStep_false_shiftPow {n : ℕ} (hn : 1 ≤ n) (r : Bool) (u : FFSeries) :
    ffStep false r (ffShiftPow n u) =
      ffShiftPow n (if r then ffOnePlusZ u else ffShiftZ u) := by
  ext i
  cases r
  · cases i with
    | zero => simp [ffStep, ffLift, ffShiftPow, show 0 < n by omega]
    | succ i =>
      simp only [ffStep, Bool.false_eq_true, ↓reduceIte, ffLift, ffShiftPow]
      by_cases h1 : i < n
      · by_cases h2 : i + 1 < n
        · simp [h1, h2]
        · have heq : i + 1 = n := by omega
          simp [h1, h2, heq]
      · have h2 : ¬ i + 1 < n := by omega
        have hsub : i + 1 - n = (i - n) + 1 := by omega
        simp [h1, h2, hsub]
  · cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n' =>
        simp [ffStep, ffLift, ffShiftPow]
    | succ i =>
      simp only [ffStep, ↓reduceIte, E_ff_apply, ffLift, ffShiftPow]
      by_cases h1 : i < n
      · by_cases h2 : i + 1 < n
        · simp [h1, h2]
        · have heq : i + 1 = n := by omega
          simp [h1, h2, heq]
      · have h2 : ¬ i + 1 < n := by omega
        have hsub : i + 1 - n = (i - n) + 1 := by omega
        simp [h1, h2, hsub]

lemma applyStepList_sub_tail {n : ℕ} (hn : 1 ≤ n) (cs : List ℕ) (y1 y2 : FFSeries)
    (hpref : ffPrefix n y1 = ffPrefix n y2) :
    ffTail n (applyStepList cs y1) - ffTail n (applyStepList cs y2) =
      (ffShiftZ^[directCount cs]) ((ffOnePlusZ^[repairCount cs]) (ffTail n y1 - ffTail n y2)) := by
  have hmain : ∀ (cs : List ℕ) (y1 y2 : FFSeries) (u : FFSeries),
      y1 - y2 = ffShiftPow n u →
      applyStepList cs y1 - applyStepList cs y2 =
        ffShiftPow n ((ffShiftZ^[directCount cs]) ((ffOnePlusZ^[repairCount cs]) u)) := by
    intro cs
    induction cs with
    | nil =>
      intro y1 y2 u hu
      simpa [applyStepList, directCount, repairCount] using hu
    | cons c cs ih =>
      intro y1 y2 u hu
      rcases hdec : decodeStep c with ⟨a, r⟩
      have h1 : ffStep a r y1 - ffStep a r y2 =
          ffShiftPow n (if r then ffOnePlusZ u else ffShiftZ u) := by
        rw [ffStep_sub, hu, ffStep_false_shiftPow hn]
      have hrec := ih (ffStep a r y1) (ffStep a r y2) _ h1
      simp only [applyStepList, hdec, directCount, repairCount]
      rw [hrec]
      congr 1
      cases r
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hcomm : ∀ k v, (ffOnePlusZ^[k]) (ffShiftZ v) = ffShiftZ ((ffOnePlusZ^[k]) v) := by
          intro k; induction k with
          | zero => intro v; rfl
          | succ k ihk => intro v; rw [Function.iterate_succ_apply', ihk, ← ffShiftZ_comm_ffOnePlusZ, ← Function.iterate_succ_apply' ffOnePlusZ]
        rw [hcomm, ← Function.iterate_succ_apply ffShiftZ, Nat.add_comm 1]
      · simp only [↓reduceIte, zero_add]
        rw [← Function.iterate_succ_apply ffOnePlusZ, Nat.add_comm 1]
  have hu : y1 - y2 = ffShiftPow n (ffTail n y1 - ffTail n y2) := by
    have hagree := (ffPrefix_eq_iff n y1 y2).mp hpref
    ext i
    by_cases hi : i < n
    · simp [ffShiftPow, hi, hagree i hi]
    · simp [ffShiftPow, ffTail, hi, Nat.add_sub_cancel' (by omega : n ≤ i)]
  have heq := hmain cs y1 y2 _ hu
  have htail := congrArg (ffTail n) heq
  rw [ffTail_ffShiftPow] at htail
  exact htail

/-- A forced step preserves membership in any sub-survivor `B ⊆ ffCylUnion n S`. -/
lemma mem_of_isForcedStep {n : ℕ} {S : List ℕ} {B : Set FFSeries}
    (hB_surv : IsSurvivor D_ff E_ff B) (hB_sub : B ⊆ ffCylUnion n S)
    (hn : 1 ≤ n) {y : FFSeries} (hyB : y ∈ B) {code : ℕ}
    (hforced : isForcedStep n S (ffPrefix n y) code = true) :
    ffStep (decodeStep code).1 (decodeStep code).2 y ∈ B := by
  rcases hdec : decodeStep code with ⟨a, r⟩
  simp only [isForcedStep, hdec, Bool.and_eq_true, Bool.not_eq_true'] at hforced
  let x := ffLift (if a then 1 else 0) y
  have hDx : D_ff x ∈ B := by simpa [x, D_ff_ffLift] using hyB
  have hchoice := hB_surv hDx
  cases r
  · have hnotE : E_ff x ∉ B := by
      intro hExB
      have hmemS : ffPrefix n (E_ff x) ∈ S := hB_sub hExB
      have hpref : ffPrefix n (E_ff x) = ffChoiceNat n (ffPrefix n y) a true :=
        ffPrefix_ffStep hn a true y
      rw [hpref] at hmemS
      exact Bool.false_ne_true (hforced.2.symm.trans (List.contains_iff_mem.mpr hmemS))
    exact hchoice.resolve_right hnotE
  · have hnotX : x ∉ B := by
      intro hxB
      have hmemS : ffPrefix n x ∈ S := hB_sub hxB
      have hpref : ffPrefix n x = ffChoiceNat n (ffPrefix n y) a false :=
        ffPrefix_ffStep hn a false y
      rw [hpref] at hmemS
      exact Bool.false_ne_true (hforced.2.symm.trans (List.contains_iff_mem.mpr hmemS))
    exact hchoice.resolve_left hnotX

lemma ffPrefix_shiftRight (n h : ℕ) (y : FFSeries) :
    ffPrefix (n + h) y >>> h = ffPrefix n y := by
  rw [Nat.shiftRight_eq_div_pow]
  have hsplit : ffPrefix (n + h) y = ffPrefix n y * 2 ^ h + ffPrefix h (ffTail n y) := by
    unfold ffPrefix ffTail
    rw [Finset.sum_range_add, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [mul_assoc, ← pow_add, show n - 1 - i + h = n + h - 1 - i by omega]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < h := Finset.mem_range.mp hi
      rw [show n + h - 1 - (n + i) = h - 1 - i by omega]
  rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (ffPrefix_lt h (ffTail n y)), zero_add]

lemma mem_of_checkForcedPath {n h : ℕ} (hn : 1 ≤ n) {S : List ℕ} {B : Set FFSeries}
    (hB_surv : IsSurvivor D_ff E_ff B) (hB_sub : B ⊆ ffCylUnion n S)
    (cs : List ℕ) {y : FFSeries} (hyB : y ∈ B)
    (hcheck : checkForcedPath n h S cs (ffPrefix (n + h) y) = true) :
    applyStepList cs y ∈ B ∧
      ffPrefix (n + h) (applyStepList cs y) = applyStepListNat (n + h) cs (ffPrefix (n + h) y) := by
  induction cs generalizing y with
  | nil => exact ⟨hyB, rfl⟩
  | cons c cs ih =>
    simp only [checkForcedPath, Bool.and_eq_true] at hcheck
    have hstep_mem : ffStep (decodeStep c).1 (decodeStep c).2 y ∈ B := by
      rw [ffPrefix_shiftRight] at hcheck
      exact mem_of_isForcedStep hB_surv hB_sub hn hyB hcheck.1
    have hstep_pref : ffPrefix (n + h) (ffStep (decodeStep c).1 (decodeStep c).2 y) =
        ffChoiceNat (n + h) (ffPrefix (n + h) y) (decodeStep c).1 (decodeStep c).2 :=
      ffPrefix_ffStep (by omega) _ _ y
    have hrec := ih hstep_mem (hstep_pref ▸ hcheck.2)
    simpa [applyStepList, applyStepListNat, hstep_pref] using hrec

/-- **Theorem 4.2 (Full-cylinder theorem from forced return loops):**
    If `B ⊆ ffCylUnion n S` is a closed sub-survivor meeting cylinder `v < 2^n`, and for some
    `h ≥ 1`, every offset `b < 2^h` is realized by a forced return loop at `v` with `h` direct
    moves, then `ffCyl n v ⊆ B`. -/
theorem forced_return_loops_full_cylinder {n h v : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hv : v < 2 ^ n)
    {S : List ℕ} {B : Set FFSeries} (hBclosed : IsClosed B)
    (hB_surv : IsSurvivor D_ff E_ff B) (hB_sub : B ⊆ ffCylUnion n S)
    (hmeet : (B ∩ ffCyl n v).Nonempty)
    (hloops : ∀ b < 2 ^ h, ∃ cs : List ℕ,
      directCount cs = h ∧
      checkForcedPath n h S cs (v <<< h) = true ∧
      applyStepListNat (n + h) cs (v <<< h) = (v <<< h) + b) :
    ffCyl n v ⊆ B := by
  have h1pz_agree (m : ℕ) (u1 u2 : FFSeries) (h : ∀ i < m, u1 i = u2 i) :
      ∀ i < m, ffOnePlusZ u1 i = ffOnePlusZ u2 i := by
    intro i hi
    cases i with
    | zero => exact h 0 hi
    | succ k =>
      change u1 k + u1 (k + 1) = u2 k + u2 (k + 1)
      rw [h k (by omega), h (k + 1) hi]
  have h1pz_iter_agree (r m : ℕ) (u1 u2 : FFSeries) (h : ∀ i < m, u1 i = u2 i) :
      ∀ i < m, (ffOnePlusZ^[r]) u1 i = (ffOnePlusZ^[r]) u2 i := by
    induction r with
    | zero => exact h
    | succ r ihr =>
      intro i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h1pz_agree m _ _ ihr i hi
  have hshift_agree (k m : ℕ) (u1 u2 : FFSeries) (h : ∀ i < m, u1 i = u2 i) :
      ∀ i < m + k, (ffShiftZ^[k]) u1 i = (ffShiftZ^[k]) u2 i := by
    induction k with
    | zero => simpa using h
    | succ k ihk =>
      intro i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      cases i with
      | zero => rfl
      | succ j => exact ihk j (by omega)
  have hshift_iter (k : ℕ) (u : FFSeries) (i : ℕ) :
      (ffShiftZ^[k]) u i = if i < k then 0 else u (i - k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      cases i with
      | zero => simp
      | succ j =>
        change (ffShiftZ^[k]) u j = if j + 1 < k + 1 then 0 else u (j + 1 - (k + 1))
        rw [ihk j]
        split_ifs with h1 h2 h2 <;> try omega
        · rfl
        · congr 1; omega
  have h1pz_inv_iter (r : ℕ) (u : FFSeries) : (ffOnePlusZ^[r]) ((ffOnePlusZInv^[r]) u) = u := by
    induction r generalizing u with
    | zero => rfl
    | succ r ihr =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ihr, ffOnePlusZ_ffOnePlusZInv]
  have happrox : ∀ j : ℕ, ∀ t : FFSeries, ∃ y ∈ B ∩ ffCyl n v, ∀ i < j * h, ffTail n y i = t i := by
    intro j
    induction j with
    | zero =>
      intro t
      obtain ⟨y, hy⟩ := hmeet
      exact ⟨y, hy, fun _ hi => by omega⟩
    | succ j ih =>
      intro t
      let b := ffPrefix h t
      have hb_lt : b < 2 ^ h := ffPrefix_lt h t
      obtain ⟨cs, hdir, hchk, hout⟩ := hloops b hb_lt
      let y0 : FFSeries := ffJoin n v 0
      have hy0_pref : ffPrefix (n + h) y0 = v <<< h := by
        have hsplit : ffPrefix (n + h) y0 = ffPrefix n y0 * 2 ^ h + ffPrefix h (ffTail n y0) := by
          unfold ffPrefix ffTail
          rw [Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < n := Finset.mem_range.mp hi
            rw [mul_assoc, ← pow_add, show n - 1 - i + h = n + h - 1 - i by omega]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < h := Finset.mem_range.mp hi
            rw [show n + h - 1 - (n + i) = h - 1 - i by omega]
        have htail0 : ffTail n y0 = 0 := by ext k; simp [ffTail, y0, ffJoin]
        rw [hsplit, ffPrefix_ffJoin hv 0, htail0, show ffPrefix h 0 = 0 by simp [ffPrefix],
            add_zero, Nat.shiftLeft_eq]
      let b_tail : FFSeries := ffTail n (applyStepList cs y0)
      have hb_tail_pref : ffPrefix h b_tail = b := by
        have hp : ffPrefix (n + h) (applyStepList cs y0) = (v <<< h) + b := by
          have hstep_all : ∀ (l : List ℕ) (z : FFSeries),
              ffPrefix (n + h) (applyStepList l z) = applyStepListNat (n + h) l (ffPrefix (n + h) z) := by
            intro l; induction l with
            | nil => intro z; rfl
            | cons c l ihl =>
              intro z
              simp only [applyStepList, applyStepListNat]
              rw [ihl, ffPrefix_ffStep (by omega)]
          rw [hstep_all cs y0, hy0_pref, hout]
        have hsplit : ffPrefix (n + h) (applyStepList cs y0) =
            ffPrefix n (applyStepList cs y0) * 2 ^ h + ffPrefix h b_tail := by
          unfold ffPrefix b_tail ffTail
          rw [Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < n := Finset.mem_range.mp hi
            rw [mul_assoc, ← pow_add, show n - 1 - i + h = n + h - 1 - i by omega]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < h := Finset.mem_range.mp hi
            rw [show n + h - 1 - (n + i) = h - 1 - i by omega]
        rw [hsplit, Nat.shiftLeft_eq] at hp
        have hmod : (ffPrefix n (applyStepList cs y0) * 2 ^ h + ffPrefix h b_tail) % 2 ^ h =
            (v * 2 ^ h + b) % 2 ^ h := congrArg (· % 2 ^ h) hp
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (ffPrefix_lt h b_tail), Nat.mod_eq_of_lt hb_lt] at hmod
        exact hmod
      have hb_agree : ∀ i < h, b_tail i = t i := (ffPrefix_eq_iff h b_tail t).mp hb_tail_pref
      let w : FFSeries := fun k => (t + b_tail) (k + h)
      have hshift_w : (ffShiftZ^[h]) w = t + b_tail := by
        ext i
        rw [hshift_iter]
        split_ifs with hi
        · change (0 : ZMod 2) = t i + b_tail i
          rw [hb_agree i hi, CharTwo.add_self_eq_zero]
        · dsimp [w]; change (t + b_tail) (i - h + h) = (t + b_tail) i; rw [Nat.sub_add_cancel (by omega)]
      let r := repairCount cs
      let t' : FFSeries := (ffOnePlusZInv^[r]) w
      obtain ⟨y, ⟨hyB, hycyl⟩, hy_agree⟩ := ih t'
      have hy_pref_n : ffPrefix n y = v := hycyl
      have hy_pref_nh : ffPrefix (n + h) y >>> h = v := by
        rw [ffPrefix_shiftRight, hy_pref_n]
      have hchk_y : checkForcedPath n h S cs (ffPrefix (n + h) y) = true := by
        have hshift_ind : ∀ (l : List ℕ) (a b : ℕ), a >>> h = b >>> h →
            checkForcedPath n h S l a = checkForcedPath n h S l b := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons c l ihl =>
            intro a b hab
            simp only [checkForcedPath, hab]
            congr 1
            apply ihl
            have hcomm_shr (x : ℕ) (d1 d2 : Bool) :
                ffChoiceNat (n + h) x d1 d2 >>> h = ffChoiceNat n (x >>> h) d1 d2 := by
              apply Nat.eq_of_testBit_eq
              intro k
              have hge_iff : (n + h - 1 ≤ h + k) ↔ (n - 1 ≤ k) := by omega
              have hsub_eq : h + k - (n + h - 1) = k - (n - 1) := by omega
              have hadd_eq : 1 + (h + k) = h + (1 + k) := by omega
              cases d2
              · simp only [ffChoiceNat, Bool.false_eq_true, ↓reduceIte, Nat.testBit_shiftRight,
                  Nat.testBit_or, Nat.testBit_shiftLeft, hge_iff, hsub_eq, hadd_eq]
              · simp only [ffChoiceNat, ↓reduceIte, Nat.testBit_shiftRight, Nat.testBit_xor,
                  Nat.testBit_or, Nat.testBit_shiftLeft, hge_iff, hsub_eq, hadd_eq]
            rw [hcomm_shr, hcomm_shr, hab]
        rw [hshift_ind cs (ffPrefix (n + h) y) (v <<< h)]
        · exact hchk
        · rw [hy_pref_nh, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel v (by positivity)]
      obtain ⟨hy'_B, hy'_pref_nh⟩ := mem_of_checkForcedPath hn hB_surv hB_sub cs hyB hchk_y
      have hy'_cyl : applyStepList cs y ∈ ffCyl n v := by
        change ffPrefix n (applyStepList cs y) = v
        have hstep_pref_n : ∀ (l : List ℕ) (z1 z2 : FFSeries),
            ffPrefix n z1 = ffPrefix n z2 →
            ffPrefix n (applyStepList l z1) = ffPrefix n (applyStepList l z2) := by
          intro l; induction l with
          | nil => intro _ _ h; exact h
          | cons c l ihl =>
            intro z1 z2 h
            simp only [applyStepList]
            exact ihl _ _ (by rw [ffPrefix_ffStep hn, ffPrefix_ffStep hn, h])
        have h0 : ffPrefix n (applyStepList cs y0) = v := by
          rw [← ffPrefix_shiftRight n h]
          have hstep_all : ∀ (l : List ℕ) (z : FFSeries),
              ffPrefix (n + h) (applyStepList l z) = applyStepListNat (n + h) l (ffPrefix (n + h) z) := by
            intro l; induction l with
            | nil => intro z; rfl
            | cons c l ihl => intro z; simp only [applyStepList, applyStepListNat]; rw [ihl, ffPrefix_ffStep (by omega)]
          rw [hstep_all cs y0, hy0_pref, hout, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
              Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hb_lt, zero_add]
        rw [hstep_pref_n cs y y0 (hy_pref_n.trans (ffPrefix_ffJoin hv 0).symm), h0]
      refine ⟨applyStepList cs y, ⟨hy'_B, hy'_cyl⟩, fun i hi => ?_⟩
      have hdiff := applyStepList_sub_tail hn cs y y0 (hy_pref_n.trans (ffPrefix_ffJoin hv 0).symm)
      have htail0 : ffTail n y0 = 0 := by ext k; simp [ffTail, y0, ffJoin]
      rw [htail0, sub_zero, hdir] at hdiff
      have hval : ffTail n (applyStepList cs y) =
          (ffShiftZ^[h]) ((ffOnePlusZ^[r]) (ffTail n y)) + b_tail := by
        ext k
        have hk := congrFun hdiff k
        change ffTail n (applyStepList cs y) k - b_tail k = (ffShiftZ^[h]) ((ffOnePlusZ^[r]) (ffTail n y)) k at hk
        change ffTail n (applyStepList cs y) k = (ffShiftZ^[h]) ((ffOnePlusZ^[r]) (ffTail n y)) k + b_tail k
        rw [← hk, sub_add_cancel]
      rw [hval]
      have hagree1 : ∀ k < j * h, (ffOnePlusZ^[r]) (ffTail n y) k = w k := by
        intro k hk
        have hiw := congrFun (h1pz_inv_iter r w) k
        rw [← hiw]
        exact h1pz_iter_agree r (j * h) (ffTail n y) t' hy_agree k hk
      have hagree2 : ∀ k < j * h + h, (ffShiftZ^[h]) ((ffOnePlusZ^[r]) (ffTail n y)) k = (t + b_tail) k := by
        intro k hk
        exact (hshift_agree h (j * h) _ w hagree1 k hk).trans (congrFun hshift_w k)
      have hi' : i < j * h + h := by
        rw [Nat.add_mul, one_mul] at hi; exact hi
      change (ffShiftZ^[h]) ((ffOnePlusZ^[r]) (ffTail n y)) i + b_tail i = t i
      rw [hagree2 i hi']
      change (t i + b_tail i) + b_tail i = t i
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  intro x hx
  have hxmem : x ∈ closure B := by
    rw [mem_closure_iff]
    intro U hUopen hxU
    rw [isOpen_pi_iff] at hUopen
    obtain ⟨I, V, hV, hsubU⟩ := hUopen x hxU
    let N := (I.sup id) + 1
    obtain ⟨y, ⟨hyB, hycyl⟩, hytail⟩ := happrox N (ffTail n x)
    refine ⟨y, hsubU ?_, hyB⟩
    intro i hi
    have hyi_eq : y i = x i := by
      by_cases hin : i < n
      · exact (ffPrefix_eq_iff n y x).mp (hycyl.trans hx.symm) i hin
      · have hilt : i - n < N * h := by
          have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
          calc i - n ≤ i := Nat.sub_le i n
            _ < N := hiN
            _ = N * 1 := (Nat.mul_one N).symm
            _ ≤ N * h := Nat.mul_le_mul_left N hh
        have := hytail (i - n) hilt
        simpa [ffTail, Nat.add_sub_cancel' (by omega : n ≤ i)] using this
    rw [hyi_eq]
    exact (hV i hi).2
  exact hBclosed.closure_eq ▸ hxmem

/-! ### Depth-7 `S7` certificate (38 prefixes, 35 full cylinders → measure `≥ 35 / 128`) -/

def S7 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 34, 35, 36, 37, 38, 39, 57,
   58, 59, 68, 69, 70, 71, 89, 90, 91, 92, 93, 108, 109, 110, 114, 115,
   116, 117, 118, 119]

private def s7From8 : List (ℕ × List ℕ) := [
  (8, []),
  (9, [2, 3, 0, 0]),
  (10, [1, 1]),
  (11, [1, 2, 0, 3, 3]),
  (12, [1]),
  (13, [2, 3, 0, 0, 1]),
  (14, [1, 1, 2, 3, 3, 3]),
  (15, [1, 1, 1]),
  (17, [2, 0, 0]),
  (18, [1, 2, 3, 0]),
  (19, [2, 3, 0]),
  (34, [2, 0]),
  (35, [1, 2, 0]),
  (36, [1, 1, 1, 2, 3]),
  (37, [1, 2, 3]),
  (38, [2, 3]),
  (39, [1, 1, 2, 3]),
  (57, [2, 0, 3, 0]),
  (58, [2, 3, 3, 0]),
  (59, [1, 2, 3, 3, 0]),
  (68, [2]),
  (69, [1, 1, 2]),
  (70, [1, 2]),
  (71, [1, 1, 1, 2]),
  (89, [2, 0, 0, 3]),
  (90, [2, 3, 0, 3]),
  (91, [1, 2, 3, 0, 3]),
  (92, [2, 0, 3, 0, 2]),
  (93, [2, 3, 3, 0, 2]),
  (108, [2, 0, 0, 3, 2]),
  (109, [2, 3, 0, 3, 2]),
  (110, [2, 0, 3, 0, 2, 2]),
  (114, [1, 2, 0, 3]),
  (115, [2, 0, 3]),
  (116, [1, 1, 2, 3, 3]),
  (117, [2, 3, 3]),
  (118, [1, 1, 1, 2, 3, 3]),
  (119, [1, 2, 3, 3])
]

private def s7To8 : List (ℕ × List ℕ) := [
  (8, []),
  (9, [2, 0, 0, 0]),
  (10, [1, 1]),
  (11, [2, 0, 0, 0]),
  (12, [1, 1, 1]),
  (13, [2, 0, 0, 0]),
  (14, [2, 0, 0, 0]),
  (15, [1]),
  (17, [0]),
  (18, [0, 2, 0, 0, 0]),
  (19, [0, 2, 0, 0, 0]),
  (34, [0, 0]),
  (35, [0, 0]),
  (36, [0, 0, 2, 0, 0, 0]),
  (37, [3, 3, 1, 1, 1]),
  (38, [3, 3, 1]),
  (39, [0, 0, 2, 0, 0, 0]),
  (57, [1, 3, 3, 1, 1, 1]),
  (58, [2, 1, 3, 1, 1]),
  (59, [1, 3, 3, 1]),
  (68, [0, 0, 0]),
  (69, [0, 0, 0]),
  (70, [0, 0, 0]),
  (71, [0, 0, 0]),
  (89, [1, 3, 1]),
  (90, [1, 3, 1, 1, 1]),
  (91, [1, 0, 1, 3, 3, 1]),
  (92, [2, 1, 1, 3, 1]),
  (93, [1, 3, 1, 1]),
  (108, [1, 1, 3, 1, 1, 1]),
  (109, [2, 0, 1, 3, 3, 1]),
  (110, [1, 1, 3, 1]),
  (114, [3, 2, 0, 0, 0]),
  (115, [3, 1, 1]),
  (116, [3, 2, 0, 0, 0]),
  (117, [3, 1]),
  (118, [0, 1, 3, 3, 1]),
  (119, [3, 1, 1, 1])
]

private def s7Loops : List (ℕ × ℕ × List (List ℕ)) := [
  (8, 1, [[2, 3, 3, 3, 1], [1, 2, 3, 3, 3, 1, 1, 1]]),
  (9, 1, [[1, 1, 2, 3, 3, 3, 1, 1, 1, 1, 1], [1, 1, 2, 3, 3, 3, 1]]),
  (10, 1, [[1, 1, 1, 2, 3, 3, 3, 1], [1, 1, 1, 2, 3, 3, 3, 1, 1, 1, 1, 1]]),
  (11, 1, [[1, 2, 3, 3, 3, 1], [2, 3, 3, 3, 1, 1, 1]]),
  (12, 1, [[2, 3, 3, 3], [2, 3, 3, 3, 1, 1, 1, 1]]),
  (13, 1, [[1, 2, 3, 3, 3, 1, 1], [1, 1, 2, 3, 3, 3]]),
  (14, 1, [[2, 3, 3, 3, 1, 1, 1, 1, 1, 1], [2, 3, 3, 3, 1, 1]]),
  (15, 1, [[1, 1, 2, 3, 3, 3, 1, 1], [1, 2, 3, 3, 3]]),
  (17, 4, [[0, 1, 1, 1, 1, 2, 0, 0], [0, 2, 0, 0], [3, 1, 0, 1, 3, 3, 1, 2, 0, 0], [3, 1, 0, 1, 3, 3, 1, 1, 1, 1, 1, 2, 0, 0], [3, 2, 1, 1, 3, 1, 2, 0, 0], [0, 1, 1, 2, 0, 0], [3, 1, 0, 1, 3, 3, 1, 1, 1, 2, 0, 0], [3, 1, 3, 2, 3, 3, 3, 1, 2, 0, 0], [3, 2, 1, 1, 3, 2, 0, 0], [0, 1, 2, 0, 0], [3, 1, 3, 2, 3, 3, 3, 2, 0, 0], [3, 1, 0, 1, 3, 3, 1, 1, 2, 0, 0], [3, 1, 0, 1, 3, 3, 2, 0, 0], [3, 1, 0, 1, 3, 3, 1, 1, 1, 1, 2, 0, 0], [3, 2, 1, 1, 3, 1, 1, 2, 0, 0], [0, 1, 1, 1, 2, 0, 0]]),
  (18, 3, [[3, 1, 3, 2, 3, 3, 3, 1, 1, 2, 3, 0], [3, 1, 0, 1, 3, 3, 2, 3, 0], [0, 1, 1, 1, 1, 1, 1, 1, 2, 3, 0], [0, 1, 1, 1, 2, 3, 0], [3, 1, 3, 2, 3, 3, 3, 1, 1, 1, 1, 2, 3, 0], [3, 1, 3, 2, 3, 3, 3, 2, 3, 0], [0, 1, 2, 3, 0], [0, 1, 1, 1, 1, 1, 2, 3, 0]]),
  (19, 3, [[3, 1, 3, 2, 3, 3, 0, 1, 0], [3, 1, 3, 2, 3, 3, 3, 1, 1, 1, 2, 3, 0], [0, 2, 3, 0], [0, 1, 1, 1, 1, 2, 3, 0], [0, 1, 1, 2, 3, 0], [0, 1, 1, 1, 1, 1, 1, 2, 3, 0], [3, 1, 3, 2, 3, 3, 3, 1, 2, 3, 0], [3, 1, 0, 1, 3, 0, 1, 0]]),
  (34, 3, [[0, 3, 1, 3, 1, 2, 0], [3, 0, 1, 3, 3, 1, 1, 1, 2, 0], [3, 3, 2, 3, 3, 3, 1, 2, 0], [3, 3, 2, 3, 3, 3, 1, 1, 1, 1, 1, 2, 0], [3, 0, 1, 3, 3, 1, 2, 0], [3, 0, 1, 3, 3, 1, 1, 1, 1, 1, 2, 0], [3, 3, 2, 3, 3, 3, 1, 1, 1, 2, 0], [3, 3, 1, 2, 3, 3, 3, 1, 2, 0]]),
  (35, 3, [[3, 0, 1, 3, 3, 1, 1, 1, 1, 2, 0], [3, 0, 1, 3, 3, 2, 0], [3, 3, 2, 3, 3, 3, 1, 1, 2, 0], [3, 3, 1, 2, 3, 3, 3, 2, 0], [3, 3, 2, 3, 3, 3, 1, 1, 1, 1, 2, 0], [3, 3, 2, 3, 3, 3, 2, 0], [0, 3, 1, 3, 2, 0], [3, 0, 1, 3, 3, 1, 1, 2, 0]]),
  (36, 2, [[3, 3, 2, 3, 3, 3, 1, 1, 2, 3], [3, 0, 1, 3, 3, 2, 3], [0, 3, 1, 3, 1, 1, 1, 1, 1, 1, 2, 3], [0, 3, 1, 3, 1, 1, 2, 3]]),
  (37, 2, [[3, 3, 2, 3, 3, 3, 2, 3], [3, 3, 2, 3, 3, 3, 1, 1, 1, 1, 2, 3], [0, 3, 1, 3, 1, 1, 1, 1, 2, 3], [0, 3, 1, 3, 2, 3]]),
  (38, 2, [[0, 3, 1, 0, 1], [0, 3, 1, 3, 1, 1, 1, 2, 3], [3, 3, 2, 3, 3, 0, 1], [3, 0, 1, 3, 3, 1, 2, 3]]),
  (39, 2, [[3, 0, 1, 3, 3, 1, 1, 1, 2, 3], [3, 0, 1, 3, 0, 1], [3, 3, 1, 2, 3, 3, 0, 1], [0, 3, 1, 3, 1, 2, 3]]),
  (57, 4, [[1, 3, 0, 1, 3, 3, 2, 0, 3, 0], [1, 3, 3, 2, 3, 3, 3, 1, 1, 2, 0, 3, 0], [2, 1, 3, 1, 2, 0, 3, 0], [2, 1, 3, 1, 1, 1, 1, 1, 2, 0, 3, 0], [1, 3, 3, 2, 3, 3, 3, 2, 0, 3, 0], [1, 3, 3, 2, 3, 3, 3, 1, 1, 1, 1, 2, 0, 3, 0], [2, 1, 3, 1, 1, 1, 2, 0, 3, 0], [2, 1, 0, 2, 1, 0], [1, 3, 3, 2, 3, 3, 0, 2, 1, 0], [1, 3, 3, 2, 3, 3, 3, 1, 1, 1, 2, 0, 3, 0], [1, 0, 3, 1, 0, 2, 1, 0], [2, 1, 3, 1, 1, 2, 0, 3, 0], [2, 1, 3, 2, 0, 3, 0], [2, 1, 3, 1, 1, 1, 1, 2, 0, 3, 0], [1, 3, 3, 2, 3, 3, 3, 1, 2, 0, 3, 0], [1, 3, 0, 1, 3, 0, 2, 1, 0]]),
  (58, 3, [[1, 0, 3, 1, 3, 1, 2, 3, 3, 0], [2, 1, 3, 2, 3, 3, 0], [1, 3, 0, 1, 3, 3, 1, 1, 1, 2, 3, 3, 0], [1, 3, 0, 1, 3, 0, 1, 3, 0], [2, 2, 1, 1, 0], [1, 0, 3, 1, 0, 1, 3, 0], [1, 3, 3, 2, 3, 3, 0, 1, 3, 0], [1, 3, 0, 1, 3, 3, 1, 2, 3, 3, 0]]),
  (59, 3, [[1, 0, 3, 2, 1, 1, 0], [1, 0, 3, 1, 3, 1, 1, 2, 3, 3, 0], [1, 3, 3, 2, 3, 0, 3, 1, 0], [1, 3, 0, 1, 3, 3, 2, 3, 3, 0], [1, 3, 0, 1, 0, 3, 1, 0], [1, 3, 0, 1, 3, 3, 1, 1, 2, 3, 3, 0], [1, 0, 3, 1, 3, 2, 3, 3, 0], [2, 1, 0, 1, 3, 0]]),
  (68, 2, [[0, 3, 3, 1, 1, 2], [3, 0, 3, 1, 3, 1, 1, 1, 2], [3, 3, 0, 1, 3, 3, 1, 2], [3, 3, 0, 1, 3, 3, 1, 1, 1, 1, 1, 2]]),
  (69, 2, [[0, 3, 3, 2], [3, 0, 3, 1, 3, 1, 2], [3, 3, 3, 2, 3, 3, 3, 1, 2], [3, 3, 0, 1, 3, 3, 1, 1, 1, 2]]),
  (70, 2, [[3, 3, 3, 2, 3, 3, 3, 2], [3, 3, 3, 2, 3, 3, 3, 1, 1, 1, 1, 2], [3, 0, 3, 1, 3, 2], [0, 3, 3, 1, 1, 1, 2]]),
  (71, 2, [[0, 3, 3, 1, 1, 1, 1, 1, 2], [0, 3, 3, 1, 2], [3, 3, 0, 1, 3, 3, 2], [3, 3, 3, 2, 3, 3, 3, 1, 1, 2]]),
  (89, 4, [[1, 3, 1, 2, 3, 3, 3, 2, 0, 0, 3], [2, 1, 1, 3, 1, 1, 2, 0, 0, 3], [1, 0, 1, 3, 3, 2, 0, 0, 3], [1, 0, 1, 3, 3, 1, 1, 1, 1, 2, 0, 0, 3], [2, 1, 1, 3, 2, 0, 0, 3], [2, 1, 1, 3, 1, 1, 1, 1, 2, 0, 0, 3], [1, 0, 1, 3, 3, 1, 1, 2, 0, 0, 3], [1, 3, 2, 3, 3, 3, 2, 0, 0, 3], [2, 1, 1, 0, 2, 2, 1], [2, 1, 1, 3, 1, 1, 1, 2, 0, 0, 3], [1, 3, 2, 3, 3, 0, 2, 2, 1], [1, 0, 1, 3, 3, 1, 2, 0, 0, 3], [1, 0, 1, 3, 0, 2, 2, 1], [1, 0, 1, 3, 3, 1, 1, 1, 2, 0, 0, 3], [2, 1, 1, 3, 1, 2, 0, 0, 3], [1, 3, 1, 2, 3, 3, 0, 2, 2, 1]]),
  (90, 3, [[1, 0, 1, 3, 0, 1, 0, 3], [1, 3, 2, 3, 3, 3, 1, 2, 3, 0, 3], [2, 1, 1, 3, 1, 2, 3, 0, 3], [2, 1, 1, 3, 1, 1, 1, 1, 1, 2, 3, 0, 3], [1, 3, 2, 3, 3, 0, 1, 0, 3], [1, 3, 2, 3, 3, 3, 1, 1, 1, 2, 3, 0, 3], [2, 1, 1, 3, 1, 1, 1, 2, 3, 0, 3], [2, 1, 1, 0, 1, 0, 3]]),
  (91, 3, [[1, 3, 2, 3, 3, 3, 1, 1, 2, 3, 0, 3], [1, 3, 2, 3, 0, 3, 2, 1], [2, 1, 1, 3, 1, 1, 2, 3, 0, 3], [2, 1, 2, 1, 2, 1], [2, 1, 1, 3, 1, 1, 1, 1, 2, 3, 0, 3], [2, 1, 1, 3, 2, 3, 0, 3], [1, 0, 1, 0, 3, 2, 1], [1, 3, 2, 3, 3, 3, 2, 3, 0, 3]]),
  (93, 4, [[2, 1, 1, 0, 1, 3, 0, 2], [1, 0, 1, 3, 3, 1, 2, 3, 3, 0, 2], [1, 3, 2, 3, 3, 0, 1, 3, 0, 2], [1, 3, 2, 3, 3, 3, 1, 1, 1, 2, 3, 3, 0, 2], [1, 0, 1, 3, 0, 1, 3, 0, 2], [1, 0, 1, 3, 3, 1, 1, 1, 2, 3, 3, 0, 2], [1, 3, 2, 3, 3, 3, 1, 2, 3, 3, 0, 2], [1, 3, 1, 2, 3, 3, 0, 1, 3, 0, 2], [1, 0, 1, 0, 3, 1, 0, 2], [1, 0, 1, 3, 3, 1, 1, 2, 3, 3, 0, 2], [1, 3, 1, 2, 3, 0, 3, 1, 0, 2], [1, 3, 2, 3, 3, 3, 2, 3, 3, 0, 2], [1, 3, 2, 3, 0, 3, 1, 0, 2], [2, 2, 0, 2], [1, 0, 1, 3, 3, 2, 3, 3, 0, 2], [2, 1, 2, 1, 1, 0, 2]]),
  (109, 4, [[1, 1, 3, 2, 3, 3, 3, 1, 2, 3, 0, 3, 2], [1, 1, 0, 1, 3, 0, 1, 0, 3, 2], [2, 3, 1, 1, 1, 1, 1, 2, 3, 0, 3, 2], [2, 3, 1, 2, 3, 0, 3, 2], [1, 1, 3, 2, 3, 3, 3, 1, 1, 1, 2, 3, 0, 3, 2], [1, 1, 3, 2, 3, 3, 0, 1, 0, 3, 2], [2, 0, 1, 0, 3, 2], [2, 3, 1, 1, 1, 2, 3, 0, 3, 2], [1, 1, 3, 2, 3, 3, 3, 1, 1, 2, 3, 0, 3, 2], [1, 1, 3, 2, 3, 0, 3, 2, 1, 2], [2, 3, 1, 1, 2, 3, 0, 3, 2], [1, 2, 1, 2, 1, 2, 1, 2], [2, 3, 1, 1, 1, 1, 2, 3, 0, 3, 2], [2, 3, 2, 3, 0, 3, 2], [1, 1, 0, 1, 0, 3, 2, 1, 2], [1, 1, 3, 2, 3, 3, 3, 2, 3, 0, 3, 2]]),
  (114, 3, [[0, 1, 3, 3, 1, 1, 2, 0, 3], [3, 1, 1, 2, 3, 3, 3, 2, 0, 3], [3, 2, 3, 3, 3, 1, 1, 1, 1, 2, 0, 3], [3, 2, 3, 3, 3, 2, 0, 3], [0, 1, 3, 3, 1, 1, 1, 1, 2, 0, 3], [0, 1, 3, 3, 2, 0, 3], [3, 1, 2, 3, 3, 3, 2, 0, 3], [3, 2, 3, 3, 3, 1, 1, 2, 0, 3]]),
  (115, 3, [[0, 1, 3, 0, 2, 1], [0, 1, 3, 3, 1, 1, 1, 2, 0, 3], [3, 1, 2, 3, 3, 0, 2, 1], [3, 2, 3, 3, 3, 1, 2, 0, 3], [3, 2, 3, 3, 0, 2, 1], [3, 2, 3, 3, 3, 1, 1, 1, 2, 0, 3], [0, 1, 3, 3, 1, 2, 0, 3], [3, 1, 1, 2, 3, 3, 0, 2, 1]]),
  (116, 2, [[3, 1, 1, 2, 3, 3, 3, 1, 2, 3, 3], [3, 1, 2, 3, 3, 0, 1, 3], [0, 1, 3, 3, 1, 1, 1, 2, 3, 3], [0, 1, 3, 0, 1, 3]]),
  (117, 2, [[3, 1, 1, 2, 3, 3, 0, 1, 3], [3, 1, 1, 2, 3, 3, 3, 1, 1, 1, 2, 3, 3], [0, 1, 3, 3, 1, 2, 3, 3], [3, 2, 3, 3, 0, 1, 3]]),
  (118, 2, [[3, 2, 3, 3, 3, 1, 1, 2, 3, 3], [3, 2, 3, 0, 3, 1], [3, 1, 2, 3, 3, 3, 2, 3, 3], [3, 1, 1, 2, 3, 0, 3, 1]]),
  (119, 2, [[3, 1, 2, 3, 0, 3, 1], [3, 1, 2, 3, 3, 3, 1, 1, 2, 3, 3], [3, 2, 3, 3, 3, 2, 3, 3], [0, 1, 0, 3, 1]])
]

private def verifyFrom8 : Bool :=
  S7.all fun v =>
    match s7From8.find? (fun p => p.1 == v) with
    | none => false
    | some (_, cs) => checkForcedPath 7 0 S7 cs 8 && (applyStepListNat 7 cs 8 == v)

private def verifyTo8 : Bool :=
  S7.all fun v =>
    match s7To8.find? (fun p => p.1 == v) with
    | none => false
    | some (_, cs) => checkForcedPath 7 0 S7 cs v && (applyStepListNat 7 cs v == 8)

private def verifyLoops : Bool :=
  (s7Loops.length == 35) &&
  decide ((s7Loops.map Prod.fst).Nodup) &&
  s7Loops.all fun (v, h, paths) =>
    S7.contains v && decide (1 ≤ h) && decide (v < 128) && (paths.length == 2 ^ h) &&
    (List.range (2 ^ h)).all fun b =>
      match paths[b]? with
      | none => false
      | some cs =>
        (directCount cs == h) &&
        checkForcedPath 7 h S7 cs (v <<< h) &&
        (applyStepListNat (7 + h) cs (v <<< h) == (v <<< h) + b)

private theorem verifyFrom8_ok : verifyFrom8 = true := by decide
private theorem verifyTo8_ok : verifyTo8 = true := by decide
private theorem verifyLoops_ok : verifyLoops = true := by decide

/-- **Theorem 4.2 (Depth-7 `35/128` certificate):** Every nonempty closed sub-survivor `B` of the
    depth-7 clopen survivor `ffCylUnion 7 S7` contains 35 full depth-7 cylinders and therefore has
    Haar measure `ffHaar B ≥ 35 / 128`. -/
theorem s7_subsurvivor_measure_ge {B : Set FFSeries}
    (hBne : B.Nonempty) (hBclosed : IsClosed B)
    (hB_surv : IsSurvivor D_ff E_ff B) (hB_sub : B ⊆ ffCylUnion 7 S7) :
    (35 / 128 : ℝ≥0∞) ≤ ffHaar B := by
  obtain ⟨y0, hy0B⟩ := hBne
  have hv0 : ffPrefix 7 y0 ∈ S7 := hB_sub hy0B
  have hmeet8 : (B ∩ ffCyl 7 8).Nonempty := by
    have hall := List.all_eq_true.mp verifyTo8_ok (ffPrefix 7 y0) hv0
    cases hfind : s7To8.find? (fun p => p.1 == ffPrefix 7 y0) with
    | none => simp [hfind] at hall
    | some p =>
      rcases p with ⟨v', cs⟩
      simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hall
      have hmem := mem_of_checkForcedPath (n := 7) (h := 0) (by decide) hB_surv hB_sub cs hy0B
        (by simpa using hall.1)
      refine ⟨applyStepList cs y0, hmem.1, ?_⟩
      change ffPrefix 7 (applyStepList cs y0) = 8
      simpa using hmem.2.trans hall.2
  have hmeet_all : ∀ v ∈ S7, (B ∩ ffCyl 7 v).Nonempty := by
    intro v hv
    obtain ⟨y8, hy8B, hy8cyl⟩ := hmeet8
    have hall := List.all_eq_true.mp verifyFrom8_ok v hv
    cases hfind : s7From8.find? (fun p => p.1 == v) with
    | none => simp [hfind] at hall
    | some p =>
      rcases p with ⟨v', cs⟩
      simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hall
      have h8 : ffPrefix 7 y8 = 8 := hy8cyl
      have hmem := mem_of_checkForcedPath (n := 7) (h := 0) (by decide) hB_surv hB_sub cs hy8B
        (by simpa [h8] using hall.1)
      refine ⟨applyStepList cs y8, hmem.1, ?_⟩
      have h2 : ffPrefix 7 (applyStepList cs y8) = applyStepListNat 7 cs 8 := by
        simpa [h8] using hmem.2
      exact h2.trans hall.2
  have hV := verifyLoops_ok
  unfold verifyLoops at hV
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV
  obtain ⟨⟨hlen35, hnodup⟩, hall_loops⟩ := hV
  let certVerts : Finset ℕ := (s7Loops.map Prod.fst).toFinset
  have hcert_card : certVerts.card = 35 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen35]
  have hcyl_sub : ∀ v ∈ certVerts, ffCyl 7 v ⊆ B := by
    intro v hv
    have hvmem : v ∈ s7Loops.map Prod.fst := List.mem_toFinset.mp hv
    obtain ⟨⟨v', h, paths⟩, hp_mem, hp_fst⟩ := List.mem_map.mp hvmem
    dsimp at hp_fst; subst hp_fst
    have hp := List.all_eq_true.mp hall_loops (v', h, paths) hp_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨hvS7, hh1⟩, hv128⟩, hplen⟩, hb_all⟩ := hp
    refine forced_return_loops_full_cylinder (by decide) hh1 (by simpa using hv128)
      hBclosed hB_surv hB_sub (hmeet_all v' (List.contains_iff_mem.mp hvS7)) ?_
    intro b hb
    have hbr := List.all_eq_true.mp hb_all b (List.mem_range.mpr hb)
    cases hget : paths[b]? with
    | none => simp [hget] at hbr
    | some cs =>
      simp only [hget, Bool.and_eq_true, beq_iff_eq] at hbr
      exact ⟨cs, hbr.1.1, hbr.1.2, hbr.2⟩
  have hdisj : Set.PairwiseDisjoint (certVerts : Set ℕ) (ffCyl 7) := by
    intro u _ v _ huv
    change Disjoint (ffCyl 7 u) (ffCyl 7 v)
    rw [Set.disjoint_left]
    intro f hfu hfv
    exact huv (hfu.symm.trans hfv)
  have hlt128 : ∀ v ∈ certVerts, v < 2 ^ 7 := by
    intro v hv
    obtain ⟨⟨v', h, paths⟩, hp_mem, hp_fst⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    dsimp at hp_fst; subst hp_fst
    have hp := List.all_eq_true.mp hall_loops (v', h, paths) hp_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    exact hp.1.1.2
  have hunion_sub : (⋃ v ∈ certVerts, ffCyl 7 v) ⊆ B :=
    iUnion₂_subset hcyl_sub
  calc (35 / 128 : ℝ≥0∞)
      = ∑ _v ∈ certVerts, ((2 : ℝ≥0∞) ^ 7)⁻¹ := by
        rw [Finset.sum_const, hcert_card, nsmul_eq_mul, div_eq_mul_inv]
        norm_num
    _ = ∑ v ∈ certVerts, ffHaar (ffCyl 7 v) :=
        Finset.sum_congr rfl fun v hv => (ffHaar_ffCyl (hlt128 v hv)).symm
    _ = ffHaar (⋃ v ∈ certVerts, ffCyl 7 v) :=
        (measure_biUnion_finset hdisj fun v _ => ffCyl_measurable 7 v).symm
    _ ≤ ffHaar B := measure_mono hunion_sub

end ForcedLoops

end DleenMath.MultiScale.ThinAndForcedLoops
