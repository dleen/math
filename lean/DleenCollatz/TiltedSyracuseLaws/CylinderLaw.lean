import DleenCollatz.TiltedSyracuseLaws.Arithmetic

/-!
# Cylinder laws of arbitrary iid positive gaps (P12)

The source is an arbitrary `PMF ℕ+`. Projectivity, mass normalization and the
finite-word pushforward are proved, without entropy or finite-mean premises.
Adapted from the author's `N03GeneralCylinderLaw`.
-/
noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace Collatz.TiltedSyracuseLaws.CylinderLaw
open Arithmetic

/-- Cylinder PMF of `n` original affine steps with gaps sampled from `p`. -/
def law (p : PMF ℕ+) : (n : ℕ) → PMF (Residue n)
  | 0 => PMF.pure 0
  | n + 1 => (law p n).bind fun y => p.map fun a => step n y a

/-- Actual real cylinder mass, with its source PMF explicit. -/
def mass (p : PMF ℕ+) (n : ℕ) (u : Residue n) : ℝ := (law p n u).toReal

theorem law_zero (p : PMF ℕ+) : law p 0 0 = 1 := by simp [law]

theorem law_one (p : PMF ℕ+) : law p 1 = p.map (step 0 0) := by
  ext u
  simp [law]

theorem law_succ_apply (p : PMF ℕ+) (n : ℕ) (u : Residue (n + 1)) :
    law p (n + 1) u = ∑' a : ℕ+, p a *
      (if legal n u a then law p n (sourceChild n u a) else 0) := by
  rw [law, PMF.bind_apply]
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  by_cases h : legal n u a
  · rw [ite_eq_left h, tsum_eq_single (sourceChild n u a)]
    · simp only [sourceChild_spec n u a h]
      exact mul_comm _ _
    · intro y hy
      have hne : u ≠ step n y a := by
        intro he
        exact hy (sourceChild_unique n u a y he.symm).symm
      simp [hne]
  · rw [ite_eq_right h, mul_zero]
    apply tsum_eq_zero_iff.mpr
    intro y
    have hne : u ≠ step n y a := fun he => h ⟨y, he.symm⟩
    simp [hne]

theorem law_recurrence_real (p : PMF ℕ+) (n : ℕ) (u : Residue (n + 1)) :
    mass p (n + 1) u = ∑' a : ℕ+,
      if legal n u a then (p a).toReal * mass p n (sourceChild n u a) else 0 := by
  unfold mass
  rw [law_succ_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    by_cases h : legal n u a <;> simp [h, ENNReal.toReal_mul]
  · intro a
    apply ENNReal.mul_ne_top (PMF.apply_ne_top p a)
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

theorem law_real_mass (p : PMF ℕ+) (n : ℕ) : (∑ u : Residue n, (law p n u).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top (law p n) u)]
  have hsum : (∑ u : Residue n, law p n u) = 1 := by
    simpa only [tsum_fintype] using PMF.tsum_coe (law p n)
  rw [hsum]
  rfl

/-- Density with respect to the uniform probability on `ZMod (3^n)`. -/
def density (p : PMF ℕ+) (n : ℕ) (u : Residue n) : ℝ := (3 : ℝ) ^ n * (law p n u).toReal

theorem law_real_nonneg (p : PMF ℕ+) (n : ℕ) (u : Residue n) : 0 ≤ (law p n u).toReal :=
  ENNReal.toReal_nonneg

theorem mass_nonneg (p : PMF ℕ+) (n : ℕ) (u : Residue n) : 0 ≤ mass p n u :=
  law_real_nonneg p n u

theorem mass_sum (p : PMF ℕ+) (n : ℕ) : (∑ u : Residue n, mass p n u) = 1 :=
  law_real_mass p n

theorem density_nonneg (p : PMF ℕ+) (n : ℕ) (u : Residue n) : 0 ≤ density p n u := by
  unfold density
  positivity

theorem density_mass (p : PMF ℕ+) (n : ℕ) : (∑ u : Residue n, density p n u) = (3 : ℝ) ^ n := by
  unfold density
  rw [← Finset.mul_sum, law_real_mass p, mul_one]

theorem density_le (p : PMF ℕ+) (n : ℕ) (u : Residue n) : density p n u ≤ (3 : ℝ) ^ n := by
  have h : (law p n u).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by finiteness : (1 : ℝ≥0∞) ≠ ⊤)
      (PMF.coe_le_one (law p n) u)
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)


/-- Forgetting the last digit of the next cylinder law recovers the current cylinder law. -/
theorem law_projective (p : PMF ℕ+) (n : ℕ) : (law p (n + 1)).map (reduceResidue n) = law p n := by
  induction n with
  | zero =>
      have hf : reduceResidue 0 = Function.const (Residue 1) (0 : Residue 0) := by
        funext u
        let : Subsingleton (Residue 0) := ZMod.subsingleton_iff.mpr (by norm_num)
        exact Subsingleton.elim _ _
      rw [hf, PMF.map_const]
      rfl
  | succ n ih =>
      change ((law p (n + 1)).bind fun y => p.map (step (n + 1) y)).map
        (reduceResidue (n + 1)) = law p (n + 1)
      rw [PMF.map_bind]
      calc
        (law p (n + 1)).bind (fun y => (p.map (step (n + 1) y)).map
            (reduceResidue (n + 1))) =
            (law p (n + 1)).bind (fun y => p.map (step n (reduceResidue n y))) := by
              congr 1
              funext y
              rw [PMF.map_comp]
              congr 1
              funext a
              exact reduceResidue_step n y a
        _ = ((law p (n + 1)).map (reduceResidue n)).bind (fun y => p.map (step n y)) := by
              rw [PMF.bind_map]
              rfl
        _ = law p (n + 1) := by rw [ih]; rfl

/-- The three-child mass identity, expressed as the full fibre of the reduction map. -/
theorem law_child_mass (p : PMF ℕ+) (n : ℕ) (u : Residue n) :
    (∑ v : Residue (n + 1), if reduceResidue n v = u then law p (n + 1) v else 0) =
      law p n u := by
  classical
  have h := congrArg (fun q : PMF (Residue n) => q u) (law_projective p n)
  rw [PMF.map_apply, tsum_fintype] at h
  calc
    (∑ v : Residue (n + 1), if reduceResidue n v = u then law p (n + 1) v else 0) =
        ∑ v : Residue (n + 1), if u = reduceResidue n v then law p (n + 1) v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : reduceResidue n v = u
      · rw [ite_eq_left hv, ite_eq_left hv.symm]
      · rw [ite_eq_right hv, ite_eq_right (Ne.symm hv)]
    _ = law p n u := by
      convert h using 1
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : u = reduceResidue n v
      · rw [ite_eq_left hv, ite_eq_left hv]
      · rw [ite_eq_right hv, ite_eq_right hv]

theorem law_child_real_mass (p : PMF ℕ+) (n : ℕ) (u : Residue n) :
    (∑ v : Residue (n + 1),
      if reduceResidue n v = u then (law p (n + 1) v).toReal else 0) =
        (law p n u).toReal := by
  have h := congrArg ENNReal.toReal (law_child_mass p n u)
  rw [ENNReal.toReal_sum] at h
  · simpa only [apply_ite ENNReal.toReal, ENNReal.toReal_zero] using h
  · intro v _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

theorem density_child_mass (p : PMF ℕ+) (n : ℕ) (u : Residue n) :
    (∑ v : Residue (n + 1),
      if reduceResidue n v = u then density p (n + 1) v else 0) =
        3 * density p n u := by
  have hf (v : Residue (n + 1)) :
      (if reduceResidue n v = u then density p (n + 1) v else 0) =
        (3 : ℝ) ^ (n + 1) *
          (if reduceResidue n v = u then (law p (n + 1) v).toReal else 0) := by
    split_ifs <;> simp [density]
  simp_rw [hf]
  rw [← Finset.mul_sum]
  rw [law_child_real_mass p, pow_succ]
  unfold density
  ring

theorem law_child_zero (p : PMF ℕ+) (n : ℕ) (u : Residue n) (h : law p n u = 0)
    (v : Residue (n + 1)) (hv : reduceResidue n v = u) : law p (n + 1) v = 0 := by
  have hz : (∑ w : Residue (n + 1),
      if reduceResidue n w = u then law p (n + 1) w else 0) = 0 := by
    rw [law_child_mass p, h]
  have hle : law p (n + 1) v ≤ ∑ w : Residue (n + 1),
      if reduceResidue n w = u then law p (n + 1) w else 0 := by
    simpa only [hv, ite_true] using Finset.single_le_sum
      (fun w (_ : w ∈ (Finset.univ : Finset (Residue (n + 1)))) =>
        (show (0 : ℝ≥0∞) ≤ if reduceResidue n w = u then law p (n + 1) w else 0 from
          zero_le)) (Finset.mem_univ v)
  exact le_antisymm (hle.trans_eq hz) zero_le

/-- Original iid positive-gap word, in chronological affine order. -/
def wordLaw (p : PMF ℕ+) : ℕ → PMF (List ℕ+)
  | 0 => PMF.pure []
  | n + 1 => p.bind fun a => (wordLaw p n).map (List.cons a)

private theorem map_cons_apply (p : PMF (List ℕ+)) (a : ℕ+) (w : List ℕ+) :
    (p.map (List.cons a)) (a :: w) = p w := by
  rw [PMF.map_apply, tsum_eq_single w]
  · simp
  · intro v hv
    have hn : a :: w ≠ a :: v := by
      intro hh
      exact hv (List.cons.inj hh).2.symm
    rw [ite_eq_right hn]

private theorem map_cons_apply_ne (p : PMF (List ℕ+)) (a b : ℕ+) (w : List ℕ+)
    (h : b ≠ a) : (p.map (List.cons a)) (b :: w) = 0 := by
  rw [PMF.map_apply]
  apply tsum_eq_zero_iff.mpr
  intro v
  simp [h]

theorem wordLaw_succ_cons (p : PMF ℕ+) (n : ℕ) (a : ℕ+) (w : List ℕ+) :
    wordLaw p (n + 1) (a :: w) = p a * wordLaw p n w := by
  rw [wordLaw, PMF.bind_apply, tsum_eq_single a]
  · rw [map_cons_apply]
  · intro b hb
    rw [map_cons_apply_ne _ b a w hb.symm, mul_zero]

theorem wordLaw_length (p : PMF ℕ+) (n : ℕ) (w : List ℕ+) (h : w ∈ (wordLaw p n).support) :
    w.length = n := by
  induction n generalizing w with
  | zero =>
      have hw : w = [] := by simpa [wordLaw] using h
      simp [hw]
  | succ n ih =>
      rw [wordLaw, PMF.mem_support_bind_iff] at h
      obtain ⟨a, _, hs⟩ := h
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
      simpa only [List.length_cons] using congrArg Nat.succ (ih v hv)

theorem wordLaw_apply_of_wrong_length (p : PMF ℕ+) (n : ℕ) (w : List ℕ+) (h : w.length ≠ n) :
    wordLaw p n w = 0 := by
  by_contra hn
  exact h (wordLaw_length p n w (by simpa only [PMF.mem_support_iff] using hn))

theorem wordLaw_weight_product (p : PMF ℕ+) (w : List ℕ+) :
    wordLaw p w.length w = (w.map p).prod := by
  induction w with
  | nil => simp [wordLaw]
  | cons a w ih =>
      rw [List.length_cons, wordLaw_succ_cons p, List.map_cons, List.prod_cons, ih]

theorem wordLaw_weight_fin_product (p : PMF ℕ+) (w : List ℕ+) :
    wordLaw p w.length w = ∏ i : Fin w.length, p (w.get i) := by
  rw [wordLaw_weight_product p]
  calc
    (w.map p).prod = (List.ofFn (fun i : Fin w.length => p (w.get i))).prod := by
      rw [List.ofFn_comp', List.ofFn_get]
    _ = ∏ i : Fin w.length, p (w.get i) := List.prod_ofFn

/-- Exact real iid word weights; no uniformity conditional on the total is asserted. -/
theorem wordLaw_real_weight (p : PMF ℕ+) (w : List ℕ+) :
    (wordLaw p w.length w).toReal = (w.map (fun a => (p a).toReal)).prod := by
  induction w with
  | nil => simp [wordLaw]
  | cons a w ih =>
      rw [List.length_cons, wordLaw_succ_cons, ENNReal.toReal_mul,
        List.map_cons, List.prod_cons, ih]

/-- A prefix of fixed word length observed at any ternary conductor. -/
def prefixLaw (p : PMF ℕ+) (r n : ℕ) : PMF (Residue n) :=
  (wordLaw p r).map (wordValue n)

theorem prefixLaw_projective (p : PMF ℕ+) (r n : ℕ) :
    (prefixLaw p r (n + 1)).map (reduceResidue n) = prefixLaw p r n := by
  rw [prefixLaw, PMF.map_comp]
  congr 1
  funext w
  exact wordValue_reduce n w

/-- The recursively constructed cylinder law is the pushforward of the original iid word. -/
theorem law_eq_wordLaw (p : PMF ℕ+) (n : ℕ) : law p n = (wordLaw p n).map (wordValue n) := by
  induction n with
  | zero => simp [law, wordLaw, wordValue, Arithmetic.wordValue, PMF.pure_map]
  | succ n ih =>
      change ((law p n).bind fun y => p.map (step n y)) =
        (wordLaw p (n + 1)).map (wordValue (n + 1))
      rw [ih, PMF.bind_map]
      symm
      rw [wordLaw, PMF.map_bind]
      calc
        p.bind (fun a => ((wordLaw p n).map (List.cons a)).map (wordValue (n + 1))) =
            p.bind (fun a => (wordLaw p n).map (fun w => step n (wordValue n w) a)) := by
              congr 1
              funext a
              rw [PMF.map_comp]
              congr 1
              funext w
              simp only [Function.comp_apply, Arithmetic.wordValue]
              rw [affine_factor_reduce, wordValue_reduce]
        _ = (wordLaw p n).bind (fun w => p.map (fun a => step n (wordValue n w) a)) :=
          PMF.bind_comm p (wordLaw p n) (fun a w => PMF.pure (step n (wordValue n w) a))


/-- Exact original one-gap transition kernel, retaining every positive gap. -/
def transition (p : PMF ℕ+) (n : ℕ) (y : Residue n) : PMF (Residue (n + 1)) := p.map (step n y)

theorem law_transition (p : PMF ℕ+) (n : ℕ) : law p (n + 1) = (law p n).bind (transition p n) := rfl


end Collatz.TiltedSyracuseLaws.CylinderLaw
