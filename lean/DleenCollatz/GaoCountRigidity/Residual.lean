import DleenCollatz.GaoCountRigidity.Words

open scoped BigOperators

namespace Collatz.GaoCountRigidity

open Collatz.Terras

/-- Positive source mass after deducting a lower bound for its image credit. -/
noncomputable def sourceResidual (k u : ℕ) (β : ℝ) : ℝ :=
  max ((u : ℝ)⁻¹ - β / (4 * (accelerated^[k] u : ℝ))) 0

theorem residual_affine_bound {u v a A β : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a)
    (hA : 0 ≤ v - a * u) (hcap : v - a * u ≤ A) :
    max (u⁻¹ - β / (4 * v)) 0 ≤
      u⁻¹ * max (1 - β / (4 * a)) 0 + A / (a * u ^ 2) := by
  let ε := (v - a * u) / (a * u)
  have hε : 0 ≤ ε := div_nonneg hA (by positivity)
  have he : 1 + ε = v / (a * u) := by dsimp [ε]; field_simp; ring
  have heq : u⁻¹ * (1 - (β / (4 * a)) / (1 + ε)) = u⁻¹ - β / (4 * v) := by
    rw [he]
    field_simp
  have hmax : max (u⁻¹ - β / (4 * v)) 0 =
      u⁻¹ * max (1 - (β / (4 * a)) / (1 + ε)) 0 := by
    rw [mul_max_of_nonneg _ _ (by positivity), heq, mul_zero]
  have hb := mul_le_mul_of_nonneg_left (soft_error (β / (4 * a)) ε hε)
    (show 0 ≤ u⁻¹ by positivity)
  have herr : u⁻¹ * ε ≤ A / (a * u ^ 2) := by
    calc
      _ = (v - a * u) / (a * u ^ 2) := by dsimp [ε]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hcap (by positivity)
  rw [hmax]
  linarith only [hb, herr]

/-- The negative `3⁻ʳ` component of the affine tax is retained. -/
noncomputable def affineTaxWeight (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ r - (1 / 3 : ℝ) ^ r

theorem affineTaxWeight_nonneg (r : ℕ) : 0 ≤ affineTaxWeight r := by
  unfold affineTaxWeight
  exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) r)

/-- A whole source in one dyadic shell is bounded by its formal-word residual
plus the paid affine intercept. Both sides are nonnegative. -/
theorem sourceResidual_le_word {k u q : ℕ} {w : ParityWord k} (hq : 0 < q)
    (hlo : 2 ^ k * q ≤ u) (hw : parityPrefix k u = w) (β : ℝ) :
    sourceResidual k u β ≤ (1 / 2 : ℝ) ^ k *
      (max (1 - β / (4 * wordMultiplier w)) 0 / (q : ℝ) +
        affineTaxWeight (numOdd w) / (q : ℝ) ^ 2) := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hlo
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hloR : (2 : ℝ) ^ k * (q : ℝ) ≤ u := by exact_mod_cast hlo
  have ha := wordMultiplier_pos w
  have hAff := affine_intercept_bound k u
  rw [hw] at hAff
  have hA : 0 ≤ (3 / 2 : ℝ) ^ numOdd w - 1 := by
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hpoint := residual_affine_bound huR
    (show (0 : ℝ) < (accelerated^[k] u : ℝ) by exact_mod_cast shortcut_iterate_pos hu k)
    ha hAff.1 hAff.2 (β := β)
  have hinv : (u : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ k / (q : ℝ) := by
    calc
      _ ≤ ((2 : ℝ) ^ k * q)⁻¹ := inv_anti₀ (by positivity) hloR
      _ = _ := by
        rw [mul_inv_rev, ← inv_pow]
        norm_num [div_eq_mul_inv]
        ring
  have herr : ((3 / 2 : ℝ) ^ numOdd w - 1) / (wordMultiplier w * (u : ℝ) ^ 2) ≤
      (1 / 2 : ℝ) ^ k * affineTaxWeight (numOdd w) / (q : ℝ) ^ 2 := by
    calc
      _ ≤ ((3 / 2 : ℝ) ^ numOdd w - 1) /
          (wordMultiplier w * ((2 : ℝ) ^ k * q) ^ 2) := by
        apply div_le_div_of_nonneg_left hA (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hloR 2) ha.le
      _ = _ := by
        unfold wordMultiplier affineTaxWeight
        simp only [div_pow, one_pow]
        field_simp
  have hm := mul_le_mul_of_nonneg_right hinv (le_max_right (1 - β / (4 * wordMultiplier w)) 0)
  exact hpoint.trans ((add_le_add hm herr).trans_eq (by ring))

/-- Lower image-credit coefficient in a dyadic shell. -/
noncomputable def residualCredit (k u : ℕ) : ℝ :=
  if u < 12 * 2 ^ k then 1 else if Even (accelerated^[k] u) then 3 else 13 / 8

noncomputable def residualWeight (a β : ℝ) : ℝ := max (1 - β / (4 * a)) 0

theorem residualWeight_antitone {a : ℝ} (ha : 0 < a) : Antitone (residualWeight a) := by
  intro b c hbc
  apply max_le_max _ le_rfl
  exact sub_le_sub_left (div_le_div_of_nonneg_right hbc (by positivity)) 1

theorem concrete_phase (A s b r : ℕ) (hA : A % 3 = 1 ∨ A % 3 = 2)
    {f₁ fₒ fₑ : ℝ} (h₀ : 0 ≤ fₑ) (h₁ : fₑ ≤ fₒ) (h₂ : fₒ ≤ f₁) :
    (∑ q ∈ Finset.Ico (9 : ℕ) 18, if 3 ∣ s + A * q then 0 else
      (if q < 12 then f₁ else if Even (b + 3 ^ r * q) then fₑ else fₒ) / (q : ℝ)) ≤
        (19 / 90 : ℝ) * f₁ + (7 / 48 : ℝ) * fₒ + (28 / 195 : ℝ) * fₑ := by
  have hslt := Nat.mod_lt s (by decide : 0 < 3)
  have hblt := Nat.mod_lt b (by decide : 0 < 2)
  generalize hs : s % 3 = sm at hslt
  generalize hb : b % 2 = bm at hblt
  interval_cases sm <;> interval_cases bm <;> rcases hA with hA | hA <;>
    norm_num [Finset.sum_Ico_eq_add_neg, Finset.sum_range_succ, Nat.dvd_iff_mod_eq_zero,
      Nat.even_iff, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hs, hb, hA] <;> linarith

theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with hh | hh <;> rw [hh] <;> norm_num

theorem cofactor_credit {k s q : ℕ} (hs : s < 2 ^ k) :
    residualCredit k (s + 2 ^ k * q) =
      if q < 12 then 1 else
        if Even (accelerated^[k] s + 3 ^ numOdd (parityPrefix k s) * q) then 3 else 13 / 8 := by
  have hband : s + 2 ^ k * q < 12 * 2 ^ k ↔ q < 12 := by
    constructor
    · intro hh
      by_contra hq
      have hp := Nat.mul_le_mul_left (2 ^ k) (show 12 ≤ q by omega)
      nlinarith only [hh, hp]
    · intro hq
      have hp := Nat.mul_le_mul_left (2 ^ k) (show q ≤ 11 by omega)
      nlinarith only [hs, hp]
  unfold residualCredit
  simp only [hband, accelerated_iterate_add_two_pow_mul_of_prefix rfl]

set_option maxHeartbeats 1000000 in
/-- Finite cofactor sum for one residue, with phase and image parity coupled. -/
theorem residue_residual_bound {k s : ℕ} (hs : s < 2 ^ k) :
    (∑ q ∈ Finset.Ico (9 : ℕ) 18, if 3 ∣ s + 2 ^ k * q then 0 else
      sourceResidual k (s + 2 ^ k * q) (residualCredit k (s + 2 ^ k * q))) ≤
      (1 / 2 : ℝ) ^ k *
        ((19 / 90 : ℝ) * residualWeight (wordMultiplier (parityPrefix k s)) 1 +
        (7 / 48 : ℝ) * residualWeight (wordMultiplier (parityPrefix k s)) (13 / 8) +
        (28 / 195 : ℝ) * residualWeight (wordMultiplier (parityPrefix k s)) 3 +
        affineTaxWeight (numOdd (parityPrefix k s)) *
          (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2)) := by
  let a := wordMultiplier (parityPrefix k s)
  let δ := affineTaxWeight (numOdd (parityPrefix k s))
  have ha : 0 < a := wordMultiplier_pos _
  have hδ : 0 ≤ δ := affineTaxWeight_nonneg _
  have hpref (q : ℕ) : parityPrefix k (s + 2 ^ k * q) = parityPrefix k s := by
    apply parityPrefix_eq_of_modEq_twoPow
    exact Nat.add_mul_mod_self_left s (2 ^ k) q
  have hsum :
      (∑ q ∈ Finset.Ico (9 : ℕ) 18, if 3 ∣ s + 2 ^ k * q then 0 else
        sourceResidual k (s + 2 ^ k * q) (residualCredit k (s + 2 ^ k * q))) ≤
      ∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 / 2 : ℝ) ^ k *
        ((if 3 ∣ s + 2 ^ k * q then 0 else
          residualWeight a (residualCredit k (s + 2 ^ k * q)) / (q : ℝ)) + δ / (q : ℝ) ^ 2) := by
    apply Finset.sum_le_sum
    intro q hq
    by_cases hd : 3 ∣ s + 2 ^ k * q
    · simp only [ite_eq_left hd, zero_add]
      positivity
    · simp only [ite_eq_right hd]
      exact sourceResidual_le_word (by have := (Finset.mem_Ico.mp hq).1; omega)
        (by omega) (hpref q) _
  have hphase := concrete_phase (2 ^ k) s (accelerated^[k] s)
    (numOdd (parityPrefix k s)) (two_pow_mod_three k)
    (le_max_right _ _) (residualWeight_antitone ha (by norm_num : (13 / 8 : ℝ) ≤ 3))
    (residualWeight_antitone ha (by norm_num : (1 : ℝ) ≤ 13 / 8))
  have heq :
      (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 / 2 : ℝ) ^ k *
        ((if 3 ∣ s + 2 ^ k * q then 0 else residualWeight a (residualCredit k (s + 2 ^ k * q)) / (q : ℝ)) +
          δ / (q : ℝ) ^ 2)) =
      (1 / 2 : ℝ) ^ k *
        ((∑ q ∈ Finset.Ico (9 : ℕ) 18, if 3 ∣ s + 2 ^ k * q then 0 else
          (if q < 12 then residualWeight a 1 else
            if Even (accelerated^[k] s + 3 ^ numOdd (parityPrefix k s) * q)
              then residualWeight a 3 else residualWeight a (13 / 8)) / (q : ℝ)) +
          δ * (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2)) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, div_eq_mul_inv, one_mul]
    congr 2
    apply Finset.sum_congr rfl
    intro q hq
    rw [cofactor_credit hs]
    split_ifs <;> rfl
  apply hsum.trans
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [residualWeight] using add_le_add hphase
    (le_refl (δ * (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2)))

/-- The common-phase cost of one word, including all nine affine-error cofactors. -/
noncomputable def wordCost {k : ℕ} (w : ParityWord k) : ℝ :=
  (19 / 90 : ℝ) * residualWeight (wordMultiplier w) 1 +
  (7 / 48 : ℝ) * residualWeight (wordMultiplier w) (13 / 8) +
  (28 / 195 : ℝ) * residualWeight (wordMultiplier w) 3 +
  affineTaxWeight (numOdd w) * (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2)

theorem wordCost_nonneg {k : ℕ} (w : ParityWord k) : 0 ≤ wordCost w := by
  have ht := affineTaxWeight_nonneg (numOdd w)
  unfold wordCost residualWeight
  positivity

theorem odd_residues_to_words (j : ℕ) (F : ParityWord (j + 1) → ℝ)
    (hF : ∀ w, 0 ≤ F w) :
    (∑ s ∈ (Finset.range (2 ^ (j + 1))).filter (fun s => ¬Even s),
      F (parityPrefix (j + 1) s)) ≤ ∑ w : ParityWord j, F (Fin.cons true w) := by
  classical
  let e : ℕ → ParityWord j := fun s i => parityPrefix (j + 1) s i.succ
  have hprefix (s : ℕ) (ho : ¬Even s) : parityPrefix (j + 1) s = Fin.cons true (e s) := by
    ext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simpa only [parityPrefix, Fin.val_zero, Function.iterate_zero_apply, Fin.cons_zero] using
      parityBit_eq_true_iff_not_even s |>.mpr ho
  apply Finset.sum_le_sum_of_injOn e
  · intro s hs t ht heq
    obtain ⟨hslt, hso⟩ := Finset.mem_filter.mp hs
    obtain ⟨htlt, hto⟩ := Finset.mem_filter.mp ht
    have hp : parityPrefix (j + 1) s = parityPrefix (j + 1) t := by
      rw [hprefix s hso, hprefix t hto, heq]
    have hm := modEq_twoPow_of_parityPrefix_eq hp
    exact hm.eq_of_lt_of_lt (Finset.mem_range.mp hslt) (Finset.mem_range.mp htlt)
  · intro w hw
    exact Finset.mem_univ _
  · intro s hs
    rw [hprefix s (Finset.mem_filter.mp hs).2]
  · intro w hw hnot
    exact hF _

theorem wordCost_odd_sum (j : ℕ) :
    (1 / 2 : ℝ) ^ (j + 1) * (∑ w : ParityWord j, wordCost (Fin.cons true w)) =
      (1 / 2 : ℝ) * ((19 / 90 : ℝ) * wordAverage j (fun x => max (1 - x⁻¹) 0) 6 +
        (7 / 48 : ℝ) * wordAverage j (fun x => max (1 - x⁻¹) 0) (48 / 13) +
        (28 / 195 : ℝ) * wordAverage j (fun x => max (1 - x⁻¹) 0) 2) +
      ((1 / 2 : ℝ) ^ (j + 1) * ∑ w : ParityWord j,
        ((1 / 2 : ℝ) ^ (numOdd w + 1) - (1 / 3 : ℝ) ^ (numOdd w + 1))) *
          (∑ q ∈ Finset.Ico (9 : ℕ) 18, (1 : ℝ) / (q : ℝ) ^ 2) := by
  have h₀ (w : ParityWord j) : residualWeight (wordMultiplier (Fin.cons true w)) 1 =
      max (1 - (6 * wordMultiplier w)⁻¹) 0 := by
    rw [wordMultiplier_cons]
    unfold residualWeight
    norm_num
    congr 1
    field_simp
    ring
  have h₁ (w : ParityWord j) : residualWeight (wordMultiplier (Fin.cons true w)) (13 / 8) =
      max (1 - ((48 / 13) * wordMultiplier w)⁻¹) 0 := by
    rw [wordMultiplier_cons]
    unfold residualWeight
    norm_num
    congr 1
    field_simp
    ring
  have h₂ (w : ParityWord j) : residualWeight (wordMultiplier (Fin.cons true w)) 3 =
      max (1 - (2 * wordMultiplier w)⁻¹) 0 := by
    rw [wordMultiplier_cons]
    unfold residualWeight
    norm_num
    congr 1
    field_simp
    ring
  unfold wordCost wordAverage
  simp only [h₀, h₁, h₂, numOdd_cons, ite_true, add_comm 1, affineTaxWeight,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_succ]
  ring

theorem total_wordCost_eq (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) *
      ∑ w : ParityWord j, wordCost (Fin.cons true w)) = wordResidualBudget N := by
  simp_rw [wordCost_odd_sum]
  unfold wordResidualBudget wordTax
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    binaryOccupation_eq_sum]

theorem shell_residual_bound (j : ℕ) :
    (∑ s ∈ (Finset.range (2 ^ (j + 1))).filter (fun s => ¬Even s),
      ∑ q ∈ Finset.Ico (9 : ℕ) 18, if 3 ∣ s + 2 ^ (j + 1) * q then 0 else
        sourceResidual (j + 1) (s + 2 ^ (j + 1) * q) (residualCredit (j + 1) (s + 2 ^ (j + 1) * q))) ≤
      (1 / 2 : ℝ) ^ (j + 1) * ∑ w : ParityWord j, wordCost (Fin.cons true w) := by
  calc
    _ ≤ ∑ s ∈ (Finset.range (2 ^ (j + 1))).filter (fun s => ¬Even s),
        (1 / 2 : ℝ) ^ (j + 1) * wordCost (parityPrefix (j + 1) s) := by
      apply Finset.sum_le_sum
      intro s hs
      exact residue_residual_bound (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
    _ = (1 / 2 : ℝ) ^ (j + 1) *
        ∑ s ∈ (Finset.range (2 ^ (j + 1))).filter (fun s => ¬Even s), wordCost (parityPrefix (j + 1) s) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_residues_to_words j wordCost wordCost_nonneg) (by positivity)

noncomputable def sourceScale (u : ℕ) : ℕ := (dyadicSize u).toNat

noncomputable def actualResidual (u : ℕ) : ℝ :=
  sourceResidual (sourceScale u) u (residualCredit (sourceScale u) u)

theorem source_coordinates {u : ℕ} (hu : 18 ≤ u) :
    0 < sourceScale u ∧ 9 ≤ u / 2 ^ sourceScale u ∧ u / 2 ^ sourceScale u < 18 ∧
      u % 2 ^ sourceScale u < 2 ^ sourceScale u ∧
      u = u % 2 ^ sourceScale u + 2 ^ sourceScale u * (u / 2 ^ sourceScale u) := by
  have hk := dyadicSize_high hu
  have hcast : (sourceScale u : ℤ) = dyadicSize u := Int.toNat_of_nonneg (by omega)
  have hlo := dyadicSize_lower (show 0 < u by omega)
  have hup := dyadicSize_upper u
  rw [← hcast, zpow_natCast] at hlo
  rw [← hcast, zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at hup
  have hloN : 9 * 2 ^ sourceScale u ≤ u := by
    have : (9 : ℝ) * (2 : ℝ) ^ sourceScale u ≤ u := by linarith
    exact_mod_cast this
  have hupN : u < 18 * 2 ^ sourceScale u := by
    have : (u : ℝ) < 18 * (2 : ℝ) ^ sourceScale u := by linarith
    exact_mod_cast this
  refine ⟨by unfold sourceScale; omega, ?_, ?_, Nat.mod_lt _ (by positivity),
    (Nat.mod_add_div _ _).symm⟩
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr hloN
  · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hupN

theorem source_remainder_odd {u : ℕ} (hu : 18 ≤ u) (ho : ¬Even u) :
    ¬Even (u % 2 ^ sourceScale u) := by
  have hk := (source_coordinates hu).1
  have hp : 2 ^ sourceScale u % 2 = 0 := by
    rw [Nat.pow_mod]
    simp only [Nat.mod_self, zero_pow hk.ne', Nat.zero_mod]
  have he := (source_coordinates hu).2.2.2.2
  have hm := congrArg (fun t : ℕ => t % 2) he
  simp only [Nat.add_mod, Nat.mul_mod, hp, zero_mul, Nat.zero_mod, add_zero] at hm
  rw [Nat.even_iff] at ho ⊢
  omega

/-- The actual-to-word residual estimate: only distinct nonnegative source
residuals are enlarged, while the actual image-credit mass remains untouched. -/
theorem actual_residual_budget (S : Finset ℕ)
    (hS : ∀ u ∈ S, 18 ≤ u ∧ ¬Even u ∧ ¬3 ∣ u) :
    (∑ u ∈ S, actualResidual u) < (20 / 7 : ℝ) := by
  classical
  let N := S.sup sourceScale
  let e : ℕ → Σ _ : ℕ, ℕ × ℕ := fun u =>
    ⟨sourceScale u - 1, (u % 2 ^ sourceScale u, u / 2 ^ sourceScale u)⟩
  let B : Finset (Σ _ : ℕ, ℕ × ℕ) := (Finset.range N).sigma (fun j =>
    ((Finset.range (2 ^ (j + 1))).filter (fun s => ¬Even s)).product (Finset.Ico 9 18))
  let g : (Σ _ : ℕ, ℕ × ℕ) → ℝ := fun p =>
    if 3 ∣ p.2.1 + 2 ^ (p.1 + 1) * p.2.2 then 0 else
      sourceResidual (p.1 + 1) (p.2.1 + 2 ^ (p.1 + 1) * p.2.2)
        (residualCredit (p.1 + 1) (p.2.1 + 2 ^ (p.1 + 1) * p.2.2))
  have hsum : (∑ u ∈ S, actualResidual u) ≤ ∑ p ∈ B, g p := by
    apply Finset.sum_le_sum_of_injOn e
    · intro u hu v hv heq
      have hku := (source_coordinates (hS u hu).1).1
      have hkv := (source_coordinates (hS v hv).1).1
      have hj := congrArg Sigma.fst heq
      have hs := congrArg (fun p : Σ _ : ℕ, ℕ × ℕ => p.2.1) heq
      have hq := congrArg (fun p : Σ _ : ℕ, ℕ × ℕ => p.2.2) heq
      change sourceScale u - 1 = sourceScale v - 1 at hj
      change u % 2 ^ sourceScale u = v % 2 ^ sourceScale v at hs
      change u / 2 ^ sourceScale u = v / 2 ^ sourceScale v at hq
      have hk : sourceScale u = sourceScale v := by omega
      have hdu := (source_coordinates (hS u hu).1).2.2.2.2
      have hdv := (source_coordinates (hS v hv).1).2.2.2.2
      rw [hs, hq, hk] at hdu
      omega
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hku, hlo, hup, hrem, heq⟩ := source_coordinates (hS u hu).1
      have hk : sourceScale u - 1 + 1 = sourceScale u := by omega
      have hN : sourceScale u ≤ N := Finset.le_sup (f := sourceScale) hu
      simp only [B, e, Finset.mem_sigma]
      rw [hk]
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrem,
          source_remainder_odd (hS u hu).1 (hS u hu).2.1⟩, Finset.mem_Ico.mpr ⟨hlo, hup⟩⟩⟩
    · intro u hu
      have hkpos := (source_coordinates (hS u hu).1).1
      have hk : sourceScale u - 1 + 1 = sourceScale u := by omega
      have heq := (source_coordinates (hS u hu).1).2.2.2.2
      simp only [e, g, hk, ← heq, ite_eq_right (hS u hu).2.2, actualResidual]
      exact le_rfl
    · intro p hp hnot
      dsimp [g]
      split_ifs
      · exact le_rfl
      · exact le_max_right _ _
  have hbudget : (∑ p ∈ B, g p) ≤ wordResidualBudget N := by
    unfold B
    rw [Finset.sum_sigma]
    calc
      _ = ∑ j ∈ Finset.range N,
          ∑ s ∈ (Finset.range (2 ^ (j + 1))).filter (fun s => ¬Even s),
            ∑ q ∈ Finset.Ico (9 : ℕ) 18, g ⟨j, (s, q)⟩ := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Finset.sum_product _ _ (fun p => g ⟨j, p⟩)
      _ ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) *
          ∑ w : ParityWord j, wordCost (Fin.cons true w) :=
        Finset.sum_le_sum (fun j _ => shell_residual_bound j)
      _ = _ := total_wordCost_eq N
  exact (hsum.trans hbudget).trans_lt (wordResidualBudget_lt N)

end Collatz.GaoCountRigidity
