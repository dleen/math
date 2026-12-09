import Langlands.PassageDescentBook
import Mathlib.Analysis.Polynomial.Basic

/-!
# Balanced shortcut mergers and ordinary first visits

The coupling uses the ordinary clock. A shortcut block of length `h` spends
one extra ordinary step for each odd input, so equality of the odd counts is
what permits a comparison of absolute visit times.
-/

namespace Langlands.TwoSquareSynchronization

open Function Filter Collatz.Terras
open Langlands.PassageDescentBook
open scoped BigOperators Topology

/-- The ordinary first visit to `a`, with value `⊤` when there is no visit. -/
noncomputable def firstVisit (n a : ℕ) : WithTop ℕ :=
  sInf {t | ∃ k : ℕ, t = (k : WithTop ℕ) ∧ Collatz.step^[k] n = a}

/-- When a target is reached, the first visit is the least ordinary hitting time. -/
theorem firstVisit_eq_find {n a : ℕ} (h : ∃ k, Collatz.step^[k] n = a) :
    firstVisit n a = (Nat.find h : WithTop ℕ) := by
  apply le_antisymm
  · exact sInf_le ⟨Nat.find h, rfl, Nat.find_spec h⟩
  · apply le_sInf
    rintro _ ⟨k, rfl, hk⟩
    exact_mod_cast Nat.find_min' h hk

/-- The top value records the absence of any ordinary hit. -/
theorem firstVisit_eq_top_iff {n a : ℕ} :
    firstVisit n a = ⊤ ↔ ¬ ∃ k, Collatz.step^[k] n = a := by
  constructor
  · intro h hn
    rw [firstVisit_eq_find hn] at h
    exact WithTop.coe_ne_top h
  · intro hn
    rw [firstVisit]
    have h : {t : WithTop ℕ | ∃ k : ℕ, t = (k : WithTop ℕ) ∧ Collatz.step^[k] n = a} =
        ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨k, _, hk⟩
      exact hn ⟨k, hk⟩
    rw [h, sInf_empty]

/-- A merger at the specified shortcut time with equal elapsed ordinary clocks. -/
def BalancedMerger (h n₁ n₂ : ℕ) : Prop :=
  accelerated^[h] n₁ = accelerated^[h] n₂ ∧
    numOdd (parityPrefix h n₁) = numOdd (parityPrefix h n₂)

private lemma odd_count_eq (h n : ℕ) :
    numOdd (parityPrefix h n) =
      ((Finset.range h).filter fun i => ¬ Even (accelerated^[i] n)).card := by
  classical
  unfold numOdd
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simpa [parityPrefix, parityBit] using hi
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact ⟨⟨i, Finset.mem_range.mp hi'.1⟩, by
      simpa [parityPrefix, parityBit] using hi'.2, rfl⟩

private lemma ordinary_clock_succ (h n : ℕ) :
    h + 1 + numOdd (parityPrefix (h + 1) n) =
      (1 + if Even (accelerated^[h] n) then 0 else 1) +
        (h + numOdd (parityPrefix h n)) := by
  classical
  rw [odd_count_eq, odd_count_eq, Finset.range_add_one, Finset.filter_insert]
  by_cases he : Even (accelerated^[h] n)
  · simp [he]
    omega
  · simp [he]
    omega

private lemma ordinary_prefix_above {R h n : ℕ}
    (hn : ∀ i < h, R < accelerated^[i] n) :
    ∀ k < h + numOdd (parityPrefix h n), R < Collatz.step^[k] n := by
  induction h with
  | zero => simp [odd_count_eq]
  | succ h ih =>
    intro k hk
    let t := h + numOdd (parityPrefix h n)
    by_cases hkt : k < t
    · exact ih (fun i hi => hn i (by omega)) k hkt
    have hhit : Collatz.step^[t] n = accelerated^[h] n :=
      (accelerated_iter_eq_collatz_step_iter h n).symm
    have hh := hn h (by omega)
    rw [ordinary_clock_succ] at hk
    change k < (1 + if Even (accelerated^[h] n) then 0 else 1) + t at hk
    by_cases he : Even (accelerated^[h] n)
    · simp only [he, ↓reduceIte, add_zero] at hk
      rwa [show k = t by omega, hhit]
    · simp only [he, ↓reduceIte] at hk
      have hcases : k = t ∨ k = t + 1 := by omega
      rcases hcases with rfl | rfl
      · rwa [hhit]
      · rw [iterate_succ_apply', hhit]
        simp only [Collatz.step, he, ↓reduceIte]
        omega

/-- A balanced merger above the target range preserves every absolute ordinary first visit. -/
theorem balanced_merger_eq_firstVisit {R h n₁ n₂ : ℕ}
    (hm : BalancedMerger h n₁ n₂)
    (h₁ : ∀ i < h, R < accelerated^[i] n₁)
    (h₂ : ∀ i < h, R < accelerated^[i] n₂) {a : ℕ} (ha : a ≤ R) :
    firstVisit n₁ a = firstVisit n₂ a := by
  let t := h + numOdd (parityPrefix h n₁)
  have ht : t = h + numOdd (parityPrefix h n₂) := by dsimp [t]; rw [hm.2]
  have heq : Collatz.step^[t] n₁ = Collatz.step^[t] n₂ := by
    calc
      _ = accelerated^[h] n₁ := (accelerated_iter_eq_collatz_step_iter h n₁).symm
      _ = accelerated^[h] n₂ := hm.1
      _ = _ := by rw [ht, accelerated_iter_eq_collatz_step_iter]
  have hits (k : ℕ) : Collatz.step^[k] n₁ = a ↔ Collatz.step^[k] n₂ = a := by
    by_cases hk : k < t
    · have hlt₁ := ordinary_prefix_above h₁ k hk
      have hlt₂ := ordinary_prefix_above h₂ k (ht ▸ hk)
      exact iff_of_false (by omega) (by omega)
    · let j := k - t
      rw [show k = j + t by dsimp [j]; omega]
      simp only [iterate_add_apply, heq]
  simp only [firstVisit, hits]

private lemma le_scaled_shortcut (n h : ℕ) : n ≤ 2 ^ h * accelerated^[h] n := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [iterate_succ_apply', pow_succ, mul_assoc]
    apply ih.trans (Nat.mul_le_mul_left _ ?_)
    by_cases he : Even (accelerated^[h] n)
    · rw [two_mul_accelerated_eq_of_even he]
    · rw [two_mul_accelerated_eq_of_not_even he]
      omega

/-- The height bound alone keeps the entire shortcut prefix above the target range. -/
theorem shortcut_prefix_above_of_height {R h n : ℕ} (hn : 2 ^ h * R < n) :
    ∀ i ≤ h, R < accelerated^[i] n := by
  intro i hi
  by_contra! hz
  apply hn.not_ge
  exact (le_scaled_shortcut n i).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) hz)

/-- The first-visit record over the target interval `[0, R]`. -/
noncomputable def visitRecord (R n : ℕ) : {a : ℕ // a ≤ R} → WithTop ℕ :=
  fun a => firstVisit n a

/-- A balanced merger above the target interval preserves the whole ordinary record. -/
theorem balanced_merger_eq_visitRecord {h R n₁ n₂ : ℕ}
    (hm : BalancedMerger h n₁ n₂)
    (h₁ : ∀ i < h, R < accelerated^[i] n₁)
    (h₂ : ∀ i < h, R < accelerated^[i] n₂) :
    visitRecord R n₁ = visitRecord R n₂ :=
  funext fun a => balanced_merger_eq_firstVisit hm h₁ h₂ a.2

/-- Finite total variation, as the supremum over all event probability discrepancies. -/
noncomputable def finiteTV {ι κ α : Type*}
    (S : Finset ι) (w : ι → ℝ) (X : ι → α)
    (T : Finset κ) (v : κ → ℝ) (Y : κ → α) : ℝ :=
  sSup (Set.range fun A : Set α =>
    |mass S w (fun i => X i ∈ A) - mass T v (fun j => Y j ∈ A)|)

private lemma abs_mass_le {ι : Type*} (S : Finset ι) (w : ι → ℝ) (p : ι → Prop) :
    |mass S w p| ≤ ∑ i ∈ S, |w i| := by
  classical
  simp only [mass, Finset.sum_filter]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    split_ifs <;> simp)

private lemma event_le_finiteTV {ι κ α : Type*}
    (S : Finset ι) (w : ι → ℝ) (X : ι → α)
    (T : Finset κ) (v : κ → ℝ) (Y : κ → α) (A : Set α) :
    |mass S w (fun i => X i ∈ A) - mass T v (fun j => Y j ∈ A)| ≤
      finiteTV S w X T v Y := by
  unfold finiteTV
  refine le_csSup ?_ (Set.mem_range_self A)
  refine ⟨(∑ i ∈ S, |w i|) + ∑ j ∈ T, |v j|, ?_⟩
  rintro _ ⟨E, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (abs_mass_le S w _) (abs_mass_le T v _))

/-- For a finite coupling of a start and an additive shift, the observable's
total variation is bounded by the shifted-start discrepancy and the merger failure mass. -/
theorem record_tv_le_smoothed_add_merger {ι κ α : Type*}
    (S : Finset ι) (w : ι → ℝ) (N D : ι → ℕ)
    (T : Finset κ) (v : κ → ℝ) (U : κ → ℕ) (F : ℕ → α) (R h : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hF : ∀ n₁ n₂, BalancedMerger h n₁ n₂ →
      (∀ i < h, R < accelerated^[i] n₁) → (∀ i < h, R < accelerated^[i] n₂) →
      F n₁ = F n₂) :
    let failure := fun i => ¬ (BalancedMerger h (N i) (N i + D i) ∧
      (∀ j < h, R < accelerated^[j] (N i)) ∧
      (∀ j < h, R < accelerated^[j] (N i + D i)))
    finiteTV S w (F ∘ N) T v (F ∘ U) ≤
      finiteTV S w (fun i => N i + D i) T v U + mass S w failure := by
  classical
  intro failure
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨A, rfl⟩
  let E := fun i => N i + D i ∈ F ⁻¹' A
  have hc :
      |mass S w (fun i => F (N i) ∈ A) - mass S w E| ≤ mass S w failure := by
    simp only [mass, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    by_cases hf : failure i
    · rw [if_pos hf]
      split_ifs <;> simp [abs_of_nonneg (hw i hi), abs_neg, hw i hi]
    · rw [if_neg hf]
      have hh : BalancedMerger h (N i) (N i + D i) ∧
          (∀ j < h, R < accelerated^[j] (N i)) ∧
          (∀ j < h, R < accelerated^[j] (N i + D i)) := not_not.mp hf
      simp [E, hF _ _ hh.1 hh.2.1 hh.2.2]
  calc
    _ ≤ _ := abs_sub_le _ (mass S w E) _
    _ ≤ _ := add_le_add hc (event_le_finiteTV S w (fun i => N i + D i) T v U (F ⁻¹' A))
    _ = _ := add_comm _ _

/-! ## Dyadic residues and polynomial starts -/

private lemma balancedMerger_add_period (h n D j : ℕ) :
    BalancedMerger h (n + 2 ^ h * j) (n + 2 ^ h * j + D) ↔ BalancedMerger h n (n + D) := by
  rw [show n + 2 ^ h * j + D = (n + D) + 2 ^ h * j by ac_rfl]
  have hp (x : ℕ) : parityPrefix h (x + 2 ^ h * j) = parityPrefix h x :=
    parityPrefix_eq_of_modEq_twoPow (Nat.add_mul_mod_self_left x (2 ^ h) j)
  unfold BalancedMerger
  rw [hp, hp, accelerated_iterate_add_two_pow_mul_of_prefix rfl,
    accelerated_iterate_add_two_pow_mul_of_prefix rfl]
  constructor
  · rintro ⟨hm, hb⟩
    rw [hb] at hm
    exact ⟨Nat.add_right_cancel hm, hb⟩
  · rintro ⟨hm, hb⟩
    exact ⟨by rw [hm, hb], hb⟩

/-- Residues at which the specified shortcut block and shift fail to merge on the ordinary clock. -/
noncomputable def badMergerResidues (h D : ℕ) : Finset (ZMod (2 ^ h)) := by
  classical
  exact Finset.univ.filter fun x => ¬ BalancedMerger h x.val (x.val + D)

/-- Failure probability under the uniform law on one full dyadic period. -/
noncomputable def mergerFailureMass (h D : ℕ) : ℝ :=
  (badMergerResidues h D).card / (2 : ℝ) ^ h

private lemma badMergerResidues_iff (h n D : ℕ) :
    (n : ZMod (2 ^ h)) ∈ badMergerResidues h D ↔ ¬ BalancedMerger h n (n + D) := by
  classical
  simp only [badMergerResidues, Finset.mem_filter, Finset.mem_univ, true_and,
    ZMod.val_natCast]
  have hb := balancedMerger_add_period h (n % 2 ^ h) D (n / 2 ^ h)
  rw [Nat.mod_add_div] at hb
  exact not_congr hb.symm

/-- The general dyadic Hensel pullback over an interval of arbitrary length.
Only the regular-fiber term pays for the number of input periods. -/
private lemma polynomial_residue_pullback (P : Polynomial ℤ) (M N h s ℓ : ℕ)
    (hs : s ≤ h) (B : Finset (ZMod (2 ^ h)))
    (hlc : ¬ (2 : ℤ) ^ (s - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff) :
    ((Finset.Ico M (M + N)).filter
      (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ h)) ∈ B)).card ≤
        (P.natDegree - 1) * (N / 2 ^ ℓ + 1) +
          ((N + 2 ^ h - 1) / 2 ^ h) * (B.card * 2 ^ (2 * s)) := by
  classical
  let I := Finset.Ico M (M + N)
  let q : ℕ := 2 ^ h
  let E := I.filter fun m : ℕ => (2 : ℤ) ^ s ∣ P.derivative.eval (m : ℤ)
  let J := Finset.range ((N + q - 1) / q)
  let F := fun (j : ℕ) (b : ZMod q) =>
    (Finset.Ico (M + j * q) (M + j * q + q)).filter
      (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod q) = b ∧
        ¬ (2 : ℤ) ^ s ∣ P.derivative.eval m)
  have hcover : (I.filter (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod q) ∈ B)) ⊆
      E ∪ J.biUnion (fun j => B.biUnion (F j)) := by
    intro m hm
    obtain ⟨hmI, hmB⟩ := Finset.mem_filter.mp hm
    by_cases hd : (2 : ℤ) ^ s ∣ P.derivative.eval (m : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hd⟩)
    · obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ico.mp hmI
      let j := (m - M) / q
      have hq : 0 < q := by dsimp [q]; positivity
      have hmul : j * q ≤ m - M := by
        simpa [j] using Nat.div_mul_le_self (m - M) q
      have hj : j ∈ J := by
        apply Finset.mem_range.mpr
        apply Nat.lt_of_succ_le
        exact (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.succ_mul]; omega)
      have hlt : m - M < (j + 1) * q :=
        (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
      rw [Nat.add_mul, one_mul] at hlt
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_biUnion.mpr ⟨_, hmB, Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl, hd⟩⟩⟩)
  apply (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add (poly_derivative_excision_card_le P M N s ℓ hlc)
  simpa [J, q] using Finset.card_biUnion_le_card_mul J (fun j => B.biUnion (F j))
    (B.card * 2 ^ (2 * s)) (fun j _ =>
      Finset.card_biUnion_le_card_mul B (F j) _ fun b _ =>
        poly_dyadic_fiber_card_le P (M + j * q) h s hs b)

/-- The fraction of starts whose complete ordinary record differs after an additive shift. -/
noncomputable def shiftedRecordFailure (f : ℕ → ℕ) (M D R : ℕ) : ℝ :=
  open Classical in
  (((Finset.Ico M (2 * M)).filter
    (fun m => visitRecord R (f m) ≠ visitRecord R (f m + D))).card : ℝ) / M

/-- Finite polynomial synchronization with the exact number of covering input periods. -/
theorem collatz_poly_shift_synchronization_period_bound (P : Polynomial ℤ) {M D R h s ℓ : ℕ}
    (hM : 0 < M) (hs : s ≤ h)
    (hlc : ¬ (2 : ℤ) ^ (s - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff)
    (hlarge : ∀ m ∈ Finset.Ico M (2 * M), ((2 ^ h * R : ℕ) : ℤ) < P.eval (m : ℤ)) :
    shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R ≤
      ((P.natDegree - 1) * (M / 2 ^ ℓ + 1) : ℕ) / (M : ℝ) +
        ((((M + 2 ^ h - 1) / 2 ^ h : ℕ) : ℝ) * 2 ^ h / M) *
          (2 : ℝ) ^ (2 * s) * mergerFailureMass h D := by
  classical
  let B := badMergerResidues h D
  let f := fun m : ℕ => (P.eval (m : ℤ)).toNat
  have hsub : ((Finset.Ico M (2 * M)).filter
      (fun m => visitRecord R (f m) ≠ visitRecord R (f m + D))) ⊆
      (Finset.Ico M (M + M)).filter
        (fun m : ℕ => ((P.eval (m : ℤ) : ℤ) : ZMod (2 ^ h)) ∈ B) := by
    intro m hm
    obtain ⟨hmI, hm'⟩ := Finset.mem_filter.mp hm
    have hp := hlarge m hmI
    have hp₀ : 0 ≤ P.eval (m : ℤ) := (Int.natCast_nonneg _).trans hp.le
    have he : (f m : ℤ) = P.eval (m : ℤ) := Int.toNat_of_nonneg hp₀
    have hh : 2 ^ h * R < f m := by exact_mod_cast (he.symm ▸ hp)
    refine Finset.mem_filter.mpr ⟨by simpa [two_mul] using hmI, ?_⟩
    rw [← he, Int.cast_natCast]
    apply (badMergerResidues_iff h (f m) D).mpr
    intro hb
    exact hm' (balanced_merger_eq_visitRecord hb
      (fun i hi => shortcut_prefix_above_of_height hh i hi.le)
      (fun i hi => shortcut_prefix_above_of_height (hh.trans_le (Nat.le_add_right ..)) i hi.le))
  have hb := (Finset.card_le_card hsub).trans (polynomial_residue_pullback P M M h s ℓ hs B hlc)
  have hb' : (((Finset.Ico M (2 * M)).filter
      (fun m => visitRecord R (f m) ≠ visitRecord R (f m + D))).card : ℝ) ≤
      ((P.natDegree - 1) * (M / 2 ^ ℓ + 1) : ℕ) +
        (((M + 2 ^ h - 1) / 2 ^ h : ℕ) : ℝ) * ((B.card : ℝ) * 2 ^ (2 * s)) := by exact_mod_cast hb
  change _ / (M : ℝ) ≤ _
  apply (div_le_div_of_nonneg_right hb' (Nat.cast_nonneg _)).trans
  rw [add_div]
  apply add_le_add_right
  unfold mergerFailureMass
  change _ / (M : ℝ) ≤ _ * (2 : ℝ) ^ (2 * s) * ((B.card : ℝ) / 2 ^ h)
  field_simp
  exact le_rfl

/-- Finite polynomial synchronization bound. The factor `1 + 2^h/M` covers
the last partial input period and tends to one for fixed merger time. -/
theorem collatz_poly_shift_synchronization_bound (P : Polynomial ℤ) {M D R h s ℓ : ℕ}
    (hM : 0 < M) (hs : s ≤ h)
    (hlc : ¬ (2 : ℤ) ^ (s - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff)
    (hlarge : ∀ m ∈ Finset.Ico M (2 * M), ((2 ^ h * R : ℕ) : ℤ) < P.eval (m : ℤ)) :
    shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R ≤
      ((P.natDegree - 1) * (M / 2 ^ ℓ + 1) : ℕ) / (M : ℝ) +
        (1 + (2 : ℝ) ^ h / M) * (2 : ℝ) ^ (2 * s) * mergerFailureMass h D := by
  apply (collatz_poly_shift_synchronization_period_bound P hM hs hlc hlarge).trans
  have hq : 0 < (2 : ℕ) ^ h := by positivity
  have hqR : 0 < (2 : ℝ) ^ h := by positivity
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiv : (((M + 2 ^ h - 1) / 2 ^ h : ℕ) : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ h + 1 := by
    have hceil : (M + 2 ^ h - 1) / 2 ^ h ≤ M / 2 ^ h + 1 :=
      (Nat.div_le_div_right (Nat.sub_le (M + 2 ^ h) 1)).trans_eq (Nat.add_div_right M hq)
    have hn : ((M / 2 ^ h : ℕ) : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ h := by
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := M) (n := 2 ^ h))
    exact (by exact_mod_cast hceil : _ ≤ ((M / 2 ^ h : ℕ) : ℝ) + 1).trans (by linarith)
  have hmass : 0 ≤ mergerFailureMass h D := by unfold mergerFailureMass; positivity
  gcongr
  calc
    _ ≤ (((M : ℝ) / (2 : ℝ) ^ h + 1) * 2 ^ h) / M := by gcongr
    _ = _ := by field_simp

/-- On an interval containing a whole number of input periods the failure
contribution is exactly bounded by `2^(2s)` times the residue failure mass. -/
theorem collatz_poly_shift_synchronization_full_periods (P : Polynomial ℤ)
    {M D R h s ℓ : ℕ} (hM : 0 < M) (hs : s ≤ h) (hperiod : 2 ^ h ∣ M)
    (hlc : ¬ (2 : ℤ) ^ (s - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff)
    (hlarge : ∀ m ∈ Finset.Ico M (2 * M), ((2 ^ h * R : ℕ) : ℤ) < P.eval (m : ℤ)) :
    shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R ≤
      ((P.natDegree - 1) * (M / 2 ^ ℓ + 1) : ℕ) / (M : ℝ) +
        (2 : ℝ) ^ (2 * s) * mergerFailureMass h D := by
  have hbound := collatz_poly_shift_synchronization_period_bound P hM hs hlc hlarge (D := D)
  let q := 2 ^ h
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨j, hj⟩ := hperiod
  change M = q * j at hj
  have hcount : (M + q - 1) / q = j := by
    rw [hj, show q * j + q - 1 = q * j + (q - 1) by omega,
      Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
  have hMR : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hfactor : ((((M + 2 ^ h - 1) / 2 ^ h : ℕ) : ℝ) * 2 ^ h / M) = 1 := by
    have hqR : (q : ℝ) = (2 : ℝ) ^ h := by simp [q]
    rw [← hqR]
    change ((((M + q - 1) / q : ℕ) : ℝ) * (q : ℝ) / M) = 1
    rw [hcount, mul_comm]
    have hmul : (q : ℝ) * j = M := by exact_mod_cast hj.symm
    rw [hmul, div_self hMR]
  simpa only [hfactor, one_mul] using hbound

private lemma eventual_poly_height (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (hlc : 0 < P.leadingCoeff) (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, (A : ℤ) < P.eval (m : ℤ) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let Q := P.map f
  have hf : Function.Injective f := Int.cast_injective
  have hdeg : 0 < Q.degree := by
    rw [Polynomial.degree_map_eq_of_injective hf]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hP
  have hlead : 0 ≤ Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective hf]
    change (0 : ℝ) ≤ (P.leadingCoeff : ℝ)
    exact_mod_cast hlc.le
  have ht : Tendsto (fun m : ℕ => Q.eval (m : ℝ)) atTop atTop :=
    (Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (A : ℝ)] with m hm
  change (A : ℝ) < Q.eval (m : ℝ) at hm
  rw [show (m : ℝ) = f (m : ℤ) by simp [f], Polynomial.eval_map_apply] at hm
  change (A : ℝ) < ((P.eval (m : ℤ) : ℤ) : ℝ) at hm
  exact_mod_cast hm

/-- For a fixed shift, vanishing balanced-merger failure on the uniform
dyadic residues implies density-one synchronization of polynomial starts. -/
theorem collatz_poly_shift_synchronization (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) (D R : ℕ)
    (hfail : Tendsto (fun h => mergerFailureMass h D) atTop (𝓝 0)) :
    Tendsto (fun M => shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R)
      atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e : ℕ := P.natDegree - 1
  let v := padicValInt 2 P.derivative.leadingCoeff
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (ε⁻¹ * (4 * (e : ℝ))) (by norm_num : (1 : ℝ) < 2)
  let s := e * (ℓ - 1) + v + 1
  have hs : ¬ (2 : ℤ) ^ (s - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff := by
    have hn : P.derivative.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.derivative_ne_zero.mpr hP.ne')
    rw [Polynomial.natDegree_derivative]
    change ¬ (2 : ℤ) ^ (s - e * (ℓ - 1)) ∣ P.derivative.leadingCoeff
    intro hd
    have hval := ((padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) _ _).mp hd).resolve_left hn
    change s - e * (ℓ - 1) ≤ v at hval
    dsimp [s] at hval
    omega
  let C : ℝ := 2 ^ (2 * s)
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall : 0 < ε / (4 * C) := by positivity
  obtain ⟨h, hh, hhfail⟩ := ((eventually_ge_atTop s).and
    (hfail.eventually (Iio_mem_nhds hsmall))).exists
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventual_poly_height P hP hlc (2 ^ h * R))
  have hMlarge : ∀ᶠ M : ℕ in atTop, ε⁻¹ * (4 * (e : ℝ)) < (M : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (2 ^ h : ℕ),
    eventually_gt_atTop (0 : ℕ), hMlarge] with M hML hMh hM hMe
  have hlarge (m : ℕ) (hm : m ∈ Finset.Ico M (2 * M)) :
      ((2 ^ h * R : ℕ) : ℤ) < P.eval (m : ℤ) :=
    hL m (hML.trans (Finset.mem_Ico.mp hm).1)
  have hb := collatz_poly_shift_synchronization_bound P hM hh hs hlarge (D := D)
  have hM₀ : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmass : 0 ≤ mergerFailureMass h D := by unfold mergerFailureMass; positivity
  have hq : (2 : ℝ) ^ h / M ≤ 1 := by
    apply (div_le_one hM₀).mpr
    exact_mod_cast hMh
  have h₁ : (e : ℝ) / 2 ^ ℓ < ε / 4 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ ℓ)]
    have h := (div_lt_iff₀ hε).mp (show (4 * (e : ℝ)) / ε < 2 ^ ℓ by
      simpa [div_eq_mul_inv, mul_comm] using hℓ)
    linarith only [h]
  have h₂ : (e : ℝ) / M < ε / 4 := by
    rw [div_lt_iff₀ hM₀]
    have h := (div_lt_iff₀ hε).mp (show (4 * (e : ℝ)) / ε < M by
      simpa [div_eq_mul_inv, mul_comm] using hMe)
    linarith only [h]
  have hex : ((e * (M / 2 ^ ℓ + 1) : ℕ) : ℝ) / M ≤ (e : ℝ) / 2 ^ ℓ + e / M := by
    have hh' : ((M / 2 ^ ℓ : ℕ) : ℝ) ≤ (M : ℝ) / 2 ^ ℓ := by
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := M) (n := 2 ^ ℓ))
    push_cast
    calc
      _ ≤ ((e : ℝ) * ((M : ℝ) / 2 ^ ℓ + 1)) / M := by gcongr
      _ = _ := by field_simp
  have hf : (1 + (2 : ℝ) ^ h / M) * C * mergerFailureMass h D < ε / 2 := by
    have hhfail' : mergerFailureMass h D < ε / (4 * C) := hhfail
    have hbound := (lt_div_iff₀ (by positivity : 0 < 4 * C)).mp hhfail'
    calc
      _ ≤ (1 + 1) * C * mergerFailureMass h D := by gcongr
      _ < _ := by nlinarith only [hbound]
  have hnon : 0 ≤ shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R := by
    unfold shiftedRecordFailure
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  change shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R ≤
    ((e * (M / 2 ^ ℓ + 1) : ℕ) : ℝ) / M +
      (1 + (2 : ℝ) ^ h / M) * C * mergerFailureMass h D at hb
  linarith

/-- Any vanishing upper bound on the residue failure mass suffices. -/
theorem collatz_poly_shift_synchronization_of_bound (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) (D R : ℕ) (failMass : ℕ → ℝ)
    (hb : ∀ᶠ h in atTop, mergerFailureMass h D ≤ failMass h)
    (ht : Tendsto failMass atTop (𝓝 0)) :
    Tendsto (fun M => shiftedRecordFailure (fun m => (P.eval (m : ℤ)).toNat) M D R)
      atTop (𝓝 0) := by
  apply collatz_poly_shift_synchronization P hP hlc D R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun h => by unfold mergerFailureMass; positivity) hb

/-- The explicit finite bound for quadratic translates. Taking `c = 0` and
`c = 1` gives the two starts with derivative `2X` and excision exponent `ℓ + 1`. -/
theorem collatz_quadratic_shift_synchronization_bound (c : ℕ) {M D R h ℓ : ℕ}
    (hM : 0 < M) (hℓ : 1 ≤ ℓ) (hh : ℓ + 1 ≤ h) (hheight : 2 ^ h * R < M ^ 2 + c) :
    shiftedRecordFailure (fun m => m ^ 2 + c) M D R ≤
      ((M / 2 ^ ℓ + 1 : ℕ) : ℝ) / M +
        (1 + (2 : ℝ) ^ h / M) * (2 : ℝ) ^ (2 * (ℓ + 1)) * mergerFailureMass h D := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.C (c : ℤ)
  have hp (m : ℕ) : P.eval (m : ℤ) = ((m ^ 2 + c : ℕ) : ℤ) := by simp [P]
  have hd : P.natDegree = 2 := by
    unfold P
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  have hderiv : P.derivative = Polynomial.C 2 * Polynomial.X := by
    simp [P]
  have hlead : ¬ (2 : ℤ) ^ (ℓ + 1 - P.derivative.natDegree * (ℓ - 1)) ∣
      P.derivative.leadingCoeff := by
    rw [hderiv, Polynomial.leadingCoeff_C_mul_X,
      Polynomial.natDegree_C_mul_X 2 (by decide)]
    rw [show ℓ + 1 - 1 * (ℓ - 1) = 2 by omega]
    decide
  have hlarge (m : ℕ) (hm : m ∈ Finset.Ico M (2 * M)) :
      ((2 ^ h * R : ℕ) : ℤ) < P.eval (m : ℤ) := by
    rw [hp]
    exact_mod_cast hheight.trans_le
      (Nat.add_le_add_right (Nat.pow_le_pow_left (Finset.mem_Ico.mp hm).1 2) c)
  have hb := collatz_poly_shift_synchronization_bound P hM hh hlead hlarge (D := D)
  simpa only [hp, Int.toNat_natCast, hd, Nat.reduceSub, one_mul] using hb

/-- The two quadratic starts obey the same synchronization implication. -/
theorem collatz_quadratic_shift_synchronization (D R : ℕ)
    (hfail : Tendsto (fun h => mergerFailureMass h D) atTop (𝓝 0)) :
    Tendsto (fun M => shiftedRecordFailure (fun m => m ^ 2) M D R) atTop (𝓝 0) ∧
    Tendsto (fun M => shiftedRecordFailure (fun m => m ^ 2 + 1) M D R) atTop (𝓝 0) := by
  have hsq : (0 : ℕ) < ((Polynomial.X : Polynomial ℤ) ^ 2).natDegree := by simp
  have hsq₁ : (0 : ℕ) < ((Polynomial.X : Polynomial ℤ) ^ 2 + 1).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    exact hsq
  have hl₁ : ((Polynomial.X : Polynomial ℤ) ^ 2 + 1).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (by simp)]
    simp
  constructor
  · have h := collatz_poly_shift_synchronization _ hsq (by simp) D R hfail
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, ← Int.natCast_pow, Int.toNat_natCast] using h
  · have h := collatz_poly_shift_synchronization _ hsq₁ (by simp [hl₁]) D R hfail
    simpa only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_add, Int.toNat_natCast] using h

/-! ## Counting two-square fibers modulo powers of two -/

private lemma four_mul_two_pow_sub_two {h : ℕ} (hh : 2 ≤ h) :
    4 * 2 ^ (h - 2) = 2 ^ h := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_cancel' hh]

private def squarePairs (h b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 ^ h)) ×ˢ (Finset.range (2 ^ h))).filter
    fun p => p.1 ^ 2 + p.2 ^ 2 ≡ b [MOD 2 ^ h]

private lemma mem_squarePairs {h b : ℕ} {p : ℕ × ℕ} :
    p ∈ squarePairs h b ↔ p.1 < 2 ^ h ∧ p.2 < 2 ^ h ∧ p.1 ^ 2 + p.2 ^ 2 ≡ b [MOD 2 ^ h] := by
  simp [squarePairs, and_assoc]

private lemma square_residue_card_eq (h : ℕ) (b : ZMod (2 ^ h)) :
    (Finset.univ.filter (fun p : ZMod (2 ^ h) × ZMod (2 ^ h) => p.1 ^ 2 + p.2 ^ 2 = b)).card =
      (squarePairs h b.val).card := by
  classical
  apply Finset.card_bij (fun p _ => (p.1.val, p.2.val))
  · intro p hp
    refine mem_squarePairs.mpr ⟨p.1.val_lt, p.2.val_lt, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using (Finset.mem_filter.mp hp).2
  · intro x _ y _ he
    apply Prod.ext
    · simpa using congrArg (fun p : ℕ × ℕ => (p.1 : ZMod (2 ^ h))) he
    · simpa using congrArg (fun p : ℕ × ℕ => (p.2 : ZMod (2 ^ h))) he
  · intro p hp
    obtain ⟨hx, hy, hz⟩ := mem_squarePairs.mp hp
    refine ⟨((p.1 : ZMod (2 ^ h)), (p.2 : ZMod (2 ^ h))), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz⟩
    · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private lemma squarePairs_mod (h b : ℕ) :
    squarePairs h (b % 2 ^ h) = squarePairs h b := by
  ext p
  simp [mem_squarePairs, Nat.ModEq]

private lemma square_mod_four (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  have hm : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hp : n ≡ n % 4 [MOD 4] := by simp [Nat.ModEq]
  have h := hp.pow 2
  change n ^ 2 % 4 = (n % 4) ^ 2 % 4 at h
  rw [h, ← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)]
  interval_cases (n % 4) <;> decide

private lemma square_mod_eight_odd {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have hm : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp : n ≡ n % 8 [MOD 8] := by simp [Nat.ModEq]
  have h := hp.pow 2
  change n ^ 2 % 8 = (n % 8) ^ 2 % 8 at h
  rw [h]
  rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)] at hn
  interval_cases (n % 8) <;> first | contradiction | decide

private lemma even_residue_of_square_mod_eight {x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0)
    (he : x ^ 2 % 8 = y ^ 2 % 8) : x % 4 = y % 4 := by
  have hx₈ : x % 8 < 8 := Nat.mod_lt _ (by decide)
  have hy₈ : y % 8 < 8 := Nat.mod_lt _ (by decide)
  have hx' : x ≡ x % 8 [MOD 8] := by simp [Nat.ModEq]
  have hy' : y ≡ y % 8 [MOD 8] := by simp [Nat.ModEq]
  have h := ((hx'.pow 2).symm.trans (show x ^ 2 ≡ y ^ 2 [MOD 8] from he)).trans (hy'.pow 2)
  change (x % 8) ^ 2 % 8 = (y % 8) ^ 2 % 8 at h
  rw [← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 8)] at hx
  rw [← Nat.mod_mod_of_dvd y (by decide : 2 ∣ 8)] at hy
  rw [← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 8), ← Nat.mod_mod_of_dvd y (by decide : 4 ∣ 8)]
  interval_cases (x % 8) <;> interval_cases (y % 8) <;> first | contradiction | decide

private lemma squarePair_parity {h b : ℕ} {p : ℕ × ℕ}
    (hh : 2 ≤ h) (hp : p ∈ squarePairs h b) : p.1 % 2 + p.2 % 2 = b % 4 := by
  have hm := (mem_squarePairs.mp hp).2.2.of_dvd
    (show 4 ∣ 2 ^ h from pow_dvd_pow 2 hh)
  change (p.1 ^ 2 + p.2 ^ 2) % 4 = b % 4 at hm
  rw [Nat.add_mod, square_mod_four, square_mod_four, Nat.mod_eq_of_lt (by omega)] at hm
  exact hm

private lemma card_residue_class (q k r : ℕ) (hq : 0 < q) :
    ((Finset.range (q * k)).filter (fun n => n % q = r)).card ≤ k := by
  rw [← Finset.card_range k]
  apply Finset.card_le_card_of_injOn (fun n => n / q)
  · intro n hn
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by
      simpa [mul_comm] using (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)))
  · intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change x / q = y / q at he
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [hx', ← hy', he, Nat.mod_add_div]

private lemma sq_modEq_of_odd_same_class {h x y : ℕ}
    (hx : x % 2 = 1) (hxy : x % 4 = y % 4) (hs : x ^ 2 ≡ y ^ 2 [MOD 2 ^ h]) :
    x ≡ y [MOD 2 ^ (h - 1)] := by
  have ha : ¬ (2 : ℤ) ^ 2 ∣ (y : ℤ) + x := by
    norm_num
    omega
  have hd : (2 : ℤ) ^ h ∣ ((y : ℤ) + x) * ((y : ℤ) - x) := by
    have ht := (Int.natCast_modEq_iff.mpr hs).dvd
    push_cast at ht
    convert ht using 1
    ring
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  push_cast
  by_cases hzero : (y : ℤ) - x = 0
  · simp [hzero]
  have ha' := not_or.mp (mt (padicValInt_dvd_iff (p := 2) 2 _).mpr ha)
  have hv := ((padicValInt_dvd_iff (p := 2) h _).mp hd).resolve_left (mul_ne_zero ha'.1 hzero)
  rw [padicValInt.mul ha'.1 hzero] at hv
  exact (padicValInt_dvd_iff (p := 2) _ _).mpr (Or.inr (by omega))

private lemma card_odd_square_fiber (h b y : ℕ) (hh : 1 ≤ h) :
    ((Finset.range (2 ^ h)).filter
      (fun x => x % 2 = 1 ∧ x ^ 2 + y ^ 2 ≡ b [MOD 2 ^ h])).card ≤ 4 := by
  let q : ℕ := 2 ^ (h - 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : q * 2 = 2 ^ h := by dsimp [q]; rw [← pow_succ, Nat.sub_add_cancel hh]
  let T := ({1, 3} : Finset ℕ) ×ˢ Finset.range 2
  have ht : T.card = 4 := by decide
  rw [← ht]
  apply Finset.card_le_card_of_injOn (fun x => (x % 4, x / q))
  · intro x hx
    obtain ⟨hx, ho, _⟩ := Finset.mem_filter.mp hx
    have h4 := Nat.mod_lt x (show 0 < 4 by decide)
    have ho' : (x % 4) % 2 = 1 := by rwa [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)]
    apply Finset.mem_product.mpr
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · apply Finset.mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by
        rw [mul_comm, hp]
        exact Finset.mem_range.mp hx)
  · intro x hx z hz he
    obtain ⟨_, hxo, hxb⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, _, hzb⟩ := Finset.mem_filter.mp hz
    have hc := sq_modEq_of_odd_same_class hxo (congrArg Prod.fst he)
      (Nat.ModEq.add_right_cancel' _ (hxb.trans hzb.symm))
    have hd : x / q = z / q := congrArg Prod.snd he
    change x % q = z % q at hc
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div _ _).symm
      _ = z := by rw [hc, hd, Nat.mod_add_div]

private lemma card_squarePairs_with_odd_x {h b : ℕ} (hh : 1 ≤ h) (J : Finset ℕ)
    (hJ : ∀ p ∈ squarePairs h b, p.1 % 2 = 1 → p.2 ∈ J) :
    ((squarePairs h b).filter (fun p => p.1 % 2 = 1)).card ≤ J.card * 4 := by
  classical
  let X := fun y : ℕ => (Finset.range (2 ^ h)).filter
    (fun x => x % 2 = 1 ∧ x ^ 2 + y ^ 2 ≡ b [MOD 2 ^ h])
  let F := fun y : ℕ => (X y).map ⟨fun x => (x, y), fun _ _ h => congrArg Prod.fst h⟩
  have hsub : ((squarePairs h b).filter (fun p => p.1 % 2 = 1)) ⊆ J.biUnion F := by
    intro p hp
    obtain ⟨hp, hp₁⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨p.2, hJ p hp hp₁, Finset.mem_map.mpr
      ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_squarePairs.mp hp).1,
        hp₁, (mem_squarePairs.mp hp).2.2⟩, rfl⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => by
      simpa [F, X] using card_odd_square_fiber h b y hh))

private lemma card_odd_x_of_odd_target {h b : ℕ} (hh : 3 ≤ h) (hb : b % 2 = 1) :
    ((squarePairs h b).filter (fun p => p.1 % 2 = 1)).card ≤ 2 ^ h := by
  classical
  by_cases he : ((squarePairs h b).filter (fun p => p.1 % 2 = 1)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := he
    obtain ⟨hp₀, ho₀⟩ := Finset.mem_filter.mp hp₀
    let J := (Finset.range (2 ^ h)).filter (fun y => y % 4 = p₀.2 % 4)
    have hp : 4 * 2 ^ (h - 2) = 2 ^ h := four_mul_two_pow_sub_two (by omega)
    have hJ : J.card ≤ 2 ^ (h - 2) := by
      dsimp [J]
      rw [← hp]
      exact card_residue_class _ _ _ (by decide)
    refine (card_squarePairs_with_odd_x (by omega : 1 ≤ h) J ?_).trans
      ((Nat.mul_le_mul_right _ hJ).trans (by omega))
    intro p hp ho
    have hmod₂ : b % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)]
    have hpa := squarePair_parity (by omega : 2 ≤ h) hp
    have hp₀a := squarePair_parity (by omega : 2 ≤ h) hp₀
    have hy : p.2 % 2 = 0 := by omega
    have hy₀ : p₀.2 % 2 = 0 := by omega
    have hm₈ := ((mem_squarePairs.mp hp).2.2.trans
      (mem_squarePairs.mp hp₀).2.2.symm).of_dvd (show 8 ∣ 2 ^ h from pow_dvd_pow 2 hh)
    change (p.1 ^ 2 + p.2 ^ 2) % 8 = (p₀.1 ^ 2 + p₀.2 ^ 2) % 8 at hm₈
    rw [Nat.add_mod (p.1 ^ 2) (p.2 ^ 2) 8, Nat.add_mod (p₀.1 ^ 2) (p₀.2 ^ 2) 8,
      square_mod_eight_odd ho, square_mod_eight_odd ho₀] at hm₈
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_squarePairs.mp hp).2.1,
      even_residue_of_square_mod_eight hy hy₀ (by omega)⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private lemma card_even_squarePairs {h b : ℕ} (hh : 2 ≤ h) (hb : b % 4 = 0) :
    (squarePairs h b).card ≤ (squarePairs (h - 2) (b / 4)).card * 4 := by
  classical
  let q := 2 ^ (h - 2)
  let T := squarePairs (h - 2) (b / 4) ×ˢ (Finset.range 2 ×ˢ Finset.range 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hpow : 4 * q = 2 ^ h := four_mul_two_pow_sub_two hh
  have hT : T.card = (squarePairs (h - 2) (b / 4)).card * 4 := by simp [T]
  rw [← hT]
  let f := fun p : ℕ × ℕ => ((p.1 / 2 % q, p.2 / 2 % q), (p.1 / 2 / q, p.2 / 2 / q))
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hx, hy, hxy⟩ := mem_squarePairs.mp hp
    have hpar := squarePair_parity hh hp
    rw [hb] at hpar
    have hx' : p.1 = 2 * (p.1 / 2) := by omega
    have hy' : p.2 = 2 * (p.2 / 2) := by omega
    have hc : (p.1 / 2) ^ 2 + (p.2 / 2) ^ 2 ≡ b / 4 [MOD q] := by
      apply Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
      rw [hpow, show 4 * (b / 4) = b by omega, show
        4 * ((p.1 / 2) ^ 2 + (p.2 / 2) ^ 2) = p.1 ^ 2 + p.2 ^ 2 by
          conv_rhs => rw [hx', hy']
          ring]
      exact hxy
    have hmod (n : ℕ) : n % q ≡ n [MOD q] := by simp [Nat.ModEq]
    refine Finset.mem_product.mpr ⟨mem_squarePairs.mpr ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq,
      (((hmod _).pow 2).add ((hmod _).pow 2)).trans hc⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by omega)),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))⟩
  · intro p hp p' hp' he
    have ha := squarePair_parity hh hp
    have ha' := squarePair_parity hh hp'
    rw [hb] at ha ha'
    have h₁ : p.1 / 2 % q = p'.1 / 2 % q := congrArg (fun z => z.1.1) he
    have h₂ : p.2 / 2 % q = p'.2 / 2 % q := congrArg (fun z => z.1.2) he
    have h₃ : p.1 / 2 / q = p'.1 / 2 / q := congrArg (fun z => z.2.1) he
    have h₄ : p.2 / 2 / q = p'.2 / 2 / q := congrArg (fun z => z.2.2) he
    have hm (n : ℕ) := Nat.mod_add_div (n / 2) q
    have hleft : p.1 / 2 = p'.1 / 2 := calc
      _ = p.1 / 2 % q + q * (p.1 / 2 / q) := (hm p.1).symm
      _ = _ := by rw [h₁, h₃, hm]
    have hright : p.2 / 2 = p'.2 / 2 := calc
      _ = p.2 / 2 % q + q * (p.2 / 2 / q) := (hm p.2).symm
      _ = _ := by rw [h₂, h₄, hm]
    exact Prod.ext (by omega) (by omega)

private lemma card_squarePairs_le (h b : ℕ) : (squarePairs h b).card ≤ 2 * 2 ^ h := by
  induction h using Nat.strong_induction_on generalizing b with
  | ind h ih =>
    by_cases hh : 3 ≤ h
    · by_cases hb : b % 4 = 0
      · have hrec := (card_even_squarePairs (by omega) hb).trans
          (Nat.mul_le_mul_right 4 (ih (h - 2) (by omega) (b / 4)))
        have hpow : 4 * 2 ^ (h - 2) = 2 ^ h := four_mul_two_pow_sub_two (by omega)
        omega
      by_cases hodd : b % 2 = 1
      · let S := (squarePairs h b).filter (fun p => p.1 % 2 = 1)
        let T := (squarePairs h b).filter (fun p => p.2 % 2 = 1)
        have hcover : squarePairs h b ⊆ S ∪ T := by
          intro p hp
          have h := squarePair_parity (by omega : 2 ≤ h) hp
          have hz : b % 4 % 2 = 1 := by rwa [Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)]
          have hc : p.1 % 2 = 1 ∨ p.2 % 2 = 1 := by omega
          exact hc.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩))
            (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩))
        have hs : S.card ≤ 2 ^ h := card_odd_x_of_odd_target hh hodd
        have ht : T.card ≤ S.card := by
          apply Finset.card_le_card_of_injOn Prod.swap
          · intro p hp
            obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hp
            obtain ⟨hx, hy, hm⟩ := mem_squarePairs.mp hp
            exact Finset.mem_filter.mpr ⟨mem_squarePairs.mpr ⟨hy, hx, by
              simpa [add_comm] using hm⟩, ho⟩
          · intro p _ p' _ he
            exact congrArg Prod.swap he
        have hf := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
        omega
      · have hb₂ : b % 4 = 2 := by
          have hmod := Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4)
          omega
        have hfilter : (squarePairs h b).filter (fun p => p.1 % 2 = 1) = squarePairs h b := by
          apply Finset.filter_eq_self.mpr
          intro p hp
          have h := squarePair_parity (by omega : 2 ≤ h) hp
          omega
        let J := (Finset.range (2 ^ h)).filter (fun y => y % 2 = 1)
        have hq : 2 * 2 ^ (h - 1) = 2 ^ h := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
        have hJ : J.card ≤ 2 ^ (h - 1) := by
          dsimp [J]
          rw [← hq]
          exact card_residue_class _ _ _ (by decide)
        rw [← hfilter]
        have hc := card_squarePairs_with_odd_x (b := b) (by omega : 1 ≤ h) J (fun p hp _ => by
          have ha := squarePair_parity (by omega : 2 ≤ h) hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_squarePairs.mp hp).2.1, by omega⟩)
        exact hc.trans ((Nat.mul_le_mul_right _ hJ).trans (by omega))
    · have hex : h = 0 ∨ h = 1 ∨ h = 2 := by omega
      have he := square_residue_card_eq h (b : ZMod (2 ^ h))
      rw [ZMod.val_natCast, squarePairs_mod] at he
      rw [← he]
      rcases hex with rfl | rfl | rfl
      · have hsmall : ∀ z : ZMod 1,
          (Finset.univ.filter (fun p : ZMod 1 × ZMod 1 => p.1 ^ 2 + p.2 ^ 2 = z)).card ≤ 2 := by decide
        exact hsmall (b : ZMod 1)
      · have hsmall : ∀ z : ZMod 2,
          (Finset.univ.filter (fun p : ZMod 2 × ZMod 2 => p.1 ^ 2 + p.2 ^ 2 = z)).card ≤ 4 := by decide
        exact hsmall (b : ZMod 2)
      · have hsmall : ∀ z : ZMod 4,
          (Finset.univ.filter (fun p : ZMod 4 × ZMod 4 => p.1 ^ 2 + p.2 ^ 2 = z)).card ≤ 8 := by decide
        exact hsmall (b : ZMod 4)

/-- The sharp uniform bound on the number of ordered square pairs in a dyadic residue. -/
theorem card_twoSquares_mod_twoPow_le (h : ℕ) (b : ZMod (2 ^ h)) :
    (Finset.univ.filter (fun p : ZMod (2 ^ h) × ZMod (2 ^ h) => p.1 ^ 2 + p.2 ^ 2 = b)).card ≤
      2 * 2 ^ h := by
  rw [square_residue_card_eq]
  exact card_squarePairs_le h b.val

end Langlands.TwoSquareSynchronization
