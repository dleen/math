import DleenMath.LatticeSkewness.CofactorLower

/-!
# Arbitrary prefix edits of a cyclic reference

A clean period determines every affine reference combination. The last edit
then eliminates the prefix coefficients in triangular order.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- Prescribe a prefix and flip the next reference bit. -/
def prefixEdit {n : ℕ} (b : ZMod n → Bool) (pref : List Bool) (j : ℕ) : Bool :=
  if h : j < pref.length then pref[j] else
    if j = pref.length then !(b j) else b j

theorem prefixEdit_prefix {n : ℕ} (b : ZMod n → Bool) (pref : List Bool)
    (j : Fin pref.length) : prefixEdit b pref j.val = pref[j.val] := by
  simp [prefixEdit, j.isLt]

theorem prefixEdit_last {n : ℕ} (b : ZMod n → Bool) (pref : List Bool) :
    prefixEdit b pref pref.length = !(b pref.length) := by simp [prefixEdit]

theorem prefixEdit_clean {n : ℕ} (b : ZMod n → Bool) (pref : List Bool)
    {j : ℕ} (hj : pref.length < j) : prefixEdit b pref j = b j := by
  simp [prefixEdit, Nat.not_lt.mpr hj.le, hj.ne']

/-- Independence of the constant and the first `n-1` cyclic shifts. -/
def CyclicAffineIndependent (n : ℕ) (b : ZMod n → Bool) : Prop :=
  ∀ (c : ℝ) (a : Fin (n - 1) → ℝ),
    (∀ u : ZMod n, c + ∑ i, a i * bit (b (u + i.val)) = 0) → c = 0 ∧ a = 0

/-- A relation supported at start zero has every coefficient zero. -/
theorem prefixEdit_affine_impulse_independent {n N : ℕ} [NeZero n]
    (hn : 2 ≤ n) (b : ZMod n → Bool) (hb : CyclicAffineIndependent n b)
    (pref : List Bool) (hN : pref.length + (n - 1) + 2 ≤ N)
    (c d : ℝ) (a : Fin (pref.length + (n - 1)) → ℝ)
    (h : ∀ u : Fin N,
      c + ∑ i, a i * bit (prefixEdit b pref (u.val + i.val)) = if u.val = 0 then d else 0) :
    c = 0 ∧ a = 0 ∧ d = 0 := by
  classical
  let t := pref.length
  let f : ZMod n → ℝ := fun u => c + ∑ i, a i * bit (b (u + i.val))
  have hf (u : ZMod n) : f u = 0 := by
    let j := (u - ((t + 1 : ℕ) : ZMod n)).val
    have hj : j < n := ZMod.val_lt _
    have hu : t + 1 + j < N := by omega
    have he := h ⟨t + 1 + j, hu⟩
    rw [ite_eq_right (by dsimp only [t] at *; omega)] at he
    have hcast : ((t + 1 + j : ℕ) : ZMod n) = u := by
      simp only [Nat.cast_add, j, ZMod.natCast_zmod_val]
      push_cast
      abel
    change c + ∑ i, a i * bit (b (u + i.val)) = 0
    convert he using 2
    apply Finset.sum_congr rfl
    intro i _
    rw [prefixEdit_clean b pref (by dsimp [t] at *; omega), Nat.cast_add, hcast]
  have hlow (k : ℕ) (hk : k < t) : a ⟨k, by omega⟩ = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let u := t - k
      have hu : u < N := by omega
      have hu0 : u ≠ 0 := by omega
      have ha := h ⟨u, hu⟩
      rw [ite_eq_right hu0] at ha
      have hr := hf (u : ZMod n)
      have hd : ∑ i, a i * (bit (prefixEdit b pref (u + i.val)) - bit (b (u + i.val))) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        have he : (∑ i, a i * bit (b ((u : ZMod n) + i.val))) =
            ∑ i, a i * bit (b ((u + i.val : ℕ) : ZMod n)) := by simp only [Nat.cast_add]
        dsimp only [f] at hr
        rw [he] at hr
        linarith
      have hsingle : (∑ i, a i * (bit (prefixEdit b pref (u + i.val)) - bit (b (u + i.val)))) =
          a ⟨k, by omega⟩ * (bit (!(b t)) - bit (b t)) := by
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (t + (n - 1)))]
        · have huk : u + k = t := by omega
          simp only [← Nat.cast_add, huk]
          rw [prefixEdit_last]
        · intro i _ hik
          by_cases hi : i.val < k
          · have hai : a i = 0 := by simpa using ih i.val hi (by omega)
            simp [hai]
          · have hki : k < i.val := by
              have hne : i.val ≠ k := fun he => hik (Fin.ext he)
              omega
            rw [prefixEdit_clean b pref (by dsimp [u, t] at *; omega), Nat.cast_add, sub_self, mul_zero]
        · simp
      rw [hsingle] at hd
      have hne : bit (!(b t)) - bit (b t) ≠ 0 := by cases b t <;> norm_num [bit]
      exact (mul_eq_zero.mp hd).resolve_right hne
  let a' : Fin (n - 1) → ℝ := fun i => a ⟨t + i.val, by omega⟩
  have htail (u : ZMod n) : c + ∑ i, a' i * bit (b (u + i.val)) = 0 := by
    have hr := hf (u - (t : ZMod n))
    dsimp only [f] at hr
    rw [Fin.sum_univ_add] at hr
    have hz : (∑ i : Fin t, a (Fin.castAdd (n - 1) i) *
        bit (b (u - (t : ZMod n) + (Fin.castAdd (n - 1) i).val))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [show a (Fin.castAdd (n - 1) i) = 0 from hlow i.val i.isLt, zero_mul]
    rw [hz, zero_add] at hr
    convert hr using 2
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a', t]
    congr 3
    simp
    abel
  obtain ⟨hc, hat⟩ := hb c a' htail
  have haz : a = 0 := by
    funext i
    by_cases hi : i.val < t
    · exact hlow i.val hi
    · have hi' : i.val - t < n - 1 := by omega
      have hz := congrFun hat ⟨i.val - t, hi'⟩
      change a ⟨t + (i.val - t), _⟩ = 0 at hz
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt hi), Pi.zero_apply] using hz
  refine ⟨hc, haz, ?_⟩
  have hz := h ⟨0, by omega⟩
  simpa only [hc, haz, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_true] using hz.symm

/-- The affine-coordinate definition as an ordinary sum of bit rows. -/
theorem mem_windowSpace_iff (w : ℕ → Bool) (ℓ N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ windowSpace w ℓ N ↔ ∃ c : ℝ, ∃ a : Fin ℓ → ℝ,
      ∀ u, v u = c + ∑ i, a i * bit (w (u.val + i.val)) := by
  have hs (a : Fin ℓ → ℝ) (u : Fin N) :
      (∑ i ∈ window w ℓ u.val, a i) = ∑ i, a i * bit (w (u.val + i.val)) := by
    simp [window, Finset.sum_filter, bit]
  change (∃ c : ℝ, ∃ a : Fin ℓ → ℝ, ∀ u, v u = c + ∑ i ∈ window w ℓ u.val, a i) ↔ _
  simp_rw [hs]

/-- The first coordinate direction is outside the edited affine window span. -/
theorem prefixEdit_single_not_mem {n N : ℕ} [NeZero n]
    (hn : 2 ≤ n) (b : ZMod n → Bool) (hb : CyclicAffineIndependent n b)
    (pref : List Bool) (hN : pref.length + (n - 1) + 2 ≤ N) :
    EuclideanSpace.single (⟨0, by omega⟩ : Fin N) (1 : ℝ) ∉
      windowSpace (prefixEdit b pref) (pref.length + (n - 1)) N := by
  intro hm
  obtain ⟨c, a, ha⟩ := (mem_windowSpace_iff _ _ _ _).mp hm
  have hr := prefixEdit_affine_impulse_independent hn b hb pref hN c 1 a (fun u => by
    rw [← ha u]
    simp [EuclideanSpace.single, Fin.ext_iff])
  norm_num at hr

/-- Full independence of the augmented bit rows after arbitrary prefix edits. -/
theorem prefixEdit_rows_linearIndependent {n N : ℕ} [NeZero n]
    (hn : 2 ≤ n) (b : ZMod n → Bool) (hb : CyclicAffineIndependent n b)
    (pref : List Bool) (hN : pref.length + (n - 1) + 2 ≤ N) :
    LinearIndependent ℝ (fun i =>
      intVector (augmentedWindowMatrix (prefixEdit b pref) (pref.length + (n - 1)) N i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hr := prefixEdit_affine_impulse_independent hn b hb pref hN (a 0) 0
    (fun i => a i.succ) (fun u => by
      have he := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v u) ha
      simpa [Fin.sum_univ_succ, intVector, augmentedWindowMatrix, Fin.cons, bit] using he)
  intro i
  exact Fin.cases hr.1 (fun j => congrFun hr.2.1 j) i

/-- The edited affine window space has the manuscript's full dimension. -/
theorem prefixEdit_finrank {n N : ℕ} [NeZero n]
    (hn : 2 ≤ n) (b : ZMod n → Bool) (hb : CyclicAffineIndependent n b)
    (pref : List Bool) (hN : pref.length + (n - 1) + 2 ≤ N) :
    Module.finrank ℝ (windowSpace (prefixEdit b pref) (pref.length + (n - 1)) N) =
      pref.length + (n - 1) + 1 := by
  rw [windowSpace_eq_integerRowSpace]
  unfold integerRowSpace
  rw [finrank_span_eq_card (prefixEdit_rows_linearIndependent hn b hb pref hN)]
  exact Fintype.card_fin _

end

end DleenMath.LatticeSkewness
