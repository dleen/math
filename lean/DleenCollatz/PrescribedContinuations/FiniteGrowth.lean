import DleenCollatz.PrescribedContinuations.DensityTwoThirds

/-! # Finite counting bounds for actual sustained growth

These bounds concern the actual signed shortcut orbit and canonical integer
starts. They do not assume a slice law or a ballot asymptotic.
-/
namespace Collatz.PrescribedContinuations

open SeamAffineWord Finset

def actualBits (σ z : ℤ) (m : ℕ) : Fin m → Bool :=
  fun i => (DReflection.word 3 σ z m)[i.val]'(by simp)

theorem ofFn_actualBits (σ z : ℤ) (m : ℕ) :
    List.ofFn (actualBits σ z m) = DReflection.word 3 σ z m := by
  apply List.ext_getElem <;> simp [actualBits]

theorem actualBits_follows (σ z : ℤ) (m : ℕ) :
    Follows σ (List.ofFn (actualBits σ z m)) z := by
  rw [ofFn_actualBits,follows_iff_word]
  simp

theorem canonical_actualBits_injective {σ : ℤ} (hσ : Odd σ) (m : ℕ)
    {x y : ℤ} (hx₀ : 0 ≤ x) (hx₁ : x < 2^m) (hy₀ : 0 ≤ y) (hy₁ : y < 2^m)
    (he : actualBits σ x m = actualBits σ y m) : x = y := by
  have hx := actualBits_follows σ x m
  have hy := actualBits_follows σ y m
  rw [← he] at hy
  have hc := (cylinder_class hσ hx y).mp hy
  change y % (2 : ℤ)^(List.ofFn (actualBits σ x m)).length =
    x % (2 : ℤ)^(List.ofFn (actualBits σ x m)).length at hc
  simpa [Int.emod_eq_of_lt hx₀ hx₁,Int.emod_eq_of_lt hy₀ hy₁] using hc.symm

theorem canonical_slice_card_le {σ : ℤ} (hσ : Odd σ) (m r : ℕ)
    (S : Finset ℤ) (h₀ : ∀ x ∈ S, 0 ≤ x) (h₁ : ∀ x ∈ S, x < 2^m)
    (hweight : ∀ x ∈ S, oddCount (List.ofFn (actualBits σ x m)) = r) :
    S.card ≤ m.choose r := by
  classical
  let f : {x // x ∈ S} → {A : Finset (Fin m) // A.card = r} := fun x =>
    ⟨univ.filter (fun i => actualBits σ x.val m i),by
      have hw := hweight x.val x.property
      rwa [oddCount_ofFn,← Finset.card_filter] at hw⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply canonical_actualBits_injective hσ m (h₀ x.val x.property) (h₁ x.val x.property)
      (h₀ y.val y.property) (h₁ y.val y.property)
    funext i
    have hi := congrArg (fun A : {A : Finset (Fin m) // A.card = r} => i ∈ A.val) h
    change (i ∈ univ.filter (fun i => actualBits σ x.val m i)) =
      (i ∈ univ.filter (fun i => actualBits σ y.val m i)) at hi
    simpa using hi
  have hc := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_finset_len] using hc

theorem oddCount_le_length (u : List Bool) : oddCount u ≤ u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp_all [oddCount,FirstReturn.ones] <;> omega

theorem wordC_eq_zero_of_weight_zero {u : List Bool} (h : oddCount u = 0) :
    wordC u = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp_all [oddCount,FirstReturn.ones,wordC]

theorem positive_canonical_weight {σ x : ℤ} (hσ : Odd σ) (u : List Bool)
    (hx₀ : 0 < x) (hx₁ : x < wordP u) (hf : Follows σ u x) : 0 < oddCount u := by
  by_contra hn
  have he : oddCount u = 0 := by omega
  have ha := signed_affine hσ u x hf
  rw [wordC_eq_zero_of_weight_zero he,wordQ,he,pow_zero,mul_zero,add_zero,one_mul] at ha
  have hp := wordP_pos u
  have hy : (shortcut σ)^[u.length] x ≤ 0 ∨ 1 ≤ (shortcut σ)^[u.length] x := by omega
  rcases hy with hy | hy <;> nlinarith

noncomputable def sustainedStarts (σ : ℤ) (m : ℕ) (rate : ℝ) (M : ℕ) : Finset ℤ := by
  classical
  exact (Ico (M : ℤ) ((2 : ℤ)^m)).filter fun x =>
    ∀ j ≤ m, (x : ℝ)*rate^j ≤ ((shortcut σ)^[j] x : ℤ)

/-- A finite binomial bound for sustained starts. Every allowable weight is
priced once; starts below `M` can be added separately at cost at most `M`.
The strict inequality uses the canonical endpoint bound, for both signs. -/
theorem sustained_growth_finite_count {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (m M : ℕ) (hM : 0 < M) {rate : ℝ} (hrate : 0 ≤ rate) :
    (sustainedStarts σ m rate M).card ≤
      ∑ r ∈ range (m+1), if (M : ℝ)*rate^m < (3 : ℝ)^r then m.choose r else 0 := by
  classical
  let S := sustainedStarts σ m rate M
  let wt := fun x => oddCount (List.ofFn (actualBits σ x m))
  have hmem (x : ℤ) (hx : x ∈ S) :
      (M : ℤ) ≤ x ∧ x < 2^m ∧ ∀ j ≤ m, (x : ℝ)*rate^j ≤ ((shortcut σ)^[j] x : ℤ) := by
    simpa [S,sustainedStarts,and_assoc] using hx
  have hodd : Odd σ := by rcases hσ with rfl | rfl <;> norm_num
  have hcond (x : ℤ) (hx : x ∈ S) : (M : ℝ)*rate^m < (3 : ℝ)^(wt x) := by
    obtain ⟨hxM,hx₁,hgrow⟩ := hmem x hx
    have hxpos : 0 < x := by omega
    have hf := actualBits_follows σ x m
    have hk := positive_canonical_weight hodd _ hxpos (by simpa [wordP] using hx₁) hf
    have hb := canonical_endpoint_bounds hσ hxpos.le (by simpa [wordP] using hx₁) hk hf
    simp only [List.length_ofFn,wordQ] at hb
    have hxr : (M : ℝ) ≤ x := by exact_mod_cast hxM
    have hy : (((shortcut σ)^[m] x : ℤ) : ℝ) < (3 : ℝ)^(wt x) := by exact_mod_cast hb.2
    exact (mul_le_mul_of_nonneg_right hxr (pow_nonneg hrate _)).trans_lt
      ((hgrow m le_rfl).trans_lt hy)
  rw [card_eq_sum_card_fiberwise (f := wt) (t := range (m+1)) (by
    intro x hx
    have hh := oddCount_le_length (List.ofFn (actualBits σ x m))
    simpa [wt] using hh)]
  apply sum_le_sum
  intro r hr
  by_cases hc : (M : ℝ)*rate^m < (3 : ℝ)^r
  · rw [ite_eq_left hc]
    apply canonical_slice_card_le hodd m r
    · intro x hx
      have := (hmem x (mem_filter.mp hx).1).1
      omega
    · intro x hx
      exact (hmem x (mem_filter.mp hx).1).2.1
    · intro x hx
      exact (mem_filter.mp hx).2
  · rw [ite_eq_right hc]
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := hcond x (mem_filter.mp hx).1
    rw [(mem_filter.mp hx).2] at hh
    exact hc hh

end Collatz.PrescribedContinuations
