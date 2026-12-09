import DleenCollatz.PrescribedContinuations.AffineSystems

/-!
# Paper 25: arithmetic behind zero Hankel windows

The exact shift, nonzero-source fact, exponential all-zero-window bound
(including its offset cost), and filtered denominator divisibility are
unconditional. The general short-filter and rational rank-deficit estimates
remain unproved. The filtered source bound states its nonvanishing premise
explicitly.
-/

namespace Collatz.PrescribedContinuations

private theorem affineConstant_replicate_zero (P D : ℤ) (n : ℕ) :
    affineConstant P D (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,affineConstant,ih]

/-- Coprimality forces the full denominator power into the initial integer
of an integral homogeneous recurrence. -/
theorem homogeneous_initial_divisibility {P D u v : ℤ} (hD : D ≠ 0)
    (hcop : IsCoprime D P) (n : ℕ)
    (hpath : AffinePath P D (List.replicate n 0) u v) : D^n ∣ u := by
  have h := (affine_path_iff hD hcop _ u v).mp hpath
  rw [List.length_replicate,affineConstant_replicate_zero,add_zero] at h
  apply hcop.pow.dvd_of_dvd_mul_left
  exact ⟨v,h.symm⟩

/-- The appendix's shift removes the constant eight from a zero digit block. -/
theorem zero_block_shift (P D σ : ℤ) (n : ℕ) {z z' : ℤ}
    (h : AffinePath P D (List.replicate n (8*σ)) z z') :
    AffinePath P D (List.replicate n 0) ((P-D)*z+8*σ) ((P-D)*z'+8*σ) := by
  induction n generalizing z with
  | zero => exact congrArg (fun x => (P-D)*x+8*σ) h
  | succ n ih =>
    obtain ⟨u,hstep,htail⟩ := h
    refine ⟨(P-D)*u+8*σ,?_,ih htail⟩
    linear_combination (P-D)*hstep

theorem appendix_shifted_recurrence (σ z z' e : ℤ)
    (h : 512*z' = 6561*z+σ*(8+19*e)) :
    512*(6049*z'+8*σ)-6561*(6049*z+8*σ) = 19*σ*6049*e := by
  linear_combination 6049*h

/-- No nonempty appendix source word can start at zero, for either sign. -/
theorem appendix_source_nonzero {σ z z' e : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (he : e = 0 ∨ e = 1) (h : 512*z' = 6561*z+σ*(8+19*e)) : z ≠ 0 := by
  intro hz
  subst z
  rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> omega

/-- An all-zero appendix block forces exponential size already at its
entrance, for arbitrary signed integer sources. This is the full-deficit
special case without the offset-to-initial-source analytic estimate. -/
theorem zero_block_source_bound {σ z z' : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    (h : AffinePath 6561 512 (List.replicate n (8*σ)) z z') :
    (512 : ℤ)^n ≤ 6049*|z|+8 := by
  have hcop : IsCoprime (512 : ℤ) 6561 := by
    exact ⟨-1243,97,by norm_num⟩
  have hd := homogeneous_initial_divisibility (by norm_num : (512 : ℤ) ≠ 0) hcop n
    (zero_block_shift 6561 512 σ n h)
  norm_num only [show (6561 : ℤ)-512 = 6049 by norm_num] at hd
  have hne : 6049*z+8*σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> omega
  obtain ⟨k,hk⟩ := hd
  have hk₀ : k ≠ 0 := by intro he; simp [he] at hk; exact hne hk
  have hkabs : 1 ≤ |k| := by have := abs_pos.mpr hk₀; omega
  have hb : (512 : ℤ)^n ≤ |6049*z+8*σ| := by
    calc
      _ = (512 : ℤ)^n*1 := by ring
      _ ≤ (512 : ℤ)^n*|k| := mul_le_mul_of_nonneg_left hkabs (by positivity)
      _ = |(512 : ℤ)^n*k| := by rw [abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 512^n)]
      _ = _ := congrArg abs hk.symm
  have ht := abs_add_le (6049*z) (8*σ)
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [abs_mul,abs_mul,hs] at ht
  norm_num at ht
  omega

/-- An integer version of the forward exponential bound, with an additive
one absorbing both possible affine constants and both signs. -/
theorem appendix_step_abs_growth {σ z z' e : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (he : e = 0 ∨ e = 1) (h : 512*z' = 6561*z+σ*(8+19*e)) :
    512*(|z'|+1) ≤ 6561*(|z|+1) := by
  have ha := abs_add_le (6561*z) (σ*(8+19*e))
  rw [← h,abs_mul,abs_mul] at ha
  rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num at ha ⊢ <;> omega

theorem appendix_sequence_abs_growth {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (e z : ℕ → ℤ) (a : ℕ) (he : ∀ i < a, e i = 0 ∨ e i = 1)
    (hstep : ∀ i < a, 512*z (i+1) = 6561*z i+σ*(8+19*e i)) :
    (512 : ℤ)^a*(|z a|+1) ≤ 6561^a*(|z 0|+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hi := ih (fun i hi => he i (by omega)) (fun i hi => hstep i (by omega))
    have hs := appendix_step_abs_growth hσ (he a (by omega)) (hstep a (by omega))
    calc
      (512 : ℤ)^(a+1)*(|z (a+1)|+1) = 512^a*(512*(|z (a+1)|+1)) := by ring
      _ ≤ 512^a*(6561*(|z a|+1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 6561*(512^a*(|z a|+1)) := by ring
      _ ≤ 6561*(6561^a*(|z 0|+1)) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = _ := by ring

/-- Full-deficit (all-zero) windows now bound the original source, including
the cost of the offset. This is exact integer arithmetic before taking logs. -/
theorem zero_window_initial_source_bound {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (e z : ℕ → ℤ) (a n : ℕ) (he : ∀ i < a, e i = 0 ∨ e i = 1)
    (hstep : ∀ i < a, 512*z (i+1) = 6561*z i+σ*(8+19*e i))
    (hzero : AffinePath 6561 512 (List.replicate n (8*σ)) (z a) (z (a+n))) :
    (512 : ℤ)^(a+n) ≤ 6049*6561^a*(|z 0|+1) := by
  have hz := zero_block_source_bound hσ n hzero
  have hg := appendix_sequence_abs_growth hσ e z a he hstep
  calc
    (512 : ℤ)^(a+n) = 512^a*512^n := pow_add _ _ _
    _ ≤ 512^a*(6049*|z a|+8) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ 6049*(512^a*(|z a|+1)) := by
      nlinarith [show (0 : ℤ) ≤ 512^a by positivity]
    _ ≤ 6049*(6561^a*(|z 0|+1)) := mul_le_mul_of_nonneg_left hg (by norm_num)
    _ = _ := by ring

/-- Telescoping an arbitrary finite homogeneous integer recurrence. -/
theorem homogeneous_sequence_identity (P D : ℤ) (f : ℕ → ℤ) (n : ℕ)
    (h : ∀ i < n, D*f (i+1) = P*f i) : D^n*f n = P^n*f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hs := h n (by omega)
    calc
      D^(n+1)*f (n+1) = D^n*(D*f (n+1)) := by ring
      _ = D^n*(P*f n) := by rw [hs]
      _ = P*(D^n*f n) := by ring
      _ = P^(n+1)*f 0 := by rw [hi]; ring

/-- Every integral Hankel annihilator gives the full denominator divisibility
of its filtered shifted source, in arbitrary dimensions. -/
theorem hankel_filter_divisibility {σ : ℤ} (e z : ℕ → ℤ) (a n l : ℕ)
    (B : Fin l → ℤ)
    (hstep : ∀ i < n, ∀ j : Fin l,
      512*z (a+i+j.val+1) = 6561*z (a+i+j.val)+σ*(8+19*e (a+i+j.val)))
    (hann : ∀ i < n, ∑ j, B j*e (a+i+j.val) = 0) :
    (512 : ℤ)^n ∣ ∑ j, B j*(6049*z (a+j.val)+8*σ) := by
  let U := fun i => ∑ j, B j*(6049*z (a+i+j.val)+8*σ)
  have hu : ∀ i < n, 512*U (i+1) = 6561*U i := by
    intro i hi
    have hs (j : Fin l) := appendix_shifted_recurrence σ _ _ _ (hstep i hi j)
    have heq := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun j _ => congrArg (fun x : ℤ => B j*x) (hs j))
    have ha := hann i hi
    have hz : ∑ j, B j*(19*σ*6049*e (a+i+j.val)) = 0 := by
      calc
        _ = (19*σ*6049)*∑ j, B j*e (a+i+j.val) := by rw [Finset.mul_sum]; congr 1; funext j; ring
        _ = 0 := by rw [ha]; ring
    rw [hz] at heq
    dsimp [U]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sub_eq_zero.mp
    calc
      _ = ∑ j, B j*(512*(6049*z (a+i+j.val+1)+8*σ)-
          6561*(6049*z (a+i+j.val)+8*σ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [show a+(i+1)+j.val = a+i+j.val+1 by omega]
        ring
      _ = 0 := heq
  have hid := homogeneous_sequence_identity 6561 512 U n hu
  have hcop : IsCoprime (512 : ℤ) 6561 := ⟨-1243,97,by norm_num⟩
  apply hcop.pow.dvd_of_dvd_mul_left
  exact ⟨U n, by simpa [U] using hid.symm⟩

/-- The finite source obstruction from an arbitrary Hankel filter. The
nonvanishing premise is explicit: constructing a short filter with this
property is a remaining step in the general rank-deficit theorem. -/
theorem hankel_filter_source_bound {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (e z : ℕ → ℤ) (a n l : ℕ) (B : Fin l → ℤ)
    (hstep : ∀ i < n, ∀ j : Fin l,
      512*z (a+i+j.val+1) = 6561*z (a+i+j.val)+σ*(8+19*e (a+i+j.val)))
    (hann : ∀ i < n, ∑ j, B j*e (a+i+j.val) = 0)
    (hne : (∑ j, B j*(6049*z (a+j.val)+8*σ)) ≠ 0) :
    (512 : ℤ)^n ≤ 6049*(∑ j, |B j| * |z (a+j.val)|)+8*(∑ j, |B j|) := by
  have hd := hankel_filter_divisibility e z a n l B hstep hann
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  calc
    (512 : ℤ)^n ≤ |∑ j, B j*(6049*z (a+j.val)+8*σ)| := Int.le_abs_of_dvd hne hd
    _ ≤ ∑ j, |B j*(6049*z (a+j.val)+8*σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B j| * (6049*|z (a+j.val)|+8) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hh := abs_add_le (6049*z (a+j.val)) (8*σ)
      simpa [abs_mul,hs] using hh
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

end Collatz.PrescribedContinuations
