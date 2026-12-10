import DleenCollatz.FlatCycles.SalikhovCoeff

/-!
# Paper 20, Appendix A: explicit antiderivative of Salikhov's integrand

With `ω = t - 12t²`, the integrand `q(ω)^n / ω^(2n+1)` has an explicit
antiderivative built from the symmetric partial fractions of `1/(s(1-s))^(k+1)`
(`s = 12t`) and from polynomial antiderivatives of `ω^e`.
-/

namespace Collatz.FlatCycles.SalikhovEffective

open Polynomial Finset

noncomputable section

/-- Truncated negative-binomial sum. -/
noncomputable def Ub (k : ℕ) (s : ℝ) : ℝ :=
  ∑ m ∈ range (k+1), ((k+m).choose m : ℝ) * s^m

theorem Ub_succ_rec (k : ℕ) (s : ℝ) :
    (1 - s) * Ub (k+1) s = Ub k s + ((2*k+1).choose (k+1) : ℝ) * s^(k+1) * (1 - 2*s) := by
  have hpas : ∀ m : ℕ, ((k+1+(m+1)).choose (m+1) : ℝ) =
      ((k+1+m).choose m : ℝ) + ((k+(m+1)).choose (m+1) : ℝ) := by
    intro m
    have h1 : k+1+(m+1) = (k+1+m)+1 := by ring
    have h2 : k+1+m = k+(m+1) := by ring
    rw [h1, Nat.choose_succ_succ']
    push_cast
    rw [h2]
  have hU1 : Ub (k+1) s = 1 + ∑ m ∈ range (k+1),
      (((k+1+m).choose m : ℝ) + ((k+(m+1)).choose (m+1) : ℝ)) * s^(m+1) := by
    unfold Ub
    rw [Finset.sum_range_succ']
    simp only [hpas]
    simp
    ring
  have hsplit : ∑ m ∈ range (k+1),
      (((k+1+m).choose m : ℝ) + ((k+(m+1)).choose (m+1) : ℝ)) * s^(m+1) =
      s * ∑ m ∈ range (k+1), ((k+1+m).choose m : ℝ) * s^m +
      ∑ m ∈ range (k+1), ((k+(m+1)).choose (m+1) : ℝ) * s^(m+1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  have hA : ∑ m ∈ range (k+1), ((k+1+m).choose m : ℝ) * s^m =
      Ub (k+1) s - ((2*k+2).choose (k+1) : ℝ) * s^(k+1) := by
    unfold Ub
    rw [Finset.sum_range_succ (n := k+1)]
    have : k+1+(k+1) = 2*k+2 := by ring
    rw [this]
    ring
  have hB : ∑ m ∈ range (k+1), ((k+(m+1)).choose (m+1) : ℝ) * s^(m+1) =
      Ub k s - 1 + ((2*k+1).choose (k+1) : ℝ) * s^(k+1) := by
    unfold Ub
    have h := Finset.sum_range_succ' (fun m => ((k+m).choose m : ℝ) * s^m) (k+1)
    rw [Finset.sum_range_succ] at h
    have : k+(k+1) = 2*k+1 := by ring
    rw [this] at h
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h
    linarith
  have hC : ((2*k+2).choose (k+1) : ℝ) = 2 * ((2*k+1).choose (k+1) : ℝ) := by
    have h1 : (2*k+2).choose (k+1) = (2*k+1).choose k + (2*k+1).choose (k+1) := by
      have : 2*k+2 = (2*k+1)+1 := by ring
      rw [this, Nat.choose_succ_succ']
    have h2 : (2*k+1).choose k = (2*k+1).choose (k+1) := by
      have := Nat.choose_symm (n := 2*k+1) (k := k) (by omega)
      rw [← this]; congr 1; omega
    rw [h1, h2]; push_cast; ring
  have key := hU1
  rw [hsplit, hA, hB, hC] at key
  linear_combination key

theorem Ub_symm (k : ℕ) (s : ℝ) :
    (1 - s)^(k+1) * Ub k s + s^(k+1) * Ub k (1 - s) = 1 := by
  induction k with
  | zero => simp [Ub]
  | succ k ih =>
    have h1 := Ub_succ_rec k s
    have h2 := Ub_succ_rec k (1 - s)
    calc (1 - s)^(k+1+1) * Ub (k+1) s + s^(k+1+1) * Ub (k+1) (1 - s)
        = (1 - s)^(k+1) * ((1 - s) * Ub (k+1) s) +
            s^(k+1) * ((1 - (1 - s)) * Ub (k+1) (1 - s)) := by ring
      _ = 1 := by linear_combination (1 - s)^(k+1) * h1 + s^(k+1) * h2 + ih



/-! ### Real-variable setup -/

def omr (t : ℝ) : ℝ := t - 12*t^2
def qr (y : ℝ) : ℝ := (1-48*y)*(1-49*y)*(1-50*y)

theorem natDegree_q : q.natDegree ≤ 3 := by
  unfold q; compute_degree!

theorem aeval_q (y : ℝ) : aeval y q = qr y := by
  simp only [q, qr, map_mul, map_sub, map_one, aeval_X, map_ofNat]

theorem qr_pow_eq_sum (n : ℕ) (y : ℝ) :
    qr y ^ n = ∑ i ∈ range (3*n+1), (hc n i : ℝ) * y^i := by
  have hdeg : (q^n).natDegree < 3*n+1 := by
    have := natDegree_pow_le_of_le n natDegree_q; omega
  rw [← aeval_q, ← map_pow, aeval_eq_sum_range' hdeg]
  refine sum_congr rfl fun i _ => ?_
  rw [hc_eq, zsmul_eq_mul]

/-! ### Partial-fraction antiderivative of `1/ω^(k+1)` -/

def Gk (k : ℕ) (t : ℝ) : ℝ :=
  12^k * (((2*k).choose k : ℝ) * (Real.log (12*t) - Real.log (1-12*t)) +
    ∑ m ∈ range k, ((k+m).choose m : ℝ) *
      ((((1-12*t)^(k-m))⁻¹ - ((12*t)^(k-m))⁻¹) / ((k-m : ℕ) : ℝ)))

theorem hasDerivAt_term (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (h0 : 0 < 12*t) (h1 : 0 < 1-12*t) :
    HasDerivAt (fun t : ℝ => (((1-12*t)^j)⁻¹ - ((12*t)^j)⁻¹) / (j:ℝ))
      (12 * (((12*t)^(j+1))⁻¹ + ((1-12*t)^(j+1))⁻¹)) t := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  have hA : HasDerivAt (fun t : ℝ => 1-12*t) (-12) t := by
    simpa using ((hasDerivAt_id t).const_mul 12).const_sub 1
  have hB : HasDerivAt (fun t : ℝ => 12*t) 12 t := by
    simpa using (hasDerivAt_id t).const_mul 12
  have hA' := (hA.pow (i+1)).inv (pow_ne_zero _ h1.ne')
  have hB' := (hB.pow (i+1)).inv (pow_ne_zero _ h0.ne')
  have h := (hA'.sub hB').div_const ((i+1 : ℕ) : ℝ)
  refine h.congr_deriv ?_
  simp only [Nat.add_sub_cancel, Pi.pow_apply]
  have ha : (1-12*t) ≠ 0 := h1.ne'
  have hb : (12*t) ≠ 0 := h0.ne'
  generalize 1-12*t = a at ha ⊢
  generalize 12*t = b at hb ⊢
  push_cast
  field_simp
  ring

theorem hasDerivAt_Gk (k : ℕ) {t : ℝ} (h0 : 0 < 12*t) (h1 : 0 < 1-12*t) :
    HasDerivAt (Gk k) ((omr t ^ (k+1))⁻¹) t := by
  have hA : HasDerivAt (fun t : ℝ => 1-12*t) (-12) t := by
    simpa using ((hasDerivAt_id t).const_mul 12).const_sub 1
  have hB : HasDerivAt (fun t : ℝ => 12*t) 12 t := by
    simpa using (hasDerivAt_id t).const_mul 12
  have hlog := ((hB.log h0.ne').sub (hA.log h1.ne')).const_mul ((2*k).choose k : ℝ)
  have hsum : HasDerivAt (fun t : ℝ => ∑ m ∈ range k, ((k+m).choose m : ℝ) *
      ((((1-12*t)^(k-m))⁻¹ - ((12*t)^(k-m))⁻¹) / ((k-m : ℕ) : ℝ)))
      (∑ m ∈ range k, ((k+m).choose m : ℝ) *
        (12 * (((12*t)^(k-m+1))⁻¹ + ((1-12*t)^(k-m+1))⁻¹))) t := by
    apply HasDerivAt.fun_sum
    intro m hm
    have hm' : m < k := mem_range.mp hm
    exact (hasDerivAt_term (k-m) (by omega) h0 h1).const_mul _
  have h := (hlog.add hsum).const_mul ((12:ℝ)^k)
  refine h.congr_deriv ?_
  set s : ℝ := 12*t with hs
  have hom : omr t = s*(1-s)/12 := by rw [hs]; unfold omr; ring
  rw [hom]
  clear_value s
  have key := Ub_symm k s
  have hs0 : s ≠ 0 := h0.ne'
  have hs1 : 1 - s ≠ 0 := h1.ne'
  have hS : Ub k s * (s^(k+1))⁻¹ = ((2*k).choose k : ℝ) * s⁻¹ +
      ∑ m ∈ range k, ((k+m).choose m : ℝ) * ((s^(k-m+1))⁻¹) := by
    unfold Ub
    rw [sum_range_succ, add_mul, sum_mul, show k+k = 2*k by ring, add_comm]
    congr 1
    · rw [pow_succ]; field_simp
    · refine sum_congr rfl fun m hm => ?_
      have hm' : m < k := mem_range.mp hm
      rw [show k+1 = m + (k-m+1) by omega, pow_add]
      field_simp
  have hU : Ub k (1-s) * ((1-s)^(k+1))⁻¹ = ((2*k).choose k : ℝ) * (1-s)⁻¹ +
      ∑ m ∈ range k, ((k+m).choose m : ℝ) * (((1-s)^(k-m+1))⁻¹) := by
    unfold Ub
    rw [sum_range_succ, add_mul, sum_mul, show k+k = 2*k by ring, add_comm]
    congr 1
    · rw [pow_succ]; field_simp
    · refine sum_congr rfl fun m hm => ?_
      have hm' : m < k := mem_range.mp hm
      rw [show k+1 = m + (k-m+1) by omega, pow_add]
      field_simp
  have hsplit : ∑ m ∈ range k, ((k+m).choose m : ℝ) *
        (12 * ((s^(k-m+1))⁻¹ + ((1-s)^(k-m+1))⁻¹)) =
      12 * (∑ m ∈ range k, ((k+m).choose m : ℝ) * ((s^(k-m+1))⁻¹)) +
      12 * (∑ m ∈ range k, ((k+m).choose m : ℝ) * (((1-s)^(k-m+1))⁻¹)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => by ring
  rw [hsplit]
  have hfin : (12:ℝ)^k * (((2*k).choose k : ℝ) * (12 / s - -12 / (1-s)) +
      (12 * (∑ m ∈ range k, ((k+m).choose m : ℝ) * ((s^(k-m+1))⁻¹)) +
      12 * (∑ m ∈ range k, ((k+m).choose m : ℝ) * (((1-s)^(k-m+1))⁻¹)))) =
      12^(k+1) * (Ub k s * (s^(k+1))⁻¹ + Ub k (1-s) * ((1-s)^(k+1))⁻¹) := by
    rw [hS, hU]; field_simp; ring
  rw [hfin]
  have hden : Ub k s * (s^(k+1))⁻¹ + Ub k (1-s) * ((1-s)^(k+1))⁻¹ =
      ((s*(1-s))^(k+1))⁻¹ := by
    rw [mul_pow]
    field_simp
    linear_combination key
  rw [hden, div_pow]
  field_simp

/-! ### Polynomial antiderivatives of `ω^e` -/

def Pe (e : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ range (e+1), (e.choose l : ℝ) * (1/48)^(e-l) * (-12)^l * (t - 1/24)^(2*l+1) / (2*l+1)

theorem hasDerivAt_Pe (e : ℕ) (t : ℝ) : HasDerivAt (Pe e) (omr t ^ e) t := by
  have h : HasDerivAt (Pe e) (∑ l ∈ range (e+1),
      (e.choose l : ℝ) * (1/48)^(e-l) * (-12)^l * (((2*l+1 : ℕ) : ℝ) * (t - 1/24)^(2*l)) /
        (2*l+1)) t := by
    apply HasDerivAt.fun_sum
    intro l _
    have := ((hasDerivAt_id t).sub_const (1/24 : ℝ)).pow (2*l+1)
    simp only [id, mul_one, Nat.add_sub_cancel] at this
    exact (this.const_mul _).div_const _
  refine h.congr_deriv ?_
  have hom : omr t = -12*(t-1/24)^2 + 1/48 := by unfold omr; ring
  rw [hom, add_pow]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_pow, ← pow_mul]
  have h2 : ((2*l+1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h2 ⊢
  field_simp

/-! ### The full antiderivative -/

def Gfull (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (2*n+1), (hc n i : ℝ) * Gk (2*n-i) t +
    ∑ e ∈ range n, (hc n (2*n+1+e) : ℝ) * Pe e t

def fI (n : ℕ) (t : ℝ) : ℝ := qr (omr t) ^ n / omr t ^ (2*n+1)

theorem hasDerivAt_Gfull (n : ℕ) {t : ℝ} (h0 : 0 < 12*t) (h1 : 0 < 1-12*t) :
    HasDerivAt (Gfull n) (fI n t) t := by
  have hA : HasDerivAt (fun t => ∑ i ∈ range (2*n+1), (hc n i : ℝ) * Gk (2*n-i) t)
      (∑ i ∈ range (2*n+1), (hc n i : ℝ) * (omr t ^ (2*n-i+1))⁻¹) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_Gk _ h0 h1).const_mul _
  have hB : HasDerivAt (fun t => ∑ e ∈ range n, (hc n (2*n+1+e) : ℝ) * Pe e t)
      (∑ e ∈ range n, (hc n (2*n+1+e) : ℝ) * omr t ^ e) t :=
    HasDerivAt.fun_sum fun e _ => (hasDerivAt_Pe e t).const_mul _
  have h := hA.add hB
  refine h.congr_deriv ?_
  have hom : omr t ≠ 0 := by
    have : omr t = (12*t)*(1-12*t)/12 := by unfold omr; ring
    rw [this]; positivity
  unfold fI
  rw [qr_pow_eq_sum, show 3*n+1 = (2*n+1)+n from by ring, sum_range_add (fun i => (hc n i : ℝ) * omr t ^ i) (2*n+1) n, add_div, sum_div, sum_div]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 2*n := by have := mem_range.mp hi; omega
    rw [show 2*n+1 = i + (2*n-i+1) by omega, pow_add]
    field_simp
    ring
  · refine sum_congr rfl fun e _ => ?_
    rw [pow_add]
    field_simp

end
end Collatz.FlatCycles.SalikhovEffective

