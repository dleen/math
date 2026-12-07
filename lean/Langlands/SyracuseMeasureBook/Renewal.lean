import Langlands.ComponentDensity85
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Exchanging the gap and component clocks

Adding successive renewal equations gives a finite-level certificate. Conversely
the minimum of the difference between a renewed density and a subeigenfunction
propagates a strict factor from one gap to the next.
-/

namespace Langlands.SyracuseMeasureBook

open ComponentDensity85 CartierComponentZeta Filter Topology

def Level (k : ℕ) (f : ℕ → ℝ) : Prop := ∀ x, f (x % 3^k) = f x

private lemma level_mono {j k : ℕ} {f : ℕ → ℝ} (h : Level j f) (hj : j ≤ k) : Level k f := by
  intro x
  rw [← h (x % 3^k),Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hj),h x]

private lemma level_min {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ} (hf : Level k f) :
    ∃ b : ℕ, b % 3 ≠ 0 ∧ ∀ x : ℕ, x % 3 ≠ 0 → f b ≤ f x := by
  let U := (Finset.range (3^k)).filter fun x => x%3 ≠ 0
  have hn : U.Nonempty := ⟨1, by simp [U,one_lt_pow₀ (by norm_num : 1 < (3:ℕ)) hk.ne']⟩
  obtain ⟨b,hb,h⟩ := U.exists_min_image f hn
  refine ⟨b,(Finset.mem_filter.mp hb).2,fun x hx => ?_⟩
  rw [← hf x]
  exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
    by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hk.ne')]⟩)

private lemma level_max {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ} (hf : Level k f) :
    ∃ b : ℕ, b%3 ≠ 0 ∧ ∀ x : ℕ, x%3 ≠ 0 → f x ≤ f b := by
  obtain ⟨b,hb,h⟩ := level_min hk (f := fun x => -f x) (fun x => congrArg Neg.neg (hf x))
  exact ⟨b,hb,fun x hx => neg_le_neg_iff.mp (h x hx)⟩

def oddTerm (v : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ := if isSplit x then v*f (oddChild x) else 0

private noncomputable def completeOp (p : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  2^(-p)*f (2*x) + oddTerm ((3/2 : ℝ)^p) f x

private lemma worst_le_complete {k : ℕ} (hk : 2 ≤ k) (p : ℝ) {g : ℕ → ℝ} (hg : Level k g)
    {x : ℕ} (hx : x % 3 ≠ 0) : worstLiftOp k p g x ≤ completeOp p g x := by
  have h9 : 9 ∣ 3^k := pow_dvd_pow 3 hk
  have h3 : 3 ∣ 3^k := dvd_pow_self 3 (by omega)
  have hsplit : isSplit (x%3^k) = isSplit x := by simp [isSplit,Nat.mod_mod_of_dvd _ h9]
  have hdiv : 3^k/3 = 3^(k-1) := by
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide)]
  simp only [worstLiftOp,completeOp,oddTerm, Nat.mod_mod_of_dvd _ h3, if_neg hx,hsplit,Nat.mul_mod_mod,hg (2*x)]
  split_ifs with hs
  · apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
    obtain ⟨j,hj,he⟩ := oddChild_mod_lift h9 (pow_pos (by decide) _) hs
    rw [← hg (oddChild x),he,hdiv]
    interval_cases j <;> simp
  · rfl

private lemma worst_eq_complete {k : ℕ} (p : ℝ) {g : ℕ → ℝ}
    (hg : Level (k-1) g) {x : ℕ} (hxl : x < 3^k) (hx : x % 3 ≠ 0) :
    worstLiftOp k p g x = completeOp p g x := by
  have hgk := level_mono hg (Nat.sub_le k 1)
  simp only [worstLiftOp,Nat.mod_eq_of_lt hxl,if_neg hx,hgk (2*x),completeOp,oddTerm]
  split_ifs with hs
  · let B := 3^(k-1)
    let y := oddChild x
    have he (i : ℕ) : g (y%B+i*B) = g y := by
      rw [← hg (y%B+i*B)]
      change g ((y%B+i*B)%B) = g y
      rw [Nat.add_mul_mod_self_right,Nat.mod_mod]
      exact hg y
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at h₀ h₁
    change _ + _ * min (g (y%B)) (min (g (y%B+B)) (g (y%B+2*B))) = _
    rw [h₀,h₁,h₂,min_self,min_self]
  · rfl

/-- The strict renewal threshold in terms of the actual finite worst-lift operator.
`F n` is a rescaled level-`n` density and `a n` its attained unit minimum. -/
theorem renewal_expansion_iff {p γ : ℝ} (hp : 0 < p) (F : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (hper : ∀ n, Level n (F n)) (hpos : ∀ n > 0, 0 < a n)
    (hlow : ∀ n > 0, ∀ x : ℕ, x%3 ≠ 0 → a n ≤ F n x)
    (hatt : ∀ n > 0, ∃ x : ℕ, x%3 ≠ 0 ∧ F n x = a n)
    (hrec : ∀ n > 0, ∀ x : ℕ, x%3 ≠ 0 →
      F (n+1) x = 2^(-p)*F (n+1) (2*x) + oddTerm ((3/2 : ℝ)^p) (F n) x)
    (hlim : Tendsto (fun n : ℕ => a n ^ (1/(n:ℝ))) atTop (𝓝 γ)) :
    1 < γ ↔ ∃ k : ℕ, 2 ≤ k ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ x < 3^k, x%3 ≠ 0 →
      1 < (worstLiftOp k p)^[n] (fun _ => (1:ℝ)) x := by
  let r : ℝ := 2^(-p)
  let v : ℝ := (3/2:ℝ)^p
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)
  have hv : 0 < v := by dsimp [v]; positivity
  constructor
  · intro h
    obtain ⟨q,hq,hq'⟩ := exists_between h
    have habove : ∀ᶠ n : ℕ in atTop, q^n ≤ a n := by
      filter_upwards [hlim.eventually (lt_mem_nhds hq'),eventually_gt_atTop 0] with n hn hn'
      have H := pow_le_pow_left₀ ((by linarith : 0 < q).le) hn.le n
      simpa [one_div,Real.rpow_inv_natCast_pow (hpos n hn').le hn'.ne'] using H
    obtain ⟨b,hb,hmax⟩ := level_max (by decide : 0 < 1) (hper 1)
    obtain ⟨N,⟨hN,hpN⟩,hN'⟩ := ((habove.and ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (F 1 b+1))).and
      (eventually_ge_atTop 2)).exists
    obtain ⟨n,hn⟩ : ∃ n : ℕ, N=n+2 := ⟨N-2,by omega⟩
    subst N
    let G := fun x => ∑ i ∈ Finset.range (n+1), F (i+2) x
    have hG : Level (n+2) G := by
      intro x
      apply Finset.sum_congr rfl
      intro i hi
      exact level_mono (hper (i+2)) (by simp at hi; omega) x
    have hGpos x (hx : x%3 ≠ 0) : 0 < G x := by
      refine (hpos 2 (by decide)).trans_le ((hlow 2 (by decide) x hx).trans ?_)
      exact Finset.single_le_sum (f := fun i => F (i+2) x) (fun i _ => (hpos (i+2) (by omega)).le.trans
        (hlow _ (by omega) x hx)) (Finset.mem_range.mpr (by omega : 0 < n+1))
    obtain ⟨b₀,h₀,hmin⟩ := level_min (by omega : 0 < n+2) hG
    let ε := min 1 (G b₀/2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos (hGpos _ h₀))
    let g := fun x => G x-ε
    have hgpos (x : ℕ) (hx : x%3≠0) : 0 < g x := by
      dsimp [g]
      linarith [hmin x hx,min_le_right (1:ℝ) (G b₀/2),hGpos _ h₀]
    have hg : Level (n+2) g := fun x => congrArg (·-ε) (hG x)
    have htel (x : ℕ) (hx : x%3 ≠ 0) : g x + (1-r)*ε ≤ completeOp p g x := by
      have H := Finset.sum_congr (s₁ := Finset.range (n+1)) rfl
        (fun i _ => hrec (i+1) (by omega) x hx)
      by_cases hs : isSplit x = true
      · let y := oddChild x
        have hdiff : (∑ i ∈ Finset.range (n+1), F (i+2) y) - (∑ i ∈ Finset.range (n+1), F (i+1) y)
            = F (n+2) y - F 1 y := by
          have T := Finset.sum_range_sub (fun i => F (i+1) y) (n+1)
          simpa only [Finset.sum_sub_distrib] using T
        have hy := (oddChild_spec hs).2.2.1
        have hlead := (hmax _ hy).trans (by linarith only [hN,hpN] : F 1 b ≤ a (n+2)-1)
        have hlast := hlow (n+2) (by omega) y hy
        simp only [oddTerm,hs,if_true,Finset.sum_add_distrib,← Finset.mul_sum] at H
        change G x = r*G (2*x) + v * ∑ i ∈ Finset.range (n+1), F (i+1) y at H
        change G y - _ = _ at hdiff
        simp only [completeOp,oddTerm,hs,if_true]
        change G x-ε+(1-r)*ε ≤ r*(G (2*x)-ε) + v*(G y-ε)
        nlinarith only [H,congrArg (v*·) hdiff,mul_nonneg hv.le (show 0 ≤ F (n+2) y-F 1 y-ε by
          linarith [min_le_left (1:ℝ) (G b₀/2)])]
      · have hf : isSplit x = false := by simpa using hs
        simp only [oddTerm,hf,Bool.false_eq_true,if_false,add_zero,← Finset.mul_sum] at H
        change G x = r*G (2*x) at H
        simp [completeOp,oddTerm,hf]
        change G x-ε+(1-r)*ε ≤ r*(G (2*x)-ε)
        linarith
    obtain ⟨b₁,h₁,hcap⟩ := level_max (by omega : 0<n+2) hg
    let δ := (1-r)*ε/g b₁
    have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hr') hε) (hgpos _ h₁)
    refine ⟨n+3,by omega,(level_certificate_iff_uniform_expansion (by omega : 2 ≤ n+3) p).mp
      ⟨1+δ,g,by linarith,level_mono hg (by omega),fun x _ hx => hgpos x hx,?_⟩⟩
    intro x hxl hx
    rw [worst_eq_complete (k := n+3) p (by simpa using hg) hxl hx]
    apply le_trans _ (htel x hx)
    have H := mul_le_mul_of_nonneg_left (hcap x hx) hδ.le
    have he : δ*g b₁ = (1-r)*ε := div_mul_cancel₀ _ (hgpos _ h₁).ne'
    linarith
  · rintro ⟨k,hk,hex⟩
    obtain ⟨lam,g,hl,hg,hgp,hge⟩ := (level_certificate_iff_uniform_expansion hk p).mpr hex
    have hred (x : ℕ) (hx : x%3 ≠ 0) : x%3^k%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    have hgp' (x : ℕ) (hx : x%3≠0) : 0 < g x := hg x ▸ hgp _ (Nat.mod_lt _ (by positivity)) (hred x hx)
    have hfull (x : ℕ) (hx : x%3≠0) : lam*g x ≤ completeOp p g x := by
      apply le_trans _ (worst_le_complete hk p hg hx)
      simpa only [hg,worstLiftOp_mod] using hge _ (Nat.mod_lt x (pow_pos (by decide) k)) (hred x hx)
    obtain ⟨lo,hlo,hfloor⟩ := level_min (by omega : 0<k) hg
    obtain ⟨hi,hhi,hcap⟩ := level_max (by omega : 0<k) hg
    let q := 1+(lam-1)*g lo/g hi
    let c := a 1/g hi
    have hlo' := hgp' _ hlo
    have hhi' := hgp' _ hhi
    have hc : 0<c := div_pos (hpos 1 (by decide)) hhi'
    have hq : 1<q := lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hl) hlo') hhi')
    have hq0 : 0<q := lt_trans zero_lt_one hq
    have H (n : ℕ) (x : ℕ) (hx : x%3 ≠ 0) : c*q^n*g x ≤ F (n+1) x := by
      induction n generalizing x with
      | zero =>
        rw [pow_zero,mul_one]
        apply le_trans _ (hlow 1 (by decide) x hx)
        exact (mul_le_mul_of_nonneg_left (hcap x hx) hc.le).trans_eq (div_mul_cancel₀ _ hhi'.ne')
      | succ n ih =>
        let A := c*q^n
        let D := fun x => F (n+2) x - A*g x
        have hD : Level (max (n+2) k) D := fun x => by
          simp only [D,level_mono (hper (n+2)) (le_max_left (n+2) k) x,
            level_mono hg (le_max_right (n+2) k) x]
        obtain ⟨u,hu,hmin⟩ := level_min (by omega : 0 < max (n+2) k) hD
        have hA : 0<A := mul_pos hc (pow_pos hq0 _)
        have hrec' := hrec (n+1) (by omega) u hu
        have he := hfull u hu
        have hu2 : (2*u)%3 ≠ 0 := by omega
        have hVs : A*oddTerm v g u ≤ oddTerm v (F (n+1)) u := by
          unfold oddTerm
          split_ifs with hs
          · nlinarith only [mul_le_mul_of_nonneg_left (ih (oddChild u) (oddChild_spec hs).2.2.1) hv.le]
          · simp
        change lam*g u ≤ r*g (2*u)+oddTerm v g u at he
        change F (n+2) u = r*F (n+2) (2*u)+oddTerm v (F (n+1)) u at hrec'
        have hmin' := hmin (2*u) hu2
        have hDstep : (1-r)*D u ≥ A*(lam-1)*g lo := by
          dsimp [D] at *
          nlinarith only [hrec',hVs,mul_le_mul_of_nonneg_left he hA.le,
            mul_le_mul_of_nonneg_left hmin' hr.le,mul_le_mul_of_nonneg_left (hfloor u hu) (mul_pos hA (sub_pos.mpr hl)).le]
        have hDu : 0 < D u := by
          have hh : 0 < A*(lam-1)*g lo := by positivity
          exact pos_of_mul_pos_right (hh.trans_le hDstep) (sub_nonneg.mpr hr'.le)
        have haux : A*(q-1)*g x ≤ A*(lam-1)*g lo := by
          have ht := mul_le_mul_of_nonneg_left (hcap x hx) (mul_nonneg hA.le (sub_nonneg.mpr hq.le))
          have hqeq : (q-1)*g hi = (lam-1)*g lo := by dsimp [q]; rw [add_sub_cancel_left,div_mul_cancel₀ _ hhi'.ne']
          nlinarith only [ht,congrArg (A*·) hqeq]
        have hx' := hmin x hx
        rw [pow_succ,← mul_assoc]
        change A*q*g x ≤ _
        change D u ≤ F (n+2) x-A*g x at hx'
        nlinarith only [haux,hDstep,hx',mul_nonneg hr.le hDu.le]
    have hC : 0 < c*g lo/q := div_pos (mul_pos hc hlo') hq0
    have hlim' : Tendsto (fun n : ℕ => (c*g lo/q)^(1/(n:ℝ))*q) atTop (𝓝 q) := by
      simpa using ((tendsto_const_nhds (x := c*g lo/q)).rpow tendsto_one_div_atTop_nhds_zero_nat (.inl hC.ne')).mul_const q
    apply hq.trans_le
    apply le_of_tendsto_of_tendsto hlim' hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨x,hx,hax⟩ := hatt n hn
    have hN : (c*g lo/q)*q^n ≤ a n := by
      rw [← hax,hm,pow_succ]
      have hp := (mul_le_mul_of_nonneg_left (hfloor x hx) (mul_nonneg hc.le (pow_nonneg hq0.le m))).trans (H m x hx)
      calc _ = c*q^m*g lo := by field_simp
           _ ≤ _ := hp
    simpa [Real.mul_rpow hC.le (pow_nonneg hq0.le n),one_div,Real.pow_rpow_inv_natCast hq0.le hn.ne'] using
      Real.rpow_le_rpow (mul_nonneg hC.le (pow_nonneg hq0.le n)) hN (by positivity : 0 ≤ 1/(n:ℝ))

end Langlands.SyracuseMeasureBook
