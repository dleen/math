import Langlands.SyracuseMeasureBook.Cylinders

/-! # Bounded positive-gap codings and density of the fixed-point orbit -/

namespace Langlands.SyracuseMeasureBook

def Z3Units : Set ℤ_[3] := {x | IsUnit x}

private lemma three_zero : (3 : ZMod (3^1)) = 0 := by decide

private theorem mod_three_zero_of_nonunit {x : ℤ_[3]} (hx : ¬IsUnit x) :
    PadicInt.toZModPow 1 x = 0 := by
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hx)
  rw [hy, map_mul, map_natCast]
  change (3 : ZMod (3^1))*_ = 0
  rw [three_zero,zero_mul]

theorem phi_isUnit (e : ℕ) (y : ℤ_[3]) : IsUnit (phi e y) := by
  by_contra h
  have he := congrArg (PadicInt.toZModPow 1) (phi_spec e y)
  simp only [map_pow, map_mul, map_add, map_one, map_ofNat, three_zero, mod_three_zero_of_nonunit h,
    zero_mul, mul_zero, add_zero] at he
  exact (by decide : (0 : ZMod 3) ≠ 1) he

/-- Each unit has a gap between two and six leaving a unit carry. -/
theorem exists_bounded_gap {x : ℤ_[3]} (hx : IsUnit x) :
    ∃ e : ℕ, 2 ≤ e ∧ e ≤ 6 ∧ ∃ y : ℤ_[3], IsUnit y ∧ x = phi e y := by
  have table : ∀ b : (ZMod 9)ˣ, ∃ e : Fin 7, 2 ≤ e.val ∧ ∃ k : Fin 2,
      (2 : ZMod 9)^e.val*b.val = 1+3*(k.val+1) := by decide +kernel
  let π := PadicInt.toZModPow (p := 3) 2
  obtain ⟨e,he,k,hk⟩ := table ((hx.map π).unit)
  let c : ℤ_[3] := (k.val : ℤ_[3])+1
  have hker : (2^e.val*x-(1+3*c)) ∈ RingHom.ker π := by
    simpa [RingHom.mem_ker, π, c, map_ofNat, sub_eq_zero] using hk
  change _ ∈ RingHom.ker (PadicInt.toZModPow 2) at hker
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨u,hu⟩ := hker
  refine ⟨e,he,by omega,c+3*u,?_,?_⟩
  · by_contra h
    have hzero := mod_three_zero_of_nonunit h
    simp only [c, map_add, map_natCast, map_one, map_mul, map_ofNat, three_zero, zero_mul, add_zero] at hzero
    fin_cases k <;> revert hzero <;> decide
  · apply mul_left_cancel₀ (a := (2 : ℤ_[3])^e.val) (pow_ne_zero _ (by norm_num))
    rw [phi_spec]
    linear_combination hu

/-- A coding of every finite depth using gaps in the closed interval [2,6]. -/
theorem exists_bounded_word (m : ℕ) {x : ℤ_[3]} (hx : IsUnit x) :
    ∃ w : List ℕ, w.length = m ∧ (∀ e ∈ w, 2 ≤ e ∧ e ≤ 6) ∧
      ∃ y : ℤ_[3], IsUnit y ∧ x = applySyracuseSim w y := by
  induction m generalizing x with
  | zero => exact ⟨[],rfl,by simp,x,hx,rfl⟩
  | succ m ih =>
    obtain ⟨e,he,he',y,hy,hxy⟩ := exists_bounded_gap hx
    obtain ⟨w,hw,hb,z,hz,hyz⟩ := ih hy
    exact ⟨e::w,by simp [hw],by simpa [he,he'] using hb,z,hz,hxy.trans (congrArg (phi e) hyz)⟩

private theorem sim_isUnit (w : List ℕ) : IsUnit (applySyracuseSim w (-1)) := by
  cases w with
  | nil => simp [applySyracuseSim]
  | cons e u => exact phi_isUnit e _

/-- Every unit cylinder contains an image of the all-ones fixed point. -/
theorem fixed_point_orbit_dense :
    Dense {x : Z3Units | ∃ w : List ℕ, Positive w ∧ x.val = applySyracuseSim w (-1)} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt 3 hr
  obtain ⟨w,hw,hb,y,_,hy⟩ := exists_bounded_word m x.property
  refine ⟨⟨_,sim_isUnit w⟩,?_,w,fun e he => lt_of_lt_of_le (by decide : 0 < 2) (hb e he).1,rfl⟩
  rw [Metric.mem_ball]
  apply lt_of_le_of_lt _ hm
  change dist (applySyracuseSim w (-1)) x.val ≤ _
  have h := (wordCompat_iff_residue w x.val (-1)).mp (hy ▸ wordCompat_apply w y)
  rw [dist_eq_norm, ← hw, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact h.symm

end Langlands.SyracuseMeasureBook
