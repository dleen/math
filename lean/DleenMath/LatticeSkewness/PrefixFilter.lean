import DleenMath.LatticeSkewness.PrefixBridge

/-!
# Turning the periodic congruence into an actual short integer point
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

/-- Integer bit value. -/
def intBit (b : Bool) : ℤ := if b then 1 else 0

theorem intBit_cast (b : Bool) : (intBit b : ℝ) = bit b := by cases b <;> rfl

/-- A bit row belongs to the augmented window space. -/
theorem bitRow_mem_windowSpace (w : ℕ → Bool) {ℓ N i : ℕ} (hi : i < ℓ) :
    bitRow w N i ∈ windowSpace w ℓ N := by
  classical
  apply (mem_windowSpace_iff _ _ _ _).mpr
  refine ⟨0, Pi.single ⟨i, hi⟩ 1, fun u => ?_⟩
  simp [bitRow, Pi.single_apply]

/-- The constant row belongs to the augmented window space. -/
theorem constant_mem_windowSpace (w : ℕ → Bool) (ℓ N : ℕ) (c : ℝ) :
    WithLp.toLp 2 (fun _ : Fin N => c) ∈ windowSpace w ℓ N := by
  apply (mem_windowSpace_iff _ _ _ _).mpr
  exact ⟨c, 0, by simp⟩

/-- A modular filter with a single unit impulse gives the distance upper bound.
The integer point is constructed by exact integer division. -/
theorem delta_le_of_modular_filter {w : ℕ → Bool} {ℓ N k t M : ℕ}
    (hN : 0 < N) (hk : t + k ≤ ℓ) (hM : 0 < M)
    (he : EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ) ∉ windowSpace w ℓ N)
    (a : Fin k → ℤ) (r ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hdiv : ∀ u : Fin N, (M : ℤ) ∣
      (∑ i, a i * intBit (w (u.val + (t + i.val)))) - r - if u.val = 0 then ε else 0) :
    delta w ℓ N ≤ ENNReal.ofReal (1 / (M : ℝ)) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  let e := -(ε : ℝ) • e₀
  let B (u : Fin N) : ℤ := ∑ i, a i * intBit (w (u.val + (t + i.val)))
  let z (u : Fin N) : ℤ := (B u - r - if u.val = 0 then ε else 0) / (M : ℤ)
  let v : EuclideanSpace ℝ (Fin N) := (M : ℝ)⁻¹ •
    ((∑ i : Fin k, (a i : ℝ) • bitRow w N (t + i.val)) - WithLp.toLp 2 (fun _ => (r : ℝ)))
  have hv : v ∈ windowSpace w ℓ N := by
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (bitRow_mem_windowSpace w (by omega)))
    · exact constant_mem_windowSpace w ℓ N r
  have he' : e ∉ windowSpace w ℓ N := by
    have hne : -(ε : ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact fun hm => he ((Submodule.smul_mem_iff _ hne).mp hm)
  have hnorm : ‖e‖ = 1 := by
    have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
    rcases hε with rfl | rfl <;> simp [e, hnorm₀]
  apply delta_le_of_impulse e he' hnorm (M : ℝ) (by exact_mod_cast hM) z hv
  ext u
  have hzInt := Int.mul_ediv_cancel' (hdiv u)
  have hz : (M : ℝ) * (z u : ℝ) = (B u : ℝ) - r - if u.val = 0 then (ε : ℝ) else 0 := by
    exact_mod_cast hzInt
  have hB : (B u : ℝ) = ∑ i : Fin k, (a i : ℝ) * bit (w (u.val + (t + i.val))) := by
    simp only [B, Int.cast_sum, Int.cast_mul, intBit_cast]
  simp only [intVector, PiLp.sub_apply, v, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, bitRow, smul_eq_mul, e, e₀, EuclideanSpace.single,
    PiLp.single_apply]
  rw [← hB]
  have hMn : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases hu : u.val = 0
  · have hu' : u = ⟨0, hN⟩ := Fin.ext hu
    simp only [hu', ite_true] at hz ⊢
    field_simp
    nlinarith
  · have hu' : u ≠ ⟨0, hN⟩ := fun hh => hu (congrArg Fin.val hh)
    simp only [hu, hu', ite_false] at hz ⊢
    field_simp
    nlinarith

/-- The exact impulse created by flipping the bit following the prefix. -/
theorem prefixEdit_filter_difference {n k : ℕ} (hnk : 0 < k)
    (b : ZMod n → Bool) (pref : List Bool) (a : Fin k → ℤ) (ha : a ⟨0, hnk⟩ = 1) (u : ℕ) :
    (∑ i, a i * intBit (prefixEdit b pref (u + (pref.length + i.val)))) -
      (∑ i, a i * intBit (b (u + (pref.length + i.val)))) =
        if u = 0 then 1 - 2 * intBit (b pref.length) else 0 := by
  classical
  rw [← Finset.sum_sub_distrib]
  by_cases hu : u = 0
  · subst u
    rw [Finset.sum_eq_single (⟨0, hnk⟩ : Fin k)]
    · simp only [zero_add, Nat.add_zero, ha, one_mul, prefixEdit_last, ite_true]
      cases hb : b (pref.length : ZMod n) <;> simp [intBit, hb]
    · intro i _ hi
      have hi0 : 0 < i.val := by have : i.val ≠ 0 := fun hh => hi (Fin.ext hh); omega
      rw [prefixEdit_clean b pref (j := 0 + (pref.length + i.val)) (by omega)]
      simp only [Nat.cast_add, sub_self]
    · simp
  · rw [ite_eq_right hu]
    apply Finset.sum_eq_zero
    intro i _
    rw [prefixEdit_clean b pref (j := u + (pref.length + i.val)) (by omega)]
    simp only [Nat.cast_add, sub_self]

/-- A constant cyclic bit-filter congruence survives arbitrary prefix edits
and produces the manuscript's `1/M` bound at every admissible count. -/
theorem prefixEdit_delta_upper {n N M : ℕ} [NeZero n]
    (hn : 2 ≤ n) (b : ZMod n → Bool) (hb : CyclicAffineIndependent n b)
    (pref : List Bool) (hN : pref.length + (n - 1) + 2 ≤ N) (hM : 0 < M)
    (a : Fin (n - 1) → ℤ) (ha : a ⟨0, by omega⟩ = 1)
    (hc : ∃ r : ZMod M, ∀ u : ZMod n,
      ∑ i, (a i : ZMod M) * (intBit (b (u + i.val)) : ZMod M) = r) :
    delta (prefixEdit b pref) (pref.length + (n - 1)) N ≤ ENNReal.ofReal (1 / (M : ℝ)) := by
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨r, hr⟩ := hc
  apply delta_le_of_modular_filter (t := pref.length) (k := n - 1) (by omega) le_rfl hM
    (prefixEdit_single_not_mem hn b hb pref hN) a r.val (1 - 2 * intBit (b pref.length))
  · cases b pref.length <;> simp [intBit]
  · intro u
    have hd := prefixEdit_filter_difference (by omega : 0 < n - 1) b pref a ha u.val
    have href := hr ((u.val + pref.length : ℕ) : ZMod n)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    have heq :
        ((∑ i, a i * intBit (b (u.val + (pref.length + i.val))) : ℤ) : ZMod M) = r := by
      simpa only [Int.cast_sum, Int.cast_mul, Nat.cast_add, add_assoc] using href
    have hex : (∑ i, a i * intBit (prefixEdit b pref (u.val + (pref.length + i.val)))) -
        (r.val : ℤ) - (if u.val = 0 then 1 - 2 * intBit (b pref.length) else 0) =
        (∑ i, a i * intBit (b (u.val + (pref.length + i.val)))) - (r.val : ℤ) := by
      linarith
    rw [hex, Int.cast_sub, heq, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]

end

end DleenMath.LatticeSkewness
