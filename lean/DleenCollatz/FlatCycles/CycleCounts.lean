import DleenCollatz.FlatCycles.NormalizedProfile
import DleenCollatz.FlatCycles.ActualPrefixes
import DleenCollatz.FlatCycles.CompressedSpacing
import DleenCollatz.FlatCycles.SalikhovTransfer

/-! # Paper 20: actual-cycle double-step counts and periodic profile assembly -/

namespace Collatz.FlatCycles.OddCycle

open scoped BigOperators

noncomputable section

variable {R : ℕ} [NeZero R]

theorem period_ge_odd (C : OddCycle R) : R ≤ C.period := by
  have hh := (C.clock_strictMono 0).id_le R
  rwa [C.clock_full] at hh

/-- A full periodic floor profile is recovered from the finite profile in the statement. -/
theorem floorProfile_of_heightOne (C : OddCycle R) {i : ZMod R} (h : C.HeightOneProfile i) :
    ∃ P : C.FloorProfile i, ∀ t, P.defect t ≤ 1 := by
  obtain ⟨d, h0, hd, hp⟩ := h
  have he (t : ℕ) : C.clock i t+d t = t*C.period/R := by
    have hbase := hp (t%R) (Nat.mod_lt _ (NeZero.pos R))
    rw [C.clock_full] at hbase
    have hq : t*C.period/R = (t%R)*C.period/R+(t/R)*C.period := by
      have hn : t*C.period = (t%R)*C.period+R*((t/R)*C.period) := by
        nlinarith [Nat.mod_add_div t R]
      rw [hn, Nat.add_mul_div_left _ _ (NeZero.pos R)]
    have hz : (((t%R : ℕ) : ZMod R)) = (t : ZMod R) := by simp
    rw [C.clock_div_mod, hq]
    rw [hz] at hbase
    omega
  refine ⟨⟨fun t => d t, by simpa using h0, he, ?_⟩, fun t => hd t⟩
  intro t
  simp only [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Translating the origin preserves the height-one clock estimate. -/
theorem FloorProfile.translated_clock_bound {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (hd : ∀ t, P.defect t ≤ 1) (a j : ℕ) :
    C.clock (i+a) j*R < j*C.period+2*R := by
  have ha := P.equation a
  have haj := P.equation (a+j)
  rw [C.clock_add] at haj
  apply clock_bound_of_height_one (a := a) (d₀ := P.defect a) (dⱼ := P.defect (a+j))
    (NeZero.pos R) (hd a)
  omega

/-- The Appendix A estimate bounds every actual odd state, including undefected origins. -/
theorem FloorProfile.salikhov_state_size {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (hd : ∀ t, P.defect t ≤ 1) (H : EffectiveSalikhovInput)
    (a : ZMod R) : (3*C.state a)^7 < 2^(57*7)*R^39 := by
  have hh := C.salikhov_height_one_size H (i+(a-i).val)
    (fun j _ => by rw [C.clock_full]; exact P.translated_clock_bound hd (a-i).val j)
  simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using hh

/-- Lemma `lem:spacing`, assembled on distinct actual odd states. -/
theorem double_step_prefix_bound (C : OddCycle R) (i : ZMod R)
    {d : ℕ → ℕ} {n M G lo hi : ℕ}
    (hG : 2 ≤ G) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s, C.clock i s+d s = s*C.period/R)
    (hsep : ∀ a b, a < b → d a = 1 → d b = 1 → G ≤ b-a)
    (hM : (n+1)*R ≤ M*C.period)
    (hmem : ∀ j, C.state j ∈ Set.Icc lo hi) (hspan : hi-lo < 2^n) :
    R ≤ M*min (Spacing.fG G M)
      (Spacing.fG ((G-1)*(C.period-R)/R+1) ((M-1)*(C.period-R)/R+2)) := by
  have hh := CompressedSpacing.double_step_factor_count (c₀ := 0) (NeZero.pos R) C.period_ge_odd hG hd
    (fun s => by simpa only [Nat.add_zero] using hp s) (C.clock_strictMono i)
    (C.parityWord_ones i) hsep hM (Finset.range R)
  rwa [C.actual_factor_card i hmem hspan] at hh

/-- The cyclic-distance convention of the manuscript, assembled with the double-step bound. -/
theorem cyclic_double_step_bound (C : OddCycle R) {i : ZMod R} {d : ZMod R → ℕ}
    {n M G lo hi : ℕ} (hG : 2 ≤ G) (hRG : G ≤ R)
    (h0 : d 0 = 0) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s < R, C.clock i s+d s = s*C.period/R)
    (hsep : Spacing.CyclicSeparated G d) (hM : (n+1)*R ≤ M*C.period)
    (hmem : ∀ j, C.state j ∈ Set.Icc lo hi) (hspan : hi-lo < 2^n) :
    R ≤ M*min (Spacing.fG G M)
      (Spacing.fG ((G-1)*(C.period-R)/R+1) ((M-1)*(C.period-R)/R+2)) := by
  have hfinite : C.HeightOneProfile i := by
    refine ⟨d, h0, hd, ?_⟩
    intro s hs
    simpa only [C.clock_full] using hp s hs
  obtain ⟨P, hP⟩ := C.floorProfile_of_heightOne hfinite
  -- The reconstructed profile has exactly the original periodic defect bits.
  have heq (s : ℕ) : P.defect s = d s := by
    have hf := P.equation s
    have hg := P.equation (s%R)
    have hold := hp (s%R) (Nat.mod_lt _ (NeZero.pos R))
    have hpperiod : P.defect s = P.defect (s%R) := by
      have hrep (q u : ℕ) : P.defect (u+q*R) = P.defect u := by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show u+(q+1)*R = (u+q*R)+R by ring, P.periodic, ih]
      have hh := hrep (s/R) (s%R)
      have he : s%R+(s/R)*R = s := by nlinarith [Nat.mod_add_div s R]
      rwa [he] at hh
    rw [hpperiod]
    have hz : ((s%R : ℕ) : ZMod R) = (s : ZMod R) := by simp
    rw [hz] at hold
    omega
  apply C.double_step_prefix_bound i hG hP P.equation ?_ hM hmem hspan
  intro a b hab ha hb
  rw [heq] at ha hb
  exact Spacing.cyclic_to_linear_separation hRG hsep hab ha hb

end
end Collatz.FlatCycles.OddCycle
