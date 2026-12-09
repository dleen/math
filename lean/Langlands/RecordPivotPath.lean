import Langlands.CrossingThreeReceivers

/-!
# The clock-one path and its consecutive dyadic records

This is the path of Theorem A in *Cubic fields at Collatz records*. Both
crossings use the literal odd iterates of the same seed. The real-threshold
criterion retains the shift by one; the integer criterion uses parity to
remove it. The CRT condition gives the departure residues on these same
iterates.
-/

namespace Langlands.RecordPivotPath

open Langlands.Collision Langlands.CrossingThreeReceivers

/-- The explicit shifted state on the clock-one prefix. -/
def shifted (h u i : ℕ) : ℕ := 3 ^ (i + 1) * 2 ^ (h + 1 - i) * u

def state (h u i : ℕ) : ℕ := shifted h u i - 1

def seed (h u : ℕ) : ℕ := state h u 0

theorem seed_formula (h u : ℕ) : seed h u = 3 * 2 ^ (h + 1) * u - 1 := by
  simp [seed, state, shifted]

theorem state_add_one {h u i : ℕ} (hu : 0 < u) : state h u i + 1 = shifted h u i := by
  have hs : 0 < shifted h u i := by unfold shifted; positivity
  unfold state
  omega

theorem state_add_one_dyadic_dvd {h u i r : ℕ} (hu : 0 < u) (hr : r ≤ h + 1 - i) :
    2 ^ r ∣ state h u i + 1 := by
  rw [state_add_one hu, shifted]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 hr) _) _

theorem state_add_one_three_pow_dvd {h u i : ℕ} (hu : 0 < u) :
    3 ^ (i + 1) ∣ state h u i + 1 := by
  rw [state_add_one hu, shifted]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem state_add_one_parameter_dvd {h u i m : ℕ} (hu : 0 < u) (hm : m ∣ u) :
    m ∣ state h u i + 1 := by
  rw [state_add_one hu, shifted]
  exact dvd_mul_of_dvd_right hm _

theorem state_odd {h u i : ℕ} (hu : 0 < u) (hi : i ≤ h) : Odd (state h u i) := by
  have hd : 2 ∣ state h u i + 1 := by
    simpa only [pow_one] using state_add_one_dyadic_dvd hu (r := 1) (by omega : 1 ≤ h + 1 - i)
  obtain ⟨a, ha⟩ := hd
  exact ⟨a - 1, by omega⟩

theorem state_not_three_dvd {h u i : ℕ} (hu : 0 < u) : ¬ 3 ∣ state h u i := by
  have hd : 3 ∣ 3 ^ (i + 1) := by
    simpa only [pow_one] using pow_dvd_pow (3 : ℕ) (by omega : 1 ≤ i + 1)
  have h₁ : 3 ∣ state h u i + 1 := hd.trans (state_add_one_three_pow_dvd hu)
  omega

theorem seed_odd {h u : ℕ} (hu : 0 < u) : Odd (seed h u) :=
  state_odd hu (Nat.zero_le h)

theorem seed_not_three_dvd {h u : ℕ} (hu : 0 < u) : ¬ 3 ∣ seed h u :=
  state_not_three_dvd hu

private theorem shifted_edge {h u i : ℕ} (hi : i < h) :
    2 * shifted h u (i + 1) = 3 * shifted h u i := by
  unfold shifted
  rw [show h + 1 - i = (h + 1 - (i + 1)) + 1 by omega,
    pow_succ 2 (h + 1 - (i + 1)), pow_succ 3 (i + 1)]
  ring

theorem state_edge {h u i : ℕ} (hu : 0 < u) (hi : i < h) :
    2 * state h u (i + 1) = 3 * state h u i + 1 := by
  have he := shifted_edge (u := u) hi
  rw [← state_add_one (h := h) (i := i + 1) hu, ← state_add_one (h := h) (i := i) hu] at he
  omega

theorem state_lt_succ {h u i : ℕ} (hu : 0 < u) (hi : i < h) :
    state h u i < state h u (i + 1) := by
  have he := state_edge hu hi
  omega

theorem state_lt_state {h u i j : ℕ} (hu : 0 < u) (hij : i < j) (hj : j ≤ h) :
    state h u i < state h u j := by
  induction j with
  | zero => omega
  | succ j ih =>
      rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hij'
      · exact state_lt_succ hu (by omega)
      · exact (ih hij' (by omega)).trans (state_lt_succ hu (by omega))

theorem state_le_state {h u i j : ℕ} (hu : 0 < u) (hij : i ≤ j) (hj : j ≤ h) :
    state h u i ≤ state h u j := by
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact le_rfl
  · exact (state_lt_state hu hij' hj).le

/-- The closed form is the actual Syracuse iterate throughout the prefix. -/
theorem oddState_eq_state {h u i : ℕ} (hu : 0 < u) (hi : i ≤ h) :
    oddState (seed h u) i = state h u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [oddState_succ, ih (by omega)]
      have he : 3 * state h u i + 1 = 2 ^ 1 * state h u (i + 1) := by
        simpa only [pow_one] using (state_edge hu (by omega : i < h)).symm
      rw [Collatz.TargetPredecessorSeed.syracuse_eq_oddPart_of_edge he]
      simp only [Collatz.TargetPredecessorSeed.oddPart, Nat.divMaxPow,
        Nat.maxPowDvdDiv_of_not_dvd (state_odd hu hi).not_two_dvd_nat]

theorem oddClock_eq_one {h u i : ℕ} (hu : 0 < u) (hi : i < h) :
    oddClock (seed h u) i = 1 := by
  have hlt : (oddState (seed h u) i : ℝ) < oddState (seed h u) (i + 1) := by
    rw [oddState_eq_state hu hi.le, oddState_eq_state hu (by omega : i + 1 ≤ h)]
    exact_mod_cast state_lt_succ hu hi
  exact rising_clock (oddClock_pos (seed_odd hu) i) (odd_edge (seed h u) i) le_rfl hlt

theorem state_add_one_eq_ratio_pow {h u i : ℕ} (hu : 0 < u) (hi : i ≤ h) :
    (state h u i : ℝ) + 1 = (3 / 2 : ℝ) ^ i * ((seed h u : ℝ) + 1) := by
  induction i with
  | zero => simp [seed]
  | succ i ih =>
      have he : (2 : ℝ) * state h u (i + 1) = 3 * (state h u i : ℝ) + 1 := by
        exact_mod_cast state_edge hu (by omega : i < h)
      calc
        (state h u (i + 1) : ℝ) + 1 = (3 / 2 : ℝ) * ((state h u i : ℝ) + 1) := by
          linarith only [he]
        _ = _ := by rw [ih (by omega), pow_succ]; ring

theorem oddState_add_one_le_ratio_pow {h u i : ℕ} (hu : 0 < u) (hi : i ≤ h) :
    (oddState (seed h u) i : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ h * ((seed h u : ℝ) + 1) := by
  rw [oddState_eq_state hu hi, ← state_add_one_eq_ratio_pow hu (le_rfl : h ≤ h)]
  have hs : (state h u i : ℝ) ≤ state h u h := by exact_mod_cast state_le_state hu hi le_rfl
  linarith only [hs]

/-- In the strictly increasing prefix, the two states next to the cut
characterize the first exit from the original seed. -/
theorem firstExit_succ_iff {h u i : ℕ} (hu : 0 < u) (hi : i < h) (Y : ℝ) :
    FirstExit (seed h u) Y (i + 1) ↔ (state h u i : ℝ) ≤ Y ∧ Y < state h u (i + 1) := by
  have hs := oddState_eq_state hu (by omega : i + 1 ≤ h)
  constructor
  · intro hx
    exact ⟨by simpa only [oddState_eq_state hu hi.le] using hx.2 i (Nat.lt_succ_self i),
      by simpa only [hs] using hx.1⟩
  · rintro ⟨hl, hr⟩
    refine ⟨by simpa only [hs] using hr, ?_⟩
    intro k hk
    have hki : k ≤ i := by omega
    rw [oddState_eq_state hu (hki.trans hi.le)]
    have hk' : (state h u k : ℝ) ≤ state h u i := by
      exact_mod_cast state_le_state hu hki hi.le
    exact hk'.trans hl

/-- Exact criterion for two successive first exits at Y and 2Y, for an
arbitrary real threshold. -/
theorem firstExit_pair_iff_real {h u i : ℕ} (hu : 0 < u) (hi : i + 2 ≤ h) (Y : ℝ) :
    FirstExit (seed h u) Y (i + 1) ∧ FirstExit (seed h u) (2 * Y) (i + 2) ↔
      (state h u i : ℝ) ≤ Y ∧ 8 * Y + 4 < 9 * ((state h u i : ℝ) + 1) := by
  rw [firstExit_succ_iff hu (by omega : i < h), firstExit_succ_iff hu (by omega : i + 1 < h)]
  have h₁ : (2 : ℝ) * state h u (i + 1) = 3 * (state h u i : ℝ) + 1 := by
    exact_mod_cast state_edge hu (by omega : i < h)
  have h₂ : (2 : ℝ) * state h u (i + 2) = 3 * (state h u (i + 1) : ℝ) + 1 := by
    exact_mod_cast state_edge hu (by omega : i + 1 < h)
  have hp : (1 : ℝ) ≤ state h u i := by
    exact_mod_cast (state_odd hu (by omega : i ≤ h)).pos
  constructor
  · rintro ⟨⟨hlo, _⟩, ⟨_, hhi⟩⟩
    exact ⟨hlo, by linarith only [h₁, h₂, hhi]⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨hlo, by linarith only [hlo, hhi, h₁, h₂, hp]⟩,
      ⟨by linarith only [hlo, h₁, hp], by linarith only [hhi, h₁, h₂]⟩⟩

/-- At an integer threshold 2Y is even and the state at time i+2 is odd,
so the strict comparison survives shifting that state up by one. -/
theorem firstExit_pair_iff_nat {h u i : ℕ} (hu : 0 < u) (hi : i + 2 ≤ h) (Y : ℕ) :
    FirstExit (seed h u) (Y : ℝ) (i + 1) ∧ FirstExit (seed h u) (2 * (Y : ℝ)) (i + 2) ↔
      state h u i ≤ Y ∧ 8 * Y < 9 * (state h u i + 1) := by
  rw [firstExit_pair_iff_real hu hi]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hhi' : 8 * Y + 4 < 9 * (state h u i + 1) := by exact_mod_cast hhi
    exact ⟨by exact_mod_cast hlo, by omega⟩
  · rintro ⟨hlo, hhi⟩
    have h₁ := state_edge hu (by omega : i < h)
    have h₂ : 2 * state h u (i + 2) = 3 * state h u (i + 1) + 1 :=
      state_edge hu (by omega : i + 1 < h)
    have hs : 4 * (state h u (i + 2) + 1) = 9 * (state h u i + 1) := by omega
    have hlt : 2 * Y < state h u (i + 2) + 1 := by omega
    have hlt' : 2 * Y < state h u (i + 2) := by
      obtain ⟨k, hk⟩ := state_odd hu hi
      omega
    have hhi' : 8 * Y + 4 < 9 * (state h u i + 1) := by omega
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi'⟩

/-- A pair is observed on the seed itself. The index margin includes the
earliest owners of both cuts and keeps both cuts within the prefix. -/
structure IsDyadicPair (h u i j : ℕ) : Prop where
  index_lower : 4 ≤ i
  index_upper : i + 5 ≤ h
  index_stride : 50 ∣ i
  first : FirstExit (seed h u) ((2 : ℝ) ^ j) (i + 1)
  second : FirstExit (seed h u) ((2 : ℝ) ^ (j + 1)) (i + 2)

theorem isDyadicPair_iff {h u i j : ℕ} (hu : 0 < u) :
    IsDyadicPair h u i j ↔
      4 ≤ i ∧ i + 5 ≤ h ∧ 50 ∣ i ∧
        state h u i ≤ 2 ^ j ∧ 8 * 2 ^ j < 9 * (state h u i + 1) := by
  have hc₁ : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
  have hc₂ : 2 * ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) := by rw [hc₁, pow_succ']
  have hpair (hi : i + 5 ≤ h) := firstExit_pair_iff_nat hu (by omega : i + 2 ≤ h) (2 ^ j)
  rw [hc₂, hc₁] at hpair
  constructor
  · intro hp
    exact ⟨hp.index_lower, hp.index_upper, hp.index_stride,
      (hpair hp.index_upper).mp ⟨hp.first, hp.second⟩⟩
  · rintro ⟨hi, hh, h50, hlo, hhi⟩
    obtain ⟨h₁, h₂⟩ := (hpair hh).mpr ⟨hlo, hhi⟩
    exact ⟨hi, hh, h50, h₁, h₂⟩

/-- The shifted-state window used by the rotation schedule implies a pair
at the two actual, unshifted thresholds. -/
theorem isDyadicPair_of_window {h u i : ℕ} (hu : 0 < u) (hi : 4 ≤ i)
    (hh : i + 5 ≤ h) (h50 : 50 ∣ i) {j : ℕ}
    (hlo : (8 : ℝ) * 2 ^ j < 9 * ((state h u i : ℝ) + 1))
    (hhi : (state h u i : ℝ) + 1 ≤ (2 : ℝ) ^ j) : IsDyadicPair h u i j := by
  apply (isDyadicPair_iff hu).mpr
  refine ⟨hi, hh, h50, ?_, by exact_mod_cast hlo⟩
  have ht : (state h u i : ℝ) ≤ (2 : ℝ) ^ j := by linarith only [hhi]
  exact_mod_cast ht

private theorem dyadic_pow_le {j k : ℕ} (hjk : j ≤ k) : (2 : ℝ) ^ j ≤ 2 ^ k := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hjk

theorem dyadicPair_unique_level {h u i j k : ℕ}
    (ha : IsDyadicPair h u i j) (hb : IsDyadicPair h u i k) : j = k := by
  have hle {a b : ℕ} (hp : IsDyadicPair h u i a) (hq : IsDyadicPair h u i b) : b ≤ a := by
    by_contra! hab
    have he := hp.second.2 (i + 1) (by omega)
    exact (not_lt_of_ge (he.trans (dyadic_pow_le (by omega : a + 1 ≤ b)))) hq.first.1
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- Distinct sampled departures use disjoint pairs of dyadic levels, in
their order along the path. -/
theorem dyadicPair_disjoint {h u i j k l : ℕ}
    (ha : IsDyadicPair h u i j) (hb : IsDyadicPair h u k l) (hik : i < k) : j + 1 < l := by
  obtain ⟨a, ha'⟩ := ha.index_stride
  obtain ⟨b, hb'⟩ := hb.index_stride
  have ht : i + 2 < k + 1 := by omega
  by_contra! hbad
  exact (not_lt_of_ge ((hb.first.2 (i + 2) ht).trans (dyadic_pow_le hbad))) ha.second.1

/-- The larger threshold is strictly below the same explicit height
bound as the increasing clock-one prefix. -/
theorem dyadicPair_height_lt {h u i j : ℕ} (hu : 0 < u) (hp : IsDyadicPair h u i j) :
    (2 : ℝ) ^ (j + 1) < (3 / 2 : ℝ) ^ h * ((seed h u : ℝ) + 1) := by
  have hh := hp.index_upper
  have hs := oddState_add_one_le_ratio_pow hu (by omega : i + 2 ≤ h)
  linarith only [hs, hp.second.1]

/-- The two congruences imposed on the parameter in Theorem A. -/
def SeedClass (h u : ℕ) : Prop :=
  13 * 19 ∣ u ∧ Nat.ModEq 125 (3 * 2 ^ (h + 1) * u) 109

/-- The simultaneous seed conditions form one complete class of fixed
modulus. Only its representative depends on the prefix length. -/
theorem exists_crt_class (h : ℕ) :
    ∃ r < 125 * (13 * 19), ∀ u : ℕ, SeedClass h u ↔ Nat.ModEq (125 * (13 * 19)) u r := by
  let A := 3 * 2 ^ (h + 1)
  have hA : Nat.Coprime A 125 := (by decide : Nat.Coprime 3 125).mul_left
    ((by decide : Nat.Coprime 2 125).pow_left _)
  have hunit : IsUnit (A : ZMod 125) := (ZMod.isUnit_iff_coprime A 125).mpr hA
  let b : ZMod 125 := (A : ZMod 125)⁻¹ * 109
  have hb : Nat.ModEq 125 (A * b.val) 109 := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    change (A : ZMod 125) * ((A : ZMod 125)⁻¹ * 109) = 109
    rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
  have hcop : Nat.Coprime 125 (13 * 19) := by decide
  let r := Nat.chineseRemainder hcop b.val 0
  refine ⟨r, Nat.chineseRemainder_lt_mul hcop _ _ (by decide) (by decide), ?_⟩
  intro u
  constructor
  · rintro ⟨hu, hmod⟩
    exact Nat.chineseRemainder_modEq_unique hcop
      (Nat.ModEq.cancel_left_of_coprime hA.symm (hmod.trans hb.symm))
      (Nat.modEq_zero_iff_dvd.mpr hu)
  · intro hr
    have h₁ := (hr.of_mul_right (13 * 19)).trans r.prop.1
    have h₂ := (hr.of_mul_left 125).trans r.prop.2
    exact ⟨Nat.modEq_zero_iff_dvd.mp h₂, (h₁.mul_left A).trans hb⟩

private theorem shifted_cast_succ {h u i : ℕ} (hi : i < h) :
    (shifted h u (i + 1) : ZMod 125) = 64 * (shifted h u i : ZMod 125) := by
  have he : (2 : ZMod 125) * (shifted h u (i + 1) : ZMod 125) =
      3 * (shifted h u i : ZMod 125) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod 125)) (shifted_edge (u := u) hi)
  calc
    (shifted h u (i + 1) : ZMod 125) = 63 * (2 * (shifted h u (i + 1) : ZMod 125)) := by
      rw [← mul_assoc, show (63 : ZMod 125) * 2 = 1 by decide, one_mul]
    _ = 64 * (shifted h u i : ZMod 125) := by
      rw [he, ← mul_assoc, show (63 : ZMod 125) * 3 = 64 by decide]

private theorem shifted_cast_formula {h u i : ℕ} (hi : i ≤ h) :
    (shifted h u i : ZMod 125) = 64 ^ i * (shifted h u 0 : ZMod 125) := by
  induction i with
  | zero => simp
  | succ i ih =>
      simp only [shifted_cast_succ (by omega : i < h), ih (by omega), pow_succ', mul_assoc]

private theorem modEq_state_of_shifted {h u i r : ℕ} (hu : 0 < u)
    (hr : (shifted h u i : ZMod 125) = (r : ZMod 125) + 1) :
    Nat.ModEq 125 (state h u i) r := by
  have ha : (state h u i : ZMod 125) + 1 = (shifted h u i : ZMod 125) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ZMod 125)) (state_add_one (h := h) (i := i) hu)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel (ha.trans hr))

/-- The two successive departure residues belong to the same CRT seed.
The clock-one transition multiplies the shifted residue by 64. -/
theorem state_pair_residues {h u i : ℕ} (hu : 0 < u) (hi : i < h) (h50 : 50 ∣ i)
    (hclass : SeedClass h u) :
    Nat.ModEq 125 (state h u i) 108 ∧ Nat.ModEq 125 (state h u (i + 1)) 100 := by
  have hseed : (shifted h u 0 : ZMod 125) = 109 := by
    apply (ZMod.natCast_eq_natCast_iff _ 109 125).mpr
    simpa [shifted] using hclass.2
  obtain ⟨k, hk⟩ := h50
  have hpow : (64 : ZMod 125) ^ i = 1 := by
    rw [hk, pow_mul, show (64 : ZMod 125) ^ 50 = 1 by decide, one_pow]
  have h₁ : (shifted h u i : ZMod 125) = 109 := by
    rw [shifted_cast_formula hi.le, hpow, one_mul, hseed]
  have h₂ : (shifted h u (i + 1) : ZMod 125) = 101 := by
    calc
      _ = (64 : ZMod 125) * 109 := by rw [shifted_cast_succ hi, h₁]
      _ = 101 := by decide
  exact ⟨modEq_state_of_shifted hu (h₁.trans (by decide)),
    modEq_state_of_shifted hu (h₂.trans (by decide))⟩

/-- The observed pair with the original seed, the complete prefix clock
and the arithmetic inputs on its actual departures and ancestors. -/
structure AdmittedDyadicPair (h u i j : ℕ) : Prop where
  pair : IsDyadicPair h u i j
  odd_seed : Odd (seed h u)
  three_free_seed : ¬ 3 ∣ seed h u
  clock_one : ∀ k < h, oddClock (seed h u) k = 1
  left_residue : Nat.ModEq 125 (oddState (seed h u) i) 108
  right_residue : Nat.ModEq 125 (oddState (seed h u) (i + 1)) 100
  precision : ∀ k ≤ h, 2 ^ (h + 1 - k) ∣ oddState (seed h u) k + 1 ∧
    3 ^ (k + 1) ∣ oddState (seed h u) k + 1 ∧ 13 * 19 ∣ oddState (seed h u) k + 1

theorem admit_dyadic_pair {h u i j : ℕ} (hu : 0 < u) (hclass : SeedClass h u)
    (hp : IsDyadicPair h u i j) : AdmittedDyadicPair h u i j := by
  have hh := hp.index_upper
  obtain ⟨h₁, h₂⟩ := state_pair_residues hu (by omega : i < h) hp.index_stride hclass
  refine ⟨hp, seed_odd hu, seed_not_three_dvd hu, fun _ hk => oddClock_eq_one hu hk,
    ?_, ?_, ?_⟩
  · rw [oddState_eq_state hu (by omega : i ≤ h)]
    exact h₁
  · rw [oddState_eq_state hu (by omega : i + 1 ≤ h)]
    exact h₂
  · intro k hk
    rw [oddState_eq_state hu hk]
    exact ⟨state_add_one_dyadic_dvd hu le_rfl, state_add_one_three_pow_dvd hu,
      state_add_one_parameter_dvd hu hclass.1⟩

/-- An arithmetic window and the seed congruences supply the observed
pair, with both first exits at their literal dyadic thresholds. -/
theorem admitted_dyadic_pair_of_window {h u i : ℕ} (hu : 0 < u) (hclass : SeedClass h u)
    (hi : 4 ≤ i) (hh : i + 5 ≤ h) (h50 : 50 ∣ i) {j : ℕ}
    (hlo : (8 : ℝ) * 2 ^ j < 9 * ((state h u i : ℝ) + 1))
    (hhi : (state h u i : ℝ) + 1 ≤ (2 : ℝ) ^ j) : AdmittedDyadicPair h u i j :=
  admit_dyadic_pair hu hclass (isDyadicPair_of_window hu hi hh h50 hlo hhi)

end Langlands.RecordPivotPath
