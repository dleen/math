import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Fixed-clock Syracuse cylinders

Words are written in composition order: the first gap is the outermost similarity.
The cleared numerator forgets the first gap. Its parity recovers every subsequent
gap backwards, and the total clock recovers the first.
-/

namespace Langlands.SyracuseMeasureBook

open Filter Topology
open scoped BigOperators

abbrev wordClock (w : List ℕ) : ℕ := w.sum

def wordNum : List ℕ → ℕ
  | [] => 0
  | _ :: u => 2 ^ wordClock u + 3 * wordNum u

def Positive (w : List ℕ) : Prop := ∀ e ∈ w, 0 < e

/-- Concatenation in the affine semigroup, with both denominators cleared. -/
theorem wordNum_append (u v : List ℕ) :
    wordNum (u ++ v) = 2 ^ wordClock v * wordNum u + 3 ^ u.length * wordNum v := by
  induction u with
  | nil => simp [wordNum]
  | cons e u ih => simp [wordNum, wordClock, ih, pow_add, pow_succ]; ring

private lemma num_odd {w : List ℕ} (hw : Positive w) (hne : w ≠ []) : Odd (wordNum w) := by
  induction w with
  | nil => contradiction
  | cons a u ih =>
    cases u with
    | nil => exact ⟨0, rfl⟩
    | cons b v =>
      have hb : 0 < b := hw b (by simp)
      obtain ⟨d, hd⟩ := ih (fun e he => hw e (.tail _ he)) (by simp)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [wordNum, hd]
      simp only [wordClock, List.sum_cons, Nat.succ_add, pow_succ]
      exact ⟨2 ^ (b + v.sum) + 3 * d + 1, by omega⟩

private lemma peel {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have val {c : ℕ} (hc : Odd c) (n : ℕ) : padicValNat 2 (2 ^ n * c) = n := by
    have hc0 : c ≠ 0 := by obtain ⟨d, rfl⟩ := hc; omega
    have hnd : ¬ (2 ∣ c) := by obtain ⟨d, rfl⟩ := hc; omega
    rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) hc0 n,
      multiplicity_eq_zero_of_not_dvd hnd, Nat.zero_add]
  have he := congrArg (padicValNat 2) h
  rw [val hu, val hv] at he
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

private lemma decode_last {u v : List ℕ} {e f : ℕ} (hu : Positive u) (hv : Positive v)
    (hl : u.length = v.length) (hc : wordClock u+e = wordClock v+f)
    (hn : wordNum (u++[e]) = wordNum (v++[f])) : e=f ∧ wordNum u=wordNum v := by
  rw [wordNum_append, wordNum_append, hl] at hn
  simp only [wordClock, List.sum_singleton, wordNum, List.sum_nil, pow_zero,
    mul_zero, add_zero, mul_one, Nat.add_left_inj] at hn
  by_cases h : u=[]
  · subst u
    have := List.length_eq_zero_iff.mp hl.symm
    simp_all
  · exact peel (num_odd hu h) (num_odd hv (by grind)) hn

/-- At fixed length and clock the integer numerator identifies the whole positive word. -/
theorem wordNum_injective_of_length_and_clock {u v : List ℕ} (hu : Positive u) (hv : Positive v)
    (hl : u.length = v.length) (hc : wordClock u = wordClock v) (hn : wordNum u = wordNum v) :
    u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa using hl.symm
  | append_singleton u e ih =>
    induction v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v f _ =>
      have hp : Positive u := fun a ha => hu a (List.mem_append_left _ ha)
      have hq : Positive v := fun a ha => hv a (List.mem_append_left _ ha)
      obtain ⟨rfl,he⟩ := decode_last hp hq (by simpa using hl) (by simpa [wordClock] using hc) hn
      rw [ih hp hq (by simpa using hl) (by simpa [wordClock] using hc) he]

/-- Congruence of the cleared numerator in the actual depth-`m` quotient. -/
def wordCompat (m : ℕ) (w : List ℕ) (x : ℤ_[3]) : Prop :=
  (2 : ZMod (3 ^ m)) ^ wordClock w * PadicInt.toZModPow m x = (wordNum w : ZMod (3 ^ m))

/-- Each tuple on the antidiagonal represents its ordered list of gaps exactly once. -/
noncomputable def clockWords (m t : ℕ) (x : ℤ_[3]) : Finset (Fin m → ℕ) := by
  classical
  exact (Finset.Nat.antidiagonalTuple m t).filter fun a =>
    (∀ i, 0 < a i) ∧ wordCompat m (List.ofFn a) x

@[simp] theorem mem_clockWords {m t : ℕ} {x : ℤ_[3]} {a : Fin m → ℕ} :
    a ∈ clockWords m t x ↔ (∑ i, a i) = t ∧ (∀ i, 0 < a i) ∧ wordCompat m (List.ofFn a) x := by
  classical
  simp [clockWords, Finset.Nat.mem_antidiagonalTuple]

noncomputable def countClock (m t : ℕ) (x : ℤ_[3]) : ℕ := (clockWords m t x).card

noncomputable def cylMass (r : ℝ) (m : ℕ) (x : ℤ_[3]) : ℝ :=
  ∑' t, (countClock m t x : ℝ) * (1 - r)^m * r^(t - m)

private theorem countClock_le (m t : ℕ) (x : ℤ_[3]) : countClock m t x ≤ t^m := by
  classical
  have sub : clockWords m t x ⊆ Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 t) := by
    intro a ha
    obtain ⟨hs, hp, _⟩ := mem_clockWords.mp ha
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨hp i,
      hs ▸ Finset.single_le_sum (f := a) (by simp) (Finset.mem_univ i)⟩
  simpa [countClock] using Finset.card_le_card sub

theorem cylMass_summable {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    Summable (fun t => (countClock m t x : ℝ) * (1-r)^m * r^(t-m)) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one m (r := r) (by simpa [abs_of_pos hr])
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_right ((1-r)^m / r^m)) ?_
  filter_upwards [eventually_ge_atTop m] with t ht
  have hc : (countClock m t x : ℝ) ≤ (t : ℝ)^m := by exact_mod_cast countClock_le m t x
  dsimp
  rw [abs_of_nonneg (by positivity), pow_sub₀ _ hr.ne' ht]
  calc
    _ ≤ (t : ℝ)^m * (1-r)^m * (r^t / r^m) := by gcongr; rfl
    _ = _ := by ring

theorem length_le_wordClock {w : List ℕ} (hw : Positive w) : w.length ≤ wordClock w := by
  induction w with
  | nil => simp [wordClock]
  | cons a u ih =>
    have := ih fun e he => hw e (.tail _ he)
    have := hw a (by simp)
    simp only [wordClock, List.sum_cons, List.length_cons] at *
    omega

private noncomputable def twoUnit : ℤ_[3]ˣ :=
  (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_p_sub_one (p := 3))).unit

private theorem twoUnit_val : (twoUnit : ℤ_[3]) = 2 := IsUnit.unit_spec _

noncomputable def phi (e : ℕ) (y : ℤ_[3]) : ℤ_[3] :=
  (↑(twoUnit⁻¹ ^ e) : ℤ_[3]) * (1 + 3*y)

noncomputable def applySyracuseSim (w : List ℕ) (y : ℤ_[3]) : ℤ_[3] := w.foldr phi y

theorem phi_spec (e : ℕ) (y : ℤ_[3]) : 2^e * phi e y = 1 + 3*y := by
  rw [phi, ← twoUnit_val, ← Units.val_pow_eq_pow_val, ← mul_assoc, ← Units.val_mul]
  simp

theorem applySyracuseSim_spec (w : List ℕ) (y : ℤ_[3]) :
    2 ^ wordClock w * applySyracuseSim w y = wordNum w + 3^w.length*y := by
  induction w with
  | nil => simp [applySyracuseSim, wordClock, wordNum]
  | cons a u ih =>
    change 2^(a + wordClock u) * phi a (applySyracuseSim u y) = _
    rw [add_comm, pow_add, mul_assoc, phi_spec]
    simp only [wordNum, List.length_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_mul, pow_succ]
    linear_combination 3 * ih

theorem wordCompat_apply (w : List ℕ) (y : ℤ_[3]) :
    wordCompat w.length w (applySyracuseSim w y) := by
  have h := congrArg (PadicInt.toZModPow w.length) (applySyracuseSim_spec w y)
  have hz : (3 : ZMod (3 ^ w.length)) ^ w.length = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ w.length)
  simpa [wordCompat, map_ofNat, hz] using h

theorem wordCompat_iff_exists (w : List ℕ) (x : ℤ_[3]) :
    wordCompat w.length w x ↔ ∃ y, x = applySyracuseSim w y := by
  constructor
  · intro h
    have hker : 2 ^ wordClock w * x - (wordNum w : ℤ_[3]) ∈
        RingHom.ker (PadicInt.toZModPow w.length) := by
      simpa [wordCompat, RingHom.mem_ker, map_ofNat, sub_eq_zero] using h
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    obtain ⟨y,hy⟩ := hker
    refine ⟨y, mul_left_cancel₀ (a := (2 : ℤ_[3]) ^ wordClock w) (pow_ne_zero _ (by norm_num)) ?_⟩
    rw [applySyracuseSim_spec]
    linear_combination hy
  · rintro ⟨y,rfl⟩
    exact wordCompat_apply w y

theorem wordCompat_iff_residue (w : List ℕ) (x y : ℤ_[3]) :
    wordCompat w.length w x ↔ PadicInt.toZModPow w.length x =
      PadicInt.toZModPow w.length (applySyracuseSim w y) := by
  have hu : IsUnit (2 : ZMod (3 ^ w.length)) := by
    simpa [twoUnit_val, map_ofNat] using twoUnit.isUnit.map (PadicInt.toZModPow w.length)
  unfold wordCompat
  have h : (2 : ZMod (3^w.length))^wordClock w * _ = _ := wordCompat_apply w y
  rw [← h, (hu.pow (wordClock w)).mul_right_inj]

/-- Each interval of `3^m` possible numerator values contains at most one
compatible word of the specified length and clock. -/
theorem clockWords_card_le_of_num_le {m t B : ℕ} {x : ℤ_[3]} {A : Finset (Fin m → ℕ)}
    (hA : A ⊆ clockWords m t x) (hB : ∀ a ∈ A, wordNum (List.ofFn a) ≤ B) :
    A.card ≤ B / 3^m + 1 := by
  classical
  let q := fun a : Fin m → ℕ => wordNum (List.ofFn a) / 3^m
  rw [← Finset.card_range (B / 3^m+1)]
  apply Finset.card_le_card_of_injOn q
  · intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB a ha)))
  · intro a ha b hb he
    obtain ⟨hta,hpa,hca⟩ := mem_clockWords.mp (hA ha)
    obtain ⟨htb,hpb,hcb⟩ := mem_clockWords.mp (hA hb)
    simp only [wordCompat, wordClock, Fin.sum_ofFn, hta, htb] at hca hcb
    apply List.ofFn_injective
    exact wordNum_injective_of_length_and_clock (List.forall_mem_ofFn_iff.mpr hpa)
      (List.forall_mem_ofFn_iff.mpr hpb) (by simp) (by simp [wordClock, Fin.sum_ofFn, hta, htb])
      (Nat.ext_div_modEq he ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hca.symm.trans hcb)))

/-- A single compatible word gives its full geometric cylinder weight. -/
theorem wordWeight_le_cylMass {r : ℝ} (hr : 0 < r) (hr' : r < 1) {w : List ℕ}
    (hw : Positive w) {x : ℤ_[3]} (hx : wordCompat w.length w x) :
    (1-r)^w.length * r^(wordClock w-w.length) ≤ cylMass r w.length x := by
  have hmem : w.get ∈ clockWords w.length (wordClock w) x := by
    apply mem_clockWords.mpr
    rw [← Fin.sum_ofFn, List.ofFn_get]
    exact ⟨rfl, fun i => hw _ (List.get_mem _ _), hx⟩
  have hc : 1 ≤ (countClock w.length (wordClock w) x : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  calc
    _ = 1 * (1-r)^w.length * r^(wordClock w-w.length) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)).trans ((cylMass_summable hr hr' _ _).le_tsum _ (fun _ _ => by positivity))

private theorem phi_one_neg_one : phi 1 (-1) = -1 := by
  apply mul_left_cancel₀ (a := (2 : ℤ_[3])) (by norm_num)
  linear_combination phi_spec 1 (-1)

theorem ones_fix (n : ℕ) : applySyracuseSim (List.replicate n 1) (-1) = -1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, applySyracuseSim] using
      (congrArg (phi 1) ih).trans phi_one_neg_one

/-- Uniform in the padding length: every finite image of the fixed point stays thick. -/
theorem orbit_cylMass_lower {r : ℝ} (hr : 0 < r) (hr' : r < 1) {w : List ℕ}
    (hw : Positive w) (n : ℕ) :
    (1-r)^(w.length+n) * r^(wordClock w-w.length) ≤
      cylMass r (w.length+n) (applySyracuseSim w (-1)) := by
  let u := w ++ List.replicate n 1
  have hu : Positive u := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hw _ h
    · have := List.eq_of_mem_replicate h
      omega
  have hx : applySyracuseSim u (-1) = applySyracuseSim w (-1) := by
    simpa [u, applySyracuseSim, List.foldr_append] using congrArg (applySyracuseSim w) (ones_fix n)
  simpa [u, wordClock, List.sum_replicate, Nat.add_sub_add_right] using
    wordWeight_le_cylMass hr hr' hu (hx ▸ wordCompat_apply u (-1))

theorem cylMass_neg_one_lower {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    (1-r)^m ≤ cylMass r m (-1) := by
  simpa [wordClock, applySyracuseSim] using orbit_cylMass_lower hr hr' (w := []) (by simp [Positive]) m

/-- Mathlib's metric identifies depth exactly, including the sign of the valuation. -/
theorem dist_eq_three_zpow {x y : ℤ_[3]} (h : x ≠ y) :
    dist x y = (3 : ℝ) ^ (- (x - y).valuation : ℤ) := by
  rw [dist_eq_norm, PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr h)]
  norm_num

end Langlands.SyracuseMeasureBook
