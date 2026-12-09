import Langlands.BrauerSteeredTrajectory
import Langlands.BrauerSpectrumSupport

/-!
# Tame actual mark ratios on steered terminal families

The selected delayed markers have two literal odd predecessors and a literal
odd successor after their `110`.  The source also has a prescribed residue
modulo three.  These conditions apply to the original mark ratios, including
their rational constants, before any constant-field cube adjustment.
-/

namespace Langlands.BrauerTameSteering

open Collatz.SeamAffineWord
open BrauerSteeredTrajectory BrauerTerminalClock BrauerWordSteering

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The literal first global mark ratio. -/
def firstRatio (x : ℕ) : ℚ :=
  BrauerSpectrumSupport.markCube x 0 / BrauerSpectrumSupport.markCube x 2

/-- The literal delayed global mark ratio. -/
def delayedRatio (x : ℕ) : ℚ :=
  BrauerSpectrumSupport.markCube x 0 / BrauerSpectrumSupport.markCube x 1

theorem firstRatio_formula (x : ℕ) :
    firstRatio x = (25 / 81 : ℚ) * BrauerReturn.middleA (x : ℚ) := by
  exact BrauerSpectrumSupport.mark_ratio_A (x : ℚ) (by positivity) (by positivity)

theorem delayedRatio_formula (x : ℕ) :
    delayedRatio x = (2 / 243 : ℚ) * BrauerReturn.middleB (x : ℚ) := by
  exact BrauerSpectrumSupport.mark_ratio_B (x : ℚ) (by positivity)

/-- A particularly useful representative of a tame cubic class.  Both
integer factors are prime to six, and the only displayed wild factor is 27. -/
def TameQuotient (q : ℚ) : Prop :=
  ∃ N D : ℕ, 0 < N ∧ 0 < D ∧ Nat.Coprime N 6 ∧ Nat.Coprime D 6 ∧
    q = (N : ℚ) / (27 * D)

theorem coprime_six_of_odd_not_three (a : ℕ) (ha : Odd a) (h3 : ¬ 3 ∣ a) :
    Nat.Coprime a 6 :=
  Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ha)
    ((Nat.prime_three.coprime_iff_not_dvd).mpr h3).symm

theorem TameQuotient.valuations {q : ℚ} (h : TameQuotient q) :
    padicValRat 2 q = 0 ∧ padicValRat 3 q = -3 := by
  obtain ⟨N, D, hN, hD, hN6, hD6, rfl⟩ := h
  have hn2 : ¬ 2 ∣ N := (Nat.prime_two.coprime_iff_not_dvd).mp
    (hN6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have hn3 : ¬ 3 ∣ N := (Nat.prime_three.coprime_iff_not_dvd).mp
    (hN6.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hd2 : ¬ 2 ∣ D := (Nat.prime_two.coprime_iff_not_dvd).mp
    (hD6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have hd3 : ¬ 3 ∣ D := (Nat.prime_three.coprime_iff_not_dvd).mp
    (hD6.of_dvd_right (by decide : 3 ∣ 6)).symm
  have vN2 : padicValRat 2 (N : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn2]; rfl
  have vN3 : padicValRat 3 (N : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn3]; rfl
  have vD2 : padicValRat 2 (D : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd2]; rfl
  have vD3 : padicValRat 3 (D : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd3]; rfl
  have v3_2 : padicValRat 2 (3 : ℚ) = 0 := by
    have h : padicValRat 2 ((3 : ℕ) : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]; rfl
    simpa only [Nat.cast_ofNat] using h
  have v3_3 : padicValRat 3 (3 : ℚ) = 1 := by
    simpa only [Nat.cast_ofNat] using padicValRat.self (by decide : 1 < 3)
  have v27_2 : padicValRat 2 (27 : ℚ) = 0 := by
    rw [show (27 : ℚ) = 3 ^ 3 by norm_num, padicValRat.pow, v3_2]
    norm_num
  have v27_3 : padicValRat 3 (27 : ℚ) = 3 := by
    rw [show (27 : ℚ) = 3 ^ 3 by norm_num, padicValRat.pow, v3_3]
    norm_num
  constructor
  · rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (by norm_num : (27 : ℚ) ≠ 0) (by positivity), vN2, vD2, v27_2]
    norm_num
  · rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (by norm_num : (27 : ℚ) ≠ 0) (by positivity), vN3, vD3, v27_3]
    norm_num

/-- The theta input is explicit: an integer prime to six times a rational
cube.  No numerator/denominator normalization theorem is required. -/
theorem TameQuotient.integer_representative {q : ℚ} (h : TameQuotient q) :
    ∃ A : ℤ, ∃ s : ℚ, 0 < A ∧ s ≠ 0 ∧ ¬ (2 : ℤ) ∣ A ∧ ¬ (3 : ℤ) ∣ A ∧
      q = (A : ℚ) * s ^ 3 := by
  obtain ⟨N, D, hN, hD, hN6, hD6, hq⟩ := h
  have hA6 : Nat.Coprime (N * D ^ 2) 6 := hN6.mul_left (hD6.pow_left 2)
  have hA2 : ¬ 2 ∣ N * D ^ 2 := (Nat.prime_two.coprime_iff_not_dvd).mp
    (hA6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have hA3 : ¬ 3 ∣ N * D ^ 2 := (Nat.prime_three.coprime_iff_not_dvd).mp
    (hA6.of_dvd_right (by decide : 3 ∣ 6)).symm
  refine ⟨(N * D ^ 2 : ℕ), 1 / (3 * D), by positivity, by positivity,
    by exact_mod_cast hA2, by exact_mod_cast hA3, ?_⟩
  rw [hq]
  push_cast
  field_simp
  ring

theorem seam_parameter (n : ℕ) (h : Admissible [true, true, false] (n : ℤ)) :
    ∃ B : ℕ, 0 < B ∧ Odd B ∧ n + 1 = 4 * B ∧ Collatz.shortcutStep n + 1 = 6 * B := by
  have hres := (Seam.admissible110_iff (n : ℤ)).mp h
  have hresN : n % 8 = 3 := by omega
  let k := n / 8
  have hn : n = 8 * k + 3 := by dsimp [k]; omega
  have hstep := head_first_step n h
  exact ⟨2 * k + 1, by omega, ⟨k, by omega⟩, by omega, by omega⟩

/-- A tame representative with its actual residue calibration retained. -/
def CalibratedQuotient (q : ℚ) (P : Prop) : Prop :=
  ∃ N D : ℕ, 0 < N ∧ 0 < D ∧ Nat.Coprime N 6 ∧ Nat.Coprime D 6 ∧
    q = (N:ℚ)/(27*D) ∧ (P → ((N:ZMod 13) * (D:ZMod 13)^2)^4 = 3)

theorem CalibratedQuotient.tame {q : ℚ} {P : Prop} (h : CalibratedQuotient q P) :
    TameQuotient q := by
  obtain ⟨N,D,hN,hD,hN6,hD6,hq,_⟩ := h
  exact ⟨N,D,hN,hD,hN6,hD6,hq⟩

def GoodRepresentative (q : ℚ) : Prop :=
  ∃ A : ℤ, ∃ s : ℚ, 0<A ∧ s≠0 ∧ ¬ (2:ℤ) ∣ A ∧ ¬ (3:ℤ) ∣ A ∧
      (A:ZMod 13)^4=3 ∧ q=(A:ℚ)*s^3

theorem CalibratedQuotient.representative {q : ℚ} {P : Prop} (h : CalibratedQuotient q P)
    (hP : P) : ∃ A : ℤ, ∃ s : ℚ, 0<A ∧ s≠0 ∧ ¬ (2:ℤ) ∣ A ∧ ¬ (3:ℤ) ∣ A ∧
      (A:ZMod 13)^4=3 ∧ q=(A:ℚ)*s^3 := by
  obtain ⟨N,D,hN,hD,hN6,hD6,hq,ht⟩ := h
  have hA6 := hN6.mul_left (hD6.pow_left 2)
  have hA2 := (Nat.prime_two.coprime_iff_not_dvd).mp (hA6.of_dvd_right (by decide : 2 ∣ 6)).symm
  have hA3 := (Nat.prime_three.coprime_iff_not_dvd).mp (hA6.of_dvd_right (by decide : 3 ∣ 6)).symm
  refine ⟨(N*D^2:ℕ),1/(3*D),by positivity,by positivity,by exact_mod_cast hA2,
    by exact_mod_cast hA3,by simpa using ht hP,?_⟩
  rw [hq]; push_cast; field_simp; ring

theorem firstRatio_calibration (n : ℕ) (h : Admissible [true, true, false] (n : ℤ))
    (h3 : n % 3 ≠ 2) : CalibratedQuotient (firstRatio (Collatz.shortcutStep n)) (n%13=6) := by
  obtain ⟨B, hB, hBodd, hn, hx⟩ := seam_parameter n h
  have hB3 : ¬ 3 ∣ B := by
    rintro ⟨k, hk⟩
    omega
  have hdenodd : Odd (3 * B + 2) := by
    obtain ⟨k, hk⟩ := hBodd
    exact ⟨3 * k + 2, by omega⟩
  have hden3 : ¬ 3 ∣ 3 * B + 2 := by omega
  refine ⟨25 * B, 3 * B + 2, by positivity, by positivity,
    (by decide : Nat.Coprime 25 6).mul_left (coprime_six_of_odd_not_three B hBodd hB3),
    coprime_six_of_odd_not_three _ hdenodd hden3, ?_,?_⟩
  · have hxQ : (Collatz.shortcutStep n : ℚ) + 1 = 6 * B := by exact_mod_cast hx
    have hdQ : (Collatz.shortcutStep n : ℚ) + 5 = 2 * (3 * B + 2) := by linarith
    rw [firstRatio_formula, BrauerReturn.middleA, hxQ, hdQ]
    push_cast
    field_simp
    ring
  · intro h13
    have b13 : (B:ZMod 13)=5 := (ZMod.natCast_eq_natCast_iff B 5 13).mpr (by change B%13=5; omega)
    push_cast
    rw [b13]; decide

theorem firstRatio_tame (n : ℕ) (h : Admissible [true, true, false] (n : ℤ))
    (h3 : n % 3 ≠ 2) : TameQuotient (firstRatio (Collatz.shortcutStep n)) :=
  (firstRatio_calibration n h h3).tame

/-- Preceding `11`, the selected `110`, and following `10`.  The final zero
also makes the fixed complete prefix suitable for a seam-free quiet tail. -/
def tameMarker : Word := [true, true, true, true, false, true, false]

theorem odd_step_eq (n : ℕ) (h : Odd n) :
    2 * Collatz.shortcutStep n = 3 * n + 1 := by
  rw [Collatz.shortcutStep_of_odd h]
  obtain ⟨k, hk⟩ := h
  omega

theorem admitted_true_odd (w : Word) (n : ℕ) (h : Admissible (true :: w) (n : ℤ)) :
    Odd n := by
  exact_mod_cast (of_decide_eq_true h.1 : Odd (n : ℤ))

theorem middle_denominator_parameters (x B D : ℕ)
    (hx : x + 1 = 6 * B) (hD : 2 * D + 1 = 9 * B) : 3 * x + 1 = 4 * D := by
  omega

private theorem calibration_13 (x B k D : ℕ)
    (hx : x+1 = 6*B) (hk : B=9*k) (hd : 2*D+1=9*B) (h : x%13=9) :
    (((6*k+1:ℕ):ZMod 13) * (D:ZMod 13)^2)^4 = 3 := by
  have x9 : (x:ZMod 13) = 9 := (ZMod.natCast_eq_natCast_iff x 9 13).mpr h
  have eB : (x:ZMod 13)+1 = 6*(B:ZMod 13) := by simpa using congrArg (Nat.cast : ℕ → ZMod 13) hx
  have ek : (B:ZMod 13)=9*(k:ZMod 13) := by simpa using congrArg (Nat.cast : ℕ → ZMod 13) hk
  have ed : 2*(D:ZMod 13)+1=9*(B:ZMod 13) := by simpa using congrArg (Nat.cast : ℕ → ZMod 13) hd
  rw [x9] at eB
  have b6 := (show ∀ b : ZMod 13, 9+1=6*b → b=6 by decide) _ eB
  rw [b6] at ek ed
  have k5 := (show ∀ v : ZMod 13, 6=9*v → v=5 by decide) _ ek
  have d7 := (show ∀ v : ZMod 13, 2*v+1=9*6 → v=7 by decide) _ ed
  push_cast
  rw [k5,d7]; decide

set_option maxHeartbeats 800000 in
theorem delayedRatio_calibration (n : ℕ) (h : Admissible tameMarker (n : ℤ)) :
    CalibratedQuotient (delayedRatio ((Collatz.shortcutStep^[3]) n)) (((Collatz.shortcutStep^[3]) n)%13=9) := by
  have hprepost : Admissible ([true, true] ++ [true, true, false, true, false]) (n : ℤ) := h
  obtain ⟨hpre, hpost⟩ := (admissible_append_iff _ _ (n : ℤ)).mp hprepost
  have hnodd := admitted_true_odd [true] n hpre
  have hnext : Admissible [true] (Collatz.shortcutStep n : ℤ) := by
    simpa only [Seam.shortcut_natCast] using hpre.2
  have hnextodd := admitted_true_odd [] (Collatz.shortcutStep n) hnext
  let u := (Collatz.shortcutStep^[2]) n
  change Admissible [true, true, false, true, false] ((shortcut^[2]) (n : ℤ)) at hpost
  rw [Seam.shortcut_iterate_natCast] at hpost
  obtain ⟨hhead, htail⟩ :=
    (admissible_append_iff [true, true, false] [true, false] (u : ℤ)).mp hpost
  obtain ⟨B, hB, hBodd, hu, hx⟩ := seam_parameter u hhead
  have hstep0 := odd_step_eq n hnodd
  have hstep1 := odd_step_eq (Collatz.shortcutStep n) hnextodd
  have huQ : 4 * u = 9 * n + 5 := by
    dsimp [u]
    omega
  have h16 : 16 * B = 9 * (n + 1) := by omega
  have hB9 : 9 ∣ B := (by decide : Nat.Coprime 9 16).dvd_of_dvd_mul_left ⟨n + 1, h16⟩
  obtain ⟨k, hk⟩ := hB9
  let D := (Collatz.shortcutStep^[3]) u
  have htailN : Admissible [true, false] (D : ℤ) := by
    change Admissible [true, false] ((shortcut^[3]) (u : ℤ)) at htail
    rw [Seam.shortcut_iterate_natCast] at htail
    exact htail
  have hDodd := admitted_true_odd [false] D htailN
  have hD : 0 < D := hDodd.pos
  have hblock := integer_affine [true, true, false] (u : ℤ) hhead
  change (8 : ℤ) * ((shortcut^[3]) (u : ℤ)) = 9 * (u : ℤ) + 5 at hblock
  rw [Seam.shortcut_iterate_natCast] at hblock
  have hden : 2 * D + 1 = 9 * B := by
    change (8 : ℤ) * (D : ℤ) = 9 * (u : ℤ) + 5 at hblock
    omega
  have hD3 : ¬ 3 ∣ D := by
    rintro ⟨a, ha⟩
    omega
  let N := 6 * k + 1
  have hNodd : Odd N := ⟨3 * k, by dsimp [N]; omega⟩
  have hN3 : ¬ 3 ∣ N := by dsimp [N]; omega
  have hnum : Collatz.shortcutStep u + 10 = 9 * N := by dsimp [N]; omega
  have hden' : 3 * Collatz.shortcutStep u + 1 = 4 * D :=
    middle_denominator_parameters _ _ _ hx hden
  have hq : delayedRatio (Collatz.shortcutStep u) = (N : ℚ) / (27 * D) := by
    rw [delayedRatio_formula, BrauerReturn.middleB]
    have hnumQ : (Collatz.shortcutStep u : ℚ) + 10 = 9 * N := by exact_mod_cast hnum
    have hdenQ : 3 * (Collatz.shortcutStep u : ℚ) + 1 = 4 * D := by exact_mod_cast hden'
    rw [hnumQ, hdenQ]
    field_simp
    ring
  have hmid : Collatz.shortcutStep u = (Collatz.shortcutStep^[3]) n := rfl
  rw [← hmid]
  refine ⟨N, D, by dsimp [N]; omega, hD,
    coprime_six_of_odd_not_three N hNodd hN3,
    coprime_six_of_odd_not_three D hDodd hD3, hq, ?_⟩
  exact calibration_13 _ B k D hx hk hden

theorem delayedRatio_tame (n : ℕ) (h : Admissible tameMarker (n : ℤ)) :
    TameQuotient (delayedRatio ((Collatz.shortcutStep^[3]) n)) :=
  (delayedRatio_calibration n h).tame

def tameWord : List (List Bool) → Word
  | [] => []
  | w :: ws => w ++ tameMarker ++ tameWord ws

def fullWord (gaps : List (List Bool)) : Word := [true, true, false] ++ tameWord gaps

def tameOffsets : List (List Bool) → List ℕ
  | [] => []
  | w :: ws => (w.length + 3) :: (tameOffsets ws).map (fun j => w.length + 7 + j)

def tameMiddles (m : ℕ) : List (List Bool) → ZMod m → List (ZMod m)
  | [], _ => []
  | w :: ws, z =>
    run m [true, true, true] (run m w z) ::
      tameMiddles m ws (run m tameMarker (run m w z))

theorem run_injective {m : ℕ} (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m) (w : Word) :
    Function.Injective (run m w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons b w ih => exact ih.comp (branch_injective h₂ h₃ b)

theorem prescribe_tame_middles {m : ℕ} [NeZero m]
    (h₂ : Nat.Coprime 2 m) (h₃ : Nat.Coprime 3 m)
    (targets : List (ZMod m)) (z : ZMod m) :
    ∃ gaps, tameMiddles m gaps z = targets := by
  induction targets generalizing z with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
      obtain ⟨u, hu⟩ :=
        (Finite.injective_iff_surjective.mp (run_injective h₂ h₃ [true, true, true])) x
      obtain ⟨w, hw⟩ := exists_word_to h₂ h₃ z u
      obtain ⟨ws, hws⟩ := ih (run m tameMarker u)
      exact ⟨w :: ws, by simp only [tameMiddles, hw, hu, hws]⟩

theorem tameMiddles_length (m : ℕ) (gaps : List (List Bool)) (z : ZMod m) :
    (tameMiddles m gaps z).length = gaps.length := by
  induction gaps generalizing z with
  | nil => rfl
  | cons w ws ih => simp [tameMiddles, ih]

theorem tameOffsets_length (gaps : List (List Bool)) :
    (tameOffsets gaps).length = gaps.length := by
  induction gaps with
  | nil => rfl
  | cons w ws ih => simp [tameOffsets, ih]

theorem tameOffsets_ge_three (gaps : List (List Bool)) (o : ℕ)
    (ho : o ∈ tameOffsets gaps) : 3 ≤ o := by
  induction gaps generalizing o with
  | nil => simp [tameOffsets] at ho
  | cons w ws ih =>
      simp only [tameOffsets, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih j hj
        omega

theorem tameOffsets_bound (gaps : List (List Bool)) (o : ℕ)
    (ho : o ∈ tameOffsets gaps) : o + 3 < (tameWord gaps).length := by
  induction gaps generalizing o with
  | nil => simp [tameOffsets] at ho
  | cons w ws ih =>
      have hlen : (tameWord (w :: ws)).length = w.length + 7 + (tameWord ws).length := by
        simp [tameWord, tameMarker]; omega
      rw [hlen]
      simp only [tameOffsets, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih j hj
        omega

theorem tameOffsets_ordered (gaps : List (List Bool)) :
    (tameOffsets gaps).Pairwise (· < ·) := by
  induction gaps with
  | nil => exact .nil
  | cons w ws ih =>
      rw [tameOffsets, List.pairwise_cons]
      constructor
      · intro o ho
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
        have := tameOffsets_ge_three ws j hj
        omega
      · simpa only [List.pairwise_map, add_lt_add_iff_left] using ih

theorem tameMiddles_take {m : ℕ} (gaps : List (List Bool)) (z : ZMod m) :
    tameMiddles m gaps z =
      (tameOffsets gaps).map (fun j => run m ((tameWord gaps).take j) z) := by
  induction gaps generalizing z with
  | nil => rfl
  | cons w ws ih =>
      simp only [tameMiddles, tameOffsets, tameWord, List.map_cons, List.map_map]
      congr 1
      · rw [List.append_assoc, List.take_length_add_append, run_append]
        rfl
      · rw [ih]
        apply List.map_congr_left
        intro j _
        change _ = run m (((w ++ tameMarker) ++ tameWord ws).take (w.length + 7 + j)) z
        have hw : w.length + 7 + j = (w ++ tameMarker).length + j := by
          simp [tameMarker]
        rw [hw, List.take_length_add_append, run_append, run_append]

theorem run_prefix_actual {m : ℕ} (h₂ : Nat.Coprime 2 m) (w : Word) (n j : ℕ)
    (hw : Admissible w (n : ℤ)) (hj : j ≤ w.length) :
    run m (w.take j) (n : ZMod m) = ((Collatz.shortcutStep^[j]) n : ZMod m) := by
  have hn := (admissible_iff_inCylinder w n).mp hw
  change Collatz.FirstReturn.parityWord n w.length = w at hn
  rw [← hn, Collatz.FirstReturn.parityWord_take, Nat.min_eq_left hj, run_actual h₂]

theorem tameMiddles_full_actual {m : ℕ} (h₂ : Nat.Coprime 2 m)
    (gaps : List (List Bool)) (n : ℕ) (hw : Admissible (fullWord gaps) (n : ℤ)) :
    tameMiddles m gaps (run m [true, true, false] (n : ZMod m)) =
      (tameOffsets gaps).map (fun j => ((Collatz.shortcutStep^[3 + j]) n : ZMod m)) := by
  rw [tameMiddles_take]
  apply List.map_congr_left
  intro j hj
  have hjbound := tameOffsets_bound gaps j hj
  have hprefix : (fullWord gaps).take (3 + j) =
      [true, true, false] ++ (tameWord gaps).take j := by
    exact @List.take_length_add_append Bool [true,true,false] (tameWord gaps) j
  rw [← run_append, ← hprefix]
  apply run_prefix_actual h₂ (fullWord gaps) n (3 + j) hw
  simp only [fullWord, List.length_append, List.length_cons, List.length_nil]
  omega

theorem tame_selected_pattern (gaps : List (List Bool)) (n : ℤ)
    (hw : Admissible (tameWord gaps) n) (o : ℕ) (ho : o ∈ tameOffsets gaps) :
    Admissible tameMarker ((shortcut^[o - 3]) n) := by
  induction gaps generalizing n o with
  | nil => simp [tameOffsets] at ho
  | cons w ws ih =>
      have hword : Admissible (w ++ (tameMarker ++ tameWord ws)) n := by
        simpa only [tameWord, List.append_assoc] using hw
      obtain ⟨_, hword'⟩ := (admissible_append_iff w _ n).mp hword
      obtain ⟨hmarker, hafter⟩ :=
        (admissible_append_iff tameMarker _ ((shortcut^[w.length]) n)).mp hword'
      change Admissible (tameWord ws) ((shortcut^[7]) ((shortcut^[w.length]) n)) at hafter
      have hcombine : (shortcut^[7]) ((shortcut^[w.length]) n) =
          (shortcut^[w.length + 7]) n := by rw [← Function.iterate_add_apply, Nat.add_comm]
      rw [hcombine] at hafter
      simp only [tameOffsets, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · simpa using hmarker
      · have hjpos := tameOffsets_ge_three ws j hj
        rw [show w.length + 7 + j - 3 = (j - 3) + (w.length + 7) by omega,
          Function.iterate_add_apply]
        exact ih _ hafter j hj

theorem fullWord_selected_pattern (gaps : List (List Bool)) (n : ℤ)
    (hw : Admissible (fullWord gaps) n) (o : ℕ) (ho : o ∈ tameOffsets gaps) :
    Admissible tameMarker ((shortcut^[o]) n) := by
  obtain ⟨_, htail⟩ :=
    (admissible_append_iff [true, true, false] (tameWord gaps) n).mp hw
  have h := tame_selected_pattern gaps ((shortcut^[3]) n) htail o ho
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (tameOffsets_ge_three gaps o ho)] at h
  exact h

theorem tameWord_ending_false (gaps : List (List Bool)) (hne : gaps ≠ []) :
    ∃ u : Word, tameWord gaps = u ++ [false] := by
  induction gaps with
  | nil => exact (hne rfl).elim
  | cons w ws ih =>
      cases ws with
      | nil =>
          exact ⟨w ++ [true, true, true, true, false, true], by
            simp [tameWord, tameMarker, List.append_assoc]⟩
      | cons v vs =>
          obtain ⟨u, hu⟩ := ih (by simp)
          exact ⟨w ++ tameMarker ++ u, by rw [tameWord, hu]; simp [List.append_assoc]⟩

theorem fullWord_ending_false (gaps : List (List Bool)) :
    ∃ u : Word, fullWord gaps = u ++ [false] := by
  cases gaps with
  | nil => exact ⟨[true, true], rfl⟩
  | cons w ws =>
      obtain ⟨u, hu⟩ := tameWord_ending_false (w :: ws) (by simp)
      exact ⟨[true, true, false] ++ u, by rw [fullWord, hu, List.append_assoc]⟩

theorem tameMarker_selected_seam (n : ℕ) (h : Admissible tameMarker (n : ℤ)) :
    Admissible [true, true, false] ((Collatz.shortcutStep^[2]) n : ℤ) := by
  obtain ⟨_, htail⟩ :=
    (admissible_append_iff [true, true] [true, true, false, true, false] (n : ℤ)).mp h
  change Admissible [true, true, false, true, false] ((shortcut^[2]) (n : ℤ)) at htail
  rw [Seam.shortcut_iterate_natCast] at htail
  exact ((admissible_append_iff [true, true, false] [true, false]
    (((Collatz.shortcutStep^[2]) n : ℕ) : ℤ)).mp htail).1

/-- The modulo-three condition is carried by the terminal source class;
modular steering itself still uses the factor prime to six. -/
def steerModulus {ι : Type*} [Fintype ι] (p : ι → ℕ) : ℕ := 13 * primeSquareModulus p

def tameModulus {ι : Type*} [Fintype ι] (p : ι → ℕ) : ℕ := 3 * steerModulus p

theorem squares_dvd_tame {ι : Type*} [Fintype ι] (p : ι → ℕ) :
    primeSquareModulus p ∣ tameModulus p :=
  (dvd_mul_left _ 13).trans (dvd_mul_left _ 3)

theorem squarePrime_coprime_thirteen {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, 29 < p i) :
    Nat.Coprime 13 (primeSquareModulus p) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  exact ((Nat.coprime_primes (by decide : Nat.Prime 13) (hp i)).mpr
    (by have h := hlarge i; omega)).pow_right 2

theorem tameModulus_ne_zero {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) : tameModulus p ≠ 0 :=
  mul_ne_zero (by decide) (mul_ne_zero (by decide) (primeSquareModulus_ne_zero p hp))

theorem tameModulus_coprime_two {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, 29 < p i) : Nat.Coprime 2 (tameModulus p) :=
  (by decide : Nat.Coprime 2 3).mul_right
    ((by decide : Nat.Coprime 2 13).mul_right (primeSquareModulus_coprime_two p hp hlarge))

theorem tame_source_class {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (hlarge : ∀ i, 29 < p i) :
    ∃ c : ℕ,
      (∀ n, Nat.ModEq (tameModulus p) n c → ∀ i, Nat.ModEq (p i ^ 2) n (p i - 1)) ∧
      (∀ n, Nat.ModEq (tameModulus p) n c → n % 3 = 0) ∧
      ∀ n, Nat.ModEq (tameModulus p) n c → n % 13 = 6 := by
  obtain ⟨c₀,hc₀⟩ := prime_square_source_class p hp hinj
  let b := Nat.chineseRemainder (squarePrime_coprime_thirteen p hp hlarge) 6 c₀
  let h3 := (by decide : Nat.Coprime 3 13).mul_right (primeSquareModulus_coprime_three p hp hlarge)
  let c := Nat.chineseRemainder h3 0 (b:ℕ)
  have hb (n : ℕ) (h : Nat.ModEq (tameModulus p) n c) : Nat.ModEq (steerModulus p) n (b:ℕ) :=
    (h.of_dvd (dvd_mul_left _ 3)).trans c.prop.2
  refine ⟨c,?_,?_,?_⟩
  · intro n h; exact hc₀ n (((hb n h).of_dvd (dvd_mul_left _ 13)).trans b.prop.2)
  · intro n h; exact (h.of_dvd (dvd_mul_right 3 _)).trans c.prop.1
  · intro n h; exact ((hb n h).of_dvd (dvd_mul_right 13 _)).trans b.prop.1

/-- The original local residue panel and both actual mark-ratio tameness
properties, attached to one supplied trajectory in the larger source class. -/
structure TamePanelRealization {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (S : Fin r → Set (Fin q))
    (c : ℕ) (gaps : List (List Bool)) (clocks : Fin r → ℕ) (E s : ℕ)
    extends TerminalRealization (fullWord gaps) (tameModulus p) c E s where
  head_admitted : Admissible [true, true, false] (source : ℤ)
  selected_pattern : ∀ i, Admissible tameMarker
    ((Collatz.shortcutStep^[clocks i - 3]) source : ℤ)
  selected_admitted : ∀ i, Admissible [true, true, false]
    ((Collatz.shortcutStep^[clocks i - 1]) source : ℤ)
  source_mod_three : source % 3 = 0
  source_mod_thirteen : source % 13 = 6
  middle_mod_thirteen : ∀ i, ((Collatz.shortcutStep^[clocks i]) source) % 13 = 9
  initial_valuation : ∀ j,
    (BrauerReturn.middleA (Collatz.shortcutStep source : ℚ_[p j])).valuation = 1
  denominator_units : ∀ i j,
    3 * ((Collatz.shortcutStep^[clocks i]) source : ZMod (p j)) + 1 ≠ 0
  noncube_entries : ∀ i j, j ∈ S i → BrauerResidueDesign.Noncube
    (BrauerReturn.middleB ((Collatz.shortcutStep^[clocks i]) source : ZMod (p j)))
  cube_entries : ∀ i j, j ∉ S i →
    BrauerReturn.middleB ((Collatz.shortcutStep^[clocks i]) source : ZMod (p j)) = 1
  local_B : ∀ i j, ∃ a : ℤ_[p j], IsUnit a ∧
    (a : ℚ_[p j]) = BrauerReturn.middleB
      ((Collatz.shortcutStep^[clocks i]) source : ℚ_[p j]) ∧
    PadicInt.toZMod a = BrauerReturn.middleB
      ((Collatz.shortcutStep^[clocks i]) source : ZMod (p j))
  initial_tame : TameQuotient (firstRatio (Collatz.shortcutStep source))
  delayed_tame : ∀ i, TameQuotient (delayedRatio ((Collatz.shortcutStep^[clocks i]) source))
  head_representative : GoodRepresentative (firstRatio (Collatz.shortcutStep source))
  later_representative : ∀ i, GoodRepresentative (delayedRatio ((Collatz.shortcutStep^[clocks i]) source))

/-- Tame local conditions refine a prime panel without changing its entries. -/
theorem tame_panel_steering_plan {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (hinj : Function.Injective p)
    (hlarge : ∀ j, 29 < p j) (hsplit : ∀ j, p j % 3 = 1)
    (S : Fin r → Set (Fin q)) :
    ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ,
      StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
      (∀ i, clocks i + 1 < (fullWord gaps).length) ∧
      ∀ E s, ∀ D : TerminalRealization (fullWord gaps)
        (tameModulus p) c E s,
        ∃ X : TamePanelRealization p S c gaps clocks E s, X.toTerminalRealization = D := by
  classical
  let hp : ∀ j, (p j).Prime := fun _ => Fact.out
  let M := steerModulus p
  let : NeZero M := ⟨mul_ne_zero (by decide) (primeSquareModulus_ne_zero p hp)⟩
  obtain ⟨oldRow, hden, hnoncube, hcube⟩ :=
    BrauerResidueDesign.finite_noncube_panel p hinj hlarge hsplit S
  let row (i : Fin r) := (Nat.chineseRemainder (squarePrime_coprime_thirteen p hp hlarge) 9 (oldRow i)).val
  obtain ⟨c, hc, hthree, hthirteen⟩ := tame_source_class p hp hinj hlarge
  have h₂ : Nat.Coprime 2 M := (by decide : Nat.Coprime 2 13).mul_right (primeSquareModulus_coprime_two p hp hlarge)
  have h₃ : Nat.Coprime 3 M := (by decide : Nat.Coprime 3 13).mul_right (primeSquareModulus_coprime_three p hp hlarge)
  obtain ⟨gaps, hgapsres⟩ := prescribe_tame_middles h₂ h₃
    (List.ofFn (fun i => (row i : ZMod M))) (run M [true, true, false] (c : ZMod M))
  have hgaps : gaps.length = r := by
    simpa only [tameMiddles_length, List.length_ofFn] using congrArg List.length hgapsres
  let K := (tameOffsets gaps).map (fun j => 3 + j)
  have hK : K.length = r := by simp only [K, List.length_map, tameOffsets_length, hgaps]
  let clocks := clockFamily K hK
  have hmem (i : Fin r) : clocks i ∈ K := clockFamily_mem K hK i
  have hclocks : StrictMono clocks := by
    apply clockFamily_strict K hK
    simpa only [K, List.pairwise_map, add_lt_add_iff_left] using tameOffsets_ordered gaps
  have hpos (i : Fin r) : 1 < clocks i := by
    obtain ⟨j, hj, hj'⟩ := List.mem_map.mp (hmem i)
    have := tameOffsets_ge_three gaps j hj
    omega
  have localOffset (i : Fin r) : ∃ j ∈ tameOffsets gaps, clocks i = 3+j := by
    obtain ⟨j,hj,e⟩ := List.mem_map.mp (hmem i)
    exact ⟨j,hj,e.symm⟩
  have hbound (i : Fin r) : clocks i + 1 < (fullWord gaps).length := by
    obtain ⟨j,hj,e⟩ := localOffset i
    have := tameOffsets_bound gaps j hj
    simp only [fullWord,List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨c, gaps, clocks, hclocks, hpos, hbound, ?_⟩
  intro E s D
  have hactual := tameMiddles_full_actual h₂ gaps D.source D.admitted
  have hres : (D.source : ZMod M) = (c : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (D.residue.of_dvd (dvd_mul_left M 3))
  rw [hres,hgapsres] at hactual
  have hhead : Admissible [true,true,false] (D.source:ℤ) :=
    ((admissible_append_iff _ _ _).mp D.admitted).1
  have hpattern (i : Fin r) : Admissible tameMarker
      ((Collatz.shortcutStep^[clocks i-3]) D.source : ℤ) := by
    obtain ⟨j,hj,e⟩ := localOffset i
    have := fullWord_selected_pattern gaps (D.source:ℤ) D.admitted j hj
    simpa only [e, Nat.add_sub_cancel_left, Seam.shortcut_iterate_natCast] using this
  have hshift (i : Fin r) : 3 ≤ clocks i := by
    obtain ⟨j,_,e⟩ := localOffset i
    omega
  have hselected (i : Fin r) : Admissible [true,true,false]
      ((Collatz.shortcutStep^[clocks i-1]) D.source : ℤ) := by
    have h := tameMarker_selected_seam _ (hpattern i)
    rw [←Function.iterate_add_apply, show 2+(clocks i-3)=clocks i-1 by have := hshift i; omega] at h
    exact h
  have htail : K.map (fun j => ((Collatz.shortcutStep^[j]) D.source : ZMod M)) =
      List.ofFn (fun i => (row i : ZMod M)) := by
    simpa only [K,List.map_map,Function.comp_def] using hactual.symm
  have hmiddleM (i : Fin r) :
      ((Collatz.shortcutStep^[clocks i]) D.source : ZMod M) = (row i : ZMod M) :=
    clockFamily_map K hK _ (fun i => (row i : ZMod M)) htail i
  have congrRow (i : Fin r) : Nat.ModEq M ((Collatz.shortcutStep^[clocks i]) D.source) (row i) :=
    (ZMod.natCast_eq_natCast_iff _ _ M).mp (hmiddleM i)
  have hmid13 (i : Fin r) : ((Collatz.shortcutStep^[clocks i]) D.source)%13 = 9 :=
    ((congrRow i).of_dvd (dvd_mul_right 13 _)).trans
      (Nat.chineseRemainder (squarePrime_coprime_thirteen p hp hlarge) 9 (oldRow i)).prop.1
  have hmiddle (i : Fin r) (j : Fin q) :
      ((Collatz.shortcutStep^[clocks i]) D.source : ZMod (p j)) = (oldRow i : ZMod (p j)) := by
    have hdvd : p j ∣ primeSquareModulus p := (dvd_pow_self (p j) (by decide : 2 ≠ 0)).trans
      (Finset.dvd_prod_of_mem (fun k => p k ^ 2) (Finset.mem_univ j))
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (((congrRow i).of_dvd (dvd_mul_left _ 13)).trans
      (Nat.chineseRemainder (squarePrime_coprime_thirteen p hp hlarge) 9 (oldRow i)).prop.2).of_dvd hdvd
  have hden' (i : Fin r) (j : Fin q) :
      3 * ((Collatz.shortcutStep^[clocks i]) D.source : ZMod (p j)) + 1 ≠ 0 := by
    rw [hmiddle]
    exact hden i j
  have hn' (i : Fin r) (j : Fin q) (hj : j ∈ S i) : BrauerResidueDesign.Noncube
      (BrauerReturn.middleB ((Collatz.shortcutStep^[clocks i]) D.source : ZMod (p j))) := by
    rw [hmiddle]
    exact hnoncube i j hj
  have hc' (i : Fin r) (j : Fin q) (hj : j ∉ S i) :
      BrauerReturn.middleB ((Collatz.shortcutStep^[clocks i]) D.source : ZMod (p j)) = 1 := by
    rw [hmiddle]
    exact hcube i j hj
  refine ⟨{
    toTerminalRealization := D
    source_mod_three := hthree D.source D.residue
    source_mod_thirteen := hthirteen D.source D.residue
    middle_mod_thirteen := hmid13
    initial_tame := firstRatio_tame D.source hhead (by have := hthree D.source D.residue; omega)
    head_representative := (firstRatio_calibration D.source hhead
      (by have := hthree D.source D.residue; omega)).representative (hthirteen _ D.residue)
    later_representative := fun i => by
      have h := delayedRatio_calibration _ (hpattern i)
      rw [←Function.iterate_add_apply, show 3+(clocks i-3)=clocks i by have := hshift i; omega] at h
      exact h.representative (hmid13 i)
    selected_pattern := hpattern
    delayed_tame := fun i => by
      have h := delayedRatio_tame _ (hpattern i)
      rw [←Function.iterate_add_apply, show 3+(clocks i-3)=clocks i by have := hshift i; omega] at h
      exact h
    head_admitted := hhead
    selected_admitted := hselected
    denominator_units := hden'
    noncube_entries := hn'
    cube_entries := hc'
    initial_valuation := ?_
    local_B := ?_
  }, rfl⟩
  · intro j
    exact initial_middle_A_padic_valuation (p j) D.source (hlarge j)
      (hc D.source D.residue j) hhead
  · intro i j
    obtain ⟨a, ha, hres⟩ := middleB_integral_residue (p j)
      ((Collatz.shortcutStep^[clocks i]) D.source) (hden' i j)
    refine ⟨a, CubicLocalObstruction.isUnit_of_residue_ne_zero (p j) a ?_, ha, hres⟩
    rw [hres]
    by_cases hj : j ∈ S i
    · exact (hn' i j hj).ne_zero
    · rw [hc' i j hj]
      exact one_ne_zero


end Langlands.BrauerTameSteering
