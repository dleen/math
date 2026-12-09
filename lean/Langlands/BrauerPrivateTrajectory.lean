import Langlands.BrauerSteeredTrajectory
import Langlands.QuietTerminalConnector
import Langlands.SeamChargeSeparation
import Langlands.BrauerSpectrumSupport

/-!
# Private charges on complete terminating trajectories

The proof has five steps.

1. `BrauerSteeredTrajectory.prime_panel_steering_plan` fixes an actual parity
   prefix and source class that realize the requested local residue matrix.
2. `SeamChargeSeparation` proves that all four source-coordinate charge
   roots at all complete middles of this prefix are distinct.
3. Choose one distinct prime per charge, above the original modulus, all
   slopes and all nonzero resultants.  Solve its own affine form equal to
   that prime modulo its square.  CRT preserves the original source class;
   the resultants exclude divisibility of every other charge.
4. Dyadic CRT admits the fixed word, and `QuietTerminalConnector` preserves
   the enlarged odd source class on a uniformly bounded terminal connector.
   The prefix's final even departure excludes both crossing seams.  Thus
   the complete first-hit site set is exactly the fixed prefix site set.
5. An arbitrarily high power-of-two endpoint makes all these middles high.
   The steering builder enriches this same trajectory with its original
   local rank panel.  No height-dependent word, private prime or site count
   is introduced.
-/

namespace Langlands.BrauerPrivateTrajectory

open Collatz.SeamAffineWord
open Langlands.BrauerTerminalClock Langlands.BrauerSteeredTrajectory
open Langlands.SeamChargeSeparation

noncomputable section

theorem exists_distinct_large_primes {I : Type*} [Fintype I] (B : ℕ) :
    ∃ p : I → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ B < p i := by
  classical
  let S : Set ℕ := {p | p.Prime ∧ B < p}
  have hS : S.Infinite := Set.infinite_of_forall_exists_gt fun b => by
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max B b + 1)
    exact ⟨p, ⟨hp, by omega⟩, by omega⟩
  let f : ℕ ↪ S := Set.Infinite.natEmbedding S hS
  let p : I → ℕ := fun i => (f (Fintype.equivFin I i).val).val
  refine ⟨p, ?_, fun i => (f (Fintype.equivFin I i).val).property⟩
  intro i j hij
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  exact f.injective (Subtype.ext hij)

theorem exists_linear_prime_square_residue (A : ℕ) (B : ℤ) (p : ℕ)
    (hp : p.Prime) (hA : ¬ p ∣ A) :
    ∃ a : ℕ, (Int.cast ((A : ℤ) * a + B) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : IsUnit (A : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hA
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  let x : ZMod (p ^ 2) := z * ((p : ZMod (p ^ 2)) - B)
  refine ⟨x.val, ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [x]
  calc
    (A : ZMod (p ^ 2)) * (z * ((p : ZMod (p ^ 2)) - B)) + B =
        ((A : ZMod (p ^ 2)) * z) * ((p : ZMod (p ^ 2)) - B) + B := by ring
    _ = p := by rw [hz]; ring

/-- A finite family of distinct affine roots has one source CRT class in
which each form has its own valuation-one prime.  The prescribed original
odd-modulus class is preserved. -/
theorem private_affine_crt {I : Type*} [Fintype I]
    (A : I → ℕ) (B : I → ℤ) (hA : ∀ i, 0 < A i)
    (hdet : ∀ i j, i ≠ j → (A i : ℤ) * B j - (A j : ℤ) * B i ≠ 0)
    (M c₀ : ℕ) (hM : M ≠ 0) (hodd : Nat.Coprime 2 M) :
    ∃ (p : I → ℕ) (Q c : ℕ), Function.Injective p ∧
      (∀ i, (p i).Prime ∧ 29 < p i) ∧ Q ≠ 0 ∧ Nat.Coprime 2 Q ∧ M ∣ Q ∧
      ∀ n : ℕ, Nat.ModEq Q n c → Nat.ModEq M n c₀ ∧
        ∀ i, (p i : ℤ) ∣ (A i : ℤ) * n + B i ∧
          ¬ (p i : ℤ) ^ 2 ∣ (A i : ℤ) * n + B i ∧
          ∀ j, j ≠ i → ¬ (p i : ℤ) ∣ (A j : ℤ) * n + B j := by
  classical
  let D : I × I → ℕ := fun z => ((A z.1 : ℤ) * B z.2 - (A z.2 : ℤ) * B z.1).natAbs
  let bound := 29 + M + Finset.univ.sup A + Finset.univ.sup D
  obtain ⟨p, hinj, hp⟩ := exists_distinct_large_primes (I := I) bound
  have hp29 (i : I) : 29 < p i := by have := (hp i).2; dsimp [bound] at this; omega
  have hpM (i : I) : M < p i := by have := (hp i).2; dsimp [bound] at this; omega
  have hpA (i : I) : A i < p i := by
    have hsup : A i ≤ Finset.univ.sup A := Finset.le_sup (Finset.mem_univ i)
    have := (hp i).2
    dsimp [bound] at this
    omega
  have hpdet (i j : I) (hij : i ≠ j) :
      ¬ (p i : ℤ) ∣ (A i : ℤ) * B j - (A j : ℤ) * B i := by
    intro hd
    have hle : p i ≤ D (i, j) := by
      simpa [D] using Int.natAbs_le_of_dvd_ne_zero hd (hdet i j hij)
    have hsup : D (i, j) ≤ Finset.univ.sup D := Finset.le_sup (Finset.mem_univ (i, j))
    have := (hp i).2
    dsimp [bound] at this
    omega
  have hroot (i : I) := exists_linear_prime_square_residue (A i) (B i) (p i)
    (hp i).1 (Nat.not_dvd_of_pos_of_lt (hA i) (hpA i))
  choose residue hresidue using hroot
  have hpair : Set.Pairwise (Finset.univ : Finset I)
      (fun i j => Nat.Coprime (p i ^ 2) (p j ^ 2)) := by
    intro i _ j _ hij
    exact (((Nat.coprime_primes (hp i).1 (hp j).1).mpr (hinj.ne hij)).pow_left 2).pow_right 2
  let b := Nat.chineseRemainderOfFinset residue (fun i => p i ^ 2) Finset.univ
    (fun i _ => pow_ne_zero _ (hp i).1.ne_zero) hpair
  let R := ∏ i, p i ^ 2
  have hR : R ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hp i).1.ne_zero)
  have hMR : Nat.Coprime M R := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    exact (((hp i).1.coprime_iff_not_dvd).mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hM) (hpM i))).symm.pow_right 2
  have hRodd : Nat.Coprime 2 R := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    exact ((Nat.coprime_primes (by decide : Nat.Prime 2) (hp i).1).mpr
      (by have := hp29 i; omega)).pow_right 2
  let c := Nat.chineseRemainder hMR c₀ b
  let Q := M * R
  refine ⟨p, Q, c, hinj, fun i => ⟨(hp i).1, hp29 i⟩,
    mul_ne_zero hM hR, hodd.mul_right hRodd, dvd_mul_right M R, ?_⟩
  intro n hn
  have hnM : Nat.ModEq M n c₀ := (hn.of_dvd (dvd_mul_right M R)).trans c.prop.1
  have hnR : Nat.ModEq R n b :=
    (hn.of_dvd (show R ∣ Q from ⟨M, by dsimp [Q]; ring⟩)).trans c.prop.2
  refine ⟨hnM, ?_⟩
  intro i
  have hdvd : p i ^ 2 ∣ R := Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_univ i)
  have hnr : Nat.ModEq (p i ^ 2) n (residue i) :=
    (hnR.of_dvd hdvd).trans (b.prop i (Finset.mem_univ i))
  have hcast : (Int.cast ((A i : ℤ) * n + B i) : ZMod (p i ^ 2)) = (p i : ZMod (p i ^ 2)) := by
    have he : (n : ZMod (p i ^ 2)) = (residue i : ZMod (p i ^ 2)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hnr
    push_cast
    rw [he]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hresidue i
  have hdiff : ((p i ^ 2 : ℕ) : ℤ) ∣ (A i : ℤ) * n + B i - p i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (p i) ((A i : ℤ) * n + B i) (p i ^ 2)).mp
      (by simpa only [Int.cast_natCast] using hcast.symm)
  obtain ⟨z, hz⟩ := hdiff
  have hz' : (A i : ℤ) * n + B i = p i + (p i : ℤ) ^ 2 * z := by
    push_cast at hz
    linear_combination hz
  have hown : (p i : ℤ) ∣ (A i : ℤ) * n + B i :=
    ⟨1 + p i * z, by rw [hz']; ring⟩
  refine ⟨hown, ?_, ?_⟩
  · intro hsq
    have hpdiv : (p i : ℤ) ^ 2 ∣ (p i : ℤ) := by
      have h := dvd_sub hsq (dvd_mul_right ((p i : ℤ) ^ 2) z)
      simpa only [hz', add_sub_cancel_right] using h
    have hpdiv' : p i ^ 2 ∣ p i := by exact_mod_cast hpdiv
    have := Nat.le_of_dvd (hp i).1.pos hpdiv'
    have := (hp i).1.one_lt
    nlinarith
  · intro j hji hother
    apply hpdet i j hji.symm
    have h := dvd_sub (dvd_mul_of_dvd_right hother (A i : ℤ))
      (dvd_mul_of_dvd_right hown (A j : ℤ))
    have he : (A i : ℤ) * B j - (A j : ℤ) * B i =
        (A i : ℤ) * ((A j : ℤ) * n + B j) - (A j : ℤ) * ((A i : ℤ) * n + B i) := by ring
    rwa [← he] at h

/-- Fixed complete-middle labels of a finite word. -/
abbrev MiddleIndex (w : Word) := {t : Fin w.length // CompleteMiddle w t.val}
abbrev ChargeIndex (w : Word) := MiddleIndex w × Fin 4

def chargeValue (w : Word) (n : ℕ) (z : ChargeIndex w) : ℤ :=
  middleCharge z.2 ((Collatz.shortcutStep^[z.1.val.val]) n : ℤ)

/-- Each charge has one prime to exponent one, absent from every other
charge of every complete seam of the same finite prefix. -/
def PrivateCharges (w : Word) (p : ChargeIndex w → ℕ) (n : ℕ) : Prop :=
  ∀ z, (p z : ℤ) ∣ chargeValue w n z ∧
    ¬ (p z : ℤ) ^ 2 ∣ chargeValue w n z ∧
    ∀ z', z' ≠ z → ¬ (p z : ℤ) ∣ chargeValue w n z'

theorem prime_not_dvd_wordP (p : ℕ) (hp : p.Prime) (h29 : 29 < p) (u : Word) :
    ¬ (p : ℤ) ∣ wordP u := by
  intro h
  have h' : p ∣ 2 ^ u.length := by
    unfold wordP at h
    exact_mod_cast h
  have h2 := hp.dvd_of_dvd_pow h'
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) h2

/-- The CRT is applied to the actual source-coordinate numerators supplied
by complete-word root separation, then transferred through their dyadic
denominators to the actual four charges. -/
theorem private_word_crt (w : Word) (M c₀ : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) :
    ∃ (p : ChargeIndex w → ℕ) (Q c : ℕ), Function.Injective p ∧
      (∀ z, (p z).Prime ∧ 29 < p z) ∧ Q ≠ 0 ∧ Nat.Coprime 2 Q ∧ M ∣ Q ∧
      ∀ n : ℕ, Nat.ModEq Q n c → Admissible w (n : ℤ) →
        Nat.ModEq M n c₀ ∧ PrivateCharges w p n := by
  classical
  let A : ChargeIndex w → ℕ := fun z => (initialSlope (w.take z.1.val.val) z.2).toNat
  let B : ChargeIndex w → ℤ := fun z => initialOffset (w.take z.1.val.val) z.2
  have hAc (z : ChargeIndex w) : (A z : ℤ) = initialSlope (w.take z.1.val.val) z.2 :=
    Int.toNat_of_nonneg (initialSlope_pos _ _).le
  have hA (z : ChargeIndex w) : 0 < A z := Int.pos_iff_toNat_pos.mp (initialSlope_pos _ _)
  have hdet (i j : ChargeIndex w) (hij : i ≠ j) :
      (A i : ℤ) * B j - (A j : ℤ) * B i ≠ 0 := by
    rw [hAc i, hAc j]
    have hpair : (i.1.val.val, i.2) ≠ (j.1.val.val, j.2) := by
      intro h
      have hfirst : i.1 = j.1 :=
        Subtype.ext (Fin.ext (congrArg (fun z : ℕ × Fin 4 => z.1) h))
      have hsecond : i.2 = j.2 := congrArg (fun z : ℕ × Fin 4 => z.2) h
      exact hij (Prod.ext hfirst hsecond)
    exact completeMiddle_initialDet_ne_zero w i.1.val.val j.1.val.val
      i.1.property j.1.property i.2 j.2 hpair
  obtain ⟨p, Q, c, hinj, hp, hQ, hQodd, hMQ, hclass⟩ :=
    private_affine_crt A B hA hdet M c₀ hM hodd
  refine ⟨p, Q, c, hinj, hp, hQ, hQodd, hMQ, ?_⟩
  intro n hn hw
  obtain ⟨hnM, hprivate⟩ := hclass n hn
  refine ⟨hnM, ?_⟩
  have hnum (z : ChargeIndex w) :
      wordP (w.take z.1.val.val) * chargeValue w n z = (A z : ℤ) * n + B z := by
    rw [hAc z]
    have h := completeMiddle_actual_initial_numerator w z.1.val.val z.1.property z.2 n hw
    simpa only [Seam.shortcut_iterate_natCast, initialNumerator, chargeValue, B] using h
  intro z
  obtain ⟨hown, hsq, hother⟩ := hprivate z
  have hprime : Prime (p z : ℤ) := Nat.prime_iff_prime_int.mp (hp z).1
  have hvalue : (p z : ℤ) ∣ chargeValue w n z := by
    rw [← hnum z] at hown
    exact (hprime.dvd_mul.mp hown).resolve_left
      (prime_not_dvd_wordP (p z) (hp z).1 (hp z).2 _)
  refine ⟨hvalue, ?_, ?_⟩
  · intro h
    apply hsq
    rw [← hnum z]
    exact dvd_mul_of_dvd_right h _
  · intro z' hne h
    apply hother z' hne
    rw [← hnum z']
    exact dvd_mul_of_dvd_right h _

theorem admitted_bit (w : Word) (n : ℤ) (hw : Admissible w n)
    (j : ℕ) (hj : j < w.length) :
    w[j]? = some (decide (Odd ((shortcut^[j]) n))) := by
  induction w generalizing n j with
  | nil => simp at hj
  | cons b w ih =>
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Function.iterate_zero_apply]
          exact congrArg some (hw.1.symm.trans (Bool.decide_congr Iff.rfl))
      | succ j =>
          rw [List.getElem?_cons_succ, Function.iterate_succ_apply]
          exact (ih (shortcut n) hw.2 j (by simpa using hj)).trans
            (congrArg some (Bool.decide_congr Iff.rfl))

theorem actual_seam_iff_bits (n : ℤ) (j : ℕ) :
    Admissible [true, true, false] ((shortcut^[j]) n) ↔
      decide (Odd ((shortcut^[j]) n)) = true ∧
      decide (Odd ((shortcut^[j + 1]) n)) = true ∧
      decide (Odd ((shortcut^[j + 2]) n)) = false := by
  simp only [Admissible, Function.iterate_succ_apply', and_true]

theorem completeMiddle_iff_actual_seam (w : Word) (n : ℤ) (hw : Admissible w n)
    (j : ℕ) (hj : j + 2 < w.length) :
    CompleteMiddle w (j + 1) ↔ Admissible [true, true, false] ((shortcut^[j]) n) := by
  have h₀ := admitted_bit w n hw j (by omega)
  have h₁ := admitted_bit w n hw (j + 1) (by omega)
  have h₂ := admitted_bit w n hw (j + 2) hj
  rw [CompleteMiddle, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega,
    h₀, h₁, h₂]
  simp only [Option.some.injEq, show 0 < j + 1 by omega, true_and]
  exact (actual_seam_iff_bits n j).symm

theorem completeMiddle_end_bound (w : Word) (j : ℕ) (hj : CompleteMiddle w (j + 1)) :
    j + 2 < w.length := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hj.2.2.2
  omega

def wordSites (w : Word) : Finset ℕ := by
  classical
  exact (Finset.range w.length).filter fun j => CompleteMiddle w (j + 1)

theorem mem_wordSites (w : Word) (j : ℕ) : j ∈ wordSites w ↔ CompleteMiddle w (j + 1) := by
  classical
  simp only [wordSites, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨by have := completeMiddle_end_bound w j h; omega, h⟩⟩

theorem wordSites_card_le (w : Word) : (wordSites w).card ≤ w.length := by
  classical
  unfold wordSites
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem actual_nat_seam_iff (n j : ℕ) :
    Admissible [true, true, false] ((Collatz.shortcutStep^[j]) n : ℤ) ↔
      Odd ((Collatz.shortcutStep^[j]) n) ∧ Odd ((Collatz.shortcutStep^[j + 1]) n) ∧
      Even ((Collatz.shortcutStep^[j + 2]) n) := by
  have h := actual_seam_iff_bits (n : ℤ) j
  simp only [Seam.shortcut_iterate_natCast] at h
  rw [h]
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    have ho₀ := of_decide_eq_true h₀
    have ho₁ := of_decide_eq_true h₁
    have he₂ := Int.not_odd_iff_even.mp (of_decide_eq_false h₂)
    exact_mod_cast (show Odd (((Collatz.shortcutStep^[j]) n : ℕ) : ℤ) ∧
      Odd (((Collatz.shortcutStep^[j + 1]) n : ℕ) : ℤ) ∧
      Even (((Collatz.shortcutStep^[j + 2]) n : ℕ) : ℤ) from ⟨ho₀, ho₁, he₂⟩)
  · rintro ⟨ho₀, ho₁, he₂⟩
    have ho₀' : Odd (((Collatz.shortcutStep^[j]) n : ℕ) : ℤ) := by exact_mod_cast ho₀
    have ho₁' : Odd (((Collatz.shortcutStep^[j + 1]) n : ℕ) : ℤ) := by exact_mod_cast ho₁
    have he₂' : Even (((Collatz.shortcutStep^[j + 2]) n : ℕ) : ℤ) := by exact_mod_cast he₂
    exact ⟨decide_eq_true ho₀', decide_eq_true ho₁', decide_eq_false (Int.not_odd_iff_even.mpr he₂')⟩

theorem mem_terminalSites_iff (n t j : ℕ) :
    j ∈ BrauerSpectrumSupport.terminalSites n t ↔ j + 2 < t ∧
      Admissible [true, true, false] ((Collatz.shortcutStep^[j]) n : ℤ) := by
  rw [BrauerSpectrumSupport.terminalSites, Finset.mem_filter, Finset.mem_range,
    actual_nat_seam_iff]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨by omega, h.1, h.2⟩⟩

/-- The full terminal product has exactly the fixed prefix's sites.  The
last even departure excludes both possible crossing seams. -/
theorem terminalSites_eq_wordSites (u : Word) (n t : ℕ)
    (hw : Admissible (u ++ [false]) (n : ℤ)) (hcut : (u ++ [false]).length ≤ t)
    (hquiet : ∀ j : ℕ, (u ++ [false]).length ≤ j →
      ¬ Admissible [true, true, false] ((Collatz.shortcutStep^[j]) n : ℤ)) :
    BrauerSpectrumSupport.terminalSites n t = wordSites (u ++ [false]) := by
  apply Finset.ext
  intro j
  rw [mem_terminalSites_iff, mem_wordSites]
  constructor
  · rintro ⟨_, hseam⟩
    have hj := QuietTerminalConnector.seams_within_prefix_ending_false u n hw
      (by simpa using hquiet) j hseam
    have hbound : j + 2 < (u ++ [false]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hiff := completeMiddle_iff_actual_seam _ (n : ℤ) hw j hbound
    rw [Seam.shortcut_iterate_natCast] at hiff
    exact hiff.mpr hseam
  · intro hj
    have hb := completeMiddle_end_bound _ j hj
    have hiff := completeMiddle_iff_actual_seam _ (n : ℤ) hw j hb
    rw [Seam.shortcut_iterate_natCast] at hiff
    exact ⟨by omega, hiff.mp hj⟩

theorem PrivateCharges.valuations {w : Word} {p : ChargeIndex w → ℕ} {n : ℕ}
    (D : PrivateCharges w p n) (hp : ∀ z, (p z).Prime) (z : ChargeIndex w) :
    padicValRat (p z) (chargeValue w n z : ℚ) = 1 ∧
      ∀ z', z' ≠ z → padicValRat (p z) (chargeValue w n z' : ℚ) = 0 := by
  let : Fact (p z).Prime := ⟨hp z⟩
  obtain ⟨hdiv, hsq, hother⟩ := D z
  have hne : chargeValue w n z ≠ 0 := by
    intro h
    exact hsq (by rw [h]; exact dvd_zero _)
  have hlo : 1 ≤ padicValInt (p z) (chargeValue w n z) :=
    ((padicValInt_dvd_iff (p := p z) 1 _).mp (by simpa using hdiv)).resolve_left hne
  have hhi : ¬ 2 ≤ padicValInt (p z) (chargeValue w n z) := fun h =>
    hsq ((padicValInt_dvd_iff (p := p z) 2 _).mpr (Or.inr h))
  have hval : padicValInt (p z) (chargeValue w n z) = 1 := by omega
  refine ⟨by simp only [padicValRat.of_int, hval, Nat.cast_one], ?_⟩
  intro z' hne'
  simp only [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (hother z' hne'), Nat.cast_zero]

/-- A terminal trajectory with its complete, fixed seam set and a private
prime for every charge of every site. -/
structure PrivateTerminalRealization (w : Word) (M c E H : ℕ)
    (p : ChargeIndex w → ℕ) where
  exponent : ℕ
  trajectory : TerminalRealization w M c E exponent
  clock_eq : trajectory.clock = E
  sites_eq : BrauerSpectrumSupport.terminalSites trajectory.source
    (trajectory.clock + exponent) = wordSites w
  private_charges : PrivateCharges w p trajectory.source
  middle_high : ∀ j ∈ BrauerSpectrumSupport.terminalSites trajectory.source
    (trajectory.clock + exponent), 2 ^ H ≤ (Collatz.shortcutStep^[j + 1]) trajectory.source

theorem PrivateTerminalRealization.site_count_le {w : Word} {M c E H : ℕ}
    {p : ChargeIndex w → ℕ} (D : PrivateTerminalRealization w M c E H p) :
    (BrauerSpectrumSupport.terminalSites D.trajectory.source
      (D.trajectory.clock + D.exponent)).card ≤ w.length := by
  rw [D.sites_eq]
  exact wordSites_card_le w

/-- All private primes, the odd source class and the word are fixed before
height is chosen.  Quiet gluing gives a single actual terminating trajectory
at every requested height, with no omitted terminal sites. -/
theorem private_word_terminal_family (u : Word) (M c₀ : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) :
    ∃ p : ChargeIndex (u ++ [false]) → ℕ, Function.Injective p ∧
      (∀ z, (p z).Prime ∧ 29 < p z) ∧
      ∃ E : ℕ, (u ++ [false]).length ≤ E ∧ ∀ H : ℕ,
        Nonempty (PrivateTerminalRealization (u ++ [false]) M c₀ E H p) := by
  classical
  let w := u ++ [false]
  obtain ⟨p, Q, c, hinj, hp, hQ, hQodd, _, hclass⟩ := private_word_crt w M c₀ hM hodd
  obtain ⟨a₀, ha₀⟩ := exists_admitted_natural w
  let a := Nat.chineseRemainder (hQodd.pow_left w.length) a₀ c
  have ha : Admissible w (a : ℤ) := by
    apply Seam.same_word_of_congruent w a₀ a ha₀
    simpa only [wordP, Nat.cast_pow, Nat.cast_ofNat] using a.prop.1.symm.dvd
  obtain ⟨P, E, hP, hwE, hfamily⟩ :=
    QuietTerminalConnector.prefix_quiet_terminal_family Q hQ hQodd w a ha
  refine ⟨p, hinj, hp, E, hwE, ?_⟩
  intro H
  let k := E + H + 1
  let s := P * (k + 1)
  have hs : E + H + 1 ≤ s := by dsimp [s, k]; nlinarith
  obtain ⟨n, hn, hhit, _, hnclass, hnword, hquiet, _⟩ := hfamily k
  have hnQ : Nat.ModEq Q n c :=
    ((Nat.modEq_iff_dvd.mpr hnclass).symm).trans a.prop.2
  obtain ⟨hnM, hprivate⟩ := hclass n hnQ hnword
  let D : TerminalRealization w M c₀ E s := {
    source := n
    clock := E
    source_pos := hn
    clock_le := le_rfl
    endpoint := hhit
    first_hit := first_hit_of_bounded_power_two_hit n s E E le_rfl hhit (by omega)
    admitted := hnword
    residue := hnM
    seam_window := seam_window_of_bounded_hit n s E E le_rfl hhit
  }
  have hsites : BrauerSpectrumSupport.terminalSites n (E + s) = wordSites w :=
    terminalSites_eq_wordSites u n (E + s) hnword (by change w.length ≤ E + s; omega) hquiet
  refine ⟨⟨s, D, rfl, hsites, hprivate, ?_⟩⟩
  intro j hj
  have hjw : j ∈ wordSites w := by rw [← hsites]; exact hj
  have hbound := completeMiddle_end_bound w j ((mem_wordSites w j).mp hjw)
  exact state_height_of_large_exponent n s E E H le_rfl hhit (by omega) (j + 1) (by omega)

/-- The complete private trajectory and the original diagonal residue panel
refer to one source, one first-hit clock, and one full set of seam sites. -/
structure PrivatePrimePanelRealization {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (S : Fin r → Set (Fin q))
    (c : ℕ) (gaps : List (List Bool)) (clocks : Fin r → ℕ) (E s H : ℕ)
    (privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ)
    extends PrimePanelRealization p S c gaps clocks E s where
  clock_eq : clock = E
  sites_eq : BrauerSpectrumSupport.terminalSites source (clock + s) =
    wordSites (BrauerWordSteering.markedWord ([] :: gaps))
  private_primes : ∀ z, (privatePrime z).Prime ∧ 29 < privatePrime z
  private_injective : Function.Injective privatePrime
  private_charges : PrivateCharges (BrauerWordSteering.markedWord ([] :: gaps)) privatePrime source
  middle_high : ∀ j ∈ BrauerSpectrumSupport.terminalSites source (clock + s),
    2 ^ H ≤ (Collatz.shortcutStep^[j + 1]) source
  selected_sites : ∀ i, clocks i - 1 ∈ BrauerSpectrumSupport.terminalSites source (clock + s)
  head_site : 0 ∈ BrauerSpectrumSupport.terminalSites source (clock + s)

theorem markedWord_ending_false (gaps : List (List Bool)) :
    ∃ u : Word, BrauerWordSteering.markedWord ([] :: gaps) = u ++ [false] := by
  induction gaps with
  | nil => exact ⟨[true, true], rfl⟩
  | cons g gs ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨[true, true, false] ++ g ++ u, ?_⟩
      have h : BrauerWordSteering.markedWord ([] :: g :: gs) =
          [true, true, false] ++ g ++ BrauerWordSteering.markedWord ([] :: gs) := by
        simp [BrauerWordSteering.markedWord, List.append_assoc]
      rw [h, hu]
      simp only [List.append_assoc]

theorem private_ending_false_terminal_family (w : Word)
    (hw : ∃ u : Word, w = u ++ [false]) (M c₀ : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) :
    ∃ p : ChargeIndex w → ℕ, Function.Injective p ∧
      (∀ z, (p z).Prime ∧ 29 < p z) ∧
      ∃ E : ℕ, w.length ≤ E ∧ ∀ H : ℕ,
        Nonempty (PrivateTerminalRealization w M c₀ E H p) := by
  obtain ⟨u, rfl⟩ := hw
  exact private_word_terminal_family u M c₀ hM hodd

/-- Coherent enrichment preserves the supplied private trajectory exactly. -/
theorem enrich_private_panel_eq {r q : ℕ} {p : Fin q → ℕ}
    [∀ j, Fact (p j).Prime] {S : Fin r → Set (Fin q)}
    {c : ℕ} {gaps : List (List Bool)} {clocks : Fin r → ℕ} {E H : ℕ}
    {privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ}
    (D : PrivateTerminalRealization (BrauerWordSteering.markedWord ([] :: gaps))
      (primeSquareModulus p) c E H privatePrime)
    (X : PrimePanelRealization p S c gaps clocks E D.exponent)
    (hmatch : X.toTerminalRealization = D.trajectory)
    (hpos : ∀ i, 1 < clocks i)
    (hbound : ∀ i, clocks i + 1 < (BrauerWordSteering.markedWord ([] :: gaps)).length)
    (hwE : (BrauerWordSteering.markedWord ([] :: gaps)).length ≤ E)
    (hp : ∀ z, (privatePrime z).Prime ∧ 29 < privatePrime z)
    (hinj : Function.Injective privatePrime) :
    ∃ Z : PrivatePrimePanelRealization p S c gaps clocks E D.exponent H privatePrime,
      Z.toPrimePanelRealization = X := by
  have hsource : X.source = D.trajectory.source := congrArg TerminalRealization.source hmatch
  have hclock : X.clock = D.trajectory.clock := congrArg TerminalRealization.clock hmatch
  have hclockE : X.clock = E := hclock.trans D.clock_eq
  refine ⟨{
    toPrimePanelRealization := X
    clock_eq := hclockE
    sites_eq := ?_
    private_primes := hp
    private_injective := hinj
    private_charges := ?_
    middle_high := ?_
    selected_sites := ?_
    head_site := ?_
  },rfl⟩
  · rw [hsource, hclock]
    exact D.sites_eq
  · rw [hsource]
    exact D.private_charges
  · rw [hsource, hclock]
    exact D.middle_high
  · intro i
    apply (mem_terminalSites_iff _ _ _).mpr
    refine ⟨?_, X.selected_admitted i⟩
    have := hpos i
    have := hbound i
    omega
  · apply (mem_terminalSites_iff _ _ _).mpr
    refine ⟨?_, X.head_admitted⟩
    have hlen : 3 ≤ (BrauerWordSteering.markedWord ([] :: gaps)).length := by
      simp only [BrauerWordSteering.markedWord, List.nil_append, List.length_append,
        List.length_cons, List.length_nil]
      omega
    omega

theorem enrich_private_panel {r q : ℕ} {p : Fin q → ℕ}
    [∀ j, Fact (p j).Prime] {S : Fin r → Set (Fin q)}
    {c : ℕ} {gaps : List (List Bool)} {clocks : Fin r → ℕ} {E H : ℕ}
    {privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ}
    (D : PrivateTerminalRealization (BrauerWordSteering.markedWord ([] :: gaps))
      (primeSquareModulus p) c E H privatePrime)
    (X : PrimePanelRealization p S c gaps clocks E D.exponent)
    (hmatch : X.toTerminalRealization = D.trajectory)
    (hpos : ∀ i, 1 < clocks i)
    (hbound : ∀ i, clocks i + 1 < (BrauerWordSteering.markedWord ([] :: gaps)).length)
    (hwE : (BrauerWordSteering.markedWord ([] :: gaps)).length ≤ E)
    (hp : ∀ z, (privatePrime z).Prime ∧ 29 < privatePrime z)
    (hinj : Function.Injective privatePrime) :
    Nonempty (PrivatePrimePanelRealization p S c gaps clocks E D.exponent H privatePrime) := by
  obtain ⟨Z,_⟩ := enrich_private_panel_eq D X hmatch hpos hbound hwE hp hinj
  exact ⟨Z⟩

def middleIndexOfSite (w : Word) (j : ℕ) (hj : j ∈ wordSites w) : MiddleIndex w :=
  ⟨⟨j + 1, completeMiddle_lt_length w (j + 1) ((mem_wordSites w j).mp hj)⟩,
    (mem_wordSites w j).mp hj⟩

/-- The literal unscaled integer charge at an actual terminal seam. -/
def terminalCharge (n j : ℕ) (a : Fin 4) : ℚ :=
  (middleCharge a ((Collatz.shortcutStep^[j + 1]) n : ℤ) : ℚ)

/-- Actual normalized rational valuations, indexed by every site of the
complete first-hit product rather than by an auxiliary word index. -/
def TerminalPrivateValuations (n t : ℕ) : Prop :=
  ∀ j ∈ BrauerSpectrumSupport.terminalSites n t, ∀ a : Fin 4,
    ∃ q : ℕ, q.Prime ∧ 29 < q ∧ padicValRat q (terminalCharge n j a) = 1 ∧
      ∀ j' ∈ BrauerSpectrumSupport.terminalSites n t, ∀ b : Fin 4,
        (j', b) ≠ (j, a) → padicValRat q (terminalCharge n j' b) = 0

theorem PrivatePrimePanelRealization.terminal_private_valuations
    {r q : ℕ} {p : Fin q → ℕ} [∀ j, Fact (p j).Prime]
    {S : Fin r → Set (Fin q)} {c : ℕ} {gaps : List (List Bool)}
    {clocks : Fin r → ℕ} {E s H : ℕ}
    {privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ}
    (D : PrivatePrimePanelRealization p S c gaps clocks E s H privatePrime) :
    TerminalPrivateValuations D.source (D.clock + s) := by
  intro j hj a
  let w := BrauerWordSteering.markedWord ([] :: gaps)
  have hjw : j ∈ wordSites w := by rw [← D.sites_eq]; exact hj
  let z : ChargeIndex w := (middleIndexOfSite w j hjw, a)
  obtain ⟨hv, hother⟩ := D.private_charges.valuations (fun z => (D.private_primes z).1) z
  refine ⟨privatePrime z, (D.private_primes z).1, (D.private_primes z).2, ?_, ?_⟩
  · simpa only [chargeValue, z, middleIndexOfSite, terminalCharge] using hv
  · intro j' hj' b hne
    have hjw' : j' ∈ wordSites w := by rw [← D.sites_eq]; exact hj'
    let z' : ChargeIndex w := (middleIndexOfSite w j' hjw', b)
    have hzz : z' ≠ z := by
      intro h
      have ht := congrArg (fun z : ChargeIndex w => z.1.val.val) h
      have hab := congrArg (fun z : ChargeIndex w => z.2) h
      have hjj : j' = j := by dsimp [z, z', middleIndexOfSite] at ht; omega
      exact hne (Prod.ext hjj hab)
    simpa only [chargeValue, z', middleIndexOfSite, terminalCharge] using hother z' hzz

theorem PrivatePrimePanelRealization.site_count_le
    {r q : ℕ} {p : Fin q → ℕ} [∀ j, Fact (p j).Prime]
    {S : Fin r → Set (Fin q)} {c : ℕ} {gaps : List (List Bool)}
    {clocks : Fin r → ℕ} {E s H : ℕ}
    {privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ}
    (D : PrivatePrimePanelRealization p S c gaps clocks E s H privatePrime) :
    (BrauerSpectrumSupport.terminalSites D.source (D.clock + s)).card ≤
      (BrauerWordSteering.markedWord ([] :: gaps)).length := by
  rw [D.sites_eq]
  exact wordSites_card_le _

/-- The entire prime panel, actual parity prefix, private charge primes and
site-count bound are fixed before the requested height.  Every later
realization has both the original local rank witness and all private primes
on its complete first-hit seam set. -/
theorem prime_panel_private_terminal_family {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (hinj : Function.Injective p)
    (hlarge : ∀ j, 29 < p j) (hsplit : ∀ j, p j % 3 = 1)
    (S : Fin r → Set (Fin q)) :
    ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ,
      ∃ privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ,
      ∃ E : ℕ, StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
        (∀ i, clocks i + 1 < (BrauerWordSteering.markedWord ([] :: gaps)).length) ∧
        (BrauerWordSteering.markedWord ([] :: gaps)).length ≤ E ∧
        ∀ H : ℕ, ∃ s : ℕ,
          Nonempty (PrivatePrimePanelRealization p S c gaps clocks E s H privatePrime) := by
  obtain ⟨c, gaps, clocks, hclocks, hpos, hbound, _, hbuild⟩ :=
    prime_panel_steering_plan p hinj hlarge hsplit S
  obtain ⟨privatePrime, hprivate_inj, hprivate_prime, E, hwE, hfamily⟩ :=
    private_ending_false_terminal_family (BrauerWordSteering.markedWord ([] :: gaps))
      (markedWord_ending_false gaps) (primeSquareModulus p) c
      (primeSquareModulus_ne_zero p (fun _ => Fact.out))
      (primeSquareModulus_coprime_two p (fun _ => Fact.out) hlarge)
  refine ⟨c, gaps, clocks, privatePrime, E, hclocks, hpos, hbound, hwE, ?_⟩
  intro H
  obtain ⟨D⟩ := hfamily H
  obtain ⟨X, hmatch⟩ := hbuild E D.exponent D.trajectory
  exact ⟨D.exponent, enrich_private_panel D X hmatch hpos hbound hwE
    hprivate_prime hprivate_inj⟩

/-- Number-field prime supply, diagonal-or-general residue steering, all-site
private CRT, and a quiet terminal connector are actual proved constructions.
For the diagonal panel take `q = r` and `S i = {i}`. -/
theorem number_field_private_panel_terminal_family (L : Type*) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (ζ : L) (hζ : IsPrimitiveRoot ζ 3)
    (r q : ℕ) (S : Fin r → Set (Fin q)) :
    ∃ (p : Fin q → ℕ) (hp : ∀ j, (p j).Prime), Function.Injective p ∧
      (∀ j, 29 < p j ∧ p j % 3 = 1 ∧
        (letI : Fact (p j).Prime := ⟨hp j⟩; Nonempty (L →ₐ[ℚ] ℚ_[p j]))) ∧
      (letI : ∀ j, Fact (p j).Prime := fun j => ⟨hp j⟩
       ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ,
         ∃ privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ,
         ∃ E : ℕ, StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
           (∀ i, clocks i + 1 < (BrauerWordSteering.markedWord ([] :: gaps)).length) ∧
           (BrauerWordSteering.markedWord ([] :: gaps)).length ≤ E ∧
           ∀ H : ℕ, ∃ s : ℕ,
             Nonempty (PrivatePrimePanelRealization p S c gaps clocks E s H privatePrime)) := by
  obtain ⟨p, hp, hinj, hgood⟩ := BrauerPrimeSupply.exists_prime_panel L ζ hζ q
  let : ∀ j, Fact (p j).Prime := fun j => ⟨hp j⟩
  exact ⟨p, hp, hinj, hgood,
    prime_panel_private_terminal_family p hinj (fun j => (hgood j).1)
      (fun j => (hgood j).2.1) S⟩

end

end Langlands.BrauerPrivateTrajectory
