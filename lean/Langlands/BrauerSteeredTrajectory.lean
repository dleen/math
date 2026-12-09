import Langlands.BrauerTerminalClock
import Langlands.BrauerResidueDesign
import Langlands.BrauerWordSteering
import Langlands.BrauerPrimeSupply
import Langlands.CubicLocalObstruction

/-!
# Steered finite residue panels on complete terminating trajectories

The parity word, selected clocks, starting prime-square residues and terminal
clock refer to one actual ordinary-shortcut orbit.  The uniform connector
bound is independent of the terminal power of two.
-/

namespace Langlands.BrauerSteeredTrajectory

open Collatz.SeamAffineWord
open Langlands.BrauerTerminalClock
open Langlands.BrauerWordSteering

/-- The integer admissibility predicate is precisely the actual natural
parity word, with the original chronological ordering. -/
theorem admissible_iff_inCylinder (w : Word) (n : ℕ) :
    Admissible w (n : ℤ) ↔ Collatz.FirstReturn.InCylinder w n := by
  rw [admissible_iff_actualWord, Dynamics.itinerary_eq_integer_word]
  rfl

theorem exists_admitted_natural (w : Word) : ∃ n : ℕ, Admissible w (n : ℤ) := by
  obtain ⟨n, hn⟩ := Collatz.FirstReturn.exists_lift w
  exact ⟨n, (admissible_iff_inCylinder w n).mpr hn⟩

/-- Every prescribed finite word occurs in every odd residue class on a
uniformly bounded family reaching powers of two. -/
theorem word_in_class_terminal_family (M : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) (w : Word) (c : ℕ) :
    ∃ E : ℕ, ∀ s : ℕ, ∃ n t : ℕ,
      0 < n ∧ t ≤ E ∧ (Collatz.shortcutStep^[t]) n = 2 ^ s ∧
      (Collatz.shortcutStep^[t + s]) n = 1 ∧ Admissible w (n : ℤ) ∧
      Nat.ModEq M n c ∧
      ∀ j : ℕ, Admissible [true, true, false]
        ((Collatz.shortcutStep^[j]) n : ℤ) →
        j < t ∧ j < E ∧ 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j + 1]) n := by
  obtain ⟨a, ha⟩ := exists_admitted_natural w
  have hpair : Set.Pairwise (↑({()} : Finset Unit) : Set Unit)
      (fun (_ _) => Nat.Coprime M M) := by
    intro i _ j _ hij
    exact (hij (Subsingleton.elim i j)).elim
  obtain ⟨E, hE⟩ := finite_word_panel_terminating_realization ({()} : Finset Unit)
    (fun _ => M) (fun _ => c) (fun _ _ => hM) hpair w a ha
    (by simpa using hodd.pow_left w.length)
  refine ⟨E, ?_⟩
  intro s
  obtain ⟨n, t, hn, ht, hhit, hterm, hw, hpanel, hseams⟩ := hE s
  exact ⟨n, t, hn, ht, hhit, hterm, hw, hpanel () (by simp), hseams⟩

theorem iterate_power_two_before (s j : ℕ) (hj : j ≤ s) :
    (Collatz.shortcutStep^[j]) (2 ^ s) = 2 ^ (s - j) := by
  have hpow : 2 ^ s = 2 ^ j * 2 ^ (s - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hpow, Collatz.shortcutStep_iterate_pow_two_mul]

/-- At a sufficiently high endpoint, the displayed terminal cut is the
literal first hit of `1`, not a later observation in the unit cycle. -/
theorem first_hit_of_bounded_power_two_hit (n s t E : ℕ) (ht : t ≤ E)
    (hhit : (Collatz.shortcutStep^[t]) n = 2 ^ s) (hs : E + 1 ≤ s) :
    (Collatz.shortcutStep^[t + s]) n = 1 ∧
      ∀ j < t + s, (Collatz.shortcutStep^[j]) n ≠ 1 := by
  refine ⟨terminating_of_power_two_hit n s t hhit, ?_⟩
  intro j hj
  by_cases hjt : j ≤ t
  · have hhigh := state_height_of_large_exponent n s t E 1 ht hhit hs j hjt
    norm_num only [pow_one] at hhigh
    omega
  · have htj : t ≤ j := by omega
    have hjs : j - t ≤ s := by omega
    have hstate : (Collatz.shortcutStep^[j]) n = 2 ^ (s - (j - t)) := by
      calc
        (Collatz.shortcutStep^[j]) n =
            (Collatz.shortcutStep^[j - t]) ((Collatz.shortcutStep^[t]) n) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel htj]
        _ = 2 ^ (s - (j - t)) := by rw [hhit, iterate_power_two_before s (j - t) hjs]
    have hhigh : 2 ≤ 2 ^ (s - (j - t)) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
        (by omega : 1 ≤ s - (j - t))
    rw [hstate]
    omega

/-- The CRT source class gives one and only one factor of `p` in `n+1`. -/
theorem source_prime_square_control (p n : ℕ) (hp : 1 < p)
    (hcong : Nat.ModEq (p ^ 2) n (p - 1)) :
    p ∣ n + 1 ∧ ¬ p ^ 2 ∣ n + 1 := by
  have hlt : p - 1 < p ^ 2 := by
    have : p - 1 < p := Nat.sub_lt (by omega) (by decide)
    nlinarith
  have hrem : n % p ^ 2 = p - 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hcong
  have hdiv := Nat.mod_add_div n (p ^ 2)
  rw [hrem] at hdiv
  have heq : n + 1 = p + p ^ 2 * (n / p ^ 2) := by omega
  refine ⟨?_, ?_⟩
  · refine ⟨1 + p * (n / p ^ 2), ?_⟩
    rw [heq]
    ring
  · intro h
    have hpp : p ^ 2 ∣ p := by
      have hd := Nat.dvd_sub h (dvd_mul_right (p ^ 2) (n / p ^ 2))
      simpa only [heq, Nat.add_sub_cancel_right] using hd
    have hle := Nat.le_of_dvd (by omega : 0 < p) hpp
    nlinarith

theorem head_first_step (n : ℕ) (hhead : Admissible [true, true, false] (n : ℤ)) :
    2 * Collatz.shortcutStep n = 3 * n + 1 := by
  have ho : Odd (n : ℤ) := of_decide_eq_true hhead.1
  have h := Collatz.DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
    (by norm_num) (by norm_num) (Int.not_even_iff_odd.mpr ho)
  change 2 * shortcut (n : ℤ) = 3 * (n : ℤ) + 1 at h
  rw [Seam.shortcut_natCast] at h
  exact_mod_cast h

/-- The initial literal seam has the required valuation-one numerator and
unit denominator at every prescribed prime-square source test. -/
theorem initial_middle_prime_square_control (p n : ℕ) (hp : p.Prime) (hp29 : 29 < p)
    (hcong : Nat.ModEq (p ^ 2) n (p - 1))
    (hhead : Admissible [true, true, false] (n : ℤ)) :
    p ∣ Collatz.shortcutStep n + 1 ∧
      ¬ p ^ 2 ∣ Collatz.shortcutStep n + 1 ∧
      ¬ p ∣ Collatz.shortcutStep n + 5 := by
  obtain ⟨hn, hn2⟩ := source_prime_square_control p n hp.one_lt hcong
  have hstep := head_first_step n hhead
  have heq : 2 * (Collatz.shortcutStep n + 1) = 3 * (n + 1) := by omega
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hmid : p ∣ Collatz.shortcutStep n + 1 := by
    have h := dvd_mul_of_dvd_right hn 3
    rw [← heq] at h
    exact (hp.dvd_mul.mp h).resolve_left hp2
  refine ⟨hmid, ?_, ?_⟩
  · intro h
    have h3 : p ^ 2 ∣ 3 * (n + 1) := by
      rw [← heq]
      exact dvd_mul_of_dvd_right h 2
    have hcop : Nat.Coprime (p ^ 2) 3 :=
      ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_left 2
    exact hn2 (hcop.dvd_of_dvd_mul_left h3)
  · intro h
    have hd : p ∣ 4 := by
      have hd := Nat.dvd_sub h hmid
      simpa only [show Collatz.shortcutStep n + 5 -
        (Collatz.shortcutStep n + 1) = 4 by omega] using hd
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega)) hd

theorem initial_middle_A_valuation (p n : ℕ) (hp : p.Prime) (hp29 : 29 < p)
    (hcong : Nat.ModEq (p ^ 2) n (p - 1))
    (hhead : Admissible [true, true, false] (n : ℤ)) :
    padicValRat p (BrauerReturn.middleA (Collatz.shortcutStep n : ℚ)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hnum, hnum2, hden⟩ :=
    initial_middle_prime_square_control p n hp hp29 hcong hhead
  have hnumne : Collatz.shortcutStep n + 1 ≠ 0 := by omega
  have hpne1 : p ≠ 1 := (Fact.out : Nat.Prime p).ne_one
  have hval : multiplicity p (Collatz.shortcutStep n + 1) = 1 := by
    have hlow := one_le_multiplicity_of_dvd hnumne hnum
    have hhigh : ¬ 2 ≤ multiplicity p (Collatz.shortcutStep n + 1) := by
      intro h
      exact hnum2 ((Nat.pow_dvd_iff_le_multiplicity hpne1 hnumne).mpr h)
    omega
  have hdenval : multiplicity p (Collatz.shortcutStep n + 5) = 0 :=
    multiplicity_eq_zero_of_not_dvd hden
  unfold BrauerReturn.middleA
  rw [show (Collatz.shortcutStep n : ℚ) + 1 = ((Collatz.shortcutStep n + 1 : ℕ) : ℚ)
      by push_cast; rfl,
    show (Collatz.shortcutStep n : ℚ) + 5 = ((Collatz.shortcutStep n + 5 : ℕ) : ℚ)
      by push_cast; rfl,
    padicValRat.div (by positivity) (by positivity), padicValRat.of_nat,
    padicValRat.of_nat, hval, hdenval]
  norm_num

theorem initial_middle_A_padic_valuation (p n : ℕ) [Fact p.Prime] (hp29 : 29 < p)
    (hcong : Nat.ModEq (p ^ 2) n (p - 1))
    (hhead : Admissible [true, true, false] (n : ℤ)) :
    (BrauerReturn.middleA (Collatz.shortcutStep n : ℚ_[p])).valuation = 1 := by
  have hcast : ((BrauerReturn.middleA (Collatz.shortcutStep n : ℚ) : ℚ) : ℚ_[p]) =
      BrauerReturn.middleA (Collatz.shortcutStep n : ℚ_[p]) := by
    simp [BrauerReturn.middleA]
  rw [← hcast]
  change Padic.valuation (((BrauerReturn.middleA (Collatz.shortcutStep n : ℚ) : ℚ)) : ℚ_[p]) = 1
  rw [Padic.valuation_ratCast]
  exact initial_middle_A_valuation p n Fact.out hp29 hcong hhead

def primeSquareModulus {ι : Type*} [Fintype ι] (p : ι → ℕ) : ℕ :=
  ∏ i, p i ^ 2

theorem primeSquareModulus_ne_zero {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) : primeSquareModulus p ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 2 (hp i).ne_zero)

theorem primeSquareModulus_coprime_two {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, 29 < p i) :
    Nat.Coprime 2 (primeSquareModulus p) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  exact ((Nat.coprime_primes (by decide : Nat.Prime 2) (hp i)).mpr
    (by have h := hlarge i; omega)).pow_right 2

theorem primeSquareModulus_coprime_three {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hlarge : ∀ i, 29 < p i) :
    Nat.Coprime 3 (primeSquareModulus p) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  exact ((Nat.coprime_primes (by decide : Nat.Prime 3) (hp i)).mpr
    (by have h := hlarge i; omega)).pow_right 2

theorem prime_square_source_class {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ c : ℕ, ∀ n : ℕ, Nat.ModEq (primeSquareModulus p) n c →
      ∀ i, Nat.ModEq (p i ^ 2) n (p i - 1) := by
  classical
  have hpair : Set.Pairwise (Set.univ : Set ι)
      (fun i j => Nat.Coprime (p i ^ 2) (p j ^ 2)) := by
    intro i _ j _ hij
    exact (((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow_left 2).pow_right 2
  let c := Nat.chineseRemainderOfFinset (fun i => p i - 1) (fun i => p i ^ 2)
    Finset.univ (fun i _ => pow_ne_zero 2 (hp i).ne_zero)
    (by simpa only [Finset.coe_univ] using hpair)
  refine ⟨c, ?_⟩
  intro n hn i
  have hdvd : p i ^ 2 ∣ primeSquareModulus p :=
    Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_univ i)
  exact (hn.of_dvd hdvd).trans (c.prop i (Finset.mem_univ i))

theorem markedMiddles_length (m : ℕ) (gaps : List (List Bool)) (z : ZMod m) :
    (markedMiddles m gaps z).length = gaps.length := by
  induction gaps generalizing z with
  | nil => rfl
  | cons w ws ih => simp [markedMiddles, ih]

theorem markOffsets_length (gaps : List (List Bool)) :
    (markOffsets gaps).length = gaps.length := by
  induction gaps with
  | nil => rfl
  | cons w ws ih => simp [markOffsets, ih]

theorem markOffsets_pos (gaps : List (List Bool)) (o : ℕ) (ho : o ∈ markOffsets gaps) :
    0 < o := by
  induction gaps generalizing o with
  | nil => simp [markOffsets] at ho
  | cons w ws ih =>
      simp only [markOffsets, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih j hj
        omega

theorem markOffsets_bound (gaps : List (List Bool)) (o : ℕ)
    (ho : o ∈ markOffsets gaps) : o + 1 < (markedWord gaps).length := by
  induction gaps generalizing o with
  | nil => simp [markOffsets] at ho
  | cons w ws ih =>
      have hlen : (markedWord (w :: ws)).length =
          w.length + 3 + (markedWord ws).length := by simp [markedWord]; omega
      rw [hlen]
      simp only [markOffsets, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · omega
      · have := ih j hj
        omega

theorem markOffsets_ordered (gaps : List (List Bool)) :
    (markOffsets gaps).Pairwise (· < ·) := by
  induction gaps with
  | nil => exact .nil
  | cons w ws ih =>
      rw [markOffsets, List.pairwise_cons]
      constructor
      · intro o ho
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
        have := markOffsets_pos ws j hj
        omega
      · simpa only [List.pairwise_map, add_lt_add_iff_left] using ih

/-- Every selected offset really is the middle of an admitted `110`
subword, at exactly one departure before its displayed clock. -/
theorem selected_seam_admitted (gaps : List (List Bool)) (n : ℤ)
    (hw : Admissible (markedWord gaps) n) (o : ℕ) (ho : o ∈ markOffsets gaps) :
    Admissible [true, true, false] ((shortcut^[o - 1]) n) := by
  induction gaps generalizing n o with
  | nil => simp [markOffsets] at ho
  | cons w ws ih =>
      have hword : Admissible (w ++ ([true, true, false] ++ markedWord ws)) n := by
        simpa only [markedWord, List.append_assoc] using hw
      obtain ⟨_, hword'⟩ := (admissible_append_iff w _ n).mp hword
      obtain ⟨hmarker, hafter⟩ :=
        (admissible_append_iff [true, true, false] _ ((shortcut^[w.length]) n)).mp hword'
      change Admissible (markedWord ws) ((shortcut^[3]) ((shortcut^[w.length]) n)) at hafter
      have hcombine : (shortcut^[3]) ((shortcut^[w.length]) n) =
          (shortcut^[w.length + 3]) n := by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      rw [hcombine] at hafter
      simp only [markOffsets, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · simpa using hmarker
      · have hjpos := markOffsets_pos ws j hj
        rw [show w.length + 3 + j - 1 = (j - 1) + (w.length + 3) by omega,
          Function.iterate_add_apply]
        exact ih _ hafter j hj

/-- A concrete terminal orbit, carrying its original admitted word and
source class.  All fields are proved by the construction below. -/
structure TerminalRealization (w : Word) (M c E s : ℕ) where
  source : ℕ
  clock : ℕ
  source_pos : 0 < source
  clock_le : clock ≤ E
  endpoint : (Collatz.shortcutStep^[clock]) source = 2 ^ s
  first_hit : (Collatz.shortcutStep^[clock + s]) source = 1 ∧
    ∀ j < clock + s, (Collatz.shortcutStep^[j]) source ≠ 1
  admitted : Admissible w (source : ℤ)
  residue : Nat.ModEq M source c
  seam_window : ∀ j : ℕ, Admissible [true, true, false]
    ((Collatz.shortcutStep^[j]) source : ℤ) →
    j < clock ∧ j < E ∧ 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j + 1]) source

theorem exists_terminal_realization (M : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) (w : Word) (c : ℕ) :
    ∃ E : ℕ, ∀ s : ℕ, E + 2 ≤ s → Nonempty (TerminalRealization w M c E s) := by
  obtain ⟨E, hE⟩ := word_in_class_terminal_family M hM hodd w c
  refine ⟨E, ?_⟩
  intro s hs
  obtain ⟨n, t, hn, ht, hhit, _, hw, hres, hseams⟩ := hE s
  exact ⟨⟨n, t, hn, ht, hhit,
    first_hit_of_bounded_power_two_hit n s t E ht hhit (by omega), hw, hres, hseams⟩⟩

/-- Arbitrary marked-middle residues occur at the literal selected clocks
of a complete terminating orbit beginning with a `110` head. -/
theorem steered_terminal_family (M : ℕ) [NeZero M]
    (h₂ : Nat.Coprime 2 M) (h₃ : Nat.Coprime 3 M)
    (c : ℕ) (targets : List (ZMod M)) :
    ∃ gaps : List (List Bool), ∃ E : ℕ, gaps.length = targets.length ∧
      ∀ s : ℕ, E + 2 ≤ s →
      ∃ D : TerminalRealization (markedWord ([] :: gaps)) M c E s,
        (markOffsets ([] :: gaps)).map
          (fun j => ((Collatz.shortcutStep^[j]) D.source : ZMod M)) =
          branch M true (c : ZMod M) :: targets := by
  obtain ⟨gaps, hgaps⟩ := prescribe_marked_middles h₂ h₃ targets
    (run M [true, true, false] (c : ZMod M))
  obtain ⟨E, hE⟩ := exists_terminal_realization M (NeZero.ne M) h₂
    (markedWord ([] :: gaps)) c
  refine ⟨gaps, E, ?_, ?_⟩
  · simpa only [markedMiddles_length] using congrArg List.length hgaps
  intro s hs
  obtain ⟨D⟩ := hE s hs
  refine ⟨D, ?_⟩
  have hw : Collatz.FirstReturn.parityWord D.source (markedWord ([] :: gaps)).length =
      markedWord ([] :: gaps) := (admissible_iff_inCylinder _ _).mp D.admitted
  have hactual := markedMiddles_eq_actual h₂ ([] :: gaps) D.source hw
  have hres : (D.source : ZMod M) = (c : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr D.residue
  rw [hres] at hactual
  rw [← hactual]
  change branch M true (c : ZMod M) :: markedMiddles M gaps
    (run M [true, true, false] (c : ZMod M)) = _
  rw [hgaps]

def clockFamily {r : ℕ} (K : List ℕ) (hlen : K.length = r) (i : Fin r) : ℕ :=
  K[i.val]'(by simpa only [hlen] using i.isLt)

theorem clockFamily_mem {r : ℕ} (K : List ℕ) (hlen : K.length = r) (i : Fin r) :
    clockFamily K hlen i ∈ K := List.getElem_mem _

theorem clockFamily_strict {r : ℕ} (K : List ℕ) (hlen : K.length = r)
    (hordered : K.Pairwise (· < ·)) : StrictMono (clockFamily K hlen) := by
  intro i j hij
  exact (List.pairwise_iff_getElem.mp hordered) i.val j.val
    (by simpa only [hlen] using i.isLt) (by simpa only [hlen] using j.isLt) hij

theorem clockFamily_map {α : Type*} {r : ℕ} (K : List ℕ) (hlen : K.length = r)
    (f : ℕ → α) (a : Fin r → α) (h : K.map f = List.ofFn a) (i : Fin r) :
    f (clockFamily K hlen i) = a i := by
  have hi : i.val < K.length := by simpa only [hlen] using i.isLt
  have h' := congrArg (fun l : List α => l[i.val]?) h
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    List.getElem?_ofFn, dif_pos i.isLt, clockFamily, Option.some.injEq] using h'

/-- The actual rational second charge has its expected integral local lift
whenever the original displayed denominator is nonzero modulo `p`. -/
theorem middleB_integral_residue (p x : ℕ) [Fact p.Prime]
    (hd : 3 * (x : ZMod p) + 1 ≠ 0) :
    ∃ a : ℤ_[p], (a : ℚ_[p]) = BrauerReturn.middleB (x : ℚ_[p]) ∧
      PadicInt.toZMod a = BrauerReturn.middleB (x : ZMod p) := by
  obtain ⟨a, ha, hres⟩ := CubicLocalObstruction.exists_integral_fraction_with_residue p
    ((2 * (x + 10) : ℕ) : ℤ_[p]) ((3 * x + 1 : ℕ) : ℤ_[p])
    (BrauerReturn.middleB (x : ZMod p))
    (by simpa only [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      map_add, map_mul, map_ofNat, map_one] using hd)
    (by
      simpa only [map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        map_add, map_mul, map_ofNat, map_one, BrauerReturn.middleB] using
        (div_mul_cancel₀ (2 * ((x : ZMod p) + 10)) hd).symm)
  refine ⟨a, ?_, hres⟩
  norm_num [BrauerReturn.middleB] at ha ⊢
  exact ha

/-- A finite residue matrix on actual selected middles of one complete
terminal trajectory.  The local entries are actual unit lifts in `ℚ_[p]`.
The subset `S i` specifies which columns of row `i` are noncubes. -/
structure PrimePanelRealization {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (S : Fin r → Set (Fin q))
    (c : ℕ) (gaps : List (List Bool)) (clocks : Fin r → ℕ) (E s : ℕ)
    extends TerminalRealization (markedWord ([] :: gaps)) (primeSquareModulus p) c E s where
  head_admitted : Admissible [true, true, false] (source : ℤ)
  selected_admitted : ∀ i, Admissible [true, true, false]
    ((Collatz.shortcutStep^[clocks i - 1]) source : ℤ)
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

/-- The fixed steering plan is chosen before a terminal orbit.  Its builder
adds the local residue panel to any supplied trajectory in the word and
source class, retaining that entire trajectory by literal projection equality. -/
theorem prime_panel_steering_plan {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (hinj : Function.Injective p)
    (hlarge : ∀ j, 29 < p j) (hsplit : ∀ j, p j % 3 = 1)
    (S : Fin r → Set (Fin q)) :
    ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ,
      StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
      (∀ i, clocks i + 1 < (markedWord ([] :: gaps)).length) ∧
      (∀ n, Nat.ModEq (primeSquareModulus p) n c →
        ∀ j, Nat.ModEq (p j ^ 2) n (p j - 1)) ∧
      ∀ E s, ∀ D : TerminalRealization (markedWord ([] :: gaps))
        (primeSquareModulus p) c E s,
        ∃ X : PrimePanelRealization p S c gaps clocks E s, X.toTerminalRealization = D := by
  classical
  let hp : ∀ j, (p j).Prime := fun _ => Fact.out
  let M := primeSquareModulus p
  let : NeZero M := ⟨primeSquareModulus_ne_zero p hp⟩
  obtain ⟨row, hden, hnoncube, hcube⟩ :=
    BrauerResidueDesign.finite_noncube_panel p hinj hlarge hsplit S
  obtain ⟨c, hc⟩ := prime_square_source_class p hp hinj
  have h₂ := primeSquareModulus_coprime_two p hp hlarge
  have h₃ := primeSquareModulus_coprime_three p hp hlarge
  obtain ⟨gaps, hgapsres⟩ := prescribe_marked_middles h₂ h₃
    (List.ofFn (fun i => (row i : ZMod M))) (run M [true, true, false] (c : ZMod M))
  have hgaps : gaps.length = r := by
    simpa only [markedMiddles_length, List.length_ofFn] using congrArg List.length hgapsres
  let K := (markOffsets gaps).map (fun j => 3 + j)
  have hK : K.length = r := by simp only [K, List.length_map, markOffsets_length, hgaps]
  let clocks := clockFamily K hK
  have hmem (i : Fin r) : clocks i ∈ K := clockFamily_mem K hK i
  have hclocks : StrictMono clocks := by
    apply clockFamily_strict K hK
    simpa only [K, List.pairwise_map, add_lt_add_iff_left] using markOffsets_ordered gaps
  have hpos (i : Fin r) : 1 < clocks i := by
    obtain ⟨j, hj, hj'⟩ := List.mem_map.mp (hmem i)
    have := markOffsets_pos gaps j hj
    omega
  have hfull (i : Fin r) : clocks i ∈ markOffsets ([] :: gaps) := by
    simpa only [markOffsets, List.length_nil, zero_add] using
      (List.mem_cons_of_mem 1 (hmem i))
  have hbound (i : Fin r) : clocks i + 1 < (markedWord ([] :: gaps)).length :=
    markOffsets_bound ([] :: gaps) (clocks i) (hfull i)
  refine ⟨c, gaps, clocks, hclocks, hpos, hbound, hc, ?_⟩
  intro E s D
  have hw : Collatz.FirstReturn.parityWord D.source (markedWord ([] :: gaps)).length =
      markedWord ([] :: gaps) := (admissible_iff_inCylinder _ _).mp D.admitted
  have hactual := markedMiddles_eq_actual h₂ ([] :: gaps) D.source hw
  have hres : (D.source : ZMod M) = (c : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr D.residue
  rw [hres] at hactual
  have htarget : markedMiddles M ([] :: gaps) (c : ZMod M) =
      branch M true (c : ZMod M) :: List.ofFn (fun i => (row i : ZMod M)) := by
    change branch M true (c : ZMod M) :: markedMiddles M gaps
      (run M [true, true, false] (c : ZMod M)) = _
    rw [hgapsres]
  rw [htarget] at hactual
  have hhead : Admissible [true, true, false] (D.source : ℤ) := by
    have h := selected_seam_admitted ([] :: gaps) (D.source : ℤ) D.admitted 1
      (by simp only [markOffsets, List.length_nil, zero_add, List.mem_cons, true_or])
    simpa using h
  have hselected (i : Fin r) : Admissible [true, true, false]
      ((Collatz.shortcutStep^[clocks i - 1]) D.source : ℤ) := by
    have h := selected_seam_admitted ([] :: gaps) (D.source : ℤ) D.admitted (clocks i) (hfull i)
    simpa only [Seam.shortcut_iterate_natCast] using h
  have htail : K.map (fun j => ((Collatz.shortcutStep^[j]) D.source : ZMod M)) =
      List.ofFn (fun i => (row i : ZMod M)) := by
    simpa only [markOffsets, List.length_nil, zero_add, List.map_cons, List.tail_cons,
      List.map_map, Function.comp_def, K] using (congrArg List.tail hactual).symm
  have hmiddleM (i : Fin r) :
      ((Collatz.shortcutStep^[clocks i]) D.source : ZMod M) = (row i : ZMod M) :=
    clockFamily_map K hK _ (fun i => (row i : ZMod M)) htail i
  have hmiddle (i : Fin r) (j : Fin q) :
      ((Collatz.shortcutStep^[clocks i]) D.source : ZMod (p j)) = (row i : ZMod (p j)) := by
    have hdvd : p j ∣ M := (dvd_pow_self (p j) (by decide : 2 ≠ 0)).trans
      (Finset.dvd_prod_of_mem (fun k => p k ^ 2) (Finset.mem_univ j))
    have h := congrArg (ZMod.castHom hdvd (ZMod (p j))) (hmiddleM i)
    simpa only [map_natCast] using h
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

/-- Every finite Boolean residue matrix is realized at fixed, strictly
ordered, literal clocks after the initial `110` on arbitrarily high complete
terminating trajectories. -/
theorem prime_panel_terminal_family {r q : ℕ} (p : Fin q → ℕ)
    [∀ j, Fact (p j).Prime] (hinj : Function.Injective p)
    (hlarge : ∀ j, 29 < p j) (hsplit : ∀ j, p j % 3 = 1)
    (S : Fin r → Set (Fin q)) :
    ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ, ∃ E : ℕ,
      StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
      ∀ s : ℕ, E + 2 ≤ s →
        Nonempty (PrimePanelRealization p S c gaps clocks E s) := by
  obtain ⟨c, gaps, clocks, hclocks, hpos, _, _, hbuild⟩ :=
    prime_panel_steering_plan p hinj hlarge hsplit S
  obtain ⟨E, hE⟩ := exists_terminal_realization (primeSquareModulus p)
    (primeSquareModulus_ne_zero p (fun _ => Fact.out))
    (primeSquareModulus_coprime_two p (fun _ => Fact.out) hlarge)
    (markedWord ([] :: gaps)) c
  refine ⟨c, gaps, clocks, E, hclocks, hpos, ?_⟩
  intro s hs
  obtain ⟨D⟩ := hE s hs
  obtain ⟨X, _⟩ := hbuild E s D
  exact ⟨X⟩

/-- The finite number-field prime supply and trajectory construction compose
without a residue-design, local-embedding or trajectory-realization premise. -/
theorem number_field_panel_terminal_family (L : Type*) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (ζ : L) (hζ : IsPrimitiveRoot ζ 3)
    (r q : ℕ) (S : Fin r → Set (Fin q)) :
    ∃ (p : Fin q → ℕ) (hp : ∀ j, (p j).Prime), Function.Injective p ∧
      (∀ j, 29 < p j ∧ p j % 3 = 1 ∧
        (letI : Fact (p j).Prime := ⟨hp j⟩; Nonempty (L →ₐ[ℚ] ℚ_[p j]))) ∧
      (letI : ∀ j, Fact (p j).Prime := fun j => ⟨hp j⟩
       ∃ c : ℕ, ∃ gaps : List (List Bool), ∃ clocks : Fin r → ℕ, ∃ E : ℕ,
         StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧
         ∀ s : ℕ, E + 2 ≤ s →
           Nonempty (PrimePanelRealization p S c gaps clocks E s)) := by
  obtain ⟨p, hp, hinj, hgood⟩ := BrauerPrimeSupply.exists_prime_panel L ζ hζ q
  let : ∀ j, Fact (p j).Prime := fun j => ⟨hp j⟩
  exact ⟨p, hp, hinj, hgood,
    prime_panel_terminal_family p hinj (fun j => (hgood j).1)
      (fun j => (hgood j).2.1) S⟩

theorem PrimePanelRealization.selected_clock_le {r q : ℕ} {p : Fin q → ℕ}
    [∀ j, Fact (p j).Prime] {S : Fin r → Set (Fin q)} {c E s : ℕ}
    {gaps : List (List Bool)} {clocks : Fin r → ℕ}
    (D : PrimePanelRealization p S c gaps clocks E s)
    (hpos : ∀ i, 0 < clocks i) (i : Fin r) : clocks i ≤ D.clock := by
  have h := (D.seam_window (clocks i - 1) (D.selected_admitted i)).1
  have := hpos i
  omega

theorem PrimePanelRealization.selected_high {r q : ℕ} {p : Fin q → ℕ}
    [∀ j, Fact (p j).Prime] {S : Fin r → Set (Fin q)} {c E s H : ℕ}
    {gaps : List (List Bool)} {clocks : Fin r → ℕ}
    (D : PrimePanelRealization p S c gaps clocks E s)
    (hpos : ∀ i, 0 < clocks i) (hs : E + H ≤ s) (i : Fin r) :
    2 ^ H ≤ (Collatz.shortcutStep^[clocks i]) D.source :=
  state_height_of_large_exponent D.source s D.clock E H D.clock_le D.endpoint hs
    (clocks i) (D.selected_clock_le hpos i)

/-- The diagonal specialization in the local-prime / selected-time index
order used by the common-slot nonsplitting theorem. -/
theorem PrimePanelRealization.diagonal_local_lifts {r : ℕ} {p : Fin r → ℕ}
    [∀ i, Fact (p i).Prime] {c E s : ℕ} {gaps : List (List Bool)} {clocks : Fin r → ℕ}
    (D : PrimePanelRealization p (fun i => ({i} : Set (Fin r))) c gaps clocks E s) :
    ∃ u : (i : Fin r) → Fin r → ℤ_[p i],
      (∀ i j, IsUnit (u i j)) ∧
      (∀ i j, (u i j : ℚ_[p i]) =
        BrauerReturn.middleB ((Collatz.shortcutStep^[clocks j]) D.source : ℚ_[p i])) ∧
      (∀ i, BrauerResidueDesign.Noncube (PadicInt.toZMod (u i i))) ∧
      ∀ i j, i ≠ j → PadicInt.toZMod (u i j) = 1 := by
  classical
  choose u hu hval hres using fun i j => D.local_B j i
  refine ⟨u, hu, hval, ?_, ?_⟩
  · intro i
    rw [hres]
    exact D.noncube_entries i i (Set.mem_singleton i)
  · intro i j hij
    rw [hres]
    exact D.cube_entries j i (by simpa only [Set.mem_singleton_iff] using hij)

end Langlands.BrauerSteeredTrajectory

#print axioms Langlands.BrauerSteeredTrajectory.prime_panel_terminal_family
#print axioms Langlands.BrauerSteeredTrajectory.prime_panel_steering_plan
#print axioms Langlands.BrauerSteeredTrajectory.number_field_panel_terminal_family
#print axioms Langlands.BrauerSteeredTrajectory.PrimePanelRealization.diagonal_local_lifts
