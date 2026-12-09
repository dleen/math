import Langlands.BrauerTerminalClock

/-!
# Quiet terminal connectors

The proof has four steps.

1. The existing Crandall theorem supplies one terminating word `u` in the
   desired source class modulo an odd positive `M`.  Put
   `d = M * 3 ^ oddCount u` and choose the positive Euler period `P = φ(d)`.
2. Inserting `P` even departures after each odd departure preserves `Q`
   exactly and both affine coefficients `P_word,C` modulo `d`.  Replacing
   the endpoint `1` by `2 ^ (P * (k+1))` therefore gives an integral source
   `a + M*q`.  The exact integer cylinder theorem enforces its actual word;
   positivity follows because the shortcut preserves nonpositive integers.
3. Every odd departure in the padded word is followed by an even departure.
   There are no `110` seams there or after the power-of-two endpoint.
4. An arbitrary fixed prefix is glued to this connector by its endpoint
   class modulo `M * 3 ^ oddCount prefix`.  If the prefix ends in `false`,
   every seam lies wholly inside it.  The preterminal clock is independent
   of `k`, so the elementary shortcut upper bound makes all its states high.
-/

namespace Langlands.QuietTerminalConnector

open Collatz.SeamAffineWord
open Langlands.BrauerTerminalClock

/-- Insert `P` even departures after every odd departure. -/
def pad (P : ℕ) : Word → Word
  | [] => []
  | false :: u => false :: pad P u
  | true :: u => true :: (List.replicate P false ++ pad P u)

@[simp] theorem oddCount_zeroes (k : ℕ) : oddCount (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, oddCount, Collatz.FirstReturn.ones] using ih

@[simp] theorem wordQ_zeroes (k : ℕ) : wordQ (List.replicate k false) = 1 := by
  simp [wordQ]

@[simp] theorem oddCount_pad (P : ℕ) (u : Word) : oddCount (pad P u) = oddCount u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
      change Collatz.FirstReturn.ones (pad P u) = Collatz.FirstReturn.ones u at ih
      cases b
      · simpa only [pad, oddCount, Collatz.FirstReturn.ones_cons_false] using ih
      · have hz : Collatz.FirstReturn.ones (List.replicate P false) = 0 :=
          oddCount_zeroes P
        simpa only [pad, oddCount, Collatz.FirstReturn.ones_cons_true,
          Collatz.FirstReturn.ones_append, hz, zero_add] using congrArg (1 + ·) ih

@[simp] theorem wordQ_pad (P : ℕ) (u : Word) : wordQ (pad P u) = wordQ u := by
  simp [wordQ]

theorem wordP_pad_true (P : ℕ) (u : Word) :
    wordP (pad P (true :: u)) = 2 ^ (P + 1) * wordP (pad P u) := by
  simp [wordP, pad, pow_add]
  ring

theorem wordC_pad_true (P : ℕ) (u : Word) :
    wordC (pad P (true :: u)) = wordQ u + 2 ^ (P + 1) * wordC (pad P u) := by
  simp only [pad, wordC, wordQ_append, wordC_append, wordQ_zeroes, wordQ_pad,
    C_all_even, mul_zero, one_mul, if_true]
  simp only [wordP, List.length_replicate, pow_succ]
  ring

/-- Padding changes neither affine coefficient modulo an Euler period. -/
theorem pad_coefficients_mod (P d : ℕ) (hP : (2 : ZMod d) ^ P = 1) (u : Word) :
    (wordP (pad P u) : ZMod d) = (wordP u : ZMod d) ∧
      (wordC (pad P u) : ZMod d) = (wordC u : ZMod d) := by
  induction u with
  | nil => simp [pad]
  | cons b u ih =>
      cases b
      · simpa only [pad, wordP_cons, wordC, Bool.false_eq_true, if_false,
          zero_add, Int.cast_mul, Int.cast_ofNat] using
          And.intro (congrArg ((2 : ZMod d) * ·) ih.1)
            (congrArg ((2 : ZMod d) * ·) ih.2)
      · constructor
        · rw [wordP_pad_true, wordP_cons]
          simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ, hP,
            one_mul, ih.1]
        · rw [wordC_pad_true]
          simp only [wordC, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
            pow_succ, hP, one_mul, ih.2, if_true]

/-- The integer shortcut cannot escape from the nonpositive integers. -/
theorem shortcut_nonpos {n : ℤ} (hn : n ≤ 0) : shortcut n ≤ 0 := by
  by_cases he : Even n
  · have hs := Collatz.DReflection.two_mul_U_of_even (a := 3) (d := 1) he
    change 2 * shortcut n = n at hs
    omega
  · have hs := Collatz.DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
      (by norm_num) (by norm_num) he
    change 2 * shortcut n = 3 * n + 1 at hs
    have ho := Int.not_even_iff_odd.mp he
    rw [Int.odd_iff] at ho
    omega

theorem source_pos_of_endpoint_pos (u : Word) (n : ℤ)
    (hn : 0 < (shortcut^[u.length]) n) : 0 < n := by
  by_contra h
  have hnonpos : ∀ k : ℕ, (shortcut^[k]) n ≤ 0 := by
    intro k
    induction k with
    | zero => simpa using (show n ≤ 0 by omega)
    | succ k ih => simpa only [Function.iterate_succ_apply'] using shortcut_nonpos ih
  exact (not_lt_of_ge (hnonpos u.length)) hn

/-- An integral endpoint equation forces the actual parity word, and a
positive endpoint forces a positive source. -/
theorem actual_of_endpoint_equation (u : Word) (n y : ℤ) (hy : 0 < y)
    (heq : wordQ u * n + wordC u = wordP u * y) :
    0 < n ∧ Admissible u n ∧ (shortcut^[u.length]) n = y := by
  have ha : Admissible u n := (admissible_iff_dvd u n).mpr ⟨y, heq⟩
  have hend : (shortcut^[u.length]) n = y := by
    apply mul_left_cancel₀ (wordP_pos u).ne'
    exact (integer_affine u n ha).trans heq
  exact ⟨source_pos_of_endpoint_pos u n (hend ▸ hy), ha, hend⟩

/-- Changing a fixed word's endpoint in this class preserves its source
class and its actual parity itinerary. -/
theorem fixed_word_endpoint_lift (u : Word) (a : ℤ) (ha : Admissible u a)
    (M : ℕ) (y : ℤ) (hy : 0 < y)
    (hcong : (M : ℤ) * wordQ u ∣ y - (shortcut^[u.length]) a) :
    ∃ n : ℤ, 0 < n ∧ (M : ℤ) ∣ n - a ∧ Admissible u n ∧
      (shortcut^[u.length]) n = y := by
  obtain ⟨q, hq⟩ := hcong
  let n := a + wordP u * M * q
  have heq : wordQ u * n + wordC u = wordP u * y := by
    have hold := integer_affine u a ha
    dsimp [n]
    linear_combination -hold - wordP u * hq
  obtain ⟨hn, hu, hend⟩ := actual_of_endpoint_equation u n y hy heq
  exact ⟨n, hn, ⟨wordP u * q, by dsimp [n]; ring⟩, hu, hend⟩

/-- The single affine congruence needed to lift a padded terminating word. -/
theorem padded_endpoint_lift (u : Word) (a : ℤ) (ha : Admissible u a)
    (hend : (shortcut^[u.length]) a = 1) (M P : ℕ)
    (hP : (2 : ZMod (M * 3 ^ oddCount u)) ^ P = 1) (y : ℤ) (hy : 0 < y)
    (hycong : (y : ZMod (M * 3 ^ oddCount u)) = 1) :
    ∃ n : ℤ, 0 < n ∧ (M : ℤ) ∣ n - a ∧ Admissible (pad P u) n ∧
      (shortcut^[(pad P u).length]) n = y := by
  let d := M * 3 ^ oddCount u
  obtain ⟨hPP, hCP⟩ := pad_coefficients_mod P d hP u
  have hold : wordQ u * a + wordC u = wordP u := by
    simpa [hend] using (integer_affine u a ha).symm
  have hcast : ((wordQ u * a : ℤ) : ZMod d) =
      ((wordP (pad P u) * y - wordC (pad P u) : ℤ) : ZMod d) := by
    push_cast
    rw [hPP, hCP, hycong]
    have hc := congrArg (Int.cast : ℤ → ZMod d) hold
    push_cast at hc
    linear_combination hc
  have hd : (d : ℤ) ∣ wordP (pad P u) * y - wordC (pad P u) - wordQ u * a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).mp hcast
  obtain ⟨q, hq⟩ := hd
  let n := a + M * q
  have heq : wordQ (pad P u) * n + wordC (pad P u) = wordP (pad P u) * y := by
    rw [wordQ_pad]
    have hdq : (d : ℤ) = M * wordQ u := by simp [d, wordQ]
    rw [hdq] at hq
    dsimp [n]
    linear_combination -hq
  obtain ⟨hn, hu, hny⟩ := actual_of_endpoint_equation (pad P u) n y hy heq
  exact ⟨n, hn, ⟨q, by dsimp [n]; ring⟩, hu, hny⟩

/-- A word built from even departures and isolated odd-even pairs.  In
particular, every nonempty such word ends with an even departure. -/
inductive QuietWord : Word → Prop
  | nil : QuietWord []
  | even {u : Word} : QuietWord u → QuietWord (false :: u)
  | oddEven {u : Word} : QuietWord u → QuietWord (true :: false :: u)

theorem QuietWord.zeroes_append {u : Word} (hu : QuietWord u) (k : ℕ) :
    QuietWord (List.replicate k false ++ u) := by
  induction k with
  | zero => exact hu
  | succ k ih => simpa only [List.replicate_succ, List.cons_append] using QuietWord.even ih

theorem quiet_pad (P : ℕ) (hP : 0 < P) (u : Word) : QuietWord (pad P u) := by
  cases P with
  | zero => omega
  | succ P =>
      induction u with
      | nil => exact QuietWord.nil
      | cons b u ih =>
          cases b
          · exact QuietWord.even ih
          · simpa only [pad, List.replicate_succ, List.cons_append] using
              QuietWord.oddEven (ih.zeroes_append P)

/-- Consecutive odd departures are absent even across the word's endpoint. -/
theorem QuietWord.no11 {u : Word} (hu : QuietWord u) (a : ℤ)
    (ha : Admissible u a) :
    ∀ j < u.length, ¬ Admissible [true, true] ((shortcut^[j]) a) := by
  induction hu generalizing a with
  | nil => simp
  | even hu ih =>
      intro j hj hseam
      cases j with
      | zero =>
          have hbad : false = true := ha.1.symm.trans hseam.1
          cases hbad
      | succ j =>
          apply ih (shortcut a) ha.2 j (by simpa using hj)
          simpa only [Function.iterate_succ_apply] using hseam
  | oddEven hu ih =>
      intro j hj hseam
      cases j with
      | zero =>
          have hbad : false = true := ha.2.1.symm.trans hseam.2.1
          cases hbad
      | succ j =>
          cases j with
          | zero =>
              have hbad : false = true := ha.2.1.symm.trans hseam.1
              cases hbad
          | succ j =>
              apply ih (shortcut (shortcut a)) ha.2.2 j (by simpa using hj)
              simpa only [Function.iterate_succ_apply] using hseam

theorem QuietWord.no110 {u : Word} (hu : QuietWord u) (a : ℤ)
    (ha : Admissible u a) (j : ℕ) (hj : j < u.length) :
    ¬ Admissible [true, true, false] ((shortcut^[j]) a) := by
  intro h
  exact hu.no11 a ha j hj ⟨h.1, h.2.1, trivial⟩

/-- Every odd-modulus residue class has a fixed-length quiet connector to
arbitrarily high powers of two.  The exponent lies in one positive period;
the connector length is independent of that exponent. -/
theorem quiet_residue_terminal_family (M : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) (a : ℤ) :
    ∃ P E : ℕ, 0 < P ∧ ∀ k : ℕ, ∃ n : ℕ,
      0 < n ∧ (Collatz.shortcutStep^[E]) n = 2 ^ (P * (k + 1)) ∧
      (M : ℤ) ∣ (n : ℤ) - a ∧
      (∀ j : ℕ, ¬ Admissible [true, true, false]
        ((Collatz.shortcutStep^[j]) n : ℤ)) ∧
      ∀ j ≤ E, 2 ^ (P * (k + 1)) ≤ 2 ^ E * (Collatz.shortcutStep^[j]) n := by
  obtain ⟨a₀, ha₀⟩ := (Seam.terminating_residue_infinite M hM a).nonempty
  obtain ⟨T, hT⟩ := ha₀.1
  have hU : Collatz.CrandallTree.U 3 = Collatz.shortcutStep :=
    funext Seam.crandall_eq_shortcut
  rw [hU] at hT
  let u := Collatz.FirstReturn.parityWord a₀ T
  have hu : Admissible u (a₀ : ℤ) := Dynamics.itinerary_admitted a₀ T
  have hlen : u.length = T := Dynamics.length_itinerary a₀ T
  have hend : (shortcut^[u.length]) (a₀ : ℤ) = 1 := by
    rw [hlen, Seam.shortcut_iterate_natCast, hT]
    rfl
  let d := M * 3 ^ oddCount u
  have hd : 0 < d := Nat.mul_pos (Nat.pos_of_ne_zero hM) (by positivity)
  have hcop : Nat.Coprime 2 d := by
    apply Nat.coprime_two_left.mpr
    exact (Nat.coprime_two_left.mp hodd).mul ((by decide : Odd (3 : ℕ)).pow)
  let P := d.totient
  have hPpos : 0 < P := Nat.totient_pos.mpr hd
  have hP : (2 : ZMod d) ^ P = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ P) 1 d).mpr
      (Nat.ModEq.pow_totient hcop)
    simpa using h
  let E := (pad P u).length
  refine ⟨P, E, hPpos, ?_⟩
  intro k
  let s := P * (k + 1)
  have hs : (Int.cast ((2 : ℤ) ^ s) : ZMod d) = 1 := by
    simp only [Int.cast_pow, Int.cast_ofNat, s, pow_mul, hP, one_pow]
  obtain ⟨x, hx, hxa₀, hxword, hxend⟩ :=
    padded_endpoint_lift u a₀ hu hend M P hP ((2 : ℤ) ^ s) (by positivity) hs
  let n := x.toNat
  have hnx : (n : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hn : 0 < n := by exact_mod_cast (show (0 : ℤ) < n by simpa [hnx] using hx)
  have hword : Admissible (pad P u) (n : ℤ) := by simpa [hnx] using hxword
  have hhit : (Collatz.shortcutStep^[E]) n = 2 ^ s := by
    have hh : (shortcut^[E]) (n : ℤ) = (2 : ℤ) ^ s := by simpa [hnx] using hxend
    rw [Seam.shortcut_iterate_natCast] at hh
    exact_mod_cast hh
  have hna : (M : ℤ) ∣ (n : ℤ) - a := by
    have h := dvd_add hxa₀ ha₀.2
    simpa only [sub_add_sub_cancel, hnx] using h
  refine ⟨n, hn, hhit, hna, ?_, ?_⟩
  · intro j
    by_cases hj : j < E
    · have h := (quiet_pad P hPpos u).no110 (n : ℤ) hword j hj
      rwa [Seam.shortcut_iterate_natCast] at h
    · exact no_110_after_power_two_hit n s E hhit j (by omega)
  · exact high_states_of_bounded_hit n s E E le_rfl hhit

/-- A prescribed actual prefix can be glued to a quiet connector by imposing
one odd residue class on the connector's source.  The whole preterminal
clock is fixed, all later seams are absent, and every state below that clock
becomes high together. -/
theorem prefix_quiet_terminal_family (M : ℕ) (hM : M ≠ 0)
    (hodd : Nat.Coprime 2 M) (w : Word) (a : ℤ) (ha : Admissible w a) :
    ∃ P E : ℕ, 0 < P ∧ w.length ≤ E ∧ ∀ k : ℕ, ∃ n : ℕ,
      0 < n ∧ (Collatz.shortcutStep^[E]) n = 2 ^ (P * (k + 1)) ∧
      (Collatz.shortcutStep^[E + P * (k + 1)]) n = 1 ∧
      (M : ℤ) ∣ (n : ℤ) - a ∧ Admissible w (n : ℤ) ∧
      (∀ j : ℕ, w.length ≤ j → ¬ Admissible [true, true, false]
        ((Collatz.shortcutStep^[j]) n : ℤ)) ∧
      ∀ j ≤ E, 2 ^ (P * (k + 1)) ≤ 2 ^ E * (Collatz.shortcutStep^[j]) n := by
  let N := M * 3 ^ oddCount w
  have hN : N ≠ 0 := mul_ne_zero hM (pow_ne_zero _ (by decide))
  have hNodd : Nat.Coprime 2 N := by
    apply Nat.coprime_two_left.mpr
    exact (Nat.coprime_two_left.mp hodd).mul ((by decide : Odd (3 : ℕ)).pow)
  let b := (shortcut^[w.length]) a
  obtain ⟨P, E₀, hP, hfamily⟩ := quiet_residue_terminal_family N hN hNodd b
  refine ⟨P, w.length + E₀, hP, by omega, ?_⟩
  intro k
  let s := P * (k + 1)
  obtain ⟨q, hq, hqhit, hqclass, hquiet, _⟩ := hfamily k
  have hdiv : (M : ℤ) * wordQ w ∣ (q : ℤ) - b := by
    simpa [N, wordQ] using hqclass
  obtain ⟨x, hx, hxa, hxword, hxend⟩ :=
    fixed_word_endpoint_lift w a ha M q (by exact_mod_cast hq) hdiv
  let n := x.toNat
  have hnx : (n : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hn : 0 < n := by exact_mod_cast (show (0 : ℤ) < n by simpa [hnx] using hx)
  have hword : Admissible w (n : ℤ) := by simpa [hnx] using hxword
  have hprefix : (Collatz.shortcutStep^[w.length]) n = q := by
    have hh : (shortcut^[w.length]) (n : ℤ) = q := by simpa [hnx] using hxend
    rw [Seam.shortcut_iterate_natCast] at hh
    exact_mod_cast hh
  have hhit : (Collatz.shortcutStep^[w.length + E₀]) n = 2 ^ s := by
    rw [Nat.add_comm w.length E₀, Function.iterate_add_apply, hprefix]
    exact hqhit
  refine ⟨n, hn, hhit, terminating_of_power_two_hit n s (w.length + E₀) hhit,
    by simpa [hnx] using hxa, hword, ?_, ?_⟩
  · intro j hj
    have hstate : (Collatz.shortcutStep^[j]) n =
        (Collatz.shortcutStep^[j - w.length]) q := by
      rw [← hprefix, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    rw [hstate]
    exact hquiet (j - w.length)
  · exact high_states_of_bounded_hit n s (w.length + E₀) (w.length + E₀) le_rfl hhit

/-- If the retained prefix ends in an even departure, every seam is wholly
inside that prefix: there are no seams crossing the splice. -/
theorem seams_within_prefix_ending_false (u : Word) (n : ℕ)
    (ha : Admissible (u ++ [false]) (n : ℤ))
    (hquiet : ∀ j : ℕ, u.length + 1 ≤ j →
      ¬ Admissible [true, true, false] ((Collatz.shortcutStep^[j]) n : ℤ))
    (j : ℕ) (hseam : Admissible [true, true, false]
      ((Collatz.shortcutStep^[j]) n : ℤ)) : j + 3 ≤ u.length + 1 := by
  have hfalse : decide (Odd ((Collatz.shortcutStep^[u.length]) n : ℤ)) = false := by
    have h := ((admissible_append_iff u [false] (n : ℤ)).mp ha).2.1
    rwa [Seam.shortcut_iterate_natCast] at h
  have hjlt : j < u.length + 1 := by
    by_contra h
    exact hquiet j (by omega) hseam
  have hj0 : j ≠ u.length := by
    intro h
    have hh := hseam.1
    rw [h, hfalse] at hh
    cases hh
  have hj1 : j + 1 ≠ u.length := by
    intro h
    have hh : decide (Odd ((Collatz.shortcutStep^[j + 1]) n : ℤ)) = true := by
      rw [Function.iterate_succ_apply', ← Seam.shortcut_natCast]
      exact hseam.2.1
    rw [h, hfalse] at hh
    cases hh
  omega

end Langlands.QuietTerminalConnector
