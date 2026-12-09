import Langlands.BrauerReturn
import Langlands.Dynamics
import Langlands.Seam
import Collatz.Periodic110Lift
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite word panels on uniformly bounded terminal connectors

Every fixed congruence class contains a family of actual shortcut sources
reaching `2^s` in a number of departures bounded independently of `s`.
The proof uses the already proved terminating-residue theorem, then lifts
one terminating word by changing its endpoint from `1` to a power of two.
Euler's theorem keeps the lift in the same congruence class.
The residue supplier is `Collatz.CrandallTree.reachesOne_every_modulus_infinite`,
specialized in `Langlands.Seam.terminating_residue_infinite`.

The finite-panel theorem combines this construction with the ordinary CRT.
All states in the connector become high together, and no `110` seam occurs
after its power-of-two endpoint.  These are arithmetic trajectory results;
they assert no Fourier-support or Brauer-group conclusion.
-/

namespace Langlands.BrauerTerminalClock

open Collatz.SeamAffineWord

theorem cm_shortcut_eq (n : ℕ) :
    CMTwistTrajectory.shortcut n = Collatz.shortcutStep n := by
  simp [CMTwistTrajectory.shortcut, Collatz.shortcutStep, Nat.even_iff]

/-- A shortcut departure increases a natural state by at most a factor two. -/
theorem shortcut_upper (n : ℕ) : Collatz.shortcutStep n ≤ 2 * n := by
  by_cases hn : Even n
  · rw [Collatz.shortcutStep_of_even hn]
    omega
  · rw [Collatz.shortcutStep_of_odd (Nat.not_even_iff_odd.mp hn)]
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hn
    omega

theorem shortcut_iterate_upper (n k : ℕ) :
    (Collatz.shortcutStep^[k]) n ≤ 2 ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (Collatz.shortcutStep^[k + 1]) n =
            Collatz.shortcutStep ((Collatz.shortcutStep^[k]) n) := by
              rw [Function.iterate_succ_apply']
        _ ≤ 2 * (Collatz.shortcutStep^[k]) n := shortcut_upper _
        _ ≤ 2 * (2 ^ k * n) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) * n := by ring

/-- A bounded terminal clock forces every earlier state to be high. -/
theorem high_states_of_bounded_hit (n s t E : ℕ)
    (ht : t ≤ E) (hhit : (Collatz.shortcutStep^[t]) n = 2 ^ s) :
    ∀ j ≤ t, 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j]) n := by
  intro j hj
  have heq : (Collatz.shortcutStep^[t - j]) ((Collatz.shortcutStep^[j]) n) =
      2 ^ s := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hhit]
  have hup := shortcut_iterate_upper ((Collatz.shortcutStep^[j]) n) (t - j)
  rw [heq] at hup
  exact hup.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega : t - j ≤ E)))

/-- A uniformly bounded adjustment makes an arbitrary exponent an Euler period. -/
theorem exists_bounded_exponent_adjustment (d s : ℕ) (hd : 0 < d)
    (hcop : Nat.Coprime 2 d) :
    ∃ t ≤ d.totient, d ∣ 2 ^ (s + t) - 1 := by
  let P := d.totient
  have hP : 0 < P := Nat.totient_pos.mpr hd
  let t := P - s % P
  have ht : t ≤ P := Nat.sub_le _ _
  have hmod : s % P < P := Nat.mod_lt _ hP
  have hexp : s + t = P * (s / P + 1) := by
    have hdiv := Nat.mod_add_div s P
    dsimp [t]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow := (Nat.ModEq.pow_totient hcop).pow (s / P + 1)
  rw [← pow_mul, one_pow, ← hexp] at hpow
  exact ⟨t, ht, hpow.symm.dvd'⟩

/-- Every fixed residue class has sources reaching each `2^s` at one uniformly
bounded clock.  This specializes the target to powers of two and uses no
unproved arbitrary-target transport premise. -/
theorem bounded_power_two_realization (N : ℕ) (hN : N ≠ 0) (a : ℤ) :
    ∃ E : ℕ, ∀ s : ℕ, ∃ n t : ℕ,
      0 < n ∧ t ≤ E ∧ (Collatz.shortcutStep^[t]) n = 2 ^ s ∧
      (N : ℤ) ∣ (n : ℤ) - a ∧
      ∀ j ≤ t, 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j]) n := by
  obtain ⟨e, m, hm, hNm⟩ := Nat.exists_eq_two_pow_mul_odd hN
  obtain ⟨n₀, hn₀, hn₀large⟩ :=
    (Seam.terminating_residue_infinite N hN a).exists_gt (2 ^ e)
  obtain ⟨k, hk⟩ := hn₀.1
  have hU : Collatz.CrandallTree.U 3 = Collatz.shortcutStep :=
    funext Seam.crandall_eq_shortcut
  rw [hU] at hk
  have hek : e ≤ k := by
    have hlow := Seam.shortcut_iterate_lower_bound n₀ k
    rw [hk, mul_one] at hlow
    by_contra h
    have hpow : 2 ^ k ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let u := Collatz.FirstReturn.parityWord n₀ k
  have hu : Admissible u (n₀ : ℤ) := Dynamics.itinerary_admitted n₀ k
  have hlen : u.length = k := Dynamics.length_itinerary n₀ k
  let r := oddCount u
  let d := 3 ^ r * m
  have hd : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos (by positivity) hm.pos
  have hcop : Nat.Coprime 2 d := by
    apply Nat.coprime_two_left.mpr
    exact (by norm_num : Odd (3 : ℕ)).pow.mul hm
  refine ⟨k + d.totient, ?_⟩
  intro s
  obtain ⟨t, ht, q, hq⟩ := exists_bounded_exponent_adjustment d s hd hcop
  let n := n₀ + 2 ^ k * m * q
  have hdelta : (n : ℤ) - (n₀ : ℤ) = (2 : ℤ) ^ k * m * q := by
    dsimp [n]
    ring
  have hword : wordP u ∣ (n : ℤ) - (n₀ : ℤ) := by
    rw [hdelta]
    exact ⟨(m : ℤ) * q, by simp [wordP, hlen]; ring⟩
  have hdiff := Seam.same_word_difference u n₀ n hu hword
  have hqz : (3 : ℤ) ^ r * m * q = (2 : ℤ) ^ (s + t) - 1 := by
    have hone : 1 ≤ 2 ^ (s + t) := Nat.one_le_pow _ _ (by decide)
    have hq' : 3 ^ r * m * q = 2 ^ (s + t) - 1 := by
      simpa [d, Nat.mul_assoc] using hq.symm
    exact_mod_cast hq'
  have hright : wordQ u * ((n : ℤ) - n₀) =
      wordP u * ((2 : ℤ) ^ (s + t) - 1) := by
    rw [hdelta]
    change (3 : ℤ) ^ r * ((2 : ℤ) ^ k * m * q) = _
    rw [show (3 : ℤ) ^ r * ((2 : ℤ) ^ k * m * q) =
      (2 : ℤ) ^ k * ((3 : ℤ) ^ r * m * q) by ring, hqz]
    simp [wordP, hlen]
  rw [hright] at hdiff
  have hend := mul_left_cancel₀ (wordP_pos u).ne' hdiff
  rw [hlen, Seam.shortcut_iterate_natCast, Seam.shortcut_iterate_natCast, hk] at hend
  have hend' : (Collatz.shortcutStep^[k]) n = 2 ^ (s + t) := by
    exact_mod_cast (show ((Collatz.shortcutStep^[k]) n : ℤ) =
      (2 : ℤ) ^ (s + t) by push_cast at hend; omega)
  have hhit : (Collatz.shortcutStep^[k + t]) n = 2 ^ s := by
    rw [Nat.add_comm k t, Function.iterate_add_apply, hend',
      show 2 ^ (s + t) = 2 ^ t * 2 ^ s by rw [pow_add]; ring,
      Collatz.shortcutStep_iterate_pow_two_mul]
  have hndiv : N ∣ 2 ^ k * m * q := by
    refine ⟨2 ^ (k - e) * q, ?_⟩
    have hpowk : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by
      rw [← pow_add, Nat.add_sub_of_le hek]
    rw [hNm, hpowk]
    ring
  have hndivz : (N : ℤ) ∣ (n : ℤ) - (n₀ : ℤ) := by
    rw [hdelta]
    exact_mod_cast hndiv
  have hna : (N : ℤ) ∣ (n : ℤ) - a := by
    simpa only [sub_add_sub_cancel] using dvd_add hndivz hn₀.2
  have hn₀pos : 0 < n₀ := (by positivity : 0 < 2 ^ e).trans hn₀large
  refine ⟨n, k + t, by dsimp [n]; omega, Nat.add_le_add_left ht k,
    hhit, hna, ?_⟩
  exact high_states_of_bounded_hit n s (k + t) (k + d.totient)
    (Nat.add_le_add_left ht k) hhit

/-- A finite family of compatible residue tests and one actual finite word
occur on sources with uniformly bounded terminal connectors. -/
theorem finite_word_panel_realization {ι : Type*} (S : Finset ι)
    (modulus residue : ι → ℕ) (hmodulus : ∀ i ∈ S, modulus i ≠ 0)
    (hpair : Set.Pairwise S (fun i j => Nat.Coprime (modulus i) (modulus j)))
    (w : Word) (a : ℕ) (ha : Admissible w (a : ℤ))
    (hdyadic : Nat.Coprime (2 ^ w.length) (∏ i ∈ S, modulus i)) :
    ∃ E : ℕ, ∀ s : ℕ, ∃ n t : ℕ,
      0 < n ∧ t ≤ E ∧ (Collatz.shortcutStep^[t]) n = 2 ^ s ∧
      Admissible w (n : ℤ) ∧
      (∀ i ∈ S, Nat.ModEq (modulus i) n (residue i)) ∧
      ∀ j ≤ t, 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j]) n := by
  classical
  let M := ∏ i ∈ S, modulus i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr hmodulus
  let b := Nat.chineseRemainderOfFinset residue modulus S hmodulus hpair
  let c := Nat.chineseRemainder hdyadic a b
  obtain ⟨E, hE⟩ := bounded_power_two_realization
    (2 ^ w.length * M) (mul_ne_zero (by positivity) hM) (c : ℕ)
  refine ⟨E, ?_⟩
  intro s
  obtain ⟨n, t, hn, ht, hhit, hcong, hhigh⟩ := hE s
  have hnc : Nat.ModEq (2 ^ w.length * M) n c :=
    (Nat.modEq_iff_dvd.mpr hcong).symm
  have hn2 : Nat.ModEq (2 ^ w.length) n a :=
    (hnc.of_dvd (dvd_mul_right _ _)).trans c.prop.1
  have hnM : Nat.ModEq M n b :=
    (hnc.of_dvd (dvd_mul_left _ _)).trans c.prop.2
  have hw : Admissible w (n : ℤ) := by
    apply Seam.same_word_of_congruent w a n ha
    simpa [wordP] using hn2.symm.dvd
  refine ⟨n, t, hn, ht, hhit, hw, ?_, hhigh⟩
  intro i hi
  have hdvd : modulus i ∣ M := Finset.dvd_prod_of_mem modulus hi
  exact (hnM.of_dvd hdvd).trans (b.prop i hi)

theorem shortcut_power_two (s : ℕ) :
    ∃ r : ℕ, Collatz.shortcutStep (2 ^ s) = 2 ^ r := by
  cases s with
  | zero => exact ⟨1, by decide⟩
  | succ s =>
      refine ⟨s, ?_⟩
      have heven : Even (2 ^ (s + 1) : ℕ) :=
        ⟨2 ^ s, by rw [pow_succ]; ring⟩
      rw [Collatz.shortcutStep_of_even heven, pow_succ,
        Nat.mul_div_left _ (n := 2) (by decide)]

theorem iterate_power_two (s j : ℕ) :
    ∃ r : ℕ, (Collatz.shortcutStep^[j]) (2 ^ s) = 2 ^ r := by
  induction j with
  | zero => exact ⟨s, rfl⟩
  | succ j ih =>
      obtain ⟨r, hr⟩ := ih
      rw [Function.iterate_succ_apply', hr]
      exact shortcut_power_two r

theorem power_two_has_no_110 (s : ℕ) :
    ¬ Admissible [true, true, false] ((2 ^ s : ℕ) : ℤ) := by
  cases s with
  | zero =>
      norm_num [Admissible, shortcut, Collatz.DReflection.U]
  | succ s =>
      intro h
      have ho : Odd ((2 ^ (s + 1) : ℕ) : ℤ) := of_decide_eq_true h.1
      have he : Even ((2 ^ (s + 1) : ℕ) : ℤ) := by
        exact_mod_cast (show Even (2 ^ (s + 1) : ℕ) from
          ⟨2 ^ s, by rw [pow_succ]; ring⟩)
      exact Int.not_even_iff_odd.mpr ho he

/-- Once the orbit reaches a power of two, it has no further `110` seams,
including after its first visit to the unit cycle. -/
theorem no_110_after_power_two_hit (n s t : ℕ)
    (hhit : (Collatz.shortcutStep^[t]) n = 2 ^ s) (j : ℕ) (hj : t ≤ j) :
    ¬ Admissible [true, true, false] ((Collatz.shortcutStep^[j]) n : ℤ) := by
  have heq : (Collatz.shortcutStep^[j]) n =
      (Collatz.shortcutStep^[j - t]) (2 ^ s) := by
    rw [← hhit, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  obtain ⟨r, hr⟩ := iterate_power_two s (j - t)
  rw [heq, hr]
  exact power_two_has_no_110 r

theorem terminating_of_power_two_hit (n s t : ℕ)
    (hhit : (Collatz.shortcutStep^[t]) n = 2 ^ s) :
    (Collatz.shortcutStep^[t + s]) n = 1 := by
  rw [Nat.add_comm t s, Function.iterate_add_apply, hhit]
  simpa using Collatz.shortcutStep_iterate_pow_two_mul s 1

/-- Every actual seam lies before the same bounded terminal clock, and its
middle has the same quantitative lower bound as the connector states. -/
theorem seam_window_of_bounded_hit (n s t E : ℕ) (ht : t ≤ E)
    (hhit : (Collatz.shortcutStep^[t]) n = 2 ^ s)
    (j : ℕ) (hseam : Admissible [true, true, false]
      ((Collatz.shortcutStep^[j]) n : ℤ)) :
    j < t ∧ j < E ∧
      2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j + 1]) n := by
  have hj : j < t := by
    by_contra h
    exact no_110_after_power_two_hit n s t hhit j (by omega) hseam
  exact ⟨hj, hj.trans_le ht,
    high_states_of_bounded_hit n s t E ht hhit (j + 1) (by omega)⟩

/-- The multiplicative state lower bound gives an ordinary height cutoff. -/
theorem state_height_of_large_exponent (n s t E H : ℕ) (ht : t ≤ E)
    (hhit : (Collatz.shortcutStep^[t]) n = 2 ^ s) (hs : E + H ≤ s) :
    ∀ j ≤ t, 2 ^ H ≤ (Collatz.shortcutStep^[j]) n := by
  intro j hj
  have hhigh := high_states_of_bounded_hit n s t E ht hhit j hj
  have hpow : 2 ^ (E + H) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  rw [pow_add] at hpow
  exact Nat.le_of_mul_le_mul_left (hpow.trans hhigh) (by positivity)

/-- Admissibility splits at the literal chronological clock of a word. -/
theorem admissible_append_iff (u v : Word) (n : ℤ) :
    Admissible (u ++ v) n ↔
      Admissible u n ∧ Admissible v ((shortcut^[u.length]) n) := by
  induction u generalizing n with
  | nil => simp [Admissible]
  | cons b u ih =>
      simp [Admissible, ih, Function.iterate_succ_apply, and_assoc]

def repeated110 : ℕ → Word
  | 0 => []
  | h + 1 => [true, true, false] ++ repeated110 h

@[simp] theorem repeated110_length (h : ℕ) : (repeated110 h).length = 3 * h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [repeated110, ih]; omega

/-- The standard moving anchor realizes the literal repeated `110` word. -/
theorem repeated110_admissible (h b : ℕ) (hb : 0 < b) :
    Admissible (repeated110 h) ((8 ^ h * b - 5 : ℕ) : ℤ) := by
  induction h generalizing b with
  | zero => trivial
  | succ h ih =>
      let B := 8 ^ h * b
      have hB : 0 < B := by dsimp [B]; positivity
      have hstart : 8 ^ (h + 1) * b - 5 = 8 * B - 5 := by
        dsimp [B]
        rw [pow_succ]
        congr 1
        ring
      rw [repeated110, admissible_append_iff, hstart]
      refine ⟨?_, ?_⟩
      · apply (Seam.admissible110_iff _).mpr
        have hbound : 5 ≤ 8 * B := by omega
        rw [Nat.cast_sub hbound]
        push_cast
        omega
      · change Admissible (repeated110 h) ((shortcut^[3]) ((8 * B - 5 : ℕ) : ℤ))
        rw [Seam.shortcut_iterate_natCast, Collatz.shortcutStep_three_s3 B hB]
        have heq : 9 * B - 5 = 8 ^ h * (9 * b) - 5 := by
          dsimp [B]
          congr 1
          ring
        rw [heq]
        exact ih (9 * b) (by omega)

theorem repeated110_of_congruence (h n : ℕ)
    (hcong : (8 : ℤ) ^ h ∣ (n : ℤ) + 5) :
    Admissible (repeated110 h) (n : ℤ) := by
  have hnat : 8 ^ h ∣ n + 5 := by exact_mod_cast hcong
  obtain ⟨b, hb⟩ := hnat
  have hbpos : 0 < b := by
    by_contra h
    have hbzero : b = 0 := by omega
    simp [hbzero] at hb
  have hn : n = 8 ^ h * b - 5 := by omega
  rw [hn]
  exact repeated110_admissible h b hbpos

/-- A complete terminal realization: the word and finite residue panel are
retained, the source terminates, and every actual `110` middle is high in
one window whose length is independent of the terminal exponent. -/
theorem finite_word_panel_terminating_realization {ι : Type*} (S : Finset ι)
    (modulus residue : ι → ℕ) (hmodulus : ∀ i ∈ S, modulus i ≠ 0)
    (hpair : Set.Pairwise S (fun i j => Nat.Coprime (modulus i) (modulus j)))
    (w : Word) (a : ℕ) (ha : Admissible w (a : ℤ))
    (hdyadic : Nat.Coprime (2 ^ w.length) (∏ i ∈ S, modulus i)) :
    ∃ E : ℕ, ∀ s : ℕ, ∃ n t : ℕ,
      0 < n ∧ t ≤ E ∧ (Collatz.shortcutStep^[t]) n = 2 ^ s ∧
      (Collatz.shortcutStep^[t + s]) n = 1 ∧
      Admissible w (n : ℤ) ∧
      (∀ i ∈ S, Nat.ModEq (modulus i) n (residue i)) ∧
      ∀ j : ℕ, Admissible [true, true, false]
        ((Collatz.shortcutStep^[j]) n : ℤ) →
        j < t ∧ j < E ∧ 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j + 1]) n := by
  obtain ⟨E, hE⟩ := finite_word_panel_realization S modulus residue hmodulus hpair
    w a ha hdyadic
  refine ⟨E, ?_⟩
  intro s
  obtain ⟨n, t, hn, ht, hhit, hw, hpanel, -⟩ := hE s
  exact ⟨n, t, hn, ht, hhit, terminating_of_power_two_hit n s t hhit,
    hw, hpanel, fun j hseam => seam_window_of_bounded_hit n s t E ht hhit j hseam⟩

/-- Arbitrarily many literal initial `110` blocks can be retained together
with every finite odd coprime residue panel on these terminal families. -/
theorem repeated110_panel_terminating_realization {ι : Type*} (S : Finset ι)
    (modulus residue : ι → ℕ) (hmodulus : ∀ i ∈ S, modulus i ≠ 0)
    (hpair : Set.Pairwise S (fun i j => Nat.Coprime (modulus i) (modulus j)))
    (hodd : Nat.Coprime 2 (∏ i ∈ S, modulus i)) (h : ℕ) :
    ∃ E : ℕ, ∀ s : ℕ, ∃ n t : ℕ,
      0 < n ∧ t ≤ E ∧ (Collatz.shortcutStep^[t]) n = 2 ^ s ∧
      (Collatz.shortcutStep^[t + s]) n = 1 ∧
      Admissible (repeated110 h) (n : ℤ) ∧
      (∀ i ∈ S, Nat.ModEq (modulus i) n (residue i)) ∧
      ∀ j : ℕ, Admissible [true, true, false]
        ((Collatz.shortcutStep^[j]) n : ℤ) →
        j < t ∧ j < E ∧ 2 ^ s ≤ 2 ^ E * (Collatz.shortcutStep^[j + 1]) n := by
  apply finite_word_panel_terminating_realization S modulus residue hmodulus hpair
    (repeated110 h) (8 ^ h - 5)
  · simpa using repeated110_admissible h 1 (by decide)
  · exact hodd.pow_left (repeated110 h).length

end Langlands.BrauerTerminalClock

#print axioms Langlands.BrauerTerminalClock.bounded_power_two_realization
#print axioms Langlands.BrauerTerminalClock.finite_word_panel_terminating_realization
#print axioms Langlands.BrauerTerminalClock.repeated110_panel_terminating_realization
