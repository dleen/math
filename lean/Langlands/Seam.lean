import Mathlib
import Collatz.SeamAffineWord
import Collatz.CrandallTreeEveryModulus

/-!
# The actual `110` seam

The source is `results/n13-seam-chronology.md` and the two rank arguments in
`results/{rational,integer}-seam-rank.md`.  The real marks below are the
physical positive-cube-root marks on `Y² = X³ + 1`; their signed sum is the
four-point complete-cover difference.  The rank-counting results state their
remaining visibility and fiber hypotheses explicitly.  They do not import the
written claims of nontorsion, character visibility, Bennett uniqueness, or
uniform Mordell–Lang as axioms.
-/

namespace Langlands.Seam

noncomputable section

open scoped Topology

/-! ## Admission of an actual chronological `110` block -/

open Collatz.SeamAffineWord

/-- The residue criterion is derived from the existing actual-word theorem,
not from an independently chosen affine branch. -/
theorem admissible110_iff (n : ℤ) :
    Admissible [true, true, false] n ↔ n % 8 = 3 := by
  rw [admissible_iff_dvd]
  change (8 : ℤ) ∣ 9 * n + 5 ↔ n % 8 = 3
  rw [Int.dvd_iff_emod_eq_zero]
  omega

/-- Every positive actual `110` middle lies in the stated integer class. -/
theorem admissible110_middle (n : ℤ) (hn : 0 < n)
    (hword : Admissible [true, true, false] n) :
    5 ≤ shortcut n ∧ shortcut n % 12 = 5 := by
  have hres := (admissible110_iff n).1 hword
  have hodd : ¬ Even n := by
    rw [Int.even_iff]
    omega
  have hstep := Collatz.DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
    (by norm_num) (by norm_num) hodd
  change 2 * shortcut n = 3 * n + 1 at hstep
  constructor <;> omega

/-- Conversely, every integer middle in that class comes from a positive
actual `110` block. -/
theorem actual110_middle_iff (x : ℤ) :
    (5 ≤ x ∧ x % 12 = 5) ↔
      ∃ n : ℤ, 0 < n ∧ Admissible [true, true, false] n ∧ shortcut n = x := by
  constructor
  · rintro ⟨hx, hres⟩
    let n : ℤ := (2 * x - 1) / 3
    have hnx : 3 * n = 2 * x - 1 := by
      dsimp [n]
      omega
    have hn : 0 < n := by omega
    have hnres : n % 8 = 3 := by omega
    have hword := (admissible110_iff n).2 hnres
    have hodd : ¬ Even n := by
      rw [Int.even_iff]
      omega
    have hstep := Collatz.DReflection.two_mul_U_of_not_even (a := 3) (d := 1)
      (by norm_num) (by norm_num) hodd
    change 2 * shortcut n = 3 * n + 1 at hstep
    exact ⟨n, hn, hword, by omega⟩
  · rintro ⟨n, hn, hword, rfl⟩
    exact admissible110_middle n hn hword

/-- A full positive `110` trajectory written without subtractions. -/
theorem actual110_parametrized (k : ℕ) :
    Odd (8 * k + 3) ∧ Collatz.shortcutStep (8 * k + 3) = 12 * k + 5 ∧
    Odd (12 * k + 5) ∧ Collatz.shortcutStep (12 * k + 5) = 18 * k + 8 ∧
    Even (18 * k + 8) ∧ Collatz.shortcutStep (18 * k + 8) = 9 * k + 4 := by
  have h₀ : Odd (8 * k + 3) := ⟨4 * k + 1, by omega⟩
  have h₁ : Odd (12 * k + 5) := ⟨6 * k + 2, by omega⟩
  have h₂ : Even (18 * k + 8) := ⟨9 * k + 4, by omega⟩
  refine ⟨h₀, ?_, h₁, ?_, h₂, ?_⟩
  · rw [Collatz.shortcutStep_of_odd h₀]
    omega
  · rw [Collatz.shortcutStep_of_odd h₁]
    omega
  · rw [Collatz.shortcutStep_of_even h₂]
    omega

/-- The first pair of integer charges is coprime for the exact reason used in
the two-character fiber argument. -/
theorem coprime_charges (b z : ℤ) (hz : z = 3 * b - 1) : IsCoprime b z := by
  refine ⟨3, -1, ?_⟩
  rw [hz]
  ring

/-- The other within-state common divisors are confined to 3 and 29. -/
theorem charge_common_divisors (b p : ℤ) :
    (p ∣ b → p ∣ 2 * b + 9 → p ∣ 9) ∧
    (p ∣ 2 * b + 9 → p ∣ 3 * b - 1 → p ∣ 29) := by
  constructor
  · intro hb hc
    have h := dvd_sub hc (dvd_mul_of_dvd_right hb 2)
    have he : 2 * b + 9 - 2 * b = 9 := by ring
    rwa [he] at h
  · intro hc hz
    have h := dvd_sub (dvd_mul_of_dvd_right hc 3) (dvd_mul_of_dvd_right hz 2)
    have he : 3 * (2 * b + 9) - 2 * (3 * b - 1) = 29 := by ring
    rwa [he] at h

/-- The source 3 really terminates after the middle 5; it is a control, not a
failure or a second-division conclusion. -/
theorem terminating_middle_five :
    Collatz.shortcutStep 3 = 5 ∧ Collatz.shortcutStep 5 = 8 ∧
    Collatz.shortcutStep 8 = 4 ∧ Collatz.shortcutStep 4 = 2 ∧
    Collatz.shortcutStep 2 = 1 := by
  norm_num [Collatz.shortcutStep, Nat.even_iff]

/-! ## An exact piece of the time restriction -/

/-- Any common divisor of the two indicated affine charges divides the
time-transport resultant. The additional nonvanishing and numerical bound
for an actual word remain separate obligations. -/
theorem common_divisor_dvd_time_resultant
    (p x y A P carry u v u' v' : ℤ)
    (hword : P * y = A * x + carry)
    (hx : p ∣ u * x + v) (hy : p ∣ u' * y + v') :
    p ∣ u * u' * carry - u' * A * v + u * P * v' := by
  have h₁ : p ∣ (u * P) * (u' * y + v') := dvd_mul_of_dvd_right hy _
  have h₂ : p ∣ (u' * A) * (u * x + v) := dvd_mul_of_dvd_right hx _
  have h := dvd_sub h₁ h₂
  have he : (u * P) * (u' * y + v') - (u' * A) * (u * x + v) =
      u * u' * carry - u' * A * v + u * P * v' := by
    linear_combination u * u' * hword
  rwa [he] at h

/-! ## Finite-place imitation from the existing fertile-source theorem -/

/-- In the `3x+1` shortcut, every residue class of every positive modulus
contains infinitely many terminating sources. This is the exact specialization
of the imported Crandall-tree theorem at `q = 3`, `ℓ = 2`. -/
theorem terminating_residue_infinite (N : ℕ) (hN : N ≠ 0) (a : ℤ) :
    {n : ℕ | Collatz.CrandallTree.ReachesOne 3 n ∧ (N : ℤ) ∣ (n : ℤ) - a}.Infinite := by
  exact Collatz.CrandallTree.reachesOne_every_modulus_infinite
    (q := 3) (ℓ := 2) (by norm_num) (by norm_num) (by norm_num) hN a

/-- The imported source theorem uses the same natural shortcut map. -/
theorem crandall_eq_shortcut (n : ℕ) :
    Collatz.CrandallTree.U 3 n = Collatz.shortcutStep n := by
  simp [Collatz.CrandallTree.U, Collatz.shortcutStep, Nat.even_iff]

/-- The integer word model restricts to the same natural shortcut map. -/
theorem shortcut_natCast (n : ℕ) :
    shortcut (n : ℤ) = (Collatz.shortcutStep n : ℤ) := by
  by_cases hn : Even n
  · have hni : Even (n : ℤ) := by exact_mod_cast hn
    simp [shortcut, Collatz.DReflection.U, Collatz.shortcutStep, hn, hni]
  · have hni : ¬ Even (n : ℤ) := by
      intro h
      apply hn
      exact_mod_cast h
    simp [shortcut, Collatz.DReflection.U, Collatz.shortcutStep, hn, hni]

theorem shortcut_iterate_natCast (n k : ℕ) :
    (shortcut^[k]) (n : ℤ) = ((Collatz.shortcutStep^[k]) n : ℤ) := by
  have hs : Function.Semiconj (fun a : ℕ => (a : ℤ)) Collatz.shortcutStep shortcut :=
    fun a => (shortcut_natCast a).symm
  exact (hs.iterate_right k n).symm

/-- A shortcut step decreases a natural state by at most one halving. -/
theorem shortcut_lower_bound (n : ℕ) : n ≤ 2 * Collatz.shortcutStep n := by
  by_cases hn : Even n
  · rw [Collatz.shortcutStep_of_even hn]
    obtain ⟨a, ha⟩ := hn
    omega
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    rw [Collatz.shortcutStep_of_odd ho]
    obtain ⟨a, ha⟩ := ho
    omega

theorem shortcut_iterate_lower_bound (n j : ℕ) :
    n ≤ 2 ^ j * (Collatz.shortcutStep^[j]) n := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hstep := shortcut_lower_bound ((Collatz.shortcutStep^[j]) n)
      calc
        n ≤ 2 ^ j * (Collatz.shortcutStep^[j]) n := ih
        _ ≤ 2 ^ j * (2 * Collatz.shortcutStep ((Collatz.shortcutStep^[j]) n)) :=
          Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (j + 1) * (Collatz.shortcutStep^[j + 1]) n := by
          simp [pow_succ, Function.iterate_succ_apply', Nat.mul_assoc, Nat.mul_comm]

/-- A source above `2^h` cannot visit 1 in its first `h` departures. -/
theorem shortcut_no_early_one (n h : ℕ) (hn : 2 ^ h < n) :
    ∀ j ≤ h, (Collatz.shortcutStep^[j]) n ≠ 1 := by
  intro j hj heq
  have hlow := shortcut_iterate_lower_bound n j
  rw [heq, mul_one] at hlow
  have hpow : 2 ^ j ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hj
  omega

/-- The common modulus used for all finite places and all finite clocks. -/
def imitationModulus (h : ℕ) : ℕ := 2 ^ h * (h.factorial) ^ h

theorem imitationModulus_pos (h : ℕ) : 0 < imitationModulus h := by
  unfold imitationModulus
  positivity

theorem imitationModulus_dvd_next (h : ℕ) :
    imitationModulus h ∣ imitationModulus (h + 1) := by
  unfold imitationModulus
  exact mul_dvd_mul (pow_dvd_pow 2 (Nat.le_succ h))
    (pow_dvd_pow_of_dvd_of_le (Nat.factorial_dvd_factorial (Nat.le_succ h))
      (Nat.le_succ h))

/-- Every fixed prime power eventually divides the common modulus. -/
theorem prime_power_dvd_imitationModulus (p k h : ℕ) (hp : 0 < p)
    (hph : p ≤ h) (hkh : k ≤ h) : p ^ k ∣ imitationModulus h := by
  have hfac : p ∣ h.factorial := Nat.dvd_factorial hp hph
  have hpow : p ^ k ∣ (h.factorial) ^ h := pow_dvd_pow_of_dvd_of_le hfac hkh
  exact dvd_mul_of_dvd_right hpow _

/-- One increasing sequence reaches 1, grows at the real place, and agrees
with the original source modulo the full common modulus at each index. -/
theorem exists_imitation_sequence (n : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ h, Collatz.CrandallTree.ReachesOne 3 (f h) ∧
        (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ) ∧
        max (n + imitationModulus h) (2 ^ h) < f h := by
  have supply (h previous : ℕ) :
      ∃ m : ℕ, previous < m ∧ Collatz.CrandallTree.ReachesOne 3 m ∧
        (imitationModulus h : ℤ) ∣ (m : ℤ) - (n : ℤ) ∧
        max (n + imitationModulus h) (2 ^ h) < m := by
    obtain ⟨m, hm, hlarge⟩ :=
      (terminating_residue_infinite (imitationModulus h)
        (imitationModulus_pos h).ne' n).exists_gt
        (max previous (max (n + imitationModulus h) (2 ^ h)))
    exact ⟨m, lt_of_le_of_lt (le_max_left _ _) hlarge, hm.1, hm.2,
      lt_of_le_of_lt (le_max_right _ _) hlarge⟩
  choose next hnext using supply
  let f : ℕ → ℕ := fun h => Nat.rec (next 0 0) (fun j m => next (j + 1) m) h
  refine ⟨f, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro h
    change f h < next (h + 1) (f h)
    exact (hnext (h + 1) (f h)).1
  · intro h
    cases h with
    | zero => simpa [f] using (hnext 0 0).2
    | succ h => simpa [f] using (hnext (h + 1) (f h)).2

/-- The preceding congruences imply eventual agreement modulo every fixed
positive prime power; this is an exact arithmetic form of finite-place
convergence and does not claim convergence at the real place. -/
theorem imitation_sequence_prime_power (f : ℕ → ℕ) (n p k : ℕ) (hp : 0 < p)
    (hf : ∀ h, (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ)) :
    ∀ h ≥ max p k, (p : ℤ) ^ k ∣ (f h : ℤ) - (n : ℤ) := by
  intro h hh
  have hpH : p ≤ h := (le_max_left p k).trans hh
  have hkH : k ≤ h := (le_max_right p k).trans hh
  have hnat := prime_power_dvd_imitationModulus p k h hp hpH hkH
  have hint : (p : ℤ) ^ k ∣ (imitationModulus h : ℤ) := by exact_mod_cast hnat
  exact dvd_trans hint (hf h)

/-- The existing word-realization criterion transfers a whole finite parity
itinerary under congruence modulo `2^length`. -/
theorem same_word_of_congruent (u : Word) (n m : ℤ) (hn : Admissible u n)
    (hc : wordP u ∣ m - n) : Admissible u m := by
  apply (admissible_iff_dvd u m).2
  have hd := (admissible_iff_dvd u n).1 hn
  have hm : wordP u ∣ wordQ u * (m - n) := dvd_mul_of_dvd_right hc _
  have he : wordQ u * m + wordC u =
      (wordQ u * n + wordC u) + wordQ u * (m - n) := by ring
  rw [he]
  exact dvd_add hd hm

/-- The clockwise difference is the actual ordered-word affine identity. -/
theorem same_word_difference (u : Word) (n m : ℤ) (hn : Admissible u n)
    (hc : wordP u ∣ m - n) :
    wordP u * ((shortcut^[u.length]) m - (shortcut^[u.length]) n) =
      wordQ u * (m - n) := by
  have hm := integer_affine u m (same_word_of_congruent u n m hn hc)
  have hn' := integer_affine u n hn
  linear_combination hm - hn'

/-- At every fixed finite length, the single imitation sequence retains the
actual word and its ordered affine difference once the index is large enough. -/
theorem imitation_preserves_word (f : ℕ → ℕ) (n h : ℕ) (u : Word)
    (hn : Admissible u n) (hlen : u.length ≤ h)
    (hf : (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ)) :
    Admissible u (f h : ℤ) ∧
      wordP u * ((shortcut^[u.length]) (f h : ℤ) - (shortcut^[u.length]) (n : ℤ)) =
        wordQ u * ((f h : ℤ) - (n : ℤ)) := by
  have hnat : 2 ^ u.length ∣ imitationModulus h := by
    unfold imitationModulus
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hlen) _
  have hint : wordP u ∣ (imitationModulus h : ℤ) := by
    unfold wordP
    exact_mod_cast hnat
  have hc := dvd_trans hint hf
  exact ⟨same_word_of_congruent u n (f h) hn hc,
    same_word_difference u n (f h) hn hc⟩

/-- The dyadic word modulus and any fixed prime power divide the common
modulus simultaneously, including when the prime is 2. -/
theorem wordP_mul_prime_power_dvd (u : Word) (p k h : ℕ) (hp : 0 < p)
    (hlen : u.length ≤ h) (hph : p ≤ h) (hkh : k ≤ h) :
    wordP u * (p : ℤ) ^ k ∣ (imitationModulus h : ℤ) := by
  have htwo : 2 ^ u.length ∣ 2 ^ h := pow_dvd_pow 2 hlen
  have hfac : p ^ k ∣ (h.factorial) ^ h :=
    pow_dvd_pow_of_dvd_of_le (Nat.dvd_factorial hp hph) hkh
  have hnat : 2 ^ u.length * p ^ k ∣ imitationModulus h := by
    unfold imitationModulus
    exact mul_dvd_mul htwo hfac
  unfold wordP
  exact_mod_cast hnat

/-- Congruence at a retained word's terminal clock, at any fixed prime power. -/
theorem imitation_word_clock_prime_power (f : ℕ → ℕ) (n p k h : ℕ) (u : Word)
    (hn : Admissible u n) (hp : 0 < p) (hlen : u.length ≤ h) (hph : p ≤ h)
    (hkh : k ≤ h)
    (hf : (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ)) :
    (p : ℤ) ^ k ∣ (shortcut^[u.length]) (f h : ℤ) - (shortcut^[u.length]) (n : ℤ) := by
  have hpack := dvd_trans (wordP_mul_prime_power_dvd u p k h hp hlen hph hkh) hf
  have hc : wordP u ∣ (f h : ℤ) - (n : ℤ) :=
    dvd_trans (dvd_mul_right (wordP u) ((p : ℤ) ^ k)) hpack
  have heq := same_word_difference u n (f h) hn hc
  obtain ⟨t, ht⟩ := hpack
  have hpne : wordP u ≠ 0 := (wordP_pos u).ne'
  have hcancel : (shortcut^[u.length]) (f h : ℤ) - (shortcut^[u.length]) (n : ℤ) =
      wordQ u * (p : ℤ) ^ k * t := by
    apply mul_left_cancel₀ hpne
    calc
      wordP u * ((shortcut^[u.length]) (f h : ℤ) - (shortcut^[u.length]) (n : ℤ)) =
          wordQ u * ((f h : ℤ) - (n : ℤ)) := heq
      _ = wordP u * (wordQ u * (p : ℤ) ^ k * t) := by rw [ht]; ring
  refine ⟨wordQ u * t, ?_⟩
  rw [hcancel]
  ring

/-- Every fixed actual shortcut clock of the same sequence agrees modulo
every fixed prime power eventually. -/
theorem imitation_every_clock_prime_power (f : ℕ → ℕ) (n p k j h : ℕ)
    (hp : 0 < p) (hjh : j ≤ h) (hph : p ≤ h) (hkh : k ≤ h)
    (hf : (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ)) :
    (p : ℤ) ^ k ∣
      ((Collatz.shortcutStep^[j]) (f h) : ℤ) - ((Collatz.shortcutStep^[j]) n : ℤ) := by
  let u := Collatz.DReflection.word 3 1 n j
  have hlen : u.length = j := by simp [u]
  have hn : Admissible u n := by
    apply (admissible_iff_actualWord u n).2
    simp [u]
  have h := imitation_word_clock_prime_power f n p k h u hn hp (hlen ▸ hjh) hph hkh hf
  simpa [hlen, shortcut_iterate_natCast] using h

/-- The prime-power statement gives actual convergence in each `ℚ_p` at
each fixed shortcut clock. -/
theorem imitation_every_clock_padic_tendsto (f : ℕ → ℕ) (n p j : ℕ) [Fact p.Prime]
    (hf : ∀ h, (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ)) :
    Filter.Tendsto (fun h => ((Collatz.shortcutStep^[j]) (f h) : ℚ_[p]))
      Filter.atTop (𝓝 ((Collatz.shortcutStep^[j]) n : ℚ_[p])) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨max j (max p k), ?_⟩
  intro h hh
  have hjh : j ≤ h := (le_max_left j (max p k)).trans hh
  have hph : p ≤ h := (le_max_left p k).trans ((le_max_right j (max p k)).trans hh)
  have hkh : k ≤ h := (le_max_right p k).trans ((le_max_right j (max p k)).trans hh)
  have hdiv := imitation_every_clock_prime_power f n p k j h (Fact.out : p.Prime).pos
    hjh hph hkh (hf h)
  have hnorm := (Padic.norm_int_le_pow_iff_dvd
    ((Collatz.shortcutStep^[j]) (f h) - (Collatz.shortcutStep^[j]) n : ℤ) k).2 hdiv
  have hdist : dist ((Collatz.shortcutStep^[j]) (f h) : ℚ_[p])
      ((Collatz.shortcutStep^[j]) n : ℚ_[p]) ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    simpa [dist_eq_norm] using hnorm
  exact hdist.trans_lt hk

/-- A single terminating sequence simultaneously imitates every finite clock
at every prime, tends to infinity in the real place, and cannot hit 1 by its
own index. -/
theorem exists_terminating_imitation_all_clocks (n : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Filter.Tendsto (fun h => (f h : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ h, (∃ j, (Collatz.shortcutStep^[j]) (f h) = 1) ∧
        (∀ j ≤ h, (Collatz.shortcutStep^[j]) (f h) ≠ 1) ∧
        (imitationModulus h : ℤ) ∣ (f h : ℤ) - (n : ℤ)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (j : ℕ),
        Filter.Tendsto (fun h => ((Collatz.shortcutStep^[j]) (f h) : ℚ_[p]))
          Filter.atTop (𝓝 ((Collatz.shortcutStep^[j]) n : ℚ_[p])) := by
  obtain ⟨f, hmono, hf⟩ := exists_imitation_sequence n
  refine ⟨f, hmono, ?_, ?_, ?_⟩
  · exact (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun m : ℕ => (m : ℝ)) Filter.atTop Filter.atTop).comp hmono.tendsto_atTop
  · intro h
    obtain ⟨j, hj⟩ := (hf h).1
    have hU : Collatz.CrandallTree.U 3 = Collatz.shortcutStep := funext crandall_eq_shortcut
    have hterm : (Collatz.shortcutStep^[j]) (f h) = 1 := by simpa only [hU] using hj
    have hlarge : 2 ^ h < f h := lt_of_le_of_lt (le_max_right _ _) (hf h).2.2
    exact ⟨⟨j, hterm⟩, shortcut_no_early_one (f h) h hlarge, (hf h).2.1⟩
  · intro p _ j
    exact imitation_every_clock_padic_tendsto f n p j (fun h => (hf h).2.1)

/-! ## The fixed curve and the physical real marks -/

/-- The fixed curve `E₆ : Y² = X³ + 1` over the indicated coefficient ring. -/
def e6 (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := 1

theorem e6_equation {R : Type*} [CommRing R] (x y : R) :
    (e6 R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 1 ↔ _
  simp

theorem e6_discriminant : (e6 ℝ).Δ = -432 := by
  norm_num [e6, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Positive real cube root. Its argument is nonnegative in every use below. -/
def cubeRoot (t : ℝ) : ℝ := t ^ ((3 : ℝ)⁻¹)

theorem cubeRoot_cubed {t : ℝ} (ht : 0 ≤ t) : cubeRoot t ^ 3 = t := by
  simpa [cubeRoot] using Real.rpow_inv_natCast_pow ht (by decide : 3 ≠ 0)

theorem cubeRoot_pos {t : ℝ} (ht : 0 < t) : 0 < cubeRoot t := by
  exact Real.rpow_pos_of_pos ht _

/-- A physical cube root of a nonnegative rational is algebraic over `ℚ`. -/
theorem cubeRoot_rational_algebraic (t : ℚ) (ht : 0 ≤ t) :
    IsAlgebraic ℚ (cubeRoot (t : ℝ)) := by
  refine ⟨(Polynomial.X : Polynomial ℚ) ^ 3 - Polynomial.C t,
    Polynomial.X_pow_sub_C_ne_zero (by decide) t, ?_⟩
  have htr : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change cubeRoot (t : ℝ) ^ 3 - (t : ℝ) = 0
  rw [cubeRoot_cubed htr, sub_self]

def markRadicand (u v : ℝ) : ℝ := 4 * u * v / (v - u) ^ 2

def markX (u v : ℝ) : ℝ := cubeRoot (markRadicand u v)

def markY (u v : ℝ) : ℝ := (u + v) / (v - u)

theorem markRadicand_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hvu : v ≠ u) : 0 < markRadicand u v := by
  unfold markRadicand
  positivity

theorem markX_cubed {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≠ u) :
    markX u v ^ 3 = markRadicand u v :=
  cubeRoot_cubed (markRadicand_pos hu hv hvu).le

/-- The physical coordinates at rational positive inputs are algebraic; the
construction of their common Kummer field is a separate step. -/
theorem rational_mark_coordinates_algebraic (u v : ℚ) (hu : 0 < u) (hv : 0 < v) :
    IsAlgebraic ℚ (markX (u : ℝ) (v : ℝ)) ∧
      IsAlgebraic ℚ (markY (u : ℝ) (v : ℝ)) := by
  let t : ℚ := 4 * u * v / (v - u) ^ 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcast : (t : ℝ) = markRadicand (u : ℝ) (v : ℝ) := by
    dsimp [t, markRadicand]
    push_cast
    rfl
  constructor
  · rw [markX, ← hcast]
    exact cubeRoot_rational_algebraic t ht
  · simpa [markY] using (isAlgebraic_ratCast (A := ℝ) ℚ ((u + v) / (v - u)))

/-- The physical formula satisfies the equation of the fixed curve. -/
theorem mark_equation {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≠ u) :
    (e6 ℝ).toAffine.Equation (markX u v) (markY u v) := by
  rw [e6_equation, markX_cubed hu hv hvu]
  unfold markY markRadicand
  field_simp
  ring

theorem mark_nonsingular {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≠ u) :
    (e6 ℝ).toAffine.Nonsingular (markX u v) (markY u v) := by
  apply ((e6 ℝ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp
  · exact mark_equation hu hv hvu
  · rw [e6_discriminant]
    norm_num

/-- A literal Mathlib elliptic point, with the prescribed positive real root. -/
def physicalMark (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hvu : v ≠ u) :
    (e6 ℝ).toAffine.Point :=
  .some (markX u v) (markY u v) (mark_nonsingular hu hv hvu)

def B (x : ℝ) : ℝ := x + 1
def C (x : ℝ) : ℝ := x + 10
def D (x : ℝ) : ℝ := x + 5
def Z (x : ℝ) : ℝ := (3 * x + 1) / 2

/-- The ordered `(U,V)` inputs for the four terms of the actual cover change. -/
def seamU (x : ℝ) : Fin 4 → ℝ := ![C x, 3 * B x / 2, C x, 3 * D x / 2]
def seamV (x : ℝ) : Fin 4 → ℝ := ![B x, Z x, D x, Z x]

theorem seam_gap (x : ℝ) (i : Fin 4) :
    seamU x i - seamV x i = (![9, 1, 5, 7] : Fin 4 → ℝ) i := by
  fin_cases i <;> norm_num [seamU, seamV, B, C, D, Z] <;> ring

theorem seam_inputs (x : ℝ) (hx : 5 ≤ x) (i : Fin 4) :
    0 < seamU x i ∧ 0 < seamV x i ∧ seamV x i ≠ seamU x i := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [seamU, B, C, D, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail] <;> linarith
  · fin_cases i <;>
      simp [seamV, B, D, Z, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail] <;> linarith
  · have hg := seam_gap x i
    have hp : 0 < (![9, 1, 5, 7] : Fin 4 → ℝ) i := by
      fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
    intro heq
    rw [heq, sub_self] at hg
    linarith

theorem seam_gap_pos (x : ℝ) (i : Fin 4) : 0 < seamU x i - seamV x i := by
  rw [seam_gap]
  fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

/-- All four physical marks have positive abscissa and lie on the strict
negative ordinate branch. -/
theorem seam_physical_branches (x : ℝ) (hx : 5 ≤ x) (i : Fin 4) :
    0 < markX (seamU x i) (seamV x i) ∧
      markY (seamU x i) (seamV x i) < -1 := by
  obtain ⟨hu, hv, hne⟩ := seam_inputs x hx i
  constructor
  · exact cubeRoot_pos (markRadicand_pos hu hv hne)
  · have hneg : seamV x i - seamU x i < 0 := by
      have hg := seam_gap_pos x i
      linarith
    unfold markY
    apply (div_lt_iff_of_neg hneg).2
    linarith

def seamPoint (x : ℝ) (hx : 5 ≤ x) (i : Fin 4) : (e6 ℝ).toAffine.Point :=
  physicalMark (seamU x i) (seamV x i) (seam_inputs x hx i).1
    (seam_inputs x hx i).2.1 (seam_inputs x hx i).2.2

/-- The chronological complete-cover difference, with its actual signs. -/
def K (x : ℝ) (hx : 5 ≤ x) : (e6 ℝ).toAffine.Point :=
  seamPoint x hx 0 + seamPoint x hx 1 - seamPoint x hx 2 - seamPoint x hx 3

/-- Integer-rank variables, now viewed over the real field. -/
def b (x : ℝ) : ℝ := (x + 1) / 2
def c (x : ℝ) : ℝ := x + 10
def d (x : ℝ) : ℝ := (x + 5) / 2
def z (x : ℝ) : ℝ := (3 * x + 1) / 2

theorem radicand_one (x : ℝ) :
    markRadicand (seamU x 0) (seamV x 0) = 8 * b x * c x / 81 := by
  unfold markRadicand
  have hg : seamV x 0 - seamU x 0 = -9 := by
    have h := seam_gap x 0
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h
    linarith
  rw [hg]
  simp [seamU, seamV, B, C, b, c]
  ring

theorem radicand_two (x : ℝ) :
    markRadicand (seamU x 1) (seamV x 1) = 12 * b x * z x := by
  unfold markRadicand
  have hg : seamV x 1 - seamU x 1 = -1 := by
    have h := seam_gap x 1
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h
    linarith
  rw [hg]
  change 4 * (3 * (x + 1) / 2) * ((3 * x + 1) / 2) / (-1) ^ 2 =
    12 * ((x + 1) / 2) * ((3 * x + 1) / 2)
  ring

theorem radicand_three (x : ℝ) :
    markRadicand (seamU x 2) (seamV x 2) = 8 * c x * d x / 25 := by
  unfold markRadicand
  have hg : seamV x 2 - seamU x 2 = -5 := by
    have h := seam_gap x 2
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h
    linarith
  rw [hg]
  simp [seamU, seamV, C, D, c, d, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

theorem radicand_four (x : ℝ) :
    markRadicand (seamU x 3) (seamV x 3) = 12 * d x * z x / 49 := by
  unfold markRadicand
  have hg : seamV x 3 - seamU x 3 = -7 := by
    have h := seam_gap x 3
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h
    linarith
  rw [hg]
  simp [seamU, seamV, D, Z, d, z, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

theorem affine_charge_relations (x : ℝ) :
    c x = 2 * b x + 9 ∧ d x = b x + 2 ∧ z x = 3 * b x - 1 := by
  dsimp [b, c, d, z]
  constructor
  · ring
  constructor <;> ring

/-! ## Paid cubic classes and the square of four charges -/

/-- The literal multiplicative quotient `F× / F×³`. -/
abbrev CubeClasses (F : Type*) [Field F] :=
  Fˣ ⧸ (powMonoidHom 3 : Fˣ →* Fˣ).range

def cubicClass {F : Type*} [Field F] : Fˣ →* CubeClasses F :=
  QuotientGroup.mk' _

@[simp] theorem cubicClass_cube {F : Type*} [Field F] (a : Fˣ) :
    cubicClass (a ^ 3) = 1 := by
  change ((a ^ 3 : Fˣ) : CubeClasses F) = 1
  exact (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩

/-- After the four constant factors are paid as cubes, the four actual
radicands have classes `bc`, `bz`, `cd`, `dz`. -/
theorem paid_radicand_classes {F : Type*} [Field F] (b c d z k₁ k₂ k₃ k₄ : Fˣ)
    (h₁ : ∃ a : Fˣ, k₁ = a ^ 3) (h₂ : ∃ a : Fˣ, k₂ = a ^ 3)
    (h₃ : ∃ a : Fˣ, k₃ = a ^ 3) (h₄ : ∃ a : Fˣ, k₄ = a ^ 3) :
    cubicClass (k₁ * b * c) = cubicClass (b * c) ∧
    cubicClass (k₂ * b * z) = cubicClass (b * z) ∧
    cubicClass (k₃ * c * d) = cubicClass (c * d) ∧
    cubicClass (k₄ * d * z) = cubicClass (d * z) := by
  obtain ⟨a₁, rfl⟩ := h₁
  obtain ⟨a₂, rfl⟩ := h₂
  obtain ⟨a₃, rfl⟩ := h₃
  obtain ⟨a₄, rfl⟩ := h₄
  have cancelCube (a t : Fˣ) : cubicClass (a ^ 3 * t) = cubicClass t := by
    change QuotientGroup.mk' _ (a ^ 3 * t) = QuotientGroup.mk' _ t
    apply (QuotientGroup.mk'_eq_mk' _).2
    refine ⟨(a⁻¹) ^ 3, ⟨a⁻¹, rfl⟩, ?_⟩
    simp [mul_comm, mul_assoc]
  constructor
  · simpa only [mul_assoc] using cancelCube a₁ (b * c)
  constructor
  · simpa only [mul_assoc] using cancelCube a₂ (b * z)
  constructor
  · simpa only [mul_assoc] using cancelCube a₃ (c * d)
  · simpa only [mul_assoc] using cancelCube a₄ (d * z)

/-- The sole evident square relation is literal in the quotient, without
assuming the three independent classes needed for it to be the only one. -/
theorem square_class_relation {F : Type*} [Field F] (b c d z : Fˣ) :
    cubicClass (b * c) * cubicClass (d * z) =
      cubicClass (b * z) * cubicClass (c * d) := by
  simp only [← map_mul]
  congr 1
  simp [mul_comm, mul_left_comm]

section PaidConstants

variable {F : Type*} [Field F]

/-- The first source constant is a cube once `∛3` is in the base field. -/
theorem factor_one_cube (r₃ : F) (h₃ : r₃ ^ 3 = 3) :
    ∃ a : F, a ^ 3 = 8 / 81 := by
  refine ⟨2 / r₃ ^ 4, ?_⟩
  calc
    (2 / r₃ ^ 4) ^ 3 = 8 / (r₃ ^ 3) ^ 4 := by
      rw [div_pow]
      congr 1 <;> ring
    _ = 8 / 81 := by rw [h₃]; norm_num

/-- The second source constant is a cube once `∛2,∛3` are paid. -/
theorem factor_two_cube (r₂ r₃ : F) (h₂ : r₂ ^ 3 = 2) (h₃ : r₃ ^ 3 = 3) :
    ∃ a : F, a ^ 3 = 12 := by
  refine ⟨r₂ ^ 2 * r₃, ?_⟩
  calc
    (r₂ ^ 2 * r₃) ^ 3 = (r₂ ^ 3) ^ 2 * r₃ ^ 3 := by ring
    _ = 12 := by rw [h₂, h₃]; norm_num

/-- The third source constant is a cube once `∛5` is paid. -/
theorem factor_three_cube (r₅ : F) (h₅ : r₅ ^ 3 = 5) :
    ∃ a : F, a ^ 3 = 8 / 25 := by
  refine ⟨2 / r₅ ^ 2, ?_⟩
  calc
    (2 / r₅ ^ 2) ^ 3 = 8 / (r₅ ^ 3) ^ 2 := by
      rw [div_pow]
      congr 1 <;> ring
    _ = 8 / 25 := by rw [h₅]; norm_num

/-- The fourth source constant is a cube once `∛2,∛3,∛7` are paid. -/
theorem factor_four_cube (r₂ r₃ r₇ : F) (h₂ : r₂ ^ 3 = 2)
    (h₃ : r₃ ^ 3 = 3) (h₇ : r₇ ^ 3 = 7) :
    ∃ a : F, a ^ 3 = 12 / 49 := by
  refine ⟨r₂ ^ 2 * r₃ / r₇ ^ 2, ?_⟩
  calc
    (r₂ ^ 2 * r₃ / r₇ ^ 2) ^ 3 =
        ((r₂ ^ 3) ^ 2 * r₃ ^ 3) / (r₇ ^ 3) ^ 2 := by
      rw [div_pow, mul_pow]
      congr 1 <;> ring
    _ = 12 / 49 := by rw [h₂, h₃, h₇]; norm_num

end PaidConstants

/-- Vertex rows are `b,c,d,z`; columns are `bc,bz,cd` in that order. -/
def edgeMatrix : Matrix (Fin 4) (Fin 3) (ZMod 3) :=
  !![1, 1, 0; 1, 0, 1; 0, 0, 1; 0, 1, 0]

def edgeMinor (omitted : Fin 4) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  edgeMatrix.submatrix omitted.succAbove id

/-- Every choice of three private vertex rows detects the three edge classes. -/
theorem edgeMinor_det_ne_zero (omitted : Fin 4) : (edgeMinor omitted).det ≠ 0 := by
  fin_cases omitted <;> decide

theorem edgeMinor_columns_independent (omitted : Fin 4) :
    LinearIndependent (ZMod 3) (edgeMinor omitted).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero (edgeMinor_det_ne_zero omitted)

theorem square_additive_relation {V : Type*} [AddCommGroup V] (b c d z : V) :
    (b + c) + (d + z) = (b + z) + (c + d) := by
  abel

section PrivateValuations

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

def threeEdges (b c d z : V) : Fin 3 → V := ![b + c, b + z, c + d]

/-- If three normalized private valuations have the indicated incidence
matrix, the three cubic edge classes are independent. -/
theorem threeEdges_independent_of_private_rows (b c d z : V) (omitted : Fin 4)
    (projection : V →ₗ[ZMod 3] (Fin 3 → ZMod 3))
    (hprojection : ∀ i, projection (threeEdges b c d z i) = (edgeMinor omitted).col i) :
    LinearIndependent (ZMod 3) (threeEdges b c d z) := by
  apply LinearIndependent.of_comp projection
  have he : projection ∘ threeEdges b c d z = (edgeMinor omitted).col := by
    funext i
    exact hprojection i
  rw [he]
  exact edgeMinor_columns_independent omitted

/-- The actual area expression of one seam in the degree-two exterior power. -/
def seamArea (b c d z : V) : ⋀[ZMod 3]^2 V :=
  exteriorPower.ιMulti (ZMod 3) 2 ![b - d, c - z]

/-- Two valuation forms evaluate an area by the usual determinant. -/
def areaDetector (φ ψ : V →ₗ[ZMod 3] ZMod 3) : (⋀[ZMod 3]^2 V) →ₗ[ZMod 3] ZMod 3 :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating :
      (Fin 2 → ZMod 3) [⋀^Fin 2]→ₗ[ZMod 3] ZMod 3).compLinearMap
        (LinearMap.pi ![φ, ψ]))

theorem areaDetector_apply (φ ψ : V →ₗ[ZMod 3] ZMod 3) (b c d z : V) :
    areaDetector φ ψ (seamArea b c d z) =
      φ (b - d) * ψ (c - z) - ψ (b - d) * φ (c - z) := by
  rw [areaDetector, seamArea, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp only [AlternatingMap.compLinearMap_apply]
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j => (LinearMap.pi ![φ, ψ]) (![b - d, c - z] i) j
  change A.det = _
  calc
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
    _ = _ := by simp [A, LinearMap.pi_apply]

/-- Private normalized valuations at distinct sites make the actual seam
areas linearly independent. The hypotheses expose the arithmetic private-row
input; this theorem does not assert the later elliptic division obstruction. -/
theorem seamAreas_independent_of_private_valuations {ι : Type*}
    (b c d z : ι → V) (φ ψ : ι → V →ₗ[ZMod 3] ZMod 3)
    (hdiag : ∀ i, φ i (b i - d i) = 1 ∧ ψ i (c i - z i) = 1 ∧
      φ i (c i - z i) = 0 ∧ ψ i (b i - d i) = 0)
    (hprivate : ∀ i j, i ≠ j →
      φ i (b j - d j) = 0 ∧ φ i (c j - z j) = 0) :
    LinearIndependent (ZMod 3) (fun i => seamArea (b i) (c i) (d i) (z i)) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_one
    (fun i => seamArea (b i) (c i) (d i) (z i)) (fun i => areaDetector (φ i) (ψ i))
  · intro i j hij
    obtain ⟨h₁, h₂⟩ := hprivate i j hij
    simp [areaDetector_apply, h₁, h₂]
  · intro i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hdiag i
    simp [areaDetector_apply, h₁, h₂, h₃, h₄]

end PrivateValuations

/-! ## Rational collisions do not disappear after a finite cutoff -/

/-- A positive rational parameter tending to one from below. -/
def collisionT (n : ℕ) : ℚ := ((n : ℚ) + 6) / ((n : ℚ) + 7)

/-- It solves `(x + 1) / (x + 5) = collisionT n ^ 3`. -/
def collisionX (n : ℕ) : ℚ :=
  (5 * collisionT n ^ 3 - 1) / (1 - collisionT n ^ 3)

theorem collisionT_bounds (n : ℕ) : (6 : ℚ) / 7 ≤ collisionT n ∧ collisionT n < 1 := by
  have hden : 0 < (n : ℚ) + 7 := by positivity
  constructor
  · rw [collisionT, le_div_iff₀ hden]
    nlinarith
  · rw [collisionT, div_lt_one hden]
    linarith

theorem collisionT_cube_lt_one (n : ℕ) : collisionT n ^ 3 < 1 := by
  have h := collisionT_bounds n
  have ht : 0 ≤ collisionT n := by linarith
  exact pow_lt_one₀ ht h.2 (by decide)

theorem collisionX_lower (n : ℕ) : 5 ≤ collisionX n := by
  have hb := collisionT_bounds n
  have hc : (3 : ℚ) / 5 ≤ collisionT n ^ 3 :=
    (show (3 : ℚ) / 5 ≤ ((6 : ℚ) / 7) ^ 3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hb.1 3)
  have hd : 0 < 1 - collisionT n ^ 3 := by
    have ht := collisionT_cube_lt_one n
    linarith
  unfold collisionX
  apply (le_div_iff₀ hd).2
  linarith

theorem collision_identity (n : ℕ) :
    (collisionX n + 1) / (collisionX n + 5) = collisionT n ^ 3 := by
  have hden : 1 - collisionT n ^ 3 ≠ 0 := by
    have ht := collisionT_cube_lt_one n
    linarith
  have hx : collisionX n + 5 ≠ 0 := by
    have hl := collisionX_lower n
    linarith
  apply (div_eq_iff hx).2
  unfold collisionX
  field_simp
  ring

theorem collisionT_strictMono : StrictMono collisionT := by
  intro i j hij
  have hi : 0 < (i : ℚ) + 7 := by positivity
  have hj : 0 < (j : ℚ) + 7 := by positivity
  have hij' : (i : ℚ) < (j : ℚ) := by exact_mod_cast hij
  dsimp [collisionT]
  apply (div_lt_div_iff₀ hi hj).2
  nlinarith

theorem collisionX_injective : Function.Injective collisionX := by
  intro i j h
  have hc : collisionT i ^ 3 = collisionT j ^ 3 := by
    calc
      collisionT i ^ 3 = (collisionX i + 1) / (collisionX i + 5) :=
        (collision_identity i).symm
      _ = (collisionX j + 1) / (collisionX j + 5) := by rw [h]
      _ = collisionT j ^ 3 := collision_identity j
  have hi : 0 ≤ collisionT i := by have := collisionT_bounds i; linarith
  have hj : 0 ≤ collisionT j := by have := collisionT_bounds j; linarith
  have ht : collisionT i = collisionT j :=
    (pow_left_strictMonoOn₀ (by decide : 3 ≠ 0)).injOn hi hj hc
  exact collisionT_strictMono.injective ht

/-- Infinitely many rational `x ≥ 5` have the charge ratio `(x+1)/(x+5)`
a cube. Hence a generic full cubic degree cannot dispose of all rational
specializations. No corresponding integer fiber bound is claimed here. -/
theorem infinite_rational_charge_collisions :
    {x : ℚ | 5 ≤ x ∧ ∃ t : ℚ, (x + 1) / (x + 5) = t ^ 3}.Infinite := by
  apply (Set.infinite_range_of_injective collisionX_injective).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨collisionX_lower n, collisionT n, collision_identity n⟩

/-! ## The integer rank mechanism: visibility followed by a two-state fiber

The following finite-dimensional model keeps the proof's actual mechanism:
each point has a finite character-support, and each of its first two labels
is visible in that support even when the four labels collide.  A rational
basis of the sampled points captures their supports without assuming that the
original subgroup is Galois-stable.  Visibility and the two-state fiber are
explicit hypotheses; they are not established here for the elliptic marks.
-/

section RankCounting

variable {S Λ W : Type*} [DecidableEq Λ] [AddCommGroup W]

/-- All character labels appearing in the chosen sampled spanning family. -/
def basisSupport {r : ℕ} (point : S → Λ →₀ W) (basis : Fin r → S) : Finset Λ :=
  Finset.univ.biUnion fun i => (point (basis i)).support

theorem basisSupport_card_le {r : ℕ} (point : S → Λ →₀ W) (basis : Fin r → S)
    (hfour : ∀ i, (point (basis i)).support.card ≤ 4) :
    (basisSupport point basis).card ≤ 4 * r := by
  unfold basisSupport
  calc
    (Finset.univ.biUnion fun i => (point (basis i)).support).card ≤
        ∑ i : Fin r, (point (basis i)).support.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin r, 4 := Finset.sum_le_sum fun i _ => hfour i
    _ = 4 * r := by simp [Nat.mul_comm]

variable [Module ℚ W]

/-- Linear span cannot introduce a new character coordinate. -/
theorem support_subset_basisSupport {r : ℕ} (point : S → Λ →₀ W) (basis : Fin r → S)
    {x : S} (hx : point x ∈ Submodule.span ℚ (Set.range fun i => point (basis i))) :
    (point x).support ⊆ basisSupport point basis := by
  have hspan : Submodule.span ℚ (Set.range fun i => point (basis i)) ≤
      Finsupp.supported W ℚ (basisSupport point basis : Set Λ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (Finsupp.mem_supported ℚ (point (basis i))).2
    intro a ha
    change a ∈ basisSupport point basis
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩
  have hs := (Finsupp.mem_supported ℚ (point x)).1 (hspan hx)
  exact hs

/-- From the actual support mechanism and the at-most-two pair fiber, the
sample size is bounded by `32 r²`.  `r` counts a spanning family, so choosing
a rational basis gives the written rank form. -/
theorem integer_rank_counting {r : ℕ} (sample : Finset S)
    (point : S → Λ →₀ W) (basis : Fin r → S) (labels : S → Λ × Λ)
    (hfour : ∀ i, (point (basis i)).support.card ≤ 4)
    (hspan : ∀ x ∈ sample, point x ∈ Submodule.span ℚ (Set.range fun i => point (basis i)))
    (hvisible₁ : ∀ x ∈ sample, (labels x).1 ∈ (point x).support)
    (hvisible₂ : ∀ x ∈ sample, (labels x).2 ∈ (point x).support)
    (hfiber : ∀ pair ∈ (basisSupport point basis).product (basisSupport point basis),
      (sample.filter fun x => labels x = pair).card ≤ 2) :
    sample.card ≤ 32 * r ^ 2 := by
  let U := basisSupport point basis
  have hU : U.card ≤ 4 * r := basisSupport_card_le point basis hfour
  have hmaps : ∀ x ∈ sample, labels x ∈ U.product U := by
    intro x hx
    have hs := support_subset_basisSupport point basis (hspan x hx)
    exact Finset.mem_product.mpr ⟨hs (hvisible₁ x hx), hs (hvisible₂ x hx)⟩
  have hcount : sample.card ≤ 2 * (U.product U).card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfiber
  have hsq : U.card * U.card ≤ (4 * r) * (4 * r) := Nat.mul_le_mul hU hU
  calc
    sample.card ≤ 2 * (U.card * U.card) := by simpa using hcount
    _ ≤ 2 * ((4 * r) * (4 * r)) := Nat.mul_le_mul_left 2 hsq
    _ = 32 * r ^ 2 := by ring

end RankCounting

end

end Langlands.Seam
