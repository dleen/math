import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic
import Collatz.FullBlock
import Langlands.SourceRank

/-!
# Frobenius histories

The formal power series below retains the actual state and its original clock:
an odd state at time `j` contributes `X ^ (2 ^ j * state)`.  The generic
construction works for any map on natural numbers; its Collatz specialization
uses the actual shortcut map from `Collatz.Corridor`.

The algebraic-transcendental classification of these histories and the
Evertse--Schlickewei--Schmidt estimate are not proved in this file.
-/

open scoped PowerSeries.WithPiTopology Polynomial LaurentSeries RatFunc

namespace Langlands.History

abbrev F₂ := ZMod 2
abbrev Series := PowerSeries F₂

instance : CharP Series 2 :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R := F₂)) 2

/-- The term for one observed state, including the original shortcut clock. -/
noncomputable def term (f : ℕ → ℕ) (n j : ℕ) : Series :=
  if Odd ((f^[j]) n) then PowerSeries.X ^ (2 ^ j * (f^[j]) n) else 0

private theorem coeff_term_eq_zero_of_le (f : ℕ → ℕ) (n d j : ℕ) (h : d ≤ j) :
    PowerSeries.coeff d (term f n j) = 0 := by
  classical
  unfold term
  split_ifs with ho
  · rw [PowerSeries.coeff_X_pow, if_neg]
    have hn : 1 ≤ (f^[j]) n := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hp : j < 2 ^ j := Nat.lt_two_pow_self
    have hm : 2 ^ j ≤ 2 ^ j * (f^[j]) n := by
      exact Nat.le_mul_of_pos_right (2 ^ j) hn
    omega
  · simp

/-- At every coefficient only finitely many clock terms can contribute. -/
theorem summable_term (f : ℕ → ℕ) (n : ℕ) : Summable (term f n) := by
  apply (PowerSeries.WithPiTopology.summable_iff_summable_coeff F₂).2
  intro d
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet (Finset.range d)).subset
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hj (coeff_term_eq_zero_of_le f n d j (Nat.le_of_not_gt h))

/-- The entire Frobenius history as a formal series over the two-element field. -/
noncomputable def history (f : ℕ → ℕ) (n : ℕ) : Series :=
  ∑' j, term f n j

/-- The contribution of the first `t` states in the original clock. -/
noncomputable def head (f : ℕ → ℕ) (n t : ℕ) : Series :=
  ∑ j ∈ Finset.range t, term f n j

private theorem term_add (f : ℕ → ℕ) (n j t : ℕ) :
    term f n (j + t) = (term f ((f^[t]) n) j) ^ (2 ^ t) := by
  classical
  by_cases ho : Odd ((f^[j]) ((f^[t]) n))
  · simp only [term, Function.iterate_add_apply, ho, if_true]
    rw [← pow_mul, pow_add]
    congr 1
    ring
  · simp [term, Function.iterate_add_apply, ho]

private theorem term_succ (f : ℕ → ℕ) (n j : ℕ) :
    term f n (j + 1) = (term f (f n) j) ^ 2 := by
  classical
  by_cases ho : Odd ((f^[j]) (f n))
  · simp only [term, Function.iterate_succ_apply, ho, if_true]
    rw [← pow_mul]
    congr 1
    rw [pow_succ]
    ring
  · simp [term, Function.iterate_succ_apply, ho]

/-- Removing the first state squares the history of the next state. -/
theorem history_step (f : ℕ → ℕ) (n : ℕ) :
    history f n = term f n 0 + (history f (f n)) ^ 2 := by
  have hs := (summable_term f (f n)).map_tsum
    (frobenius Series 2) (continuous_pow 2)
  calc
    history f n = term f n 0 + ∑' j, term f n (j + 1) :=
      (summable_term f n).tsum_eq_zero_add
    _ = term f n 0 + ∑' j, (term f (f n) j) ^ 2 := by
      simp_rw [term_succ]
    _ = term f n 0 + (history f (f n)) ^ 2 := by
      rw [history]
      exact congrArg (term f n 0 + ·) hs.symm

/-- The finite head and the Frobenius-shifted future recover the whole history. -/
theorem history_head (f : ℕ → ℕ) (n t : ℕ) :
    history f n = head f n t + history f ((f^[t]) n) ^ (2 ^ t) := by
  have hs := (summable_term f ((f^[t]) n)).map_tsum
    (iterateFrobenius Series 2 t) (continuous_pow (2 ^ t))
  calc
    history f n = head f n t + ∑' j, term f n (j + t) := by
      exact ((summable_term f n).sum_add_tsum_nat_add t).symm
    _ = head f n t + ∑' j, (term f ((f^[t]) n) j) ^ (2 ^ t) := by
      simp_rw [term_add]
    _ = head f n t + history f ((f^[t]) n) ^ (2 ^ t) := by
      rw [history]
      exact congrArg (head f n t + ·) hs.symm

/-- Every periodic history satisfies its finite Artin--Schreier equation. -/
theorem periodic_equation (f : ℕ → ℕ) (n d : ℕ)
    (hcycle : (f^[d]) n = n) :
    history f n ^ (2 ^ d) + history f n = head f n d := by
  have h := history_head f n d
  rw [hcycle] at h
  simpa [add_comm] using (CharTwo.eq_add_iff_add_eq.mp h)

/-- The head is the image of an explicitly given polynomial. -/
noncomputable def headPolynomial (f : ℕ → ℕ) (n t : ℕ) : F₂[X] :=
  ∑ j ∈ Finset.range t,
    if Odd ((f^[j]) n) then Polynomial.X ^ (2 ^ j * (f^[j]) n) else 0

theorem coe_headPolynomial (f : ℕ → ℕ) (n t : ℕ) :
    (headPolynomial f n t : Series) = head f n t := by
  classical
  apply PowerSeries.ext
  intro k
  simp only [headPolynomial, Polynomial.coeff_coe, Polynomial.finsetSum_coeff, head, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ho : Odd ((f^[j]) n) <;>
    simp [term, ho, Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]

abbrev Base := RatFunc F₂
abbrev Laurent := LaurentSeries F₂

/-- The literal history in `F₂((X))`, the ambient field of the source. -/
noncomputable def laurentHistory (f : ℕ → ℕ) (n : ℕ) : Laurent :=
  (history f n : Laurent)

private theorem head_algebraMap (f : ℕ → ℕ) (n t : ℕ) :
    algebraMap Base Laurent (headPolynomial f n t : Base) = (head f n t : Laurent) := by
  rw [← RatFunc.coe_coe, coe_headPolynomial]

/-- A cycle history is algebraic over `F₂(X)`; the polynomial is the stated
finite Artin--Schreier polynomial, with no classification hypothesis. -/
theorem periodic_algebraic (f : ℕ → ℕ) (n d : ℕ) (hd : 0 < d)
    (hcycle : (f^[d]) n = n) : IsAlgebraic Base (laurentHistory f n) := by
  let q := 2 ^ d
  have hq : 2 ≤ q := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd
    simpa [q] using h
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ 1 := by omega
  let P : Base[X] := Polynomial.X ^ q + Polynomial.X -
    Polynomial.C (headPolynomial f n d : Base)
  refine ⟨P, ?_, ?_⟩
  · have hc : P.coeff q = 1 := by
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_self, Polynomial.coeff_X_of_ne_one hq1,
        Polynomial.coeff_C_of_ne_zero hq0, add_zero, sub_zero]
    intro hP
    rw [hP] at hc
    norm_num at hc
  · have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (periodic_equation f n d hcycle)
    simp only [map_add, map_pow] at he
    dsimp only [P]
    simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [head_algebraMap, ← he]
    exact sub_self _

/-- A finite preperiod preserves algebraicity of a cycle history. -/
theorem eventually_periodic_algebraic (f : ℕ → ℕ) (n t d : ℕ) (hd : 0 < d)
    (hcycle : (f^[d]) ((f^[t]) n) = (f^[t]) n) :
    IsAlgebraic Base (laurentHistory f n) := by
  have ha := periodic_algebraic f ((f^[t]) n) d hd hcycle
  have hh : IsAlgebraic Base (head f n t : Laurent) := by
    rw [← head_algebraMap]
    exact isAlgebraic_algebraMap _
  have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (history_head f n t)
  simp only [map_add, map_pow] at he
  change IsAlgebraic Base ((history f n : Series) : Laurent)
  rw [he]
  exact hh.add (ha.pow _)

/-- All histories have zero constant coefficient, including the zero source. -/
theorem constantCoeff_history (f : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff 0 (history f n) = 0 := by
  rw [history, (summable_term f n).map_tsum (PowerSeries.coeff 0)
    (PowerSeries.WithPiTopology.continuous_coeff F₂ 0)]
  simp [coeff_term_eq_zero_of_le]

/-- The lacunary series `X + X² + X⁴ + ...`, with the literal Frobenius clocks. -/
noncomputable def A : Series := history (fun _ => 1) 1

theorem A_equation : A ^ 2 + A = PowerSeries.X := by
  have h := history_step (fun _ => 1) 1
  have ht : term (fun _ => 1) 1 0 = PowerSeries.X := by
    norm_num [term]
  rw [ht] at h
  change A = PowerSeries.X + A ^ 2 at h
  simpa [add_comm] using (CharTwo.eq_add_iff_add_eq.mp h)

/-- The existing shortcut map from the main Collatz formalization. -/
abbrev shortcut : ℕ → ℕ := Collatz.shortcutStep

/-- The history of the actual natural-number shortcut map. -/
noncomputable def W (n : ℕ) : Series := history shortcut n

theorem shortcut_unit_cycle : (shortcut^[2]) 1 = 1 := by
  simp [Function.iterate_succ_apply]

private theorem unit_head : head shortcut 1 2 = PowerSeries.X := by
  simp [head, Finset.sum_range_succ, term]

/-- The actual unit history has the degree-four Artin--Schreier equation. -/
theorem unit_history_equation : W 1 ^ 4 + W 1 = PowerSeries.X := by
  have h := periodic_equation shortcut 1 2 shortcut_unit_cycle
  simpa [W, unit_head] using h

private theorem quadratic_unique_zero_constant (u v : Series)
    (hu : PowerSeries.coeff 0 u = 0) (hv : PowerSeries.coeff 0 v = 0)
    (h : u ^ 2 + u = v ^ 2 + v) : u = v := by
  have hprod : (u + v) * (u + v + 1) = 0 := by
    calc
      (u + v) * (u + v + 1) = (u + v) ^ 2 + (u + v) := by ring
      _ = (u ^ 2 + u) + (v ^ 2 + v) := by rw [CharTwo.add_sq]; abel
      _ = (u ^ 2 + u) + (u ^ 2 + u) := by rw [← h]
      _ = 0 := CharTwo.add_self_eq_zero _
  rcases mul_eq_zero.mp hprod with hz | hz
  · exact CharTwo.add_eq_zero.mp hz
  · have hc := congrArg (PowerSeries.coeff 0) hz
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hu hv
    simp [hu, hv] at hc

/-- The literal lacunary series is the quadratic element of the unit history. -/
theorem A_eq_unit_history : A = W 1 ^ 2 + W 1 := by
  apply quadratic_unique_zero_constant
  · exact constantCoeff_history (fun _ => 1) 1
  · have hw : PowerSeries.constantCoeff (W 1) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact constantCoeff_history shortcut 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_pow, hw]
    simp
  · rw [A_equation]
    calc
      PowerSeries.X = W 1 ^ 4 + W 1 := unit_history_equation.symm
      _ = (W 1 ^ 2 + W 1) ^ 2 + (W 1 ^ 2 + W 1) := by
        rw [CharTwo.add_sq, ← pow_mul]
        norm_num [add_assoc, CharTwo.add_cancel_left]

/-- The finite polynomial correction in the unit-history decoder. -/
noncomputable def quadraticHead (n t : ℕ) : Series :=
  (head shortcut n t) ^ 2 + head shortcut n t + head (fun _ => 1) 1 t

/-- The auxiliary head has precisely the first `t` pure Frobenius powers. -/
theorem constant_one_head (t : ℕ) :
    head (fun _ => 1) 1 t = ∑ j ∈ Finset.range t, (PowerSeries.X : Series) ^ (2 ^ j) := by
  unfold head
  apply Finset.sum_congr rfl
  intro j _
  have hj : ((fun _ : ℕ => 1)^[j]) 1 = 1 :=
    (show Function.IsFixedPt (fun _ : ℕ => 1) 1 from rfl).iterate j
  simp [term, hj]

/-- At any supplied hit clock, the unit element has the explicit decoder
`A = W_n² + W_n + H² + H + Σ_{j<t} X^(2^j)`. The clock need not be minimal. -/
theorem A_eq_finite_decoder (n t : ℕ) (ht : (shortcut^[t]) n = 1) :
    A = W n ^ 2 + W n + quadraticHead n t := by
  have hw : W n = head shortcut n t + (W 1) ^ (2 ^ t) := by
    have h := history_head shortcut n t
    rw [ht] at h
    exact h
  have hw' : W n + head shortcut n t = (W 1) ^ (2 ^ t) := by
    apply CharTwo.eq_add_iff_add_eq.mp
    simpa [add_comm] using hw
  have hc : ((fun _ : ℕ => 1)^[t]) 1 = 1 :=
    (show Function.IsFixedPt (fun _ : ℕ => 1) 1 from rfl).iterate t
  have ha : A ^ (2 ^ t) + A = head (fun _ => 1) 1 t :=
    periodic_equation (fun _ : ℕ => 1) 1 t hc
  have hp : ((W 1) ^ 2) ^ (2 ^ t) = ((W 1) ^ (2 ^ t)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have haq : A ^ (2 ^ t) = ((W 1) ^ (2 ^ t)) ^ 2 + (W 1) ^ (2 ^ t) := by
    rw [A_eq_unit_history, add_pow_char_pow, hp]
  have ha' : A = head (fun _ => 1) 1 t + A ^ (2 ^ t) := by
    apply CharTwo.add_eq_iff_eq_add.mp
    simpa [add_comm] using ha
  calc
    A = head (fun _ => 1) 1 t + A ^ (2 ^ t) := ha'
    _ = head (fun _ => 1) 1 t + ((W 1) ^ (2 ^ t)) ^ 2 + (W 1) ^ (2 ^ t) := by
      rw [haq]
      abel
    _ = (W n + head shortcut n t) ^ 2 + (W n + head shortcut n t) +
        head (fun _ => 1) 1 t := by rw [hw']; abel
    _ = W n ^ 2 + W n + quadraticHead n t := by
      rw [CharTwo.add_sq]
      dsimp [quadraticHead]
      abel

/-- A finite Frobenius head can be inverted when the tail satisfies a later
Artin--Schreier equation. -/
private theorem recover_frobenius_head (a h v b : Series) (t u : ℕ)
    (ha : a = h + v ^ (2 ^ t)) (hb : v ^ (2 ^ (t + u)) + v = b) :
    v = b + a ^ (2 ^ u) + h ^ (2 ^ u) := by
  have hp := congrArg (fun z : Series => z ^ (2 ^ u)) ha
  rw [add_pow_char_pow, ← pow_mul, ← pow_add] at hp
  have hv : v ^ (2 ^ (t + u)) = a ^ (2 ^ u) + h ^ (2 ^ u) := by
    have hp' : a ^ (2 ^ u) = v ^ (2 ^ (t + u)) + h ^ (2 ^ u) := by
      simpa [add_comm] using hp
    exact (CharTwo.eq_add_iff_add_eq.mp hp').symm
  have hv' : v = b + v ^ (2 ^ (t + u)) := by
    apply CharTwo.add_eq_iff_eq_add.mp
    simpa [add_comm] using hb
  calc
    v = b + v ^ (2 ^ (t + u)) := hv'
    _ = b + (a ^ (2 ^ u) + h ^ (2 ^ u)) := by rw [hv]
    _ = b + a ^ (2 ^ u) + h ^ (2 ^ u) := by abel

/-- A periodic tail is explicitly recovered from the source history and finite
polynomial heads, without an imported separability theorem. -/
theorem recover_periodic_tail (f : ℕ → ℕ) (n t d : ℕ) (hd : 0 < d)
    (hcycle : (f^[d]) ((f^[t]) n) = (f^[t]) n) :
    let r := d * (t + 1)
    let u := r - t
    history f ((f^[t]) n) = head f ((f^[t]) n) r +
      history f n ^ (2 ^ u) + head f n t ^ (2 ^ u) := by
  dsimp only
  let r := d * (t + 1)
  let u := r - t
  have hle : t ≤ r := by
    have h := Nat.mul_le_mul_right (t + 1) hd
    dsimp [r]
    omega
  have htu : t + u = r := Nat.add_sub_of_le hle
  have hcycle' : (f^[r]) ((f^[t]) n) = (f^[t]) n := by
    exact (show Function.IsPeriodicPt f d ((f^[t]) n) from hcycle).mul_const (t + 1)
  have hp := periodic_equation f ((f^[t]) n) r hcycle'
  have hp' : history f ((f^[t]) n) ^ (2 ^ (t + u)) +
      history f ((f^[t]) n) = head f ((f^[t]) n) r := by
    simpa only [htu] using hp
  exact recover_frobenius_head _ _ _ _ t u (history_head f n t) hp'

/-- The actual history field inside `F₂((X))`. -/
noncomputable def historyField (f : ℕ → ℕ) (n : ℕ) : IntermediateField Base Laurent :=
  IntermediateField.adjoin Base {laurentHistory f n}

private theorem history_mem_historyField (f : ℕ → ℕ) (n : ℕ) :
    laurentHistory f n ∈ historyField f n := by
  exact IntermediateField.subset_adjoin Base _ (Set.mem_singleton _)

private theorem head_mem (K : IntermediateField Base Laurent) (f : ℕ → ℕ) (n t : ℕ) :
    (head f n t : Laurent) ∈ K := by
  rw [← head_algebraMap f n t]
  exact K.algebraMap_mem _

/-- Every finite-head source field is contained in the field of its future. -/
theorem historyField_le_future (f : ℕ → ℕ) (n t : ℕ) :
    historyField f n ≤ historyField f ((f^[t]) n) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (rfl : _ = laurentHistory f n)
  have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (history_head f n t)
  simp only [map_add, map_pow] at he
  change ((history f n : Series) : Laurent) ∈ _
  rw [he]
  have hmem : ((history f ((f^[t]) n) : Series) : Laurent) ∈
      historyField f ((f^[t]) n) := by
    exact history_mem_historyField _ _
  exact (historyField f ((f^[t]) n)).add_mem (head_mem _ f n t)
    ((historyField f ((f^[t]) n)).toSubring.pow_mem hmem (2 ^ t))

/-- On a periodic tail the finite-head inclusion is an equality of fields. -/
theorem historyField_eq_periodic_future (f : ℕ → ℕ) (n t d : ℕ) (hd : 0 < d)
    (hcycle : (f^[d]) ((f^[t]) n) = (f^[t]) n) :
    historyField f n = historyField f ((f^[t]) n) := by
  apply le_antisymm (historyField_le_future f n t)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (rfl : _ = laurentHistory f ((f^[t]) n))
  have he := congrArg (HahnSeries.ofPowerSeries ℤ F₂) (recover_periodic_tail f n t d hd hcycle)
  simp only [map_add, map_pow] at he
  change ((history f ((f^[t]) n) : Series) : Laurent) ∈ _
  rw [he]
  have hmem : ((history f n : Series) : Laurent) ∈ historyField f n := by
    exact history_mem_historyField _ _
  exact (historyField f n).add_mem
    ((historyField f n).add_mem (head_mem _ f ((f^[t]) n) _)
      ((historyField f n).toSubring.pow_mem hmem (2 ^ (d * (t + 1) - t))))
    ((historyField f n).toSubring.pow_mem (head_mem _ f n t) (2 ^ (d * (t + 1) - t)))

/-- First-hit-one is an existential forward shortcut clock. -/
def ReachesOne (n : ℕ) : Prop := ∃ t, (shortcut^[t]) n = 1

/-- Reaching one really constructs the quadratic lacunary element in the
source history field. No converse is assumed in this construction. -/
theorem A_mem_of_reachesOne (n : ℕ) (h : ReachesOne n) :
    (A : Laurent) ∈ historyField shortcut n := by
  obtain ⟨t, ht⟩ := h
  have hf : historyField shortcut n = historyField shortcut 1 := by
    have hc : (shortcut^[2]) ((shortcut^[t]) n) = (shortcut^[t]) n := by
      rw [ht]
      exact shortcut_unit_cycle
    simpa [ht] using historyField_eq_periodic_future shortcut n t 2 (by decide) hc
  rw [hf]
  have hA := congrArg (HahnSeries.ofPowerSeries ℤ F₂) A_eq_unit_history
  simp only [map_add, map_pow] at hA
  rw [hA]
  have hw : (W 1 : Laurent) ∈ historyField shortcut 1 := by
    exact history_mem_historyField shortcut 1
  exact (historyField shortcut 1).add_mem
    ((historyField shortcut 1).toSubring.pow_mem hw 2) hw

/-- A forward orbit has a genuinely positive period after a finite head. -/
def EventuallyPeriodic (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ t d, 0 < d ∧ (f^[d]) ((f^[t]) n) = (f^[t]) n

/-- Repetition in a deterministic orbit makes its entire range finite.
This is the generic finite-range form of `Collatz.N07.orbit_le_sup_of_repeat`. -/
theorem finite_range_of_eventuallyPeriodic (f : ℕ → ℕ) (n : ℕ)
    (h : EventuallyPeriodic f n) : (Set.range fun i => (f^[i]) n).Finite := by
  obtain ⟨t, d, hd, hc⟩ := h
  have hre : (f^[t + d]) n = (f^[t]) n := by
    rw [Nat.add_comm t d, Function.iterate_add_apply]
    exact hc
  have hshift (k : ℕ) : (f^[t + k]) n = (f^[t + d + k]) n := by
    rw [Nat.add_comm t k, Function.iterate_add_apply,
      Nat.add_comm (t + d) k, Function.iterate_add_apply, hre]
  have hrep : ∀ k, ∃ l, l < t + d ∧ (f^[k]) n = (f^[l]) n := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < t + d
      · exact ⟨k, hk, rfl⟩
      · have hs := hshift (k - (t + d))
        rw [show t + d + (k - (t + d)) = k by omega] at hs
        obtain ⟨l, hl, he⟩ := ih (t + (k - (t + d))) (by omega)
        exact ⟨l, hl, hs.symm.trans he⟩
  apply ((Finset.range (t + d)).finite_toSet.image (fun i => (f^[i]) n)).subset
  rintro _ ⟨k, rfl⟩
  obtain ⟨l, hl, he⟩ := hrep k
  exact ⟨l, by simpa using hl, he.symm⟩

/-- An aperiodic deterministic orbit has no repeated state. -/
theorem orbit_injective_of_not_eventuallyPeriodic (f : ℕ → ℕ) (n : ℕ)
    (h : ¬ EventuallyPeriodic f n) : Function.Injective (fun i => (f^[i]) n) := by
  intro i j heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · apply h
    refine ⟨i, j - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  · apply h
    refine ⟨j, i - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hji.le]
    exact heq

/-- The aperiodic half of the history-field classification is an explicit
literature/source input, not a consequence of the finite-head algebra above. -/
def AperiodicTranscendenceImport : Prop :=
  ∀ n, 0 < n → ¬ EventuallyPeriodic shortcut n →
    Transcendental Base (laurentHistory shortcut n)

/-- Only the aperiodic direction is imported: periodic algebraicity is proved
above using the actual Artin--Schreier polynomial. -/
theorem history_algebraic_iff_eventuallyPeriodic
    (hclass : AperiodicTranscendenceImport) (n : ℕ) (hn : 0 < n) :
    IsAlgebraic Base (laurentHistory shortcut n) ↔ EventuallyPeriodic shortcut n := by
  constructor
  · intro ha
    by_contra hp
    exact hclass n hn hp ha
  · rintro ⟨t, d, hd, hc⟩
    exact eventually_periodic_algebraic shortcut n t d hd hc

/-- The separate field-intersection input which excludes nonunit cycles as
well as escape. -/
def QuadraticDetectorImport : Prop :=
  ∀ n, 0 < n → (A : Laurent) ∈ historyField shortcut n → ReachesOne n

/-- The unit detector is conditional only in its classification direction. -/
theorem A_mem_iff_reachesOne (hclass : QuadraticDetectorImport) (n : ℕ) (hn : 0 < n) :
    (A : Laurent) ∈ historyField shortcut n ↔ ReachesOne n :=
  ⟨hclass n hn, A_mem_of_reachesOne n⟩

/-- The three integral coordinates in the complete-block S-unit equation. -/
structure SignedTriple where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

/-- All seven nonempty subsums are nonzero. -/
def Nondegenerate (u : SignedTriple) : Prop :=
  u.x ≠ 0 ∧ u.y ≠ 0 ∧ u.z ≠ 0 ∧ u.x + u.y ≠ 0 ∧
    u.x + u.z ≠ 0 ∧ u.y + u.z ≠ 0 ∧ u.x + u.y + u.z ≠ 0

/-- The genuine three-variable, coefficient-one S-unit solutions whose
rational prime-valuation vectors lie in a specified finite-rank space. -/
def sUnitSolutions (V : Submodule ℚ SourceRank.ValuationSpace) : Set SignedTriple :=
  {u | u.x + u.y + u.z = 1 ∧ Nondegenerate u ∧
    SourceRank.valuation u.x.natAbs ∈ V ∧ SourceRank.valuation u.y.natAbs ∈ V ∧
      SourceRank.valuation u.z.natAbs ∈ V}

/-- Explicit imported ESS specialization, including the rational-valuation
rank dictionary: the scalar group cut out by `V` has rank at most `dim V`,
so its cube has rank at most `3 dim V`. The factor `18^9` is the `q = 3`
case of Evertse--Schlickewei--Schmidt, Theorem 1.1. This is a hypothesis,
not an asserted formal proof of ESS or of the valuation-group dictionary. -/
def ESS3ValuationImport : Prop :=
  ∀ V : Submodule ℚ SourceRank.ValuationSpace, Module.Finite ℚ V →
    (sUnitSolutions V).Finite ∧
      ((sUnitSolutions V).ncard : ℝ) ≤
        Real.exp ((18 : ℝ) ^ 9 * (3 * (Module.finrank ℚ V : ℝ) + 1))

/-- The weaker finiteness-only specialization is sufficient for the qualitative
whole-orbit bridge; the numerical bound is needed only for quantitative claims. -/
def ESS3FinitenessImport : Prop :=
  ∀ V : Submodule ℚ SourceRank.ValuationSpace, Module.Finite ℚ V →
    (sUnitSolutions V).Finite

theorem ess3Finiteness_of_bound (hESS : ESS3ValuationImport) : ESS3FinitenessImport :=
  fun V hf => (hESS V hf).1

/-- The original anchor and base primes cost at most three scalar ranks,
yielding the exact `exp(18^9 (3R + 10))` bound of the written argument. -/
theorem ess_frame_bound (hESS : ESS3ValuationImport) (s : ℕ → ℕ)
    (hs : SourceRank.FiniteCoreRank s) :
    (sUnitSolutions (SourceRank.sUnitFrame s)).Finite ∧
      ((sUnitSolutions (SourceRank.sUnitFrame s)).ncard : ℝ) ≤
        Real.exp ((18 : ℝ) ^ 9 *
          (3 * (Module.finrank ℚ (SourceRank.relativeSpan s (s 0)) : ℝ) + 10)) := by
  obtain ⟨hf, hb⟩ := hESS _ (SourceRank.sUnitFrame_finite s hs)
  refine ⟨hf, hb.trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hr : (Module.finrank ℚ (SourceRank.sUnitFrame s) : ℝ) ≤
      (Module.finrank ℚ (SourceRank.relativeSpan s (s 0)) : ℝ) + 3 := by
    exact_mod_cast SourceRank.sUnitFrame_finrank_le s hs
  nlinarith [show (0 : ℝ) ≤ (18 : ℝ) ^ 9 by positivity]

/-- After the initial even coast, this is the first odd source. -/
def firstOdd (n : ℕ) : ℕ := Collatz.TargetPredecessorSeed.oddPart n

/-- Successive starts of the actual maximal odd-ascent/full-coast blocks. -/
def blockStarts (n i : ℕ) : ℕ := (Collatz.FullBlock.step^[i]) (firstOdd n)

/-- The shortcut clock paid by the first `i` complete blocks. -/
def blockClock (n i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,
    (Collatz.FullBlock.k (blockStarts n j) + Collatz.FullBlock.ell (blockStarts n j))

private theorem firstOdd_iterate (n : ℕ) :
    (shortcut^[padicValNat 2 n]) n = firstOdd n := by
  calc
    (shortcut^[padicValNat 2 n]) n =
        (shortcut^[padicValNat 2 n]) (2 ^ padicValNat 2 n * firstOdd n) :=
      congrArg _ (Collatz.TargetPredecessorSeed.oddPart_factorization n).symm
    _ = firstOdd n := Collatz.HercherCycleData.iterate_halve _ _

private theorem blockStarts_succ (n i : ℕ) :
    blockStarts n (i + 1) = Collatz.FullBlock.step (blockStarts n i) := by
  simp only [blockStarts, Function.iterate_succ_apply']

private theorem blockStarts_odd (n : ℕ) (hn : 0 < n) (i : ℕ) : Odd (blockStarts n i) := by
  induction i with
  | zero =>
      simpa [blockStarts, firstOdd] using Collatz.TargetPredecessorSeed.oddPart_odd hn
  | succ i ih =>
      rw [blockStarts_succ]
      exact Collatz.FullBlock.step_odd ih

private theorem blockClock_succ (n i : ℕ) :
    blockClock n (i + 1) = blockClock n i + Collatz.FullBlock.k (blockStarts n i) +
      Collatz.FullBlock.ell (blockStarts n i) := by
  simp only [blockClock, Finset.sum_range_succ, add_assoc]

/-- Each block start is an actual shortcut iterate at its exact accumulated clock. -/
theorem blockStarts_iterate (n i : ℕ) :
    (shortcut^[blockClock n i + padicValNat 2 n]) n = blockStarts n i := by
  have hblock : ∀ i, (shortcut^[blockClock n i]) (firstOdd n) = blockStarts n i := by
    intro j
    induction j with
    | zero => simp [blockClock, blockStarts]
    | succ j ih =>
        rw [blockClock_succ, add_assoc, Nat.add_comm (blockClock n j),
          Function.iterate_add_apply, ih, Collatz.FullBlock.iterate_full_block,
          blockStarts_succ]
  rw [Function.iterate_add_apply, firstOdd_iterate, hblock]

private theorem blockClock_strictMono (n : ℕ) (hn : 0 < n) : StrictMono (blockClock n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hk := Collatz.FullBlock.k_pos (blockStarts_odd n hn i)
  rw [blockClock_succ]
  omega

private theorem blockStarts_injective (n : ℕ) (hn : 0 < n)
    (h : ¬ EventuallyPeriodic shortcut n) : Function.Injective (blockStarts n) := by
  have horbit := orbit_injective_of_not_eventuallyPeriodic shortcut n h
  have hclock := (blockClock_strictMono n hn).injective
  intro i j hij
  apply hclock
  apply Nat.add_right_cancel (m := padicValNat 2 n)
  apply horbit
  simpa only [blockStarts_iterate] using hij

/-- Eventual periodicity forces finite rank of the actual whole-orbit cores. -/
theorem finiteBlockRank_of_eventuallyPeriodic (n : ℕ)
    (h : EventuallyPeriodic shortcut n) :
    SourceRank.FiniteShiftedCoreRank (blockStarts n) := by
  apply SourceRank.finiteShiftedCoreRank_of_finite_range
  apply (finite_range_of_eventuallyPeriodic shortcut n h).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨blockClock n i + padicValNat 2 n, blockStarts_iterate n i⟩

/-- The six-free shifted core at each actual complete-block start. -/
def blockCores (n i : ℕ) : ℕ := SourceRank.shiftedCore (blockStarts n i)

/-- The literal triple `X + Y + Z = 1` of successive complete blocks. -/
def blockTriple (n i : ℕ) : SignedTriple :=
  let x := blockStarts n i
  let x' := blockStarts n (i + 1)
  ⟨((3 ^ Collatz.FullBlock.k x * Collatz.FullBlock.a x : ℕ) : ℤ),
    ((2 ^ Collatz.FullBlock.ell x : ℕ) : ℤ),
    -((2 ^ (Collatz.FullBlock.ell x + Collatz.FullBlock.k x') *
      Collatz.FullBlock.a x' : ℕ) : ℤ)⟩

private theorem blockTriple_sum (n i : ℕ) :
    (blockTriple n i).x + (blockTriple n i).y + (blockTriple n i).z = 1 := by
  have hp : 1 ≤ 2 ^ Collatz.FullBlock.ell (blockStarts n i) :=
    Nat.one_le_pow _ _ (by decide)
  have h := congrArg (fun v : ℕ => (v : ℤ))
    (Collatz.FullBlock.adjacent_identity (blockStarts n i))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hp,
    Nat.cast_one, Nat.cast_ofNat] at h
  dsimp [blockTriple]
  rw [blockStarts_succ]
  omega

private theorem blockTriple_nondegenerate (n : ℕ) (hn : 0 < n) (i : ℕ) :
    Nondegenerate (blockTriple n i) := by
  have hk := Collatz.FullBlock.k_pos (blockStarts_odd n hn i)
  have he := Collatz.FullBlock.ell_pos (blockStarts_odd n hn i)
  have ha := Collatz.FullBlock.a_pos (blockStarts n i)
  have h3 : 3 ≤ 3 ^ Collatz.FullBlock.k (blockStarts n i) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hk
  have h2 : 2 ≤ 2 ^ Collatz.FullBlock.ell (blockStarts n i) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hx : (3 : ℤ) ≤ (blockTriple n i).x := by
    have hn' : 3 ≤ 3 ^ Collatz.FullBlock.k (blockStarts n i) *
        Collatz.FullBlock.a (blockStarts n i) :=
      h3.trans (Nat.le_mul_of_pos_right _ ha)
    change (3 : ℤ) ≤ (((3 ^ Collatz.FullBlock.k (blockStarts n i) *
      Collatz.FullBlock.a (blockStarts n i)) : ℕ) : ℤ)
    exact_mod_cast hn'
  have hy : (2 : ℤ) ≤ (blockTriple n i).y := by
    change (2 : ℤ) ≤ (((2 ^ Collatz.FullBlock.ell (blockStarts n i)) : ℕ) : ℤ)
    exact_mod_cast h2
  have hsum := blockTriple_sum n i
  unfold Nondegenerate
  omega

private theorem valuation_pow_mem (V : Submodule ℚ SourceRank.ValuationSpace)
    (b k : ℕ) (hb : SourceRank.valuation b ∈ V) :
    SourceRank.valuation (b ^ k) ∈ V := by
  rw [SourceRank.valuation_pow]
  exact V.smul_mem _ hb

private theorem valuation_mul_mem (V : Submodule ℚ SourceRank.ValuationSpace)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : SourceRank.valuation a ∈ V) (hvb : SourceRank.valuation b ∈ V) :
    SourceRank.valuation (a * b) ∈ V := by
  rw [SourceRank.valuation_mul ha hb]
  exact V.add_mem hva hvb

private theorem blockTriple_mem_frame (n : ℕ) (hn : 0 < n) (i : ℕ)
    (V : Submodule ℚ SourceRank.ValuationSpace)
    (h2 : SourceRank.valuation 2 ∈ V) (h3 : SourceRank.valuation 3 ∈ V)
    (ha : SourceRank.valuation (Collatz.FullBlock.a (blockStarts n i)) ∈ V)
    (ha' : SourceRank.valuation (Collatz.FullBlock.a (blockStarts n (i + 1))) ∈ V) :
    blockTriple n i ∈ sUnitSolutions V := by
  have hx : SourceRank.valuation
      (3 ^ Collatz.FullBlock.k (blockStarts n i) *
        Collatz.FullBlock.a (blockStarts n i)) ∈ V :=
    valuation_mul_mem V (by positivity) (Collatz.FullBlock.a_pos _).ne'
      (valuation_pow_mem V 3 _ h3) ha
  have hy : SourceRank.valuation (2 ^ Collatz.FullBlock.ell (blockStarts n i)) ∈ V :=
    valuation_pow_mem V 2 _ h2
  have hz : SourceRank.valuation
      (2 ^ (Collatz.FullBlock.ell (blockStarts n i) +
        Collatz.FullBlock.k (blockStarts n (i + 1))) *
          Collatz.FullBlock.a (blockStarts n (i + 1))) ∈ V :=
    valuation_mul_mem V (by positivity) (Collatz.FullBlock.a_pos _).ne'
      (valuation_pow_mem V 2 _ h2) ha'
  refine ⟨blockTriple_sum n i, blockTriple_nondegenerate n hn i, ?_, ?_, ?_⟩
  · simpa only [blockTriple, Int.natAbs_natCast] using hx
  · simpa only [blockTriple, Int.natAbs_natCast] using hy
  · simpa only [blockTriple, Int.natAbs_neg, Int.natAbs_natCast] using hz

/-- Every actual block triple is a nondegenerate solution in the paid frame. -/
theorem blockTriple_mem_sUnitSolutions (n : ℕ) (hn : 0 < n) (i : ℕ) :
    blockTriple n i ∈ sUnitSolutions (SourceRank.sUnitFrame (blockCores n)) := by
  apply blockTriple_mem_frame n hn i
  · exact SourceRank.sUnitFrame_two_mem _
  · exact SourceRank.sUnitFrame_three_mem _
  · exact SourceRank.valuation_fullBlock_a_mem_frame (blockStarts n) i
  · exact SourceRank.valuation_fullBlock_a_mem_frame (blockStarts n) (i + 1)

/-- On an aperiodic orbit distinct blocks give distinct ESS triples: equal
first coordinates have equal peaks, hence equal next block starts. -/
private theorem blockTriple_injective (n : ℕ) (hn : 0 < n)
    (h : ¬ EventuallyPeriodic shortcut n) : Function.Injective (blockTriple n) := by
  have hinj := blockStarts_injective n hn h
  intro i j hij
  have hx := congrArg SignedTriple.x hij
  change (((3 ^ Collatz.FullBlock.k (blockStarts n i) *
      Collatz.FullBlock.a (blockStarts n i)) : ℕ) : ℤ) =
    (((3 ^ Collatz.FullBlock.k (blockStarts n j) *
      Collatz.FullBlock.a (blockStarts n j)) : ℕ) : ℤ) at hx
  have hx' : 3 ^ Collatz.FullBlock.k (blockStarts n i) *
      Collatz.FullBlock.a (blockStarts n i) =
      3 ^ Collatz.FullBlock.k (blockStarts n j) *
        Collatz.FullBlock.a (blockStarts n j) := by exact_mod_cast hx
  have hp : Collatz.FullBlock.peak (blockStarts n i) =
      Collatz.FullBlock.peak (blockStarts n j) := by
    dsimp [Collatz.FullBlock.peak]
    rw [hx']
  have hs : Collatz.FullBlock.step (blockStarts n i) =
      Collatz.FullBlock.step (blockStarts n j) := by
    dsimp [Collatz.FullBlock.step]
    rw [hp]
  apply Nat.add_right_cancel (m := 1)
  apply hinj
  simpa only [blockStarts_succ] using hs

/-- A finite set of actual frame solutions alone forces periodicity. -/
theorem eventuallyPeriodic_of_finiteSUnitSolutions (n : ℕ) (hn : 0 < n)
    (hf : (sUnitSolutions (SourceRank.sUnitFrame (blockCores n))).Finite) :
    EventuallyPeriodic shortcut n := by
  by_contra hp
  have hi := blockTriple_injective n hn hp
  have hsubset : Set.range (blockTriple n) ⊆
      sUnitSolutions (SourceRank.sUnitFrame (blockCores n)) := by
    rintro _ ⟨i, rfl⟩
    exact blockTriple_mem_sUnitSolutions n hn i
  exact (Set.infinite_range_of_injective hi) (hf.subset hsubset)

/-- ESS finiteness rules out an aperiodic positive orbit whose actual
shifted-core rank is finite. -/
theorem eventuallyPeriodic_of_finiteBlockRank (hESS : ESS3FinitenessImport)
    (n : ℕ) (hn : 0 < n) (hr : SourceRank.FiniteShiftedCoreRank (blockStarts n)) :
    EventuallyPeriodic shortcut n := by
  have hr' : SourceRank.FiniteCoreRank (blockCores n) := hr
  exact eventuallyPeriodic_of_finiteSUnitSolutions n hn
    (hESS _ (SourceRank.sUnitFrame_finite (blockCores n) hr'))

/-- Whole-orbit finite shifted-core rank is equivalent to eventual periodicity,
conditional on the three-variable ESS finiteness specialization. -/
theorem finiteBlockRank_iff_eventuallyPeriodic (hESS : ESS3FinitenessImport)
    (n : ℕ) (hn : 0 < n) :
    SourceRank.FiniteShiftedCoreRank (blockStarts n) ↔ EventuallyPeriodic shortcut n :=
  ⟨eventuallyPeriodic_of_finiteBlockRank hESS n hn, finiteBlockRank_of_eventuallyPeriodic n⟩

/-- The same equivalence also covers zero, whose shortcut orbit is fixed. -/
theorem finiteBlockRank_iff_eventuallyPeriodic_all (hESS : ESS3FinitenessImport) (n : ℕ) :
    SourceRank.FiniteShiftedCoreRank (blockStarts n) ↔ EventuallyPeriodic shortcut n := by
  by_cases hn : n = 0
  · subst n
    have hp : EventuallyPeriodic shortcut 0 := by
      refine ⟨0, 1, by decide, ?_⟩
      simp [shortcut, Collatz.shortcutStep]
    exact ⟨fun _ => hp, finiteBlockRank_of_eventuallyPeriodic 0⟩
  · exact finiteBlockRank_iff_eventuallyPeriodic hESS n (Nat.pos_of_ne_zero hn)

/-- The whole-orbit rank/history bridge, with ESS and the aperiodic history
classification exposed as separate imported hypotheses. -/
theorem finiteBlockRank_iff_history_algebraic (hESS : ESS3FinitenessImport)
    (hclass : AperiodicTranscendenceImport) (n : ℕ) (hn : 0 < n) :
    SourceRank.FiniteShiftedCoreRank (blockStarts n) ↔
      IsAlgebraic Base (laurentHistory shortcut n) :=
  (finiteBlockRank_iff_eventuallyPeriodic hESS n hn).trans
    (history_algebraic_iff_eventuallyPeriodic hclass n hn).symm

/-- The first `h + 1` starts, held at the last start after that finite window. -/
def prefixBlockStarts (n h i : ℕ) : ℕ := blockStarts n (min i h)

/-- Cores seen on the endpoints of the first `h` complete edges. -/
def prefixBlockCores (n h i : ℕ) : ℕ := SourceRank.shiftedCore (prefixBlockStarts n h i)

/-- Rank of the finite core family, anchored at its actual first core. -/
noncomputable def prefixBlockRank (n h : ℕ) : ℕ :=
  Module.finrank ℚ (SourceRank.relativeSpan (prefixBlockCores n h) (prefixBlockCores n h 0))

private theorem prefixBlockCores_finiteRank (n h : ℕ) :
    SourceRank.FiniteCoreRank (prefixBlockCores n h) := by
  apply SourceRank.finiteCoreRank_of_finite_range
  apply (Set.finite_range (fun i : Fin (h + 1) => prefixBlockCores n h i)).subset
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨min i h, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ?_⟩
  change SourceRank.shiftedCore (blockStarts n (min (min i h) h)) =
    SourceRank.shiftedCore (blockStarts n (min i h))
  rw [min_eq_left (Nat.min_le_right _ _)]

private theorem blockTriple_mem_prefixFrame (n : ℕ) (hn : 0 < n) (h i : ℕ) (hi : i < h) :
    blockTriple n i ∈ sUnitSolutions (SourceRank.sUnitFrame (prefixBlockCores n h)) := by
  apply blockTriple_mem_frame n hn i
  · exact SourceRank.sUnitFrame_two_mem _
  · exact SourceRank.sUnitFrame_three_mem _
  · have ha : SourceRank.valuation (Collatz.FullBlock.a (prefixBlockStarts n h i)) ∈
        SourceRank.sUnitFrame (prefixBlockCores n h) :=
      SourceRank.valuation_fullBlock_a_mem_frame (prefixBlockStarts n h) i
    rw [show prefixBlockStarts n h i = blockStarts n i by
      simp [prefixBlockStarts, min_eq_left hi.le]] at ha
    exact ha
  · have ha : SourceRank.valuation (Collatz.FullBlock.a (prefixBlockStarts n h (i + 1))) ∈
        SourceRank.sUnitFrame (prefixBlockCores n h) :=
      SourceRank.valuation_fullBlock_a_mem_frame (prefixBlockStarts n h) (i + 1)
    rw [show prefixBlockStarts n h (i + 1) = blockStarts n (i + 1) by
      simp [prefixBlockStarts, min_eq_left (Nat.succ_le_iff.mpr hi)]] at ha
    exact ha

/-- The ESS count needs only distinctness of these `h` actual triples, not an
assumption on the infinite orbit. It uses the `h + 1` endpoint cores. -/
theorem prefixBlock_count_bound_of_injective (hESS : ESS3ValuationImport)
    (n : ℕ) (hn : 0 < n) (h : ℕ)
    (htri : Function.Injective (fun i : Fin h => blockTriple n i)) :
    (h : ℝ) ≤ Real.exp ((18 : ℝ) ^ 9 * (3 * (prefixBlockRank n h : ℝ) + 10)) := by
  classical
  have ⟨hf, hb⟩ := ess_frame_bound hESS (prefixBlockCores n h)
    (prefixBlockCores_finiteRank n h)
  let : Fintype (sUnitSolutions (SourceRank.sUnitFrame (prefixBlockCores n h))) := hf.fintype
  let a : Fin h → sUnitSolutions (SourceRank.sUnitFrame (prefixBlockCores n h)) :=
    fun i => ⟨blockTriple n i, blockTriple_mem_prefixFrame n hn h i i.isLt⟩
  have ha : Function.Injective a := by
    intro i j hij
    exact htri (congrArg Subtype.val hij)
  have hcard : h ≤ (sUnitSolutions (SourceRank.sUnitFrame (prefixBlockCores n h))).ncard := by
    have he := Fintype.card_le_of_injective a ha
    simpa only [Fintype.card_fin, Set.fintypeCard_eq_ncard] using he
  have hcard' : (h : ℝ) ≤
      ((sUnitSolutions (SourceRank.sUnitFrame (prefixBlockCores n h))).ncard : ℝ) := by
    exact_mod_cast hcard
  exact hcard'.trans (by simpa only [prefixBlockRank] using hb)

/-- On an aperiodic orbit all actual block triples are distinct. -/
theorem prefixBlock_count_bound (hESS : ESS3ValuationImport) (n : ℕ) (hn : 0 < n)
    (hp : ¬ EventuallyPeriodic shortcut n) (h : ℕ) :
    (h : ℝ) ≤ Real.exp ((18 : ℝ) ^ 9 * (3 * (prefixBlockRank n h : ℝ) + 10)) := by
  apply prefixBlock_count_bound_of_injective hESS n hn h
  intro i j hij
  apply Fin.ext
  exact (blockTriple_injective n hn hp) hij

/-- The quantitative lower bound applies whenever these `h` triples are
distinct, even when the orbit later becomes periodic. -/
theorem prefixBlock_rank_lower_bound_of_injective (hESS : ESS3ValuationImport)
    (n : ℕ) (hn : 0 < n) (h : ℕ) (hh : 0 < h)
    (htri : Function.Injective (fun i : Fin h => blockTriple n i)) :
    Real.log (h : ℝ) / (3 * (18 : ℝ) ^ 9) - 10 / 3 ≤ (prefixBlockRank n h : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hlog : Real.log (h : ℝ) ≤
      (18 : ℝ) ^ 9 * (3 * (prefixBlockRank n h : ℝ) + 10) :=
    (Real.log_le_iff_le_exp hh').2 (prefixBlock_count_bound_of_injective hESS n hn h htri)
  have hden : (0 : ℝ) < 3 * (18 : ℝ) ^ 9 := by positivity
  have hdiv : Real.log (h : ℝ) / (3 * (18 : ℝ) ^ 9) ≤
      (prefixBlockRank n h : ℝ) + 10 / 3 := by
    apply (div_le_iff₀ hden).2
    nlinarith [hlog]
  linarith

/-- The corresponding aperiodic-orbit finite-prefix rank lower bound. -/
theorem prefixBlock_rank_lower_bound (hESS : ESS3ValuationImport) (n : ℕ) (hn : 0 < n)
    (hp : ¬ EventuallyPeriodic shortcut n) (h : ℕ) (hh : 0 < h) :
    Real.log (h : ℝ) / (3 * (18 : ℝ) ^ 9) - 10 / 3 ≤ (prefixBlockRank n h : ℝ) := by
  apply prefixBlock_rank_lower_bound_of_injective hESS n hn h hh
  intro i j hij
  apply Fin.ext
  exact (blockTriple_injective n hn hp) hij

/-!
## Mechanism and remaining inputs

1. At coefficient `m`, all terms with clock `j ≥ m` vanish: any odd state is
   positive and `j < 2^j`. This construction and the finite-head identity
   work for every natural-number map and every source, including zero.
2. A positive-period return gives a nonzero polynomial
   `T^(2^d) + T - H`; the period-zero equation would be vacuous. For a
   periodic tail, the explicit decoder uses the multiple `d * (t + 1)`;
   this simple clock is sufficient and is not claimed minimal. The resulting
   field equality needs no imported separability theorem.
3. The unit two-cycle and zero-constant root uniqueness identify the literal
   lacunary `A` with `W₁² + W₁`. The displayed decoder works at any hit
   clock, not just the first one; the unit-field membership follows.
4. The initial coast and each complete odd-ascent/even-coast block are actual
   shortcut iterates, with strictly increasing accumulated clocks. Positivity
   is used to obtain odd block starts and positive block clocks. Zero is
   separately covered by its fixed orbit.
5. The adjacent-block identity gives an integral triple with first coordinate
   at least 3 and second at least 2, so all seven nonempty subsums are nonzero.
   Equal first coordinates give equal peaks and then equal next starts. Thus
   finite triple solutions alone force an actual positive orbit to repeat.
6. `SourceRank.sUnitFrame` retains the first core and the directions at 2 and
   3; it proves the scalar dimension bill `R + 3`. ESS finiteness suffices for
   the qualitative implication. Its numerical bound gives the source's
   `exp(18^9 (3R + 10))` count and the prefix logarithmic lower bound.
7. A prefix of `h` complete edges uses all `h + 1` endpoint cores. The bound
   needs distinctness only inside that prefix, so it also applies to prefixes
   that later enter a cycle. Neither it nor the orbit equivalence uses FIRST.

The ESS propositions are explicit assumptions; the quantitative one includes
the rational-valuation rank dictionary. Aperiodic-history transcendence and
the converse of the quadratic field detector are separate explicit imports.
No source-derived upper bound for core rank, nonunit-cycle exclusion, or
all-source construction of `A` follows here.
-/

end Langlands.History
