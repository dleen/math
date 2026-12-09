import Collatz.N04WalkAsymptotic
import Collatz.N04ClockMartingale

/-!
# Exact ballot count of the simple walk from one

`prefixes n k` enumerates surviving direction words with `k` down steps.
Words are stored backwards: the head is the most recently appended direction.
The guard is exactly positivity of the new level `1 + n - 2*k`.
The ballot difference is proved from this enumeration, using Pascal's identity;
the middle-binomial count follows by telescoping. No reflection count or tail
asymptotic is passed as a hypothesis.
-/

namespace Collatz.N04WalkReflection

open scoped BigOperators

/-- Number of down directions in a backwards chronological word. -/
def downs : List Bool → ℕ
  | [] => 0
  | true :: w => downs w
  | false :: w => downs w + 1

/-- Every chronological prefix remains strictly above the killing level zero.
The walk starts at one; after `j` directions its level is `1+j-2*downs`.
Since words are stored backwards, chronology is recovered by removing heads.
-/
def safe : List Bool → Prop
  | [] => True
  | b :: w => safe w ∧ 2 * downs (b :: w) ≤ (b :: w).length

/-- Exact surviving words at horizon `n`, partitioned by down-direction count.
The two branches append the latest up/down direction respectively. -/
def prefixes : ℕ → ℕ → List (List Bool)
  | 0, k => if k = 0 then [[]] else []
  | n + 1, k =>
      if 2 * k ≤ n + 1 then
        (prefixes n k).map (fun w => true :: w) ++
          if k = 0 then [] else (prefixes n (k - 1)).map (fun w => false :: w)
      else []

theorem prefixes_zero_downs (n : ℕ) : (prefixes n 0).length = 1 := by
  induction n with
  | zero => simp [prefixes]
  | succ n ih => simpa [prefixes] using ih

theorem prefixes_empty_of_high {n k : ℕ} (h : n < 2 * k) : prefixes n k = [] := by
  cases n with
  | zero => simp [prefixes, show k ≠ 0 by omega]
  | succ n => simp [prefixes, show ¬ 2 * k ≤ n + 1 by omega]

theorem mem_prefixes (n k : ℕ) (w : List Bool) :
    w ∈ prefixes n k ↔ w.length = n ∧ downs w = k ∧ safe w := by
  induction n generalizing k w with
  | zero =>
      cases w with
      | nil => simp [prefixes, downs, safe, eq_comm]
      | cons b w => simp [prefixes]
  | succ n ih =>
      cases w with
      | nil => simp [prefixes, downs, safe]
      | cons b w =>
          cases b with
          | false =>
              by_cases hk : k = 0
              · subst k
                simp [prefixes, downs]
              ·
                by_cases h : 2 * k ≤ n + 1
                · simp [prefixes, h, hk, List.mem_map, ih, downs, safe]
                  intro hl
                  constructor
                  · rintro ⟨hd, hs⟩
                    exact ⟨by omega, hs, by omega⟩
                  · rintro ⟨hd, hs, hb⟩
                    exact ⟨by omega, hs⟩
                · simp only [prefixes, h, ↓reduceIte, List.not_mem_nil,
                    List.length_cons, downs, safe]
                  constructor
                  · intro hf
                    exact hf.elim
                  · rintro ⟨hl, hd, hs, hb⟩
                    omega
          | true =>
              by_cases h : 2 * k ≤ n + 1
              · have hd : (true :: w) ∉
                    (if k = 0 then [] else (prefixes n (k - 1)).map (fun v => false :: v)) := by
                  split_ifs <;> simp
                simp [prefixes, h, hd, ih, downs, safe]
                intro hl hd hs
                omega
              · simp only [prefixes, h, ↓reduceIte, List.not_mem_nil,
                  List.length_cons, downs, safe]
                constructor
                · intro hf
                  exact hf.elim
                · rintro ⟨hl, hd, hs, hb⟩
                  omega

/-- Each finite surviving word is enumerated exactly once. -/
theorem prefixes_nodup (n k : ℕ) : (prefixes n k).Nodup := by
  induction n generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [prefixes, hk]
  | succ n ih =>
      unfold prefixes
      split_ifs with h hk
      · simpa using (ih k).map (fun _ _ h => List.cons.inj h |>.2)
      · apply List.nodup_append'.2
        refine ⟨(ih k).map (fun _ _ h => List.cons.inj h |>.2),
          (ih (k - 1)).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
        apply List.disjoint_left.2
        intro w hu hd
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 hu
        obtain ⟨d, _, heq⟩ := List.mem_map.1 hd
        cases heq
      · simp

/-- Integer ballot difference, proved for the actual finite-word enumeration.
The use of integers keeps subtraction honest before summing endpoint counts. -/
theorem reflection_endpoint (n k : ℕ) :
    ((prefixes n (k + 1)).length : ℤ) =
      if 2 * (k + 1) ≤ n then (n.choose (k + 1) : ℤ) - n.choose k else 0 := by
  induction n generalizing k with
  | zero => simp [prefixes]
  | succ n ih =>
      by_cases h : 2 * (k + 1) ≤ n + 1
      · have hp : 2 * k ≤ n := by omega
        have hrec : ((prefixes (n + 1) (k + 1)).length : ℤ) =
            ((prefixes n (k + 1)).length : ℤ) + (prefixes n k).length := by
          simp [prefixes, h]
        rw [hrec, ih, ite_eq_left h]
        by_cases hi : 2 * (k + 1) ≤ n
        · rw [ite_eq_left hi]
          cases k with
          | zero =>
              rw [prefixes_zero_downs]
              simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_succ_succ',
                Nat.cast_add]
              ring
          | succ k =>
              rw [ih k, ite_eq_left hp, Nat.choose_succ_succ', Nat.choose_succ_succ']
              push_cast
              ring
        · rw [ite_eq_right hi]
          have hn : n = 2 * k + 1 := by omega
          have hs : n.choose (k + 1) = n.choose k := by
            rw [hn]
            exact Nat.choose_symm_half k
          cases k with
          | zero =>
              subst n
              norm_num [prefixes_zero_downs]
          | succ k =>
              rw [ih k, ite_eq_left hp, Nat.choose_succ_succ', Nat.choose_succ_succ', hs]
              push_cast
              ring
      · rw [prefixes_empty_of_high (by omega), ite_eq_right h]
        simp

/-- The endpoint differences telescope through every admissible endpoint. -/
theorem reflection_partial_sum (n m : ℕ) (hm : 2 * m ≤ n) :
    (∑ k ∈ Finset.range (m + 1), ((prefixes n k).length : ℤ)) = n.choose m := by
  induction m with
  | zero => simp [prefixes_zero_downs]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), reflection_endpoint, ite_eq_left hm]
      ring

/-- Exact finite reflection count: survival through `n` directions from one. -/
theorem reflection_count (n : ℕ) :
    (∑ k ∈ Finset.range (n / 2 + 1), (prefixes n k).length) = n.choose (n / 2) := by
  exact_mod_cast reflection_partial_sum n (n / 2) (by omega)

/-- At even horizons the count is exactly the central binomial coefficient. -/
theorem reflection_count_even (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (prefixes (2 * m) k).length) = Nat.centralBinom m := by
  simpa [Nat.centralBinom] using reflection_count (2 * m)

/-- An odd horizon has the same survival probability as the following even
horizon: killing can occur only at odd times. -/
theorem reflection_count_odd (m : ℕ) :
    2 * (∑ k ∈ Finset.range (m + 1), (prefixes (2 * m + 1) k).length) =
      Nat.centralBinom (m + 1) := by
  have hc := reflection_count (2 * m + 1)
  have he : (2 * m + 1) / 2 = m := by omega
  rw [he] at hc
  rw [hc, Nat.centralBinom,
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    Nat.choose_succ_succ', Nat.choose_symm_half]
  omega

noncomputable section

open MeasureTheory
open Collatz.N04ClockMartingale
open scoped ENNReal
open scoped Classical

/-- The cylinder of a backwards chronological word on the original fair tape. -/
def wordCylinder (w : List Bool) : Set Tape :=
  Set.pi (Finset.range w.length) (fun i => {w.reverse.getD i false})

theorem measurableSet_wordCylinder (w : List Bool) : MeasurableSet (wordCylinder w) := by
  exact MeasurableSet.pi (Finset.countable_toSet _)
    (fun _ _ => measurableSet_singleton _)

theorem wordCylinder_mass (w : List Bool) :
    clockTapeLaw (wordCylinder w) = ((2 : ℝ≥0∞)⁻¹) ^ w.length := by
  have hbit (b : Bool) : fairBitLaw {b} = (2 : ℝ≥0∞)⁻¹ := fairBitLaw_singleton b
  have hc := Measure.infinitePi_pi (μ := fun _ : ℕ => fairBitLaw)
    (s := Finset.range w.length) (t := fun i => {w.reverse.getD i false})
    (fun _ _ => measurableSet_singleton _)
  simpa [clockTapeLaw, wordCylinder, hbit] using hc

theorem wordCylinder_real_mass (w : List Bool) :
    clockTapeLaw.real (wordCylinder w) = 1 / (2 : ℝ) ^ w.length := by
  simp [measureReal_def, wordCylinder_mass, div_eq_mul_inv]

/-- Equal-length words have disjoint cylinders unless the words agree. -/
theorem wordCylinder_identifies {w v : List Bool} (h : w.length = v.length)
    {Z : Tape} (hw : Z ∈ wordCylinder w) (hv : Z ∈ wordCylinder v) : w = v := by
  have hr : w.reverse = v.reverse := by
    apply List.ext_getElem (by simpa using h)
    intro i hi hj
    have hiw : i ∈ Finset.range w.length := by simpa using hi
    have hiv : i ∈ Finset.range v.length := by simpa using hj
    have hw' : Z i = w.reverse.getD i false := hw i hiw
    have hv' : Z i = v.reverse.getD i false := hv i hiv
    simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      using hw'.symm.trans hv'
  simpa using congrArg List.reverse hr

def endpointEvent (n k : ℕ) : Set Tape :=
  ⋃ w ∈ (prefixes n k).toFinset, wordCylinder w

theorem measurableSet_endpointEvent (n k : ℕ) : MeasurableSet (endpointEvent n k) :=
  MeasurableSet.iUnion (fun w => MeasurableSet.iUnion (fun _ => measurableSet_wordCylinder w))

theorem endpointEvent_real_mass (n k : ℕ) :
    clockTapeLaw.real (endpointEvent n k) = (prefixes n k).length / (2 : ℝ) ^ n := by
  have hd : Set.PairwiseDisjoint (↑(prefixes n k).toFinset) wordCylinder := by
    intro w hw v hv hne
    apply Set.disjoint_left.2
    intro Z hZw hZv
    have hw' := (mem_prefixes n k w).1 (List.mem_toFinset.1 hw)
    have hv' := (mem_prefixes n k v).1 (List.mem_toFinset.1 hv)
    exact hne (wordCylinder_identifies (hw'.1.trans hv'.1.symm) hZw hZv)
  rw [endpointEvent, measureReal_biUnion_finset hd
    (fun w _ => measurableSet_wordCylinder w)]
  calc
    (∑ w ∈ (prefixes n k).toFinset, clockTapeLaw.real (wordCylinder w)) =
        ∑ _w ∈ (prefixes n k).toFinset, (1 / (2 : ℝ) ^ n) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [wordCylinder_real_mass, ((mem_prefixes n k w).1 (List.mem_toFinset.1 hw)).1]
    _ = (prefixes n k).length / (2 : ℝ) ^ n := by
      simp [List.toFinset_card_of_nodup (prefixes_nodup n k), div_eq_mul_inv]

/-- Simple-walk survival through `n` directions, on the actual IID driver law. -/
def survivalEvent (n : ℕ) : Set Tape :=
  ⋃ k ∈ Finset.range (n / 2 + 1), endpointEvent n k

theorem measurableSet_survivalEvent (n : ℕ) : MeasurableSet (survivalEvent n) :=
  MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun _ => measurableSet_endpointEvent n k))

/-- The finite fair-tape survival probability is a proved count, not a supplier. -/
theorem survival_real_mass (n : ℕ) :
    clockTapeLaw.real (survivalEvent n) = (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (n / 2 + 1))) (endpointEvent n) := by
    intro k _ j _ hne
    apply Set.disjoint_left.2
    intro Z hk hj
    rcases Set.mem_iUnion.1 hk with ⟨w, hw⟩
    rcases Set.mem_iUnion.1 hw with ⟨hw, hZw⟩
    rcases Set.mem_iUnion.1 hj with ⟨v, hv⟩
    rcases Set.mem_iUnion.1 hv with ⟨hv, hZv⟩
    have hwp := (mem_prefixes n k w).1 (List.mem_toFinset.1 hw)
    have hvp := (mem_prefixes n j v).1 (List.mem_toFinset.1 hv)
    have heq := wordCylinder_identifies (hwp.1.trans hvp.1.symm) hZw hZv
    exact hne (hwp.2.1.symm.trans (heq ▸ hvp.2.1))
  rw [survivalEvent, measureReal_biUnion_finset hd
    (fun k _ => measurableSet_endpointEvent n k)]
  simp_rw [endpointEvent_real_mass]
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast reflection_count n

theorem survival_even_real_mass (m : ℕ) :
    clockTapeLaw.real (survivalEvent (2 * m)) =
      N04WalkAsymptotic.centralProbability m := by
  rw [survival_real_mass]
  simp only [show (2 * m) / 2 = m by omega,
    N04WalkAsymptotic.centralProbability, Nat.centralBinom]
  congr 1
  rw [pow_mul]
  norm_num

theorem survival_odd_real_mass (m : ℕ) :
    clockTapeLaw.real (survivalEvent (2 * m + 1)) =
      N04WalkAsymptotic.centralProbability (m + 1) := by
  rw [survival_real_mass]
  have hc : 2 * ((2 * m + 1).choose m) = Nat.centralBinom (m + 1) := by
    rw [Nat.centralBinom, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.choose_succ_succ', Nat.choose_symm_half]
    omega
  have hc' : (Nat.centralBinom (m + 1) : ℝ) =
      2 * ((2 * m + 1).choose m : ℝ) := by exact_mod_cast hc.symm
  rw [show (2 * m + 1) / 2 = m by omega,
    N04WalkAsymptotic.centralProbability, hc',
    show (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) by
      rw [pow_succ, pow_succ, pow_mul]
      norm_num
      ring]
  field_simp

/-- Actual chronological prefix, stored with its latest direction at the head. -/
def prefixWord (n : ℕ) (Z : Tape) : List Bool :=
  (List.ofFn (fun i : Fin n => Z i)).reverse

theorem prefixWord_length (n : ℕ) (Z : Tape) : (prefixWord n Z).length = n := by
  simp [prefixWord]

theorem prefixWord_succ (n : ℕ) (Z : Tape) :
    prefixWord (n + 1) Z = Z n :: prefixWord n Z := by
  unfold prefixWord
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat']
  rfl

theorem prefixWord_in_cylinder (n : ℕ) (Z : Tape) : Z ∈ wordCylinder (prefixWord n Z) := by
  intro i hi
  have hi' : i < n := by simpa [prefixWord] using hi
  change Z i = (prefixWord n Z).reverse.getD i false
  simp [prefixWord, List.getD_eq_getElem?_getD, hi']

theorem safe_total_bound (w : List Bool) (h : safe w) : 2 * downs w ≤ w.length := by
  cases w with
  | nil => simp [downs]
  | cons b w => exact h.2

/-- This identifies the enumerated event with positivity of every literal
chronological prefix of the original tape. -/
theorem mem_survivalEvent (n : ℕ) (Z : Tape) :
    Z ∈ survivalEvent n ↔ safe (prefixWord n Z) := by
  constructor
  · intro h
    rcases Set.mem_iUnion.1 h with ⟨k, hk⟩
    rcases Set.mem_iUnion.1 hk with ⟨_, hw⟩
    rcases Set.mem_iUnion.1 hw with ⟨w, hw⟩
    rcases Set.mem_iUnion.1 hw with ⟨hw, hZ⟩
    have hwp := (mem_prefixes n k w).1 (List.mem_toFinset.1 hw)
    have heq := wordCylinder_identifies
      ((prefixWord_length n Z).trans hwp.1.symm) (prefixWord_in_cylinder n Z) hZ
    exact heq.symm ▸ hwp.2.2
  · intro hs
    have hb := safe_total_bound (prefixWord n Z) hs
    rw [prefixWord_length] at hb
    refine Set.mem_iUnion.2 ⟨downs (prefixWord n Z), Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_range.2 (by omega)
    · refine Set.mem_iUnion.2 ⟨prefixWord n Z, Set.mem_iUnion.2 ⟨?_, prefixWord_in_cylinder n Z⟩⟩
      exact List.mem_toFinset.2 ((mem_prefixes n _ _).2 ⟨prefixWord_length n Z, rfl, hs⟩)

theorem survivalEvent_antitone : Antitone survivalEvent := by
  apply antitone_nat_of_succ_le
  intro n Z hZ
  rw [mem_survivalEvent, prefixWord_succ] at hZ
  exact (mem_survivalEvent n Z).2 hZ.1

/-- A direction at an even killing-time parity cannot kill the walk. -/
theorem survivalEvent_odd_even (m : ℕ) :
    survivalEvent (2 * m + 1) = survivalEvent (2 * m + 2) := by
  apply Set.Subset.antisymm
  · intro Z hZ
    have hs := (mem_survivalEvent _ Z).1 hZ
    have hb := safe_total_bound _ hs
    rw [prefixWord_length] at hb
    apply (mem_survivalEvent _ Z).2
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, prefixWord_succ]
    refine ⟨hs, ?_⟩
    cases hbit : Z (2 * m + 1) <;>
      simp only [downs, List.length_cons, prefixWord_length] <;> omega
  · exact survivalEvent_antitone (by omega)

open Filter
open scoped Topology

theorem centralProbability_tendsto_zero :
    Tendsto N04WalkAsymptotic.centralProbability atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := N04WalkAsymptotic.central_probability_limit.div_atTop hs
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hne

def hasReturn (Z : Tape) : Prop := ∃ n, Z ∉ survivalEvent n

/-- All nonreturn tapes form a null event, derived from the finite count. -/
theorem nonreturn_null : clockTapeLaw {Z | ¬ hasReturn Z} = 0 := by
  have hb (m : ℕ) : clockTapeLaw.real {Z | ¬ hasReturn Z} ≤
      N04WalkAsymptotic.centralProbability m := by
    rw [← survival_even_real_mass]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro Z hZ
    by_contra h
    exact hZ ⟨2 * m, h⟩
  have hz : clockTapeLaw.real {Z | ¬ hasReturn Z} ≤ 0 :=
    ge_of_tendsto centralProbability_tendsto_zero (Eventually.of_forall hb)
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).1
  exact le_antisymm hz (measureReal_nonneg)

def returnCandidate (Z : Tape) (n : ℕ) : Prop :=
  Z ∉ survivalEvent n ∨ (n = 0 ∧ ¬ hasReturn Z)

theorem returnCandidate_exists (Z : Tape) : ∃ n, returnCandidate Z n := by
  by_cases h : hasReturn Z
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

/-- First killing time; zero is used only on the null nonreturn set. -/
def killingTime (Z : Tape) : ℕ := Nat.find (returnCandidate_exists Z)

theorem killingTime_spec {Z : Tape} (h : hasReturn Z) : Z ∉ survivalEvent (killingTime Z) := by
  rcases Nat.find_spec (returnCandidate_exists Z) with hs | hs
  · exact hs
  · exact (hs.2 h).elim

theorem survival_iff_lt_killingTime {Z : Tape} (h : hasReturn Z) (n : ℕ) :
    Z ∈ survivalEvent n ↔ n < killingTime Z := by
  constructor
  · intro hn
    by_contra hle
    exact killingTime_spec h (survivalEvent_antitone (by omega) hn)
  · intro hn
    by_contra hs
    exact Nat.find_min (returnCandidate_exists Z) hn (Or.inl hs)

theorem killingTime_odd {Z : Tape} (h : hasReturn Z) : killingTime Z % 2 = 1 := by
  have hs := killingTime_spec h
  have hzero : killingTime Z ≠ 0 := by
    intro hz
    rw [hz, mem_survivalEvent] at hs
    exact hs (by simp [prefixWord, safe])
  by_contra ho
  have heven : killingTime Z % 2 = 0 := by omega
  have heq : killingTime Z = 2 * (killingTime Z / 2) := by omega
  have hq : 0 < killingTime Z / 2 := by omega
  have hprev : Z ∈ survivalEvent (2 * (killingTime Z / 2 - 1) + 1) :=
    (survival_iff_lt_killingTime h _).2 (by omega)
  rw [survivalEvent_odd_even, show 2 * (killingTime Z / 2 - 1) + 2 = killingTime Z by omega] at hprev
  exact hs hprev

/-- The shifted deadline is exactly the even survival horizon selected by
`floor (t/2)`, including both endpoints of every real-time interval. -/
theorem shifted_deadline_iff {Z : Tape} (h : hasReturn Z) {t : ℝ} (ht : 0 ≤ t) :
    t < (killingTime Z : ℝ) + 1 ↔
      Z ∈ survivalEvent (2 * N04WalkAsymptotic.halfFloor t) := by
  rw [survival_iff_lt_killingTime h]
  have hodd := killingTime_odd h
  have hlo := (N04WalkAsymptotic.halfFloor_error ht).1
  have hup : t < 2 * (N04WalkAsymptotic.halfFloor t : ℝ) + 2 := by
    have hf := Nat.lt_floor_add_one (t / 2)
    change t / 2 < (N04WalkAsymptotic.halfFloor t : ℝ) + 1 at hf
    linarith
  constructor
  · intro hlt
    by_contra hge
    have hn : killingTime Z + 1 ≤ 2 * N04WalkAsymptotic.halfFloor t := by omega
    have hr : (killingTime Z : ℝ) + 1 ≤
        2 * (N04WalkAsymptotic.halfFloor t : ℝ) := by exact_mod_cast hn
    linarith
  · intro hlt
    have hn : 2 * N04WalkAsymptotic.halfFloor t + 2 ≤ killingTime Z + 1 := by omega
    have hr : 2 * (N04WalkAsymptotic.halfFloor t : ℝ) + 2 ≤
        (killingTime Z : ℝ) + 1 := by exact_mod_cast hn
    linarith

/-- Exact producer for the reflection premise of `shifted_walk_tail_limit`.
The null nonreturn set has been proved null, rather than assumed away. -/
theorem shifted_walk_reflection (t : ℝ) (ht : 0 ≤ t) :
    clockTapeLaw.real {Z | t < (killingTime Z : ℝ) + 1} =
      N04WalkAsymptotic.centralProbability (N04WalkAsymptotic.halfFloor t) := by
  have hreturn : ∀ᵐ Z ∂clockTapeLaw, hasReturn Z := by
    rw [ae_iff]
    exact nonreturn_null
  have heq : {Z | t < (killingTime Z : ℝ) + 1} =ᵐ[clockTapeLaw]
      survivalEvent (2 * N04WalkAsymptotic.halfFloor t) := by
    filter_upwards [hreturn] with Z hZ
    exact shifted_deadline_iff hZ ht
  rw [measureReal_congr heq, survival_even_real_mass]

/-- The analytic walk-tail theorem is now instantiated by the canonical fair
simple walk. The reflection formula is supplied by a proof in this module. -/
theorem shifted_walk_tail_limit :
    Tendsto (fun t : ℝ => Real.sqrt t *
      clockTapeLaw.real {Z | t < (killingTime Z : ℝ) + 1}) atTop
      (𝓝 (Real.sqrt (2 / Real.pi))) :=
  N04WalkAsymptotic.shifted_walk_tail_limit clockTapeLaw killingTime shifted_walk_reflection

end

end Collatz.N04WalkReflection
