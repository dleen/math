import Collatz.N04ReplicaCancellation

/-!+# Finite stopping-cell sums and the pathwise replica close-pair budget

The physical horizon is fixed throughout. A future target that is not reached
by that horizon contributes zero through the literal finite scanner. The
joint prefix cancellation is imported from its separately checked primitive.
-/

namespace Collatz.N04ReplicaSecondMoment

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04HaarCesaroBias Collatz.N04LaggedBiasControl Collatz.N04ReplicaCancellation
open scoped BigOperators ENNReal Classical

local instance replicaSecondMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance replicaSecondBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Uniform weight of two independent length-n bit prefixes. -/
def jointPrefixWeight (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹ ^ 2

/-- Sum of literal earlier-arrival cells through the fixed raw horizon.
The observed second-replica epoch count is summed exactly, and its future
target expectation retains the remaining physical cap `H-n`. -/
def farStoppingSum (k q H ell ell' : ℕ) (s D : Z2) : ℝ :=
  ∑ n ∈ Finset.range (H + 1), jointPrefixWeight n *
    ∑ w : Fin n → Bool, ∑ w' : Fin n → Bool,
      ∑ h ∈ Finset.range (n + 1),
        stoppedPrefixProduct k q (H - n) ell ell' h (List.ofFn w) (List.ofFn w') s D

theorem farStoppingSum_Haar_odd_zero (k q H ell ell' : ℕ) (s : Z2)
    (hprecision : k + 1 ≤ q) :
    (∫ x, farStoppingSum k q H ell ell' s (2 * x + 1) ∂haar) = 0 := by
  have hi (n : ℕ) (w w' : Fin n → Bool) (h : ℕ) : Integrable
      (fun x : Z2 => stoppedPrefixProduct k q (H - n) ell ell' h
        (List.ofFn w) (List.ofFn w') s (2 * x + 1)) haar :=
    ((continuous_stoppedPrefixProduct k q (H - n) ell ell' h
      (List.ofFn w) (List.ofFn w') s).comp (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hiH (n : ℕ) (w w' : Fin n → Bool) : Integrable
      (fun x : Z2 => ∑ h ∈ Finset.range (n + 1), stoppedPrefixProduct k q (H - n)
        ell ell' h (List.ofFn w) (List.ofFn w') s (2 * x + 1)) haar :=
    integrable_finsetSum _ (fun h _ => hi n w w' h)
  have hiW (n : ℕ) (w : Fin n → Bool) : Integrable
      (fun x : Z2 => ∑ w' : Fin n → Bool, ∑ h ∈ Finset.range (n + 1),
        stoppedPrefixProduct k q (H - n) ell ell' h (List.ofFn w) (List.ofFn w') s (2 * x + 1)) haar :=
    integrable_finsetSum _ (fun w' _ => hiH n w w')
  have hiN (n : ℕ) : Integrable
      (fun x : Z2 => jointPrefixWeight n * ∑ w : Fin n → Bool, ∑ w' : Fin n → Bool,
        ∑ h ∈ Finset.range (n + 1), stoppedPrefixProduct k q (H - n) ell ell' h
          (List.ofFn w) (List.ofFn w') s (2 * x + 1)) haar :=
    (integrable_finsetSum _ (fun w _ => hiW n w)).const_mul _
  unfold farStoppingSum
  rw [integral_finsetSum _ (fun n _ => hiN n)]
  apply Finset.sum_eq_zero
  intro n _
  rw [integral_const_mul, integral_finsetSum _ (fun w _ => hiW n w)]
  have hz (w : Fin n → Bool) :
      (∫ x, ∑ w' : Fin n → Bool, ∑ h ∈ Finset.range (n + 1),
        stoppedPrefixProduct k q (H - n) ell ell' h (List.ofFn w) (List.ofFn w') s (2 * x + 1) ∂haar) = 0 := by
    rw [integral_finsetSum _ (fun w' _ => hiH n w w')]
    apply Finset.sum_eq_zero
    intro w' _
    rw [integral_finsetSum _ (fun h _ => hi n w w' h)]
    apply Finset.sum_eq_zero
    intro h _
    exact stoppedPrefixProduct_Haar_odd_zero k q (H - n) ell ell' h
      (List.ofFn w) (List.ofFn w') s (by simp) hprecision
  simp only [hz, Finset.sum_const_zero, mul_zero]

/-- Exact finite-word epoch count up to a physical prefix. -/
theorem wordEpochCount_take (w : List Bool) (n : ℕ) (z : RawState) (hn : n ≤ w.length) :
    wordEpochCount (w.take n) z =
      ∑ i ∈ Finset.range n, epochFlag (rawWord (w.take (i + 1)) z) := by
  unfold wordEpochCount
  rw [List.length_take, Nat.min_eq_left hn]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i + 1 ≤ n := by have := Finset.mem_range.mp hi; omega
  simp only [List.take_take, Nat.min_eq_left hin]

theorem wordEpochCount_take_succ (w : List Bool) (n : ℕ) (z : RawState)
    (hn : n + 1 ≤ w.length) :
    wordEpochCount (w.take (n + 1)) z = wordEpochCount (w.take n) z +
      epochFlag (rawWord (w.take (n + 1)) z) := by
  rw [wordEpochCount_take w (n + 1) z hn, wordEpochCount_take w n z (by omega),
    Finset.sum_range_succ]

theorem wordEpochCount_take_mono (w : List Bool) (z : RawState) :
    Monotone (fun n => wordEpochCount (w.take n) z) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n + 1 ≤ w.length
  · rw [wordEpochCount_take_succ w n z hn]
    omega
  · have hlen : w.length ≤ n := by omega
    simp only [List.take_of_length_le hlen, List.take_of_length_le (show w.length ≤ n + 1 by omega)]
    exact le_rfl

theorem wordFirstArrival_take_iff (w : List Bool) (ell n : ℕ) (z : RawState)
    (hn : n ≤ w.length) :
    wordFirstArrival (w.take n) ell z ↔
      0 < ell ∧ wordEpochCount (w.take n) z = ell ∧ wordEpochCount (w.take (n - 1)) z < ell := by
  have hd : (w.take n).dropLast = w.take (n - 1) := by
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left hn, List.take_take]
    rw [Nat.min_eq_left (Nat.sub_le n 1)]
  simp only [wordFirstArrival, hd]

theorem wordFirstArrival_take_unique (w : List Bool) (ell n m : ℕ) (z : RawState)
    (hn : n ≤ w.length) (hm : m ≤ w.length)
    (hA : wordFirstArrival (w.take n) ell z) (hB : wordFirstArrival (w.take m) ell z) : n = m := by
  rw [wordFirstArrival_take_iff w ell n z hn] at hA
  rw [wordFirstArrival_take_iff w ell m z hm] at hB
  have hmono := wordEpochCount_take_mono w z
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hnm : n ≤ m - 1 := by omega
    have hc := hmono hnm
    change wordEpochCount (w.take n) z ≤ wordEpochCount (w.take (m - 1)) z at hc
    rw [hA.2.1] at hc
    omega
  · have hmn : m ≤ n - 1 := by omega
    have hc := hmono hmn
    change wordEpochCount (w.take m) z ≤ wordEpochCount (w.take (n - 1)) z at hc
    rw [hB.2.1] at hc
    omega

/-- An absent target receives a time beyond the fixed horizon and therefore
cannot be used as an arrived close pair. -/
def wordArrivalTime (w : List Bool) (ell : ℕ) (z : RawState) : ℕ :=
  if h : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z then Nat.find h else w.length + 1

theorem wordArrivalTime_of_arrival (w : List Bool) (ell n : ℕ) (z : RawState)
    (hn : n ≤ w.length) (hA : wordFirstArrival (w.take n) ell z) :
    wordArrivalTime w ell z = n := by
  have hex : ∃ m, m ≤ w.length ∧ wordFirstArrival (w.take m) ell z := ⟨n, hn, hA⟩
  rw [wordArrivalTime, dite_eq_left hex]
  exact wordFirstArrival_take_unique w ell (Nat.find hex) n z (Nat.find_spec hex).1 hn
    (Nat.find_spec hex).2 hA

/-- A row of the close-pair strip uses the actual other-replica count at
this replica's finishing time. Its size bound is independent of the count. -/
def closeRow (I : Finset ℕ) (q : ℕ) (C : ℕ → ℕ) (j : ℕ) : Finset (ℕ × ℕ) :=
  {j} ×ˢ (I ∩ Finset.Ico (C j) (C j + q))

def closeColumn (I : Finset ℕ) (q : ℕ) (C : ℕ → ℕ) (j' : ℕ) : Finset (ℕ × ℕ) :=
  (I ∩ Finset.Ico (C j') (C j' + q)) ×ˢ {j'}

def closePairStrips (I : Finset ℕ) (q : ℕ) (C C' : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (I.biUnion (closeRow I q C)) ∪ (I.biUnion (closeColumn I q C'))

theorem closeRow_card_le (I : Finset ℕ) (q : ℕ) (C : ℕ → ℕ) (j : ℕ) :
    (closeRow I q C j).card ≤ q := by
  rw [closeRow, Finset.card_product, Finset.card_singleton, one_mul]
  exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (by simp)

theorem closeColumn_card_le (I : Finset ℕ) (q : ℕ) (C : ℕ → ℕ) (j' : ℕ) :
    (closeColumn I q C j').card ≤ q := by
  rw [closeColumn, Finset.card_product, Finset.card_singleton, mul_one]
  exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (by simp)

theorem closePairStrips_card_le (I : Finset ℕ) (q : ℕ) (C C' : ℕ → ℕ) :
    (closePairStrips I q C C').card ≤ 2 * q * I.card := by
  have hrow : (I.biUnion (closeRow I q C)).card ≤ I.card * q :=
    Finset.card_biUnion_le_card_mul I _ q (fun j _ => closeRow_card_le I q C j)
  have hcol : (I.biUnion (closeColumn I q C')).card ≤ I.card * q :=
    Finset.card_biUnion_le_card_mul I _ q (fun j _ => closeColumn_card_le I q C' j)
  exact ((Finset.card_union_le _ _).trans (Nat.add_le_add hrow hcol)).trans_eq (by ring)

/-- The concrete counts used by the strips come from the literal raw words;
they are never replaced by independent level or offset laws. -/
def actualClosePairStrips (w w' : List Bool) (L q : ℕ) (z : RawState) : Finset (ℕ × ℕ) :=
  closePairStrips (Finset.Icc L (2 * L)) q
    (fun j => wordEpochCount (w'.take (wordArrivalTime w j z)) z)
    (fun j' => wordEpochCount (w.take (wordArrivalTime w' j' z)) z)

theorem actualClosePairStrips_card_le (w w' : List Bool) (L q : ℕ) (z : RawState) :
    (actualClosePairStrips w w' L q z).card ≤ 2 * q * (L + 1) := by
  have h := closePairStrips_card_le (Finset.Icc L (2 * L)) q
    (fun j => wordEpochCount (w'.take (wordArrivalTime w j z)) z)
    (fun j' => wordEpochCount (w.take (wordArrivalTime w' j' z)) z)
  simpa only [actualClosePairStrips, Nat.card_Icc, show 2 * L + 1 - L = L + 1 by omega] using h

def appendBit (w : List Bool) (b : Bool) : List Bool := w ++ [b]

def scannerWord (k : ℕ) (w : List Bool) (c : EpochScanner) : EpochScanner :=
  w.foldl (scannerStep (cappedBias k)) c

def wordReward (k ell : ℕ) (z : RawState) (w : List Bool) : ℝ :=
  (scannerWord k w (scannerInitial (cappedBias k) ell z)).value

theorem scannerWord_append_bit (k : ℕ) (w : List Bool) (c : EpochScanner) (b : Bool) :
    scannerWord k (appendBit w b) c = scannerStep (cappedBias k) (scannerWord k w c) b := by
  simp [scannerWord, appendBit, List.foldl_append]

/-- Exact fair-word expectation of the literal scanner, using the existing
actual scanner expectation theorem, rather than a law supplier premise. -/
theorem word_expect_scanner (k n : ℕ) (w : List Bool) (c : EpochScanner) :
    Binary.expect appendBit n (fun v => (scannerWord k v c).value) w =
      Binary.expect (scannerStep (cappedBias k)) n EpochScanner.value (scannerWord k w c) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [Binary.expect_succ, Binary.avg, ih, scannerWord_append_bit]

theorem word_expect_reward (k H ell : ℕ) (z : RawState) :
    Binary.expect appendBit H (wordReward k ell z) [] = finiteEpochReward (cappedBias k) H ell z := by
  unfold wordReward
  rw [word_expect_scanner]
  simpa only [scannerWord, List.foldl_nil] using scanner_expect_eq_finiteEpochReward
    (cappedBias k) H ell z

theorem rawWord_append (v w : List Bool) (z : RawState) :
    rawWord (v ++ w) z = rawWord w (rawWord v z) := by
  induction v generalizing z with
  | nil => rfl
  | cons b v ih => simpa only [List.cons_append, rawWord] using ih (rawStep b z)

theorem wordEpochCount_cons (b : Bool) (w : List Bool) (z : RawState) :
    wordEpochCount (b :: w) z = epochFlag (rawStep b z) + wordEpochCount w (rawStep b z) := by
  unfold wordEpochCount
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.take_succ_cons, rawWord, List.take_zero]
  omega

theorem wordEpochCount_append_bit (w : List Bool) (b : Bool) (z : RawState) :
    wordEpochCount (appendBit w b) z = wordEpochCount w z + epochFlag (rawStep b (rawWord w z)) := by
  have hw : w.length + 1 = (appendBit w b).length := by simp [appendBit]
  have htake : (appendBit w b).take w.length = w := by simp [appendBit]
  have hall : (appendBit w b).take (w.length + 1) = appendBit w b := by
    rw [hw, List.take_length]
  have h := wordEpochCount_take_succ (appendBit w b) w.length z (by omega)
  rw [htake, hall] at h
  simpa only [appendBit, rawWord_append, rawWord] using h

/-- Before an actual target has been reached, the scanner is at the literal
current raw state with exactly the remaining epoch lag. -/
theorem scannerWord_before_arrival (k ell : ℕ) (w : List Bool) (z : RawState)
    (hbefore : wordEpochCount w z < ell) :
    scannerWord k w (scannerInitial (cappedBias k) ell z) =
      scannerInitial (cappedBias k) (ell - wordEpochCount w z) (rawWord w z) := by
  induction w generalizing ell z with
  | nil => simp [scannerWord, rawWord, wordEpochCount]
  | cons b w ih =>
    have hell : ell ≠ 0 := by omega
    have hcount := wordEpochCount_cons b w z
    simp only [scannerWord, List.foldl_cons]
    rw [scannerStep_initial (cappedBias k) ell z b hell]
    by_cases hE : isEpoch (rawStep b z)
    · have hflag : epochFlag (rawStep b z) = 1 := by simp [epochFlag, hE]
      simp only [hE, ite_true]
      have hb : wordEpochCount w (rawStep b z) < ell - 1 := by omega
      have h := ih (ell - 1) (rawStep b z) hb
      change scannerWord k w (scannerInitial (cappedBias k) (ell - 1) (rawStep b z)) = _
      rw [h]
      have he : ell - 1 - wordEpochCount w (rawStep b z) = ell - wordEpochCount (b :: w) z := by omega
      rw [he]
      rfl
    · have hflag : epochFlag (rawStep b z) = 0 := by simp [epochFlag, hE]
      simp only [hE, ite_false]
      have hb : wordEpochCount w (rawStep b z) < ell := by omega
      have h := ih ell (rawStep b z) hb
      change scannerWord k w (scannerInitial (cappedBias k) ell (rawStep b z)) = _
      rw [h]
      have he : ell - wordEpochCount w (rawStep b z) = ell - wordEpochCount (b :: w) z := by omega
      rw [he]
      rfl

theorem wordReward_before_arrival (k ell : ℕ) (w : List Bool) (z : RawState)
    (hbefore : wordEpochCount w z < ell) : wordReward k ell z w = 0 := by
  unfold wordReward
  rw [scannerWord_before_arrival k ell w z hbefore]
  have hne : ell - wordEpochCount w z ≠ 0 := by omega
  simp only [scannerInitial, hne, ite_false]

/-- Restart of the literal reward on every unfinished target prefix. This
keeps its remaining horizon in the suffix expectation. -/
theorem wordReward_restart (k ell : ℕ) (v w : List Bool) (z : RawState)
    (hbefore : wordEpochCount v z < ell) :
    wordReward k ell z (v ++ w) =
      wordReward k (ell - wordEpochCount v z) (rawWord v z) w := by
  unfold wordReward scannerWord
  rw [List.foldl_append]
  have h := scannerWord_before_arrival k ell v z hbefore
  change v.foldl (scannerStep (cappedBias k)) (scannerInitial (cappedBias k) ell z) = _ at h
  rw [h]

theorem wordReward_suffix_expect (k H ell : ℕ) (v : List Bool) (z : RawState)
    (hbefore : wordEpochCount v z < ell) :
    Binary.expect appendBit H (wordReward k ell z) v =
      finiteEpochReward (cappedBias k) H (ell - wordEpochCount v z) (rawWord v z) := by
  unfold wordReward
  rw [word_expect_scanner, scannerWord_before_arrival k ell v z hbefore,
    scanner_expect_eq_finiteEpochReward]

/-- Each literal stopped target reward satisfies the same cap bound, for
every deterministic driver word and every input offset. -/
theorem wordReward_abs_le (k ell : ℕ) (w : List Bool) (z : RawState) :
    |wordReward k ell z w| ≤ (k : ℝ) + 1 := by
  have h (w : List Bool) (c : EpochScanner) (hc : |c.value| ≤ (k : ℝ) + 1) :
      |(scannerWord k w c).value| ≤ (k : ℝ) + 1 := by
    induction w generalizing c with
    | nil => exact hc
    | cons b w ih =>
      exact ih _ (scannerStep_abs_le (by positivity) (cappedBias_abs_le k) c hc b)
  exact h w _ (scannerInitial_abs_le (by positivity) (cappedBias_abs_le k) ell z)

theorem scannerWord_frozen (k : ℕ) (w : List Bool) (c : EpochScanner) (hc : c.lag = 0) :
    scannerWord k w c = c := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [scannerWord, List.foldl_cons]
    have hs : scannerStep (cappedBias k) c b = c := by simp only [scannerStep, hc, ite_true]
    rw [hs]
    exact ih

/-- The scanner stores exactly the reward of its actual first target arrival. -/
theorem scannerWord_at_arrival (k ell : ℕ) (w : List Bool) (z : RawState)
    (hA : wordFirstArrival w ell z) :
    scannerWord k w (scannerInitial (cappedBias k) ell z) =
      scannerInitial (cappedBias k) 0 (rawWord w z) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [wordFirstArrival, wordEpochCount, List.length_nil, Finset.range_zero,
      Finset.sum_empty] at hA
    omega
  | append_singleton v b _ih =>
    have hd : (v ++ [b]).dropLast = v := by simp
    have hbefore : wordEpochCount v z < ell := by
      simpa only [wordFirstArrival, hd] using hA.2.2
    have hcount := wordEpochCount_append_bit v b z
    have htotal : wordEpochCount (appendBit v b) z = ell := hA.2.1
    have hE : isEpoch (rawStep b (rawWord v z)) := by
      by_contra he
      have hflag : epochFlag (rawStep b (rawWord v z)) = 0 := by simp [epochFlag, he]
      omega
    have hflag : epochFlag (rawStep b (rawWord v z)) = 1 := by simp [epochFlag, hE]
    have hlag : ell - wordEpochCount v z = 1 := by omega
    change scannerWord k (appendBit v b) (scannerInitial (cappedBias k) ell z) = _
    rw [scannerWord_append_bit, scannerWord_before_arrival k ell v z hbefore, hlag,
      scannerStep_initial (cappedBias k) 1 (rawWord v z) b (by omega)]
    simp only [hE, ite_true, Nat.sub_self, rawWord_append, rawWord]

theorem wordReward_after_arrival (k ell : ℕ) (v w : List Bool) (z : RawState)
    (hA : wordFirstArrival v ell z) :
    wordReward k ell z (v ++ w) = cappedBias k (rawWord v z) := by
  unfold wordReward scannerWord
  rw [List.foldl_append]
  have h := scannerWord_at_arrival k ell v z hA
  change v.foldl (scannerStep (cappedBias k)) (scannerInitial (cappedBias k) ell z) = _ at h
  rw [h]
  have hfreeze := scannerWord_frozen k w (scannerInitial (cappedBias k) 0 (rawWord v z)) rfl
  change w.foldl (scannerStep (cappedBias k)) (scannerInitial (cappedBias k) 0 (rawWord v z)) = _ at hfreeze
  rw [hfreeze]
  simp only [scannerInitial, ite_true]

/-- Counts grow by at most one, so an reached positive target has an actual
first-arrival prefix. No future-return assumption is used. -/
theorem exists_wordFirstArrival_of_count (w : List Bool) (ell : ℕ) (z : RawState)
    (hell : 0 < ell) (hcount : ell ≤ wordEpochCount w z) :
    ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z := by
  have hex : ∃ n : ℕ, ell ≤ wordEpochCount (w.take n) z := by
    refine ⟨w.length, ?_⟩
    simpa only [List.take_length] using hcount
  let n := Nat.find hex
  have hn : n ≤ w.length := Nat.find_min' hex (by simpa only [List.take_length] using hcount)
  have hnn : 0 < n := by
    by_contra hz
    have hn0 : n = 0 := by omega
    have h := Nat.find_spec hex
    change ell ≤ wordEpochCount (w.take n) z at h
    simp only [hn0, List.take_zero, wordEpochCount, List.length_nil, Finset.range_zero,
      Finset.sum_empty] at h
    omega
  have hprev : wordEpochCount (w.take (n - 1)) z < ell := by
    have h := Nat.find_min hex (by change n - 1 < n; omega)
    omega
  have hs := wordEpochCount_take_succ w (n - 1) z (by omega)
  have hnstep : n - 1 + 1 = n := by omega
  rw [hnstep] at hs
  have hflag : epochFlag (rawWord (w.take n) z) ≤ 1 := by
    unfold epochFlag
    split_ifs <;> omega
  have hnow : ell ≤ wordEpochCount (w.take n) z := Nat.find_spec hex
  have heq : wordEpochCount (w.take n) z = ell := by omega
  refine ⟨n, hn, ?_⟩
  exact (wordFirstArrival_take_iff w ell n z hn).mpr ⟨hell, heq, hprev⟩

theorem wordReward_arrival_time (k ell : ℕ) (w : List Bool) (z : RawState)
    (hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z) :
    wordReward k ell z w = cappedBias k (rawWord (w.take (wordArrivalTime w ell z)) z) := by
  obtain ⟨n, hn, hfirst⟩ := hA
  rw [wordArrivalTime_of_arrival w ell n z hn hfirst]
  have h := wordReward_after_arrival k ell (w.take n) (w.drop n) z hfirst
  simpa only [List.take_append_drop] using h

theorem wordReward_no_arrival (k ell : ℕ) (w : List Bool) (z : RawState)
    (hell : 0 < ell) (hA : ¬∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z) :
    wordReward k ell z w = 0 := by
  apply wordReward_before_arrival
  by_contra hc
  exact hA (exists_wordFirstArrival_of_count w ell z hell (by omega))

/-- Literal first-arrival expansion of the censored reward. Nonarrival
contributes zero, and exactly one arrived prefix contributes otherwise. -/
theorem wordReward_first_arrival_sum (k ell : ℕ) (w : List Bool) (z : RawState)
    (hell : 0 < ell) :
    wordReward k ell z w = ∑ n ∈ Finset.range (w.length + 1),
      if wordFirstArrival (w.take n) ell z then cappedBias k (rawWord (w.take n) z) else 0 := by
  by_cases hA : ∃ n, n ≤ w.length ∧ wordFirstArrival (w.take n) ell z
  · obtain ⟨n, hn, hfirst⟩ := hA
    have hr := wordReward_after_arrival k ell (w.take n) (w.drop n) z hfirst
    rw [List.take_append_drop] at hr
    rw [hr]
    symm
    rw [Finset.sum_eq_single n]
    · simp only [hfirst, ite_true]
    · intro m hm hmn
      have hmle : m ≤ w.length := by have := Finset.mem_range.mp hm; omega
      have hnot : ¬wordFirstArrival (w.take m) ell z := by
        intro hsecond
        exact hmn (wordFirstArrival_take_unique w ell m n z hmle hn hsecond hfirst)
      simp only [hnot, ite_false]
    · intro hnnot
      exact (hnnot (Finset.mem_range.mpr (by omega))).elim
  · rw [wordReward_no_arrival k ell w z hell hA]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    have hnot : ¬wordFirstArrival (w.take n) ell z := by
      intro hf
      exact hA ⟨n, by have := Finset.mem_range.mp hn; omega, hf⟩
    simp only [hnot, ite_false]

theorem wordReward_suffix_expect_after_arrival (k H ell : ℕ) (v : List Bool) (z : RawState)
    (hA : wordFirstArrival v ell z) :
    Binary.expect appendBit H (wordReward k ell z) v = cappedBias k (rawWord v z) := by
  unfold wordReward
  rw [word_expect_scanner, scannerWord_at_arrival k ell v z hA]
  rw [scanner_stopped_expect (cappedBias k) H _ rfl]
  simp only [scannerInitial, ite_true]

/-- Exact independent fair-suffix product law at an actual earlier-arrival
prefix. The earlier reward is already frozen; the later target remains
unfinished, and its physical horizon is preserved in the conditional mean. -/
theorem jointPrefix_suffix_expect (k H ell ell' : ℕ) (v v' : List Bool) (z : RawState)
    (hA : wordFirstArrival v ell z) (hB : wordEpochCount v' z < ell') :
    Binary.expect appendBit H (fun w => Binary.expect appendBit H
      (fun w' => wordReward k ell z w * wordReward k ell' z w') v') v =
      cappedBias k (rawWord v z) *
        finiteEpochReward (cappedBias k) H (ell' - wordEpochCount v' z) (rawWord v' z) := by
  have hinner (w : List Bool) : Binary.expect appendBit H
      (fun w' => wordReward k ell z w * wordReward k ell' z w') v' =
      wordReward k ell z w *
        finiteEpochReward (cappedBias k) H (ell' - wordEpochCount v' z) (rawWord v' z) := by
    rw [Binary.expect_smul, wordReward_suffix_expect k H ell' v' z hB]
  simp only [hinner]
  have houter := Binary.expect_smul appendBit
    (finiteEpochReward (cappedBias k) H (ell' - wordEpochCount v' z) (rawWord v' z))
    (wordReward k ell z) H v
  rw [wordReward_suffix_expect_after_arrival k H ell v z hA] at houter
  simpa only [mul_comm] using houter

/-- The joint censored product at an actual first-arrival/count cell is
exactly the stoppedPrefixProduct used by the Haar cancellation theorem. -/
theorem stoppedPrefixProduct_eq_conditional_suffix (k q H ell ell' h : ℕ)
    (v v' : List Bool) (s D : Z2) (hq : 0 < q) :
    stoppedPrefixProduct k q H ell ell' h v v' s D =
      if wordFirstArrival v ell (s, D) ∧ wordEpochCount v' (s, D) = h ∧ q ≤ ell' - h then
        Binary.expect appendBit H (fun w => Binary.expect appendBit H
          (fun w' => wordReward k ell (s, D) w * wordReward k ell' (s, D) w') v') v
      else 0 := by
  unfold stoppedPrefixProduct
  split_ifs with hcell
  · have hbefore : wordEpochCount v' (s, D) < ell' := by omega
    rw [jointPrefix_suffix_expect k H ell ell' v v' (s, D) hcell.1 hbefore, hcell.2.1]
  · rfl

end
end Collatz.N04ReplicaSecondMoment
