import Mathlib

/-!
# Exact finite transfer for the explicit 5/2 counting argument

The memory flag is false for K=1 and true for K=2. Histories of length two
are ranked in the 45-element triangle a+b <= 8. The carry index i represents
the even carry 2i-4. These are the occupancies and carries of
`eq:sparse-certificates` in Paper 18.
-/
namespace DleenMath.IntervalEndpoints.MomentTransfer

/-- Balanced lookup tree for kernel-efficient certificate reduction. -/
inductive CertificateTree where
  | leaf (value : ℕ)
  | branch (cut : ℕ) (left right : CertificateTree)

def CertificateTree.lookup : CertificateTree → ℕ → ℕ
  | .leaf n, _ => n
  | .branch cut left right, i => if i < cut then left.lookup i else right.lookup i
open scoped BigOperators

/-- Histories with one entry (K=1) or two disjoint occupancies (K=2). -/
def historyCount (two : Bool) : ℕ := if two then 45 else 9

/-- Enumeration of the triangular occupancy histories, newest entry first. -/
def historyPairs : Array (ℕ × ℕ) := #[
  (0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),
  (1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
  (2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),
  (3,0),(3,1),(3,2),(3,3),(3,4),(3,5),
  (4,0),(4,1),(4,2),(4,3),(4,4),
  (5,0),(5,1),(5,2),(5,3),
  (6,0),(6,1),(6,2),(7,0),(7,1),(8,0)]

def history (two : Bool) (i : ℕ) : ℕ × ℕ :=
  if two then historyPairs[i]?.getD (0,0) else (i,0)

/-- Rank of a triangular history. -/
def pairRank (a b : ℕ) : ℕ := a * (19 - a) / 2 + b

/-- Number of states in the manuscript's transfer. -/
def stateCount (two : Bool) : ℕ := historyCount two * historyCount two * 5

@[simp] theorem stateCount_one : stateCount false = 405 := by decide
@[simp] theorem stateCount_two : stateCount true = 10125 := by decide

/-- Every ranked triangular history is admissible, and the rank is its inverse. -/
theorem historyPairs_valid : ∀ i : Fin 45,
    let ab := historyPairs[i.val]?.getD (0,0)
    ab.1 + ab.2 ≤ 8 ∧ pairRank ab.1 ab.2 = i.val := by decide

/-- Every admissible pair is represented exactly. -/
theorem pairRank_history : ∀ a b : Fin 9, a.val + b.val ≤ 8 →
    historyPairs[pairRank a.val b.val]?.getD (0,0) = (a.val,b.val) := by decide

def leftHistory (two : Bool) (i : ℕ) : ℕ × ℕ :=
  history two (i / (historyCount two * 5))

def rightHistory (two : Bool) (i : ℕ) : ℕ × ℕ :=
  history two (i / 5 % historyCount two)

def availableLeft (two : Bool) (i : ℕ) : ℕ :=
  8 - ((leftHistory two i).1 + (leftHistory two i).2)

def availableRight (two : Bool) (i : ℕ) : ℕ :=
  8 - ((rightHistory two i).1 + (rightHistory two i).2)

def carryValue (i : ℕ) : ℤ := 2 * (i % 5 : ℕ) - 4

def passes (i h l : ℕ) : Prop := (carryValue i + h - l) % 5 = 0

instance (i h l : ℕ) : Decidable (passes i h l) := inferInstanceAs
  (Decidable ((carryValue i + h - l) % 5 = 0))

/-- Dropping the oldest occupancy and adding the newest one. -/
def shiftedHistory (two : Bool) (h newest : ℕ) : ℕ :=
  if two then pairRank h newest else h

/-- The next state: new occupancies and 2(z+h-l)/5 as even carry. -/
def nextState (two : Bool) (i h l : ℕ) : ℕ :=
  (shiftedHistory two h (leftHistory two i).1 * historyCount two +
    shiftedHistory two l (rightHistory two i).1) * 5 +
    ((carryValue i + h - l) / 5 + 2).toNat

/-- The exact nonnegative transfer operator M, with the manuscript's
binomial multiplicities. States outside the finite range are unused. -/
def apply (two : Bool) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (availableLeft two i + 1),
    ∑ l ∈ Finset.range (availableRight two i + 1),
      if passes i h l then
        (availableLeft two i).choose h * (availableRight two i).choose l * f (nextState two i h l)
      else 0

/-- A checkable local certificate: positive bounded vector, closed transitions,
and the entrywise inequality Mv <= Cv. -/
def RowCertificate (two : Bool) (v : ℕ → ℕ) (C i : ℕ) : Prop :=
  1 ≤ v i ∧ v i ≤ 2 ^ 224 ∧
  (∀ h ∈ Finset.range (availableLeft two i + 1),
    ∀ l ∈ Finset.range (availableRight two i + 1),
      passes i h l → nextState two i h l < stateCount two) ∧
  apply two v i ≤ C * v i

instance (two : Bool) (v : ℕ → ℕ) (C i : ℕ) : Decidable (RowCertificate two v C i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Iterating M on the all-ones vector counts the unrestricted congruence
collisions. The certificate below bounds this entire sequence. -/
def iterate (two : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i => apply two (iterate two n) i

/-- A positive subeigenvector bounds every iterate of a finite nonnegative
transfer. All row inequalities and closure facts are explicit premises. -/
theorem iterate_le_of_certificate (two : Bool) (v : ℕ → ℕ) (C : ℕ)
    (hv : ∀ i < stateCount two, RowCertificate two v C i) (n i : ℕ)
    (hi : i < stateCount two) : iterate two n i ≤ C ^ n * v i := by
  induction n generalizing i with
  | zero => simpa [iterate] using (hv i hi).1
  | succ n ih =>
    have hrow := hv i hi
    have hsum : apply two (iterate two n) i ≤ C ^ n * apply two v i := by
      unfold apply
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h hh
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      split_ifs with hp
      · have hj := hrow.2.2.1 h hh l hl hp
        have hb := ih (nextState two i h l) hj
        calc
          _ ≤ _ := Nat.mul_le_mul_left _ hb
          _ = _ := by ring
      · simp
    change apply two (iterate two n) i ≤ _
    calc
      _ ≤ C ^ n * apply two v i := hsum
      _ ≤ C ^ n * (C * v i) := Nat.mul_le_mul_left _ hrow.2.2.2
      _ = _ := by rw [pow_succ]; ring

/-- Uniform all-length bound used in `eq:sparse-collision`. -/
theorem iterate_uniform_bound (two : Bool) (v : ℕ → ℕ) (C : ℕ)
    (hv : ∀ i < stateCount two, RowCertificate two v C i) (n i : ℕ)
    (hi : i < stateCount two) : iterate two n i ≤ 2 ^ 224 * C ^ n := by
  calc
    _ ≤ C ^ n * v i := iterate_le_of_certificate two v C hv n i hi
    _ ≤ C ^ n * 2 ^ 224 := Nat.mul_le_mul_left _ (hv i hi).2.1
    _ = _ := by ring

/-- Combine finite ranges of computational certificate checks. -/
theorem join_blocks (P : ℕ → Prop) (start a b : ℕ)
    (hl : ∀ i : Fin a, P (start + i.val))
    (hr : ∀ i : Fin b, P (start + a + i.val)) :
    ∀ i : Fin (a + b), P (start + i.val) := by
  intro i
  by_cases hi : i.val < a
  · exact hl ⟨i.val, hi⟩
  · have hsub : i.val - a < b := by omega
    have hh := hr ⟨i.val - a, hsub⟩
    simpa only [Nat.add_assoc, Nat.add_sub_cancel' (by omega : a ≤ i.val)] using hh

end DleenMath.IntervalEndpoints.MomentTransfer
