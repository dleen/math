import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Finite certificates for the odd-residue monomial constructions

The affine q = 7 model uses exponents in F₄₉, written as pairs in
F₇[s]/(s²−3). The alternate model uses exponents in the cyclic group of
order 64 and has the stronger, opposition-paired cycle property.
-/

namespace AllRankSpinAcceptability.Certificates

open Function

abbrev Label := Fin 8

def labels : List Label := List.ofFn id

def cycle (f : Label → Label) (i : Label) : List Label :=
  (labels.map fun k => f^[k.val] i).eraseDups

def pairedCycle (f : Label → Label) : Bool :=
  labels.any fun i => (cycle f i).contains (i + 4)

def inversionCount (f : Label → Label) : Nat :=
  (labels.map fun i => (labels.filter fun j => i < j && f j < f i).length).sum

def affine (q : Nat) (offset : Label) (i : Label) : Label :=
  ⟨(q * i.val + offset.val) % 8, Nat.mod_lt _ (by decide)⟩

def alternateT (i : Label) : Label := if i.val % 2 = 0 then i + 2 else i - 2

def alternateCoset (a k : Fin 4) (i : Label) : Label :=
  alternateT^[2 * a.val + 1] i + ⟨2*k.val, by omega⟩

theorem q7_alternate_weights :
    (labels.map (fun i => (7 ^ i.val : ZMod 64))).Nodup ∧
    (∀ i : Label, (7 ^ (i + 4).val : ZMod 64) = (7 ^ i.val : ZMod 64) + 32) ∧
    (∀ i : Label, (7 ^ (alternateT i).val : ZMod 64) = (7 ^ i.val : ZMod 64) + 48) ∧
    (48 : ZMod 64) ≠ 0 ∧ (48 : ZMod 64) + 48 ≠ 0 ∧ (4 : ZMod 64) * 48 = 0 := by
  decide +kernel

theorem q7_alternate_all_eight_cosets :
    ∀ (a k : Fin 4), a.val < 2 → pairedCycle (alternateCoset a k) = true := by
  decide +kernel

abbrev Quadratic (p : Nat) := ZMod p × ZMod p

def fieldMul {p : Nat} (n : ZMod p) (x y : Quadratic p) : Quadratic p :=
  (x.1 * y.1 + n * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def fieldPow {p : Nat} (n : ZMod p) (x : Quadratic p) : Nat → Quadratic p
  | 0 => (1, 0)
  | k+1 => fieldMul n x (fieldPow n x k)

def traceCycle {p : Nat} (n : ZMod p) (weight : Label → Quadratic p)
    (f : Label → Label) (x : Quadratic p) (i : Label) : ZMod p :=
  ((cycle f i).map fun j => 2 * (fieldMul n x (weight j)).1).sum

def hasNegative {p : Nat} (n : ZMod p) (weight : Label → Quadratic p)
    (f : Label → Label) (x : Quadratic p) : Bool :=
  labels.any fun i => (cycle f i).length % 2 == 0 && traceCycle n weight f x i == 0

def weight7 (i : Label) : Quadratic 7 := fieldPow 3 (2, 1) i.val

theorem q7_affine_weights :
    (labels.map weight7).Nodup ∧ (∀ i : Label, weight7 (i+4) = -weight7 i) ∧
      (∀ s : ZMod 7, s*s ≠ 3) := by
  decide +kernel

/-- The first failing coset in the verifier uses offset 1 and wild weight (0,1). -/
theorem q7_affine_negative_control :
    inversionCount (affine 7 1) % 2 = 0 ∧
      hasNegative 3 weight7 (affine 7 1) (0, 1) = false := by
  decide +kernel

def affineFailures (p : Nat) (n : ZMod p) (z : Quadratic p) : Nat :=
  ((labels.filter fun a => inversionCount (affine p a) % 2 == 0).map fun a =>
    ((List.range p).map fun x =>
      ((List.range p).filter fun y =>
        !hasNegative n (fun i => fieldPow n z i.val) (affine p a) (x, y)).length).sum).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem affine_failure_counts :
    affineFailures 3 2 (1, 1) = 0 ∧ affineFailures 5 2 (0, 1) = 0 ∧
    affineFailures 7 3 (2, 1) = 168 := by
  decide +kernel

def quaternionT : Label → Label := ![1, 4, 3, 6, 5, 0, 7, 2]
def quaternionF : Label → Label := ![2, 7, 4, 1, 6, 3, 0, 5]
def splitT : Label → Label := ![1, 4, 3, 6, 5, 0, 7, 2]
def splitF : Label → Label := ![0, 1, 6, 7, 4, 5, 2, 3]

theorem spin8_quaternion_cycles :
    (∀ a : Fin 4, pairedCycle (quaternionT^[a.val] ∘ quaternionF) = true) ∧
      (∀ i : Label, quaternionT (i+4) = quaternionT i + 4 ∧
        quaternionF (i+4) = quaternionF i + 4) ∧
      (∀ i : Label, quaternionF (quaternionT i) = quaternionT^[3] (quaternionF i)) ∧
      (∀ i : Label, quaternionT^[2] i = i+4 ∧ quaternionF^[2] i = i+4) ∧
      ((List.ofFn (fun a : Fin 4 => quaternionT^[a.val] 0) ++
        List.ofFn (fun a : Fin 4 => quaternionT^[a.val] (quaternionF 0))).Nodup) := by
  decide +kernel

theorem spin8_split_cycles :
    (∀ a : Fin 4, pairedCycle (splitT^[a.val] ∘ splitF) = true) ∧
      (∀ i : Label, splitT (i+4) = splitT i + 4 ∧ splitF (i+4) = splitF i + 4) ∧
      (∀ i : Label, splitF (splitT i) = splitT (splitF i)) ∧
      (∀ i : Label, splitT^[2] i = i+4 ∧ splitF^[2] i = i) ∧
      cycle splitT 0 = [0, 1, 4, 5] ∧ cycle splitT 2 = [2, 3, 6, 7] := by
  decide +kernel

section DiagonalFiber

/-- Characters of the two-word binary code are indexed by two-bit masks. -/
def binaryPairing (word character : Fin 4) : Bool :=
  ((word.val &&& character.val).testBit 0) ^^ ((word.val &&& character.val).testBit 1)

def sixWeights : List (Fin 4) := [1, 1, 2, 2, 3, 3]
def tenWeights : List (Fin 4) := sixWeights ++ [0, 0, 0, 0]

def localDiagonal (weights : List (Fin 4)) (parity : Bool) (character : Fin 4) : Bool :=
  (List.ofFn (id : Fin 4 → Fin 4)).all fun word =>
    let bits := weights.map (binaryPairing word)
    let sign := binaryPairing word character
    if parity then bits.contains sign else !sign || (bits.contains true && bits.contains false)

def volumePairs : List (Fin 4) → List (Bool × Fin 4)
  | [] => [(false, 0)]
  | w :: tail =>
    let previous := volumePairs tail
    previous ++ previous.map fun (p, c) => (!p, Fin.ofNat 4 (c.val ^^^ w.val))

/-- For these diagonal codes every admissible parity/sign pair comes from
reversing a selection of coordinate axes. Thus the fiber has one class. -/
theorem diagonal_fiber_controls :
    (∀ (p : Bool) (c : Fin 4), localDiagonal sixWeights p c = true ∧
      (volumePairs sixWeights).contains (p, c) = true) ∧
    (∀ (p : Bool) (c : Fin 4), localDiagonal tenWeights p c = true ∧
      (volumePairs tenWeights).contains (p, c) = true) := by
  constructor <;> intro p c <;> cases p <;> revert c <;> decide +kernel

end DiagonalFiber

/-- The SO₆ quarter-grid shortcut fails already on the twelfth-grid turns
0, 6, 2: both real signs occur twice, but a primitive sixth root has
no partner under multiplication by −1. -/
theorem c4_spectral_negative_control :
    let spectrum : List (ZMod 12) := [0, 0, 6, 6, 2, -2]
    spectrum.count 0 = 2 ∧ spectrum.count 6 = 2 ∧
      spectrum.count 2 ≠ spectrum.count (2 + 6) := by
  decide +kernel

end AllRankSpinAcceptability.Certificates
