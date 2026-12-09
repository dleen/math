import Langlands.AllRankSpinAcceptability.Certificates

/-!
# Clifford lift arithmetic in ranks eight and nine

The sparse vectors use unnormalized integral coefficients. A coordinate
swap has generator eᵢ−eⱼ, before division by √2. Comparison up to
positive scale retains the actual sheet of the normalized Pin lift.
-/

namespace AllRankSpinAcceptability.CliffordCertificates

open Certificates Function

abbrev Blade := Nat × Int
abbrev Expansion := List Blade

def axes : List Nat := List.range 9

/-- Product of two ordered blades for the convention eᵢ² = −1. -/
def bladeMul (u v : Blade) : Blade :=
  let n := (axes.map fun i => if u.1.testBit i then
    (axes.filter fun j => j ≤ i && v.1.testBit j).length else 0).sum
  (u.1 ^^^ v.1, if n % 2 = 0 then u.2 * v.2 else -(u.2 * v.2))

def addBlade (u : Blade) : Expansion → Expansion
  | [] => if u.2 = 0 then [] else [u]
  | v :: vs => if u.1 < v.1 then
                  if u.2 = 0 then v :: vs else u :: v :: vs
                else if u.1 = v.1 then
                  if u.2 + v.2 = 0 then vs else (u.1, u.2 + v.2) :: vs
                else v :: addBlade u vs

def mul (x y : Expansion) : Expansion :=
  x.foldl (fun acc u => y.foldl (fun acc v => addBlade (bladeMul u v) acc) acc) []

def unit : Expansion := [(0, 1)]

def power (x : Expansion) : Nat → Expansion
  | 0 => unit
  | n+1 => mul (power x n) x

/-- Clifford conjugation gives the inverse of the normalized Pin lift.
For degree k, reversing the blade and negating each axis costs k(k+1)/2. -/
def inverseLift (x : Expansion) : Expansion :=
  x.map fun (i, c) =>
    let k := (axes.filter i.testBit).length
    (i, if (k * (k+1) / 2) % 2 = 0 then c else -c)

/-- Positive proportionality, including the sign of the leading coefficient. -/
def sameLift (u v : Expansion) : Bool :=
  match u, v with
  | (_, a) :: _, (_, b) :: _ =>
    0 < a * b && (u.map fun (i, c) => (i, b*c)) == (v.map fun (i, c) => (i, a*c))
  | _, _ => false

def generator (j : Nat) : Blade := (2 ^ j, 1)

def lift (matrix : List (Nat × Bool)) : Expansion :=
  (matrix.zipIdx.foldl (fun (order, sofar) ((target, negative), j) =>
    let i := order.idxOf target
    let other := order[j]!
    let order := order.set i other |>.set j target
    let sofar := if i = j then sofar else
      mul [generator other, (2^target, -1)] sofar
    let sofar := if negative then mul [generator target] sofar else sofar
    (order, sofar)) (List.range matrix.length, unit)).2

def realAxes (f : Label → Label) : List (Nat × Bool) :=
  (List.range 4).map (fun i => ((f (Fin.ofNat _ i)).val % 4, false)) ++
  (List.range 4).map (fun i => (4 + (f (Fin.ofNat _ i)).val % 4, decide (4 ≤ (f (Fin.ofNat _ i)).val)))

def orientedAxes (f : Label → Label) : List (Nat × Bool) :=
  realAxes f ++ [(8, inversionCount f % 2 == 1)]

def splitTame : Expansion := lift (realAxes splitT)
def splitFrob : Expansion := lift (realAxes splitF)
def quaternionTame : Expansion := lift (realAxes quaternionT)
def quaternionFrob : Expansion := lift (realAxes quaternionF)

def alternateTame : Expansion :=
  lift ((orientedAxes alternateT).map fun (i, s) => (i, if i < 8 then !s else s))
def alternateFrob : Expansion := lift (orientedAxes (fun i => i+1))

def evenLift (u : Expansion) : Bool := u.all fun (i, _) => (axes.filter i.testBit).length % 2 == 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem spin8_clifford_relations :
    evenLift quaternionTame = true ∧ evenLift quaternionFrob = true ∧
    sameLift (power quaternionTame 4) unit = true ∧
    sameLift (mul quaternionFrob quaternionTame) (mul (power quaternionTame 3) quaternionFrob) = true ∧
    sameLift (power quaternionFrob 2) (power quaternionTame 2) = true ∧
    sameLift (power quaternionTame 2) unit = false ∧
    evenLift splitTame = true ∧ evenLift splitFrob = true ∧
    sameLift (power splitTame 4) unit = true ∧
    sameLift (mul splitFrob splitTame) (mul splitTame splitFrob) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem q7_alternate_clifford_relation :
    evenLift alternateTame = true ∧ evenLift alternateFrob = true ∧
      sameLift (power alternateTame 4) unit = true ∧
      sameLift (mul alternateFrob alternateTame) (mul (power alternateTame 3) alternateFrob) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The affine q = 7 Pin lifts satisfy F T = T⁻¹ F. The failure in the
verifier is on the wild coset. -/
theorem q7_affine_clifford_relation :
    let t := lift (orientedAxes (fun i => i+1))
    let f := lift (orientedAxes (affine 7 0))
    evenLift t = true ∧ evenLift f = true ∧
      sameLift (mul f t) (mul (inverseLift t) f) = true := by
  decide +kernel

end AllRankSpinAcceptability.CliffordCertificates
