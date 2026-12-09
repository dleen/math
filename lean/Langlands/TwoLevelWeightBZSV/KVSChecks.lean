import Mathlib

/-!
# Exact color-datum checks for three Knop–Van Steirteghem realizations

Paper 29 §5 and `verify/sweep_kvs.py`.  For the realizations
`K8(Sp4 × GL4)`, `K17(2,3)` and `K21(2,5)` (canonical opens) we check, by kernel
evaluation, the exact data extracted from `sweep_kvs.py` (colors stored doubled,
`c = 2b`, so all coordinates are integers):

* the Cartan matrix `⟨a_i, h_j⟩` is a Cartan matrix (2 on the diagonal, `≤ 0` off it);
* the incidence identity of Lemma 3.1: `⟨b, h_j⟩ = 1` if `b ∈ C_j` and `≤ 0`
  otherwise, for every color `b`;
* closure of each `C_j` under `b ↦ a_j - b`;
* every color is moved by some root;
* the parity `⟨λ, 2ρ^∨⟩` of a maximal dominant translate `λ` (for `K17`, which has
  two non-self-dual maxima, one of them) (odd — 7 and 3 — in the
  self-dual symplectic cases `K8` and `K21`, matching the reported Frobenius–Schur
  sign `-1`), and that `λ` is dominant.

Coordinates are those of `sweep_kvs.py` (Euclidean, rational span of the dual
weight lattice).  The character/multiplicity sweep itself (Freudenthal) is not
reproduced here.
-/

namespace Langlands.TwoLevelWeightBZSV.KVS

/-- A doubled-coordinate color datum. -/
structure Datum where
  simple : List (List ℤ)
  coroot : List (List ℤ)
  groups : List (List (List ℤ))   -- doubled colors `2b`
  lam2 : List ℤ                    -- doubled maximal highest weight
  twoRho : List ℤ                  -- `2ρ^∨`

def dot (x y : List ℤ) : ℤ := (List.zipWith (· * ·) x y).sum

def colors (D : Datum) : List (List ℤ) := D.groups.flatten

def cartanOk (D : Datum) : Bool :=
  (List.range D.simple.length).all fun i =>
    (List.range D.coroot.length).all fun j =>
      let v := dot (D.simple.getD i []) (D.coroot.getD j [])
      if i = j then v = 2 else decide (v ≤ 0)

/-- Lemma 3.1, incidence: `⟨2b, h_j⟩ = 2` on `C_j`, `≤ 0` off it. -/
def incidenceOk (D : Datum) : Bool :=
  (colors D).all fun c =>
    (List.range D.coroot.length).all fun j =>
      let v := dot c (D.coroot.getD j [])
      if (D.groups.getD j []).contains c then v = 2 else decide (v ≤ 0)

/-- Lemma 3.1, involution: `2(a_j - b) = 2a_j - 2b ∈ 2C_j`. -/
def involOk (D : Datum) : Bool :=
  (List.range D.groups.length).all fun j =>
    (D.groups.getD j []).all fun c =>
      (D.groups.getD j []).contains
        (List.zipWith (fun a x => 2 * a - x) (D.simple.getD j []) c)

def coversOk (D : Datum) : Bool :=
  (colors D).all fun c => D.groups.any fun g => g.contains c

def dominantOk (D : Datum) : Bool := D.coroot.all fun h => decide (0 ≤ dot D.lam2 h)

/-- `⟨λ, 2ρ^∨⟩ = (2λ · 2ρ^∨)/2`. -/
def lamHeight2 (D : Datum) : ℤ := dot D.lam2 D.twoRho / 2

/-! ### K8 (Sp4 × GL4), canonical open -/

def K8 : Datum where
  simple := [[1,-1,0,0,0,0],[0,1,0,0,0,0],[0,0,1,-1,0,0],[0,0,0,1,-1,0],[0,0,0,0,1,-1]]
  coroot := [[1,-1,0,0,0,0],[0,2,0,0,0,0],[0,0,1,-1,0,0],[0,0,0,1,-1,0],[0,0,0,0,1,-1]]
  groups := [[[1,-1,1,-1,-1,1],[1,-1,-1,1,1,-1]], [[1,1,-1,1,-1,1],[-1,1,1,-1,1,-1]],
    [[1,-1,1,-1,-1,1],[-1,1,1,-1,1,-1]], [[1,1,-1,1,-1,1],[-1,-1,1,1,-1,-1]],
    [[1,-1,-1,1,1,-1],[-1,1,1,-1,1,-1]]]
  lam2 := [1,1,1,1,-1,-1]
  twoRho := [4,2,3,1,-1,-3]

theorem K8_ok : cartanOk K8 = true ∧ incidenceOk K8 = true ∧ involOk K8 = true ∧
    coversOk K8 = true ∧ dominantOk K8 = true ∧ lamHeight2 K8 = 7 := by decide +kernel

/-! ### K17(2,3), canonical open -/

def K17 : Datum where
  simple := [[1,-1,0,0,0],[0,0,1,-1,0],[0,0,0,1,-1]]
  coroot := [[1,-1,0,0,0],[0,0,1,-1,0],[0,0,0,1,-1]]
  groups := [[[0,-2,0,2,0],[2,0,0,-2,0]], [[-2,0,2,0,0],[2,0,0,-2,0]],
    [[0,-2,0,2,0],[0,2,0,0,-2]]]
  lam2 := [2,0,0,0,-2]
  twoRho := [1,-1,2,0,-2]

theorem K17_ok : cartanOk K17 = true ∧ incidenceOk K17 = true ∧ involOk K17 = true ∧
    coversOk K17 = true ∧ dominantOk K17 = true ∧ lamHeight2 K17 = 3 := by decide +kernel

/-! ### K21(2,5), canonical open -/

def K21 : Datum where
  simple := [[1,-1,0,0,0],[0,0,1,0,0],[0,0,0,1,-1]]
  coroot := [[1,-1,0,0,0],[0,0,2,0,0],[0,0,0,1,-1]]
  groups := [[[1,-1,1,-1,1],[1,-1,-1,1,-1]], [[1,-1,1,-1,1],[-1,1,1,1,-1]],
    [[-1,1,1,1,-1],[1,-1,-1,1,-1]]]
  lam2 := [1,-1,1,1,-1]
  twoRho := [1,-1,2,1,-1]

theorem K21_ok : cartanOk K21 = true ∧ incidenceOk K21 = true ∧ involOk K21 = true ∧
    coversOk K21 = true ∧ dominantOk K21 = true ∧ lamHeight2 K21 = 3 := by decide +kernel

end Langlands.TwoLevelWeightBZSV.KVS
