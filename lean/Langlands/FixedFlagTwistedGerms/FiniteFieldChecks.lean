import Mathlib

/-!
# Finite-field checks of Paper 33 (kernel-checked)

Faithful Lean transcriptions of `check_flags` and `check_fibres` in
`preprints/33-fixed-flag-twisted-germs/verify/verify.py` over `𝔽_3, 𝔽_5, 𝔽_7`,
proved by kernel evaluation (`decide +kernel`).  Vectors are lists of residues in
`[0, q)`; two-planes are enumerated by reduced row-echelon bases, exactly as in the
Python script.

* Isotropic two-planes in dimension four: alternating `(q+1)(q^2+1)`, split
  symmetric `2(q+1)`, nonsplit symmetric `0`.  The `2(q+1)` split Lagrangians fall
  into two families of `q+1` each (intersection parity with a reference Lagrangian),
  the two connected-group orbits of Theorem A.
* In dimension five (here over `𝔽_3`; over `𝔽_5, 𝔽_7` in `SO5Flags`), the isotropic two-planes of the split form number
  `(q+1)(q^2+1)`; for the unipotent isometry `h` of the script, every plane satisfies
  "`(U,(hU)^⊥)` is a fixed `GL`-flag of `hθ`" iff "`U` is isotropic and `h`-stable"
  (fixed counts `13, 31, 57`), and `h` is an isometry.
* Subregular `[3,1,1]` moment-map fibres: on every nonisotropic line of the ternary
  space `2xy + z^2` the number of isotropic lines orthogonal to it is `2` if the norm is
  a square and `0` otherwise, and both cases occur.
-/

namespace FixedFlagTwistedGerms.FiniteField

/-- All vectors of length `k` with entries in `[0, q)`. -/
def vecs (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range q).flatMap fun a => (vecs q k).map (a :: ·)

/-- A two-plane in reduced row-echelon form: pivots and the two basis rows. -/
structure Plane where
  p0 : ℕ
  p1 : ℕ
  r0 : List ℕ
  r1 : List ℕ

/-- Insert `x` at the free positions: builds a row of length `n` with `1` at the
pivot, `0` at the other pivot and before the pivot, and free entries elsewhere. -/
def buildRowAux (pivot other : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | j :: js, free =>
      if j < pivot then 0 :: buildRowAux pivot other js free
      else if j = pivot then 1 :: buildRowAux pivot other js free
      else if j = other then 0 :: buildRowAux pivot other js free
      else free.headD 0 :: buildRowAux pivot other js free.tail

def buildRow (n pivot other : ℕ) (free : List ℕ) : List ℕ :=
  buildRowAux pivot other (List.range n) free

/-- Pivot pairs `p0 < p1 < n`. -/
def pivotPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun p0 => ((List.range n).filter (p0 < ·)).map (p0, ·)

/-- Number of free entries of a reduced row-echelon plane with pivots `p0 < p1`. -/
def freeLen (n p0 p1 : ℕ) : ℕ := (n - p0 - 2) + (n - p1 - 1)

/-- The plane with pivots `p0 < p1` and free entries `f` (row 0 first). -/
def mkPlane (n p0 p1 : ℕ) (f : List ℕ) : Plane :=
  ⟨p0, p1, buildRow n p0 p1 (f.take (n - p0 - 2)), buildRow n p1 p0 (f.drop (n - p0 - 2))⟩

/-- All two-planes in `𝔽_q^n`, by reduced row-echelon bases (as `planes` in
`verify.py`): every pivot pair and every vector of free entries. -/
def planes (q n : ℕ) : List Plane :=
  (pivotPairs n).flatMap fun pp => (vecs q (freeLen n pp.1 pp.2)).map (mkPlane n pp.1 pp.2)

/-! ### Loop evaluation without materializing the list of planes -/

/-- `∀ a < n, p a` as a Boolean loop. -/
def forallLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && forallLt n p

/-- `∀ v ∈ vecs q k, p v` as nested loops. -/
def forallVecs (q : ℕ) : ℕ → (List ℕ → Bool) → Bool
  | 0, p => p []
  | k + 1, p => forallLt q fun a => forallVecs q k fun v => p (a :: v)

/-- `∀ P ∈ planes q n, p P` as nested loops. -/
def forallPlanes (q n : ℕ) (p : Plane → Bool) : Bool :=
  (pivotPairs n).all fun pp => forallVecs q (freeLen n pp.1 pp.2) fun f => p (mkPlane n pp.1 pp.2 f)

theorem forallLt_eq (n : ℕ) (p : ℕ → Bool) : forallLt n p = (List.range n).all p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forallLt, ih, List.range_succ, List.all_append]
    simp [Bool.and_comm]

theorem forallVecs_eq (q k : ℕ) (p : List ℕ → Bool) : forallVecs q k p = (vecs q k).all p := by
  induction k generalizing p with
  | zero => simp [forallVecs, vecs]
  | succ k ih =>
    simp only [forallVecs, vecs, forallLt_eq, ih, List.all_flatMap, List.all_map]
    rfl

/-- The loop evaluation agrees with the list enumeration. -/
theorem forallPlanes_eq (q n : ℕ) (p : Plane → Bool) :
    forallPlanes q n p = (planes q n).all p := by
  simp only [forallPlanes, planes, List.all_flatMap, List.all_map, forallVecs_eq]
  rfl

def g (v : List ℕ) (i : ℕ) : ℕ := v.getD i 0

/-- The split symmetric form `x_0y_2 + x_2y_0 + x_1y_3 + x_3y_1`. -/
def symmetric4 (u v : List ℕ) : ℕ := g u 0 * g v 2 + g u 2 * g v 0 + g u 1 * g v 3 + g u 3 * g v 1

/-- The nonsplit symmetric form `x_0y_2 + x_2y_0 + x_1y_1 - a x_3y_3` (mod `q`). -/
def nonsplit4 (q a : ℕ) (u v : List ℕ) : ℕ :=
  g u 0 * g v 2 + g u 2 * g v 0 + g u 1 * g v 1 + (q - a) * (g u 3 * g v 3)

/-- The alternating form `x_0y_2 - x_2y_0 + x_1y_3 - x_3y_1` (mod `q`). -/
def alternating4 (q : ℕ) (u v : List ℕ) : ℕ :=
  g u 0 * g v 2 + (q - 1) * (g u 2 * g v 0) + g u 1 * g v 3 + (q - 1) * (g u 3 * g v 1)

/-- The split symmetric form on `𝔽_q^5`. -/
def symmetric5 (u v : List ℕ) : ℕ := symmetric4 u v + g u 4 * g v 4

def Plane.rows (P : Plane) : List (List ℕ) := [P.r0, P.r1]

/-- Total isotropy of a plane. -/
def isotropic (q : ℕ) (B : List ℕ → List ℕ → ℕ) (P : Plane) : Bool :=
  P.rows.all fun u => P.rows.all fun v => B u v % q == 0

/-- The unipotent isometry `(a,b,c,d,e) ↦ (a+b, b, c, d-c, e)`. -/
def unipotent (q : ℕ) (v : List ℕ) : List ℕ :=
  [(g v 0 + g v 1) % q, g v 1, g v 2, (g v 3 + (q - 1) * g v 2) % q, g v 4]

/-- Membership of a vector in the span of a reduced row-echelon plane. -/
def contains (q : ℕ) (P : Plane) (v : List ℕ) : Bool :=
  (List.range v.length).all fun j =>
    (g v P.p0 * g P.r0 j + g v P.p1 * g P.r1 j) % q == g v j % q

def squares (q : ℕ) : List ℕ := ((List.range q).tail.map fun x => x * x % q)

def nonsquare (q : ℕ) : ℕ := ((List.range q).tail.filter fun x => !(squares q).contains x).headD 0

def countIsotropic (q n : ℕ) (B : List ℕ → List ℕ → ℕ) : ℕ :=
  ((planes q n).filter (isotropic q B)).length

/-- `U` meets the reference Lagrangian `⟨e_0, e_1⟩` in even codimension, i.e. the
projection of `U` to the last two coordinates has rank `0` or `2`.  This separates the
two families of split Lagrangians. -/
def evenFamily (q : ℕ) (P : Plane) : Bool :=
  let a := g P.r0 2; let b := g P.r0 3; let c := g P.r1 2; let d := g P.r1 3
  let det := (a * d + (q - 1) * (b * c)) % q
  det != 0 || (a == 0 && b == 0 && c == 0 && d == 0)

def familyCounts (q : ℕ) : ℕ × ℕ :=
  let L := (planes q 4).filter (isotropic q symmetric4)
  ((L.filter (evenFamily q)).length, (L.filter fun P => !evenFamily q P).length)

/-- "A fixed `GL`-flag of `hθ`": `h^2U = U` and `U ⊥ hU`. -/
def productFixed (q : ℕ) (P : Plane) : Bool :=
  (P.rows.all fun v => contains q P (unipotent q (unipotent q v))) &&
    (P.rows.all fun u => P.rows.all fun v => symmetric5 u (unipotent q v) % q == 0)

/-- "Fixed by `h` and by `θ`": `U` isotropic and `hU = U`. -/
def bothFixed (q : ℕ) (P : Plane) : Bool :=
  isotropic q symmetric5 P && P.rows.all fun v => contains q P (unipotent q v)

def unipotentIsometric (q : ℕ) (P : Plane) : Bool :=
  P.rows.all fun u => P.rows.all fun v =>
    (symmetric5 (unipotent q u) (unipotent q v)) % q == symmetric5 u v % q

/-- The per-plane equivalence and the isometry check of `verify.py`. -/
def flagCheck (q : ℕ) : Bool :=
  (planes q 5).all fun P => productFixed q P == bothFixed q P && unipotentIsometric q P

def fixedCount (q : ℕ) : ℕ := ((planes q 5).filter (bothFixed q)).length

/-! ## The subregular fibre -/

/-- Normalized representatives of the projective lines in `𝔽_q^n`. -/
def projLines (q n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap fun pivot =>
    (vecs q (n - pivot - 1)).map fun tail => List.replicate pivot 0 ++ [1] ++ tail

/-- The ternary pairing of `L^⊥/L ≃ 𝔥 ⊕ ⟨1⟩`: `a y + b x + c z`. -/
def ternary (v w : List ℕ) : ℕ := g v 0 * g w 1 + g v 1 * g w 0 + g v 2 * g w 2

/-- Isotropic lines orthogonal to `v`: the rational points of the moment-map fibre. -/
def fibre (q : ℕ) (v : List ℕ) : List (List ℕ) :=
  (projLines q 3).filter fun w => ternary w w % q == 0 && ternary v w % q == 0

/-- Every nonisotropic line has fibre of size `2` (square norm) or `0` (nonsquare). -/
def fibreCheck (q : ℕ) : Bool :=
  (projLines q 3).all fun v =>
    ternary v v % q == 0 ||
      (fibre q v).length == (if (squares q).contains (ternary v v % q) then 2 else 0)

/-- Numbers of nonisotropic lines with empty and with two-point fibre. -/
def fibreCounts (q : ℕ) : ℕ × ℕ :=
  let L := (projLines q 3).filter fun v => ternary v v % q != 0
  ((L.filter fun v => (fibre q v).length == 0).length,
    (L.filter fun v => (fibre q v).length == 2).length)

/-! ## The checks -/

set_option maxRecDepth 100000

theorem nonsquare_values : nonsquare 3 = 2 ∧ nonsquare 5 = 2 ∧ nonsquare 7 = 3 := by
  decide +kernel

theorem planes_count_four : (planes 3 4).length = 130 ∧ (planes 5 4).length = 806 ∧
    (planes 7 4).length = 2850 := by decide +kernel

/-- `Sp_4`: `(q+1)(q^2+1)` Lagrangian planes. -/
theorem alternating_counts :
    countIsotropic 3 4 (alternating4 3) = 4 * 10 ∧ countIsotropic 5 4 (alternating4 5) = 6 * 26 ∧
      countIsotropic 7 4 (alternating4 7) = 8 * 50 := by decide +kernel

/-- Split `SO_4`: `2(q+1)` maximal isotropic planes. -/
theorem split_symmetric_counts :
    countIsotropic 3 4 symmetric4 = 2 * 4 ∧ countIsotropic 5 4 symmetric4 = 2 * 6 ∧
      countIsotropic 7 4 symmetric4 = 2 * 8 := by decide +kernel

/-- The split Lagrangians form two families of `q+1` (the two connected-group orbits). -/
theorem split_symmetric_two_families :
    familyCounts 3 = (4, 4) ∧ familyCounts 5 = (6, 6) ∧ familyCounts 7 = (8, 8) := by
  decide +kernel

/-- Nonsplit `SO_4`: no maximal isotropic plane. -/
theorem nonsplit_symmetric_counts :
    countIsotropic 3 4 (nonsplit4 3 (nonsquare 3)) = 0 ∧
      countIsotropic 5 4 (nonsplit4 5 (nonsquare 5)) = 0 ∧
      countIsotropic 7 4 (nonsplit4 7 (nonsquare 7)) = 0 := by decide +kernel

/-- `SO_5` over `𝔽_3`: `40 = (q+1)(q^2+1)` isotropic two-planes.  (The `𝔽_5` and
`𝔽_7` cases are checked in chunks in `FixedFlagTwistedGerms.SO5Flags`.) -/
theorem so5_count_three : countIsotropic 3 5 symmetric5 = 40 := by decide +kernel

/-- Over `𝔽_3`: fixed flags of `hθ` are those fixed by `h` and by `θ` (per plane),
`h` is an isometry, and there are `13` fixed flags. -/
theorem fixed_flag_check_three : flagCheck 3 = true ∧ fixedCount 3 = 13 := by
  decide +kernel

/-- The subregular fibre has `2` or `0` rational points according to the norm class. -/
theorem fibre_checks : fibreCheck 3 = true ∧ fibreCheck 5 = true ∧ fibreCheck 7 = true := by
  decide +kernel

/-- Both fibre types occur: `{0: 3, 2: 6}`, `{0: 10, 2: 15}`, `{0: 21, 2: 28}`. -/
theorem fibre_counts :
    fibreCounts 3 = (3, 6) ∧ fibreCounts 5 = (10, 15) ∧ fibreCounts 7 = (21, 28) := by
  decide +kernel

end FixedFlagTwistedGerms.FiniteField

