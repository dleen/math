import Langlands.FixedFlagTwistedGerms.FiniteFieldChecks

/-!
# Dimension-five fixed-flag checks over `𝔽_5` and `𝔽_7` (chunked kernel evaluation)

The dimension-five part of `check_flags` in `verify.py` enumerates all two-planes of
`𝔽_q^5` (`3,130` for `q = 5` and `140,050` for `q = 7`).  A single kernel term over
all of them exceeds the memory of the build host, so the enumeration is split.

* `stat5 q P` records, for one plane `P`: whether `P` is isotropic for the split form,
  whether it is isotropic and stable under the unipotent isometry `h`, and whether the
  per-plane check of `verify.py` *fails* (the check is "`(U, (hU)^⊥)` is a fixed
  `GL`-flag of `hθ` iff `U` is isotropic and `h`-stable, and `h` preserves the form on
  `U`").  It uses the fixed-width vector type `V5`; `s5`, `uni` and `cont` are the
  transcriptions of `symmetric5`, `unipotent` and `contains`.
* `fullStats_eq_sum` proves that `fullStats q` is the sum of `stat5 q` over **every**
  plane of `planes q 5` (the same enumeration as in `FiniteFieldChecks`).
* `chunkStats_eq_sumLt` splits a chunk by its next free entry; each leaf (at most `q^4`
  planes) is checked by `decide +kernel` in its own declaration.

The final results `so5_flags_five` and `so5_flags_seven` give
`(156, 31, 0)` and `(400, 57, 0)`: `(q+1)(q^2+1)` isotropic planes, `31` resp. `57`
fixed flags, and no failure.  Over `𝔽_3` the same statistic is cross-checked against
the list-based definitions (`fullStats_three`).
-/

namespace FixedFlagTwistedGerms.FiniteField

/-- Fixed-width vectors of `𝔽_q^5`. -/
structure V5 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def V5.ofList (v : List ℕ) : V5 := ⟨g v 0, g v 1, g v 2, g v 3, g v 4⟩

def V5.get (v : V5) : ℕ → ℕ
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | _ => v.e

/-- `symmetric5`. -/
def s5 (u v : V5) : ℕ := u.a * v.c + u.c * v.a + u.b * v.d + u.d * v.b + u.e * v.e

theorem s5_ofList (u v : List ℕ) : s5 (V5.ofList u) (V5.ofList v) = symmetric5 u v := rfl

/-- `unipotent`: `(a,b,c,d,e) ↦ (a+b, b, c, d-c, e)`. -/
def uni (q : ℕ) (v : V5) : V5 := ⟨(v.a + v.b) % q, v.b, v.c, (v.d + (q - 1) * v.c) % q, v.e⟩

/-- `contains`: membership in the span of a reduced row-echelon plane. -/
def cont (q p0 p1 : ℕ) (r0 r1 v : V5) : Bool :=
  let x := v.get p0
  let y := v.get p1
  (x * r0.a + y * r1.a) % q == v.a % q && (x * r0.b + y * r1.b) % q == v.b % q &&
    (x * r0.c + y * r1.c) % q == v.c % q && (x * r0.d + y * r1.d) % q == v.d % q &&
    (x * r0.e + y * r1.e) % q == v.e % q

/-- Total isotropy of the plane spanned by `r0, r1`. -/
def isoV (q : ℕ) (r0 r1 : V5) : Bool :=
  s5 r0 r0 % q == 0 && s5 r0 r1 % q == 0 && s5 r1 r0 % q == 0 && s5 r1 r1 % q == 0

/-- "Fixed by `h` and by `θ`". -/
def bothV (q p0 p1 : ℕ) (r0 r1 : V5) : Bool :=
  isoV q r0 r1 && cont q p0 p1 r0 r1 (uni q r0) && cont q p0 p1 r0 r1 (uni q r1)

/-- "A fixed `GL`-flag of `hθ`": `h^2U = U` and `U ⊥ hU`. -/
def prodV (q p0 p1 : ℕ) (r0 r1 : V5) : Bool :=
  let h0 := uni q r0
  let h1 := uni q r1
  cont q p0 p1 r0 r1 (uni q h0) && cont q p0 p1 r0 r1 (uni q h1) &&
    s5 r0 h0 % q == 0 && s5 r0 h1 % q == 0 && s5 r1 h0 % q == 0 && s5 r1 h1 % q == 0

/-- `h` preserves the form on the plane. -/
def isomV (q : ℕ) (r0 r1 : V5) : Bool :=
  let h0 := uni q r0
  let h1 := uni q r1
  s5 h0 h0 % q == s5 r0 r0 % q && s5 h0 h1 % q == s5 r0 r1 % q &&
    s5 h1 h0 % q == s5 r1 r0 % q && s5 h1 h1 % q == s5 r1 r1 % q

abbrev Stat := ℕ × ℕ × ℕ

/-- Per-plane statistic: (isotropic, isotropic and `h`-stable, check failed). -/
def stat5 (q : ℕ) (P : Plane) : Stat :=
  let r0 := V5.ofList P.r0
  let r1 := V5.ofList P.r1
  (if isoV q r0 r1 then 1 else 0, if bothV q P.p0 P.p1 r0 r1 then 1 else 0,
    if (prodV q P.p0 P.p1 r0 r1 == bothV q P.p0 P.p1 r0 r1) && isomV q r0 r1 then 0 else 1)

/-- `∑_{a < n} f a` by structural recursion. -/
def sumLt : ℕ → (ℕ → Stat) → Stat
  | 0, _ => 0
  | n + 1, f => sumLt n f + f n

/-- `∑_{v ∈ vecs q k} f v` by nested loops. -/
def sumVecs (q : ℕ) : ℕ → (List ℕ → Stat) → Stat
  | 0, f => f []
  | k + 1, f => sumLt q fun a => sumVecs q k fun v => f (a :: v)

/-- The statistic summed over the planes with pivots `p0 < p1` whose free entries begin
with `pre`. -/
def chunkStats (q p0 p1 : ℕ) (pre : List ℕ) : Stat :=
  sumVecs q (freeLen 5 p0 p1 - pre.length) fun f => stat5 q (mkPlane 5 p0 p1 (pre ++ f))

/-- The statistic summed over all pivot pairs. -/
def fullStats (q : ℕ) : Stat := ((pivotPairs 5).map fun pp => chunkStats q pp.1 pp.2 []).sum

/-! ## Decomposition lemmas -/

theorem sumLt_eq (n : ℕ) (f : ℕ → Stat) : sumLt n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumLt, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sumVecs_eq (q k : ℕ) (f : List ℕ → Stat) : sumVecs q k f = ((vecs q k).map f).sum := by
  induction k generalizing f with
  | zero => simp [sumVecs, vecs]
  | succ k ih =>
    rw [sumVecs, sumLt_eq, vecs, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, ih, List.map_map]
    rfl

/-- **The chunk decomposition** used to stitch the leaf checks together. -/
theorem fullStats_eq_sum (q : ℕ) : fullStats q = ((planes q 5).map (stat5 q)).sum := by
  rw [fullStats, planes, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro pp _
  simp only [Function.comp_apply, chunkStats, List.length_nil, Nat.sub_zero, List.nil_append,
    sumVecs_eq, List.map_map]
  rfl

/-- Splitting a chunk by its next free entry. -/
theorem chunkStats_eq_sumLt {q p0 p1 : ℕ} {pre : List ℕ} (h : pre.length < freeLen 5 p0 p1) :
    chunkStats q p0 p1 pre = sumLt q fun a => chunkStats q p0 p1 (pre ++ [a]) := by
  unfold chunkStats
  rw [show freeLen 5 p0 p1 - pre.length = (freeLen 5 p0 p1 - (pre ++ [0]).length) + 1 by
    simp only [List.length_append, List.length_singleton]; omega, sumVecs]
  congr 1
  funext a
  simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]

/-- Evaluating a sum from a table of its terms. -/
theorem sumLt_eq_tableSum (q : ℕ) (f : ℕ → Stat) (l : List Stat) (hlen : l.length = q)
    (hf : ∀ a < q, f a = l.getD a 0) : sumLt q f = l.sum := by
  rw [sumLt_eq]
  subst hlen
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [hf i (by simpa using h₁), List.getD_eq_getElem _ _ h₂]

theorem pivotPairs_five :
    pivotPairs 5 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] := by
  decide

theorem fullStats_eq_pairs (q : ℕ) :
    fullStats q = chunkStats q 0 1 [] + (chunkStats q 0 2 [] + (chunkStats q 0 3 [] +
      (chunkStats q 0 4 [] + (chunkStats q 1 2 [] + (chunkStats q 1 3 [] + (chunkStats q 1 4 [] +
      (chunkStats q 2 3 [] + (chunkStats q 2 4 [] + (chunkStats q 3 4 [] + 0))))))))) := by
  rw [fullStats, pivotPairs_five]
  rfl

/-! ## Consequences of the statistic -/

theorem sum_fst {α : Type*} (l : List α) (f : α → Stat) :
    ((l.map f).sum).1 = (l.map fun x => (f x).1).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem sum_snd_fst {α : Type*} (l : List α) (f : α → Stat) :
    ((l.map f).sum).2.1 = (l.map fun x => (f x).2.1).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem sum_snd_snd {α : Type*} (l : List α) (f : α → Stat) :
    ((l.map f).sum).2.2 = (l.map fun x => (f x).2.2).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem sum_indicator {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun x => if p x then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases p x <;> simp [add_comm]

/-- From the statistic: the isotropic and fixed counts, and that the per-plane check
holds on every plane. -/
theorem consequences {q : ℕ} {s : Stat} (h : fullStats q = s) :
    (planes q 5).countP (fun P => isoV q (V5.ofList P.r0) (V5.ofList P.r1)) = s.1 ∧
      (planes q 5).countP (fun P => bothV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1)) = s.2.1 ∧
      (s.2.2 = 0 → ∀ P ∈ planes q 5,
        prodV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) =
            bothV q P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) ∧
          isomV q (V5.ofList P.r0) (V5.ofList P.r1) = true) := by
  rw [fullStats_eq_sum] at h
  subst h
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_fst]; exact (sum_indicator _ _).symm
  · rw [sum_snd_fst]; exact (sum_indicator _ _).symm
  · intro h0 P hP
    rw [sum_snd_snd, List.sum_eq_zero_iff] at h0
    have := h0 _ (List.mem_map.mpr ⟨P, hP, rfl⟩)
    simp only [stat5] at this
    split at this
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc
    · simp at this

/-! ## Cross-check over `𝔽_3` against the list-based definitions -/

set_option maxRecDepth 100000

theorem fullStats_three : fullStats 3 = (40, 13, 0) := by decide +kernel

/-! ## Leaf checks and aggregation -/

/-! ### `𝔽_5` -/

theorem leaf5_0_1_0_0 : chunkStats 5 0 1 [0, 0] = (5, 5, 0) := by
  decide +kernel

theorem leaf5_0_1_0_1 : chunkStats 5 0 1 [0, 1] = (5, 5, 0) := by
  decide +kernel

theorem leaf5_0_1_0_2 : chunkStats 5 0 1 [0, 2] = (5, 5, 0) := by
  decide +kernel

theorem leaf5_0_1_0_3 : chunkStats 5 0 1 [0, 3] = (5, 5, 0) := by
  decide +kernel

theorem leaf5_0_1_0_4 : chunkStats 5 0 1 [0, 4] = (5, 5, 0) := by
  decide +kernel

theorem leaf5_0_1_1_0 : chunkStats 5 0 1 [1, 0] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_1_1 : chunkStats 5 0 1 [1, 1] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_1_2 : chunkStats 5 0 1 [1, 2] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_1_3 : chunkStats 5 0 1 [1, 3] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_1_4 : chunkStats 5 0 1 [1, 4] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_2_0 : chunkStats 5 0 1 [2, 0] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_2_1 : chunkStats 5 0 1 [2, 1] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_2_2 : chunkStats 5 0 1 [2, 2] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_2_3 : chunkStats 5 0 1 [2, 3] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_2_4 : chunkStats 5 0 1 [2, 4] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_3_0 : chunkStats 5 0 1 [3, 0] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_3_1 : chunkStats 5 0 1 [3, 1] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_3_2 : chunkStats 5 0 1 [3, 2] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_3_3 : chunkStats 5 0 1 [3, 3] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_3_4 : chunkStats 5 0 1 [3, 4] = (10, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_4_0 : chunkStats 5 0 1 [4, 0] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_4_1 : chunkStats 5 0 1 [4, 1] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_4_2 : chunkStats 5 0 1 [4, 2] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_4_3 : chunkStats 5 0 1 [4, 3] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_1_4_4 : chunkStats 5 0 1 [4, 4] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_2_0 : chunkStats 5 0 2 [0] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_0_2_1 : chunkStats 5 0 2 [1] = (5, 0, 0) := by
  decide +kernel

theorem leaf5_0_2_2 : chunkStats 5 0 2 [2] = (5, 0, 0) := by
  decide +kernel

theorem leaf5_0_2_3 : chunkStats 5 0 2 [3] = (5, 0, 0) := by
  decide +kernel

theorem leaf5_0_2_4 : chunkStats 5 0 2 [4] = (5, 0, 0) := by
  decide +kernel

theorem leaf5_0_3 : chunkStats 5 0 3 [] = (5, 5, 0) := by
  decide +kernel

theorem leaf5_0_4 : chunkStats 5 0 4 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_1_2 : chunkStats 5 1 2 [] = (5, 0, 0) := by
  decide +kernel

theorem leaf5_1_3 : chunkStats 5 1 3 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_1_4 : chunkStats 5 1 4 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_2_3 : chunkStats 5 2 3 [] = (1, 1, 0) := by
  decide +kernel

theorem leaf5_2_4 : chunkStats 5 2 4 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf5_3_4 : chunkStats 5 3 4 [] = (0, 0, 0) := by
  decide +kernel

theorem node5_0_1_0 : chunkStats 5 0 1 [0] = (25, 25, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(5, 5, 0), (5, 5, 0), (5, 5, 0), (5, 5, 0), (5, 5, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf5_0_1_0_0
    · exact leaf5_0_1_0_1
    · exact leaf5_0_1_0_2
    · exact leaf5_0_1_0_3
    · exact leaf5_0_1_0_4

theorem node5_0_1_1 : chunkStats 5 0 1 [1] = (0, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf5_0_1_1_0
    · exact leaf5_0_1_1_1
    · exact leaf5_0_1_1_2
    · exact leaf5_0_1_1_3
    · exact leaf5_0_1_1_4

theorem node5_0_1_2 : chunkStats 5 0 1 [2] = (50, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(10, 0, 0), (10, 0, 0), (10, 0, 0), (10, 0, 0), (10, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf5_0_1_2_0
    · exact leaf5_0_1_2_1
    · exact leaf5_0_1_2_2
    · exact leaf5_0_1_2_3
    · exact leaf5_0_1_2_4

theorem node5_0_1_3 : chunkStats 5 0 1 [3] = (50, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(10, 0, 0), (10, 0, 0), (10, 0, 0), (10, 0, 0), (10, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf5_0_1_3_0
    · exact leaf5_0_1_3_1
    · exact leaf5_0_1_3_2
    · exact leaf5_0_1_3_3
    · exact leaf5_0_1_3_4

theorem node5_0_1_4 : chunkStats 5 0 1 [4] = (0, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf5_0_1_4_0
    · exact leaf5_0_1_4_1
    · exact leaf5_0_1_4_2
    · exact leaf5_0_1_4_3
    · exact leaf5_0_1_4_4

theorem node5_0_1 : chunkStats 5 0 1 [] = (125, 25, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(25, 25, 0), (0, 0, 0), (50, 0, 0), (50, 0, 0), (0, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact node5_0_1_0
    · exact node5_0_1_1
    · exact node5_0_1_2
    · exact node5_0_1_3
    · exact node5_0_1_4

theorem node5_0_2 : chunkStats 5 0 2 [] = (20, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 5 _ [(0, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0), (5, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf5_0_2_0
    · exact leaf5_0_2_1
    · exact leaf5_0_2_2
    · exact leaf5_0_2_3
    · exact leaf5_0_2_4

theorem fullStats_5 : fullStats 5 = (156, 31, 0) := by
  rw [fullStats_eq_pairs]
  rw [node5_0_1, node5_0_2, leaf5_0_3, leaf5_0_4, leaf5_1_2, leaf5_1_3, leaf5_1_4, leaf5_2_3, leaf5_2_4, leaf5_3_4]
  rfl


/-! ### `𝔽_7` -/

theorem leaf7_0_1_0_0 : chunkStats 7 0 1 [0, 0] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_0_1 : chunkStats 7 0 1 [0, 1] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_0_2 : chunkStats 7 0 1 [0, 2] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_0_3 : chunkStats 7 0 1 [0, 3] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_0_4 : chunkStats 7 0 1 [0, 4] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_0_5 : chunkStats 7 0 1 [0, 5] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_0_6 : chunkStats 7 0 1 [0, 6] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_1_1_0 : chunkStats 7 0 1 [1, 0] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_1_1 : chunkStats 7 0 1 [1, 1] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_1_2 : chunkStats 7 0 1 [1, 2] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_1_3 : chunkStats 7 0 1 [1, 3] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_1_4 : chunkStats 7 0 1 [1, 4] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_1_5 : chunkStats 7 0 1 [1, 5] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_1_6 : chunkStats 7 0 1 [1, 6] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_0 : chunkStats 7 0 1 [2, 0] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_1 : chunkStats 7 0 1 [2, 1] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_2 : chunkStats 7 0 1 [2, 2] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_3 : chunkStats 7 0 1 [2, 3] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_4 : chunkStats 7 0 1 [2, 4] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_5 : chunkStats 7 0 1 [2, 5] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_2_6 : chunkStats 7 0 1 [2, 6] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_0 : chunkStats 7 0 1 [3, 0] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_1 : chunkStats 7 0 1 [3, 1] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_2 : chunkStats 7 0 1 [3, 2] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_3 : chunkStats 7 0 1 [3, 3] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_4 : chunkStats 7 0 1 [3, 4] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_5 : chunkStats 7 0 1 [3, 5] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_3_6 : chunkStats 7 0 1 [3, 6] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_0 : chunkStats 7 0 1 [4, 0] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_1 : chunkStats 7 0 1 [4, 1] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_2 : chunkStats 7 0 1 [4, 2] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_3 : chunkStats 7 0 1 [4, 3] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_4 : chunkStats 7 0 1 [4, 4] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_5 : chunkStats 7 0 1 [4, 5] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_4_6 : chunkStats 7 0 1 [4, 6] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_0 : chunkStats 7 0 1 [5, 0] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_1 : chunkStats 7 0 1 [5, 1] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_2 : chunkStats 7 0 1 [5, 2] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_3 : chunkStats 7 0 1 [5, 3] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_4 : chunkStats 7 0 1 [5, 4] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_5 : chunkStats 7 0 1 [5, 5] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_5_6 : chunkStats 7 0 1 [5, 6] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_0 : chunkStats 7 0 1 [6, 0] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_1 : chunkStats 7 0 1 [6, 1] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_2 : chunkStats 7 0 1 [6, 2] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_3 : chunkStats 7 0 1 [6, 3] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_4 : chunkStats 7 0 1 [6, 4] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_5 : chunkStats 7 0 1 [6, 5] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_1_6_6 : chunkStats 7 0 1 [6, 6] = (14, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_0 : chunkStats 7 0 2 [0] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_1 : chunkStats 7 0 2 [1] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_2 : chunkStats 7 0 2 [2] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_3 : chunkStats 7 0 2 [3] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_4 : chunkStats 7 0 2 [4] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_5 : chunkStats 7 0 2 [5] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_0_2_6 : chunkStats 7 0 2 [6] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_0_3 : chunkStats 7 0 3 [] = (7, 7, 0) := by
  decide +kernel

theorem leaf7_0_4 : chunkStats 7 0 4 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_1_2 : chunkStats 7 1 2 [] = (7, 0, 0) := by
  decide +kernel

theorem leaf7_1_3 : chunkStats 7 1 3 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_1_4 : chunkStats 7 1 4 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_2_3 : chunkStats 7 2 3 [] = (1, 1, 0) := by
  decide +kernel

theorem leaf7_2_4 : chunkStats 7 2 4 [] = (0, 0, 0) := by
  decide +kernel

theorem leaf7_3_4 : chunkStats 7 3 4 [] = (0, 0, 0) := by
  decide +kernel

theorem node7_0_1_0 : chunkStats 7 0 1 [0] = (49, 49, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(7, 7, 0), (7, 7, 0), (7, 7, 0), (7, 7, 0), (7, 7, 0), (7, 7, 0), (7, 7, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_0_0
    · exact leaf7_0_1_0_1
    · exact leaf7_0_1_0_2
    · exact leaf7_0_1_0_3
    · exact leaf7_0_1_0_4
    · exact leaf7_0_1_0_5
    · exact leaf7_0_1_0_6

theorem node7_0_1_1 : chunkStats 7 0 1 [1] = (0, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_1_0
    · exact leaf7_0_1_1_1
    · exact leaf7_0_1_1_2
    · exact leaf7_0_1_1_3
    · exact leaf7_0_1_1_4
    · exact leaf7_0_1_1_5
    · exact leaf7_0_1_1_6

theorem node7_0_1_2 : chunkStats 7 0 1 [2] = (0, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_2_0
    · exact leaf7_0_1_2_1
    · exact leaf7_0_1_2_2
    · exact leaf7_0_1_2_3
    · exact leaf7_0_1_2_4
    · exact leaf7_0_1_2_5
    · exact leaf7_0_1_2_6

theorem node7_0_1_3 : chunkStats 7 0 1 [3] = (98, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_3_0
    · exact leaf7_0_1_3_1
    · exact leaf7_0_1_3_2
    · exact leaf7_0_1_3_3
    · exact leaf7_0_1_3_4
    · exact leaf7_0_1_3_5
    · exact leaf7_0_1_3_6

theorem node7_0_1_4 : chunkStats 7 0 1 [4] = (0, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_4_0
    · exact leaf7_0_1_4_1
    · exact leaf7_0_1_4_2
    · exact leaf7_0_1_4_3
    · exact leaf7_0_1_4_4
    · exact leaf7_0_1_4_5
    · exact leaf7_0_1_4_6

theorem node7_0_1_5 : chunkStats 7 0 1 [5] = (98, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_5_0
    · exact leaf7_0_1_5_1
    · exact leaf7_0_1_5_2
    · exact leaf7_0_1_5_3
    · exact leaf7_0_1_5_4
    · exact leaf7_0_1_5_5
    · exact leaf7_0_1_5_6

theorem node7_0_1_6 : chunkStats 7 0 1 [6] = (98, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0), (14, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_1_6_0
    · exact leaf7_0_1_6_1
    · exact leaf7_0_1_6_2
    · exact leaf7_0_1_6_3
    · exact leaf7_0_1_6_4
    · exact leaf7_0_1_6_5
    · exact leaf7_0_1_6_6

theorem node7_0_1 : chunkStats 7 0 1 [] = (343, 49, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(49, 49, 0), (0, 0, 0), (0, 0, 0), (98, 0, 0), (0, 0, 0), (98, 0, 0), (98, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact node7_0_1_0
    · exact node7_0_1_1
    · exact node7_0_1_2
    · exact node7_0_1_3
    · exact node7_0_1_4
    · exact node7_0_1_5
    · exact node7_0_1_6

theorem node7_0_2 : chunkStats 7 0 2 [] = (42, 0, 0) := by
  rw [chunkStats_eq_sumLt (by decide), sumLt_eq_tableSum 7 _ [(0, 0, 0), (7, 0, 0), (7, 0, 0), (7, 0, 0), (7, 0, 0), (7, 0, 0), (7, 0, 0)] (by decide)]
  · rfl
  · intro a ha
    interval_cases a
    · exact leaf7_0_2_0
    · exact leaf7_0_2_1
    · exact leaf7_0_2_2
    · exact leaf7_0_2_3
    · exact leaf7_0_2_4
    · exact leaf7_0_2_5
    · exact leaf7_0_2_6

theorem fullStats_7 : fullStats 7 = (400, 57, 0) := by
  rw [fullStats_eq_pairs]
  rw [node7_0_1, node7_0_2, leaf7_0_3, leaf7_0_4, leaf7_1_2, leaf7_1_3, leaf7_1_4, leaf7_2_3, leaf7_2_4, leaf7_3_4]
  rfl


/-- **`𝔽_5`:** `156 = (q+1)(q^2+1)` isotropic two-planes in `𝔽_5^5`, `31` fixed flags
of `hθ`, and the per-plane fixed-flag equivalence holds on all `3,130` planes. -/
theorem so5_flags_five :
    (planes 5 5).countP (fun P => isoV 5 (V5.ofList P.r0) (V5.ofList P.r1)) = 156 ∧
      (planes 5 5).countP (fun P => bothV 5 P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1)) = 31 ∧
      ∀ P ∈ planes 5 5,
        prodV 5 P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) =
            bothV 5 P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) ∧
          isomV 5 (V5.ofList P.r0) (V5.ofList P.r1) = true := by
  obtain ⟨h1, h2, h3⟩ := consequences fullStats_5
  exact ⟨h1, h2, h3 rfl⟩

/-- **`𝔽_7`:** `400 = (q+1)(q^2+1)` isotropic two-planes in `𝔽_7^5`, `57` fixed flags
of `hθ`, and the per-plane fixed-flag equivalence holds on all `140,050` planes. -/
theorem so5_flags_seven :
    (planes 7 5).countP (fun P => isoV 7 (V5.ofList P.r0) (V5.ofList P.r1)) = 400 ∧
      (planes 7 5).countP (fun P => bothV 7 P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1)) = 57 ∧
      ∀ P ∈ planes 7 5,
        prodV 7 P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) =
            bothV 7 P.p0 P.p1 (V5.ofList P.r0) (V5.ofList P.r1) ∧
          isomV 7 (V5.ofList P.r0) (V5.ofList P.r1) = true := by
  obtain ⟨h1, h2, h3⟩ := consequences fullStats_7
  exact ⟨h1, h2, h3 rfl⟩

end FixedFlagTwistedGerms.FiniteField

