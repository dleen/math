import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
# Core Exact Linear Algebra and Soundness Lemmas for Exceptional Residual Unitarity

This module provides the exact integer/rational replay engines and soundness proofs
used by the finite certificates for Paper 14:
1. Reflection-representation rank-one replay in the `SL₉/μ₃` realization of `E₈`
   (roots scaled by `3`, squared norm `18`, parameter scaled by `3 * D`).
2. Active root-line permutation-representation replay on `m` unoriented active roots.
3. Exact rational positive-semidefiniteness via explicit sum-of-rank-one-squares
   decompositions `M = ∑ k, d_k • (u_k ⊗ u_k)` with `d_k > 0`.
-/

namespace DleenMath.ExceptionalUnitarity

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- 9-component integer vector for the `SL₉/μ₃` realization of `E₈`. -/
structure Z9 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  deriving DecidableEq, Repr, Inhabited

def Z9.atFin (v : Z9) : Fin 9 → ℤ :=
  ![v.a0, v.a1, v.a2, v.a3, v.a4, v.a5, v.a6, v.a7, v.a8]

def Z9.ofFn (f : Fin 9 → ℤ) : Z9 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8⟩

def dotI9 (u v : Z9) : ℤ :=
  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 + u.a4 * v.a4 +
  u.a5 * v.a5 + u.a6 * v.a6 + u.a7 * v.a7 + u.a8 * v.a8

def combine9 (m : ℤ) (x : Z9) (n : ℤ) (y : Z9) : Z9 :=
  ⟨m * x.a0 + n * y.a0, m * x.a1 + n * y.a1, m * x.a2 + n * y.a2,
   m * x.a3 + n * y.a3, m * x.a4 + n * y.a4, m * x.a5 + n * y.a5,
   m * x.a6 + n * y.a6, m * x.a7 + n * y.a7, m * x.a8 + n * y.a8⟩

def neg9 (x : Z9) : Z9 :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3, -x.a4, -x.a5, -x.a6, -x.a7, -x.a8⟩

def sub9 (x y : Z9) : Z9 := combine9 1 x (-1) y

def zero9 : Z9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def linComb9 : List ℤ → List Z9 → Z9
  | [], _ => zero9
  | _, [] => zero9
  | c :: cs, v :: vs => combine9 1 (combine9 c v 0 zero9) 1 (linComb9 cs vs)

abbrev V9 (K : Type*) := Fin 9 → K

def dotK9 {K : Type*} [CommRing K] (u v : V9 K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 +
  u 5 * v 5 + u 6 * v 6 + u 7 * v 7 + u 8 * v 8

def coords9 (z : Z9) : V9 ℚ := fun i => z.atFin i

/-- Actual root in `SL₉/μ₃` has squared length `2`, so `root9 a = a / 3`. -/
def root9 (a : Z9) : V9 ℚ := fun i => coords9 a i / 3

/-- Parameter `v : Z9` with denominator `D` represents `ν = v / (3 * D)`. -/
def param9 (D : ℕ) (p : Z9) : V9 ℚ := fun i => coords9 p i / (3 * (D : ℚ))

def reflect9 {K : Type*} [Field K] (α x : V9 K) : V9 K :=
  fun i => x i - dotK9 α x * α i

def rankOne9 {K : Type*} [Field K] (α : V9 K) (c : K) (x : V9 K) : V9 K :=
  fun i => (x i + c * reflect9 α x i) / (1 + c)

def quadForm9 {K : Type*} [Field K] (M : V9 K → V9 K) (x : V9 K) : K :=
  dotK9 x (M x)

private theorem dotK9_scalars {K : Type*} [CommRing K] (x y z : V9 K) (a b : K) :
    dotK9 x (fun i => a * y i + b * z i) = a * dotK9 x y + b * dotK9 x z := by
  unfold dotK9; ring

private theorem dotK9_swap {K : Type*} [CommRing K] (x y : V9 K) :
    dotK9 x y = dotK9 y x := by
  unfold dotK9; ring

/-- Every rank-one reflection factor is symmetric with respect to `dotK9`. -/
theorem rankOne9_symmetric {K : Type*} [Field K] (α : V9 K) (c : K) (x y : V9 K) :
    dotK9 x (rankOne9 α c y) = dotK9 (rankOne9 α c x) y := by
  have h (v : V9 K) : rankOne9 α c v = fun i =>
      ((1 + c) / (1 + c)) * v i + (-(c * dotK9 α v) / (1 + c)) * α i := by
    funext i
    simp only [rankOne9, reflect9, div_eq_mul_inv]
    ring
  rw [dotK9_swap (rankOne9 α c x), h, h, dotK9_scalars, dotK9_scalars,
      dotK9_swap y x, dotK9_swap x α, dotK9_swap y α]
  ring

/-- Chronological Weyl action on `V9 ℚ`. -/
def weyl9 : List Z9 → V9 ℚ → V9 ℚ
  | [], p => p
  | a :: as, p => weyl9 as (reflect9 (root9 a) p)

/-- Chronological Barbasch–Moy long intertwining operator on `V9 ℚ`. -/
def long9 : List Z9 → V9 ℚ → V9 ℚ → V9 ℚ
  | [], _, v => v
  | a :: as, p, v => long9 as (reflect9 (root9 a) p) (rankOne9 (root9 a) (dotK9 (root9 a) p) v)

/-- Every step along the word has nonnegative root evaluation. -/
def NonnegativeSteps9 : List Z9 → V9 ℚ → Prop
  | [], _ => True
  | a :: as, p => 0 ≤ dotK9 (root9 a) p ∧ NonnegativeSteps9 as (reflect9 (root9 a) p)

private theorem coords9_combine (m : ℤ) (x : Z9) (n : ℤ) (y : Z9) (i : Fin 9) :
    coords9 (combine9 m x n y) i = (m : ℚ) * coords9 x i + (n : ℚ) * coords9 y i := by
  fin_cases i <;> simp [combine9, coords9, Z9.atFin]

private theorem eval_pair9 (D : ℕ) (a p : Z9) :
    dotK9 (root9 a) (param9 D p) = (dotI9 a p : ℚ) / (9 * (D : ℚ)) := by
  simp [dotI9, dotK9, root9, param9, coords9, Z9.atFin]
  ring

private theorem eval_witness9 (a v : Z9) :
    dotK9 (root9 a) (coords9 v) = (dotI9 a v : ℚ) / 3 := by
  simp [dotI9, dotK9, root9, coords9, Z9.atFin]
  ring

private theorem dot_coords9 (u v : Z9) :
    dotK9 (coords9 u) (coords9 v) = (dotI9 u v : ℚ) := by
  simp [dotI9, dotK9, coords9, Z9.atFin]

def nextP9 (a p : Z9) (n : ℤ) : Z9 := combine9 1 p (-n) a
def nextW9 (D : ℕ) (a w : Z9) (n : ℤ) : Z9 :=
  if n = 0 then w else combine9 (9 * ((D : ℤ) + n)) w (-n * dotI9 a w) a

private theorem nextP9_exact (D : ℕ) (hD : 0 < D) (a p : Z9) (n : ℤ)
    (hn : dotI9 a p = 9 * n) :
    reflect9 (root9 a) (param9 D p) = param9 D (nextP9 a p n) := by
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  funext i
  rw [reflect9, eval_pair9, hn]
  simp [param9, root9, nextP9, coords9_combine]
  field_simp
  ring

private theorem nextW9_exact (D : ℕ) (hD : 0 < D) (a p w : Z9) (n : ℤ)
    (hn : dotI9 a p = 9 * n) (hnn : 0 ≤ n) :
    ∃ s : ℚ, 0 < s ∧
      rankOne9 (root9 a) (dotK9 (root9 a) (param9 D p)) (coords9 w) =
        fun i => coords9 (nextW9 D a w n) i / s := by
  have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hnq : (0 : ℚ) ≤ n := by exact_mod_cast hnn
  by_cases h0 : n = 0
  · refine ⟨1, by norm_num, ?_⟩
    funext i
    rw [eval_pair9, hn, h0]
    simp [nextW9, rankOne9, reflect9]
  · refine ⟨9 * ((D : ℚ) + n), by linarith, ?_⟩
    funext i
    rw [eval_pair9, hn]
    simp only [nextW9, h0, ↓reduceIte, rankOne9, reflect9, eval_witness9, root9,
      coords9_combine, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_neg,
      Int.cast_natCast]
    have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDq
    have hDplus : (D : ℚ) + n ≠ 0 := by linarith
    have h1plus : 1 + (n : ℚ) / (D : ℚ) ≠ 0 := by
      have : 1 + (n : ℚ) / (D : ℚ) = ((D : ℚ) + n) / (D : ℚ) := by field_simp
      rw [this]; exact div_ne_zero hDplus hDne
    field_simp
    ring

private theorem long9_scale (w : List Z9) (p v : V9 ℚ) (s : ℚ) :
    long9 w p (fun i => v i / s) = fun i => long9 w p v i / s := by
  induction w generalizing p v with
  | nil => rfl
  | cons a as ih =>
    have hstep : rankOne9 (root9 a) (dotK9 (root9 a) p) (fun i => v i / s) =
        fun i => rankOne9 (root9 a) (dotK9 (root9 a) p) v i / s := by
      funext i
      simp only [rankOne9, reflect9, dotK9]
      ring
    simp only [long9, hstep]
    exact ih (reflect9 (root9 a) p) _

/-- Exact integer replay along a reduced word in `E₈` (`SL₉/μ₃` coordinates). -/
def replay9 (D : ℕ) : List Z9 → Z9 → Z9 → Option (Z9 × Z9)
  | [], p, w => some (p, w)
  | a :: as, p, w =>
    let d := dotI9 a p
    if d < 0 || d % 9 ≠ 0 then none
    else
      let n := d / 9
      replay9 D as (nextP9 a p n) (nextW9 D a w n)

/-- Soundness of integer replay for the `E₈/A₇` reflection representation. -/
theorem replay9_sound (D : ℕ) (hD : 0 < D) (word : List Z9) (p w p' w' : Z9)
    (h : replay9 D word p w = some (p', w')) :
    NonnegativeSteps9 word (param9 D p) ∧
    weyl9 word (param9 D p) = param9 D p' ∧
    ∃ s : ℚ, 0 < s ∧ long9 word (param9 D p) (coords9 w) = fun i => coords9 w' i / s := by
  induction word generalizing p w with
  | nil =>
    simp only [replay9, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨trivial, rfl, 1, by norm_num, by funext i; simp [long9]⟩
  | cons a as ih =>
    simp only [replay9] at h
    split at h
    · contradiction
    · rename_i hcond
      have hnotlt : ¬ dotI9 a p < 0 := by
        intro hlt; apply hcond; simp [hlt]
      have hmod : dotI9 a p % 9 = 0 := by
        by_contra hne; apply hcond; simp [hne]
      have hd0 : 0 ≤ dotI9 a p := Int.not_lt.mp hnotlt
      have hn0 : 0 ≤ dotI9 a p / 9 := Int.ediv_nonneg hd0 (by norm_num)
      have hdiv : dotI9 a p = 9 * (dotI9 a p / 9) := by omega
      rcases ih (nextP9 a p (dotI9 a p / 9)) (nextW9 D a w (dotI9 a p / 9)) h with
        ⟨hsteps, hweyl, s2, hs2, hlong⟩
      rcases nextW9_exact D hD a p w (dotI9 a p / 9) hdiv hn0 with ⟨s1, hs1, hw1⟩
      have hp1 : reflect9 (root9 a) (param9 D p) = param9 D (nextP9 a p (dotI9 a p / 9)) :=
        nextP9_exact D hD a p (dotI9 a p / 9) hdiv
      have heval_nn : 0 ≤ dotK9 (root9 a) (param9 D p) := by
        rw [eval_pair9]
        exact div_nonneg (by exact_mod_cast hd0) (by positivity)
      refine ⟨⟨heval_nn, by rwa [hp1]⟩, ?_, s1 * s2, mul_pos hs1 hs2, ?_⟩
      · simpa [weyl9, hp1] using hweyl
      · simp only [long9, hp1, hw1, long9_scale, hlong]
        funext i; ring

/-- An accepted integer reflection witness certifies non-unitarity (`quadForm9 < 0`)
and Hermitianity (`weyl9 word (param9 D p) = -param9 D p`). -/
def checkRefl9 (D : ℕ) (word : List Z9) (p w : Z9) : Bool :=
  D > 0 &&
  match replay9 D word p w with
  | none => false
  | some (p', w') => decide (p' = neg9 p) && decide (dotI9 w w' < 0)

theorem checkRefl9_sound (D : ℕ) (word : List Z9) (p w : Z9)
    (h : checkRefl9 D word p w = true) :
    NonnegativeSteps9 word (param9 D p) ∧
    weyl9 word (param9 D p) = (fun i => -param9 D p i) ∧
    quadForm9 (long9 word (param9 D p)) (coords9 w) < 0 := by
  simp only [checkRefl9, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hD, hmatch⟩
  cases hrep : replay9 D word p w with
  | none => rw [hrep] at hmatch; simp at hmatch
  | some pw =>
    rcases pw with ⟨p', w'⟩
    rw [hrep] at hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨rfl, hneg⟩
    rcases replay9_sound D hD word p w (neg9 p) w' hrep with ⟨hsteps, hweyl, s, hs, hlong⟩
    refine ⟨hsteps, ?_, ?_⟩
    · rw [hweyl]
      funext i
      fin_cases i <;> simp [param9, coords9, neg9, Z9.atFin, neg_div]
    · unfold quadForm9
      rw [hlong]
      have hdot : dotK9 (coords9 w) (fun i => coords9 w' i / s) = (dotI9 w w' : ℚ) / s := by
        rw [← dot_coords9 w w']
        unfold dotK9
        ring
      rw [hdot]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) hs

/-! ### Active root-line permutation representation replay -/

/-- One rank-one factor on `m` unoriented root lines induced by an involution `π`. -/
def permStep {m : ℕ} (π : Fin m → Fin m) (c : ℚ) (v : Fin m → ℚ) : Fin m → ℚ :=
  fun i => (v i + c * v (π i)) / (1 + c)

def dotFin {m : ℕ} (u v : Fin m → ℚ) : ℚ := ∑ i : Fin m, u i * v i

/-- Every permutation factor is symmetric when `π` is an involution. -/
theorem permStep_symmetric {m : ℕ} (π : Fin m → Fin m) (hπ : ∀ i, π (π i) = i)
    (c : ℚ) (u v : Fin m → ℚ) :
    dotFin u (permStep π c v) = dotFin (permStep π c u) v := by
  unfold dotFin permStep
  have h1 : ∑ i : Fin m, u i * ((v i + c * v (π i)) / (1 + c)) =
      (∑ i : Fin m, u i * v i + c * ∑ i : Fin m, u i * v (π i)) / (1 + c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    congr 1; ext i; ring
  have h2 : ∑ i : Fin m, ((u i + c * u (π i)) / (1 + c)) * v i =
      (∑ i : Fin m, u i * v i + c * ∑ i : Fin m, u (π i) * v i) / (1 + c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    congr 1; ext i; ring
  rw [h1, h2]
  congr 2
  congr 1
  let e : Fin m ≃ Fin m := Equiv.ofBijective π
    ⟨Function.Involutive.injective hπ, Function.Involutive.surjective hπ⟩
  refine Fintype.sum_equiv e (fun i => u i * v (π i)) (fun i => u (π i) * v i) ?_
  intro i
  change u i * v (π i) = u (π (π i)) * v (π i)
  rw [hπ i]

/-- Chronological long operator on `m` unoriented root lines. -/
def longLine {m : ℕ} : List (Fin m → Fin m) → List ℚ → (Fin m → ℚ) → (Fin m → ℚ)
  | [], _, v => v
  | _, [], v => v
  | π :: πs, c :: cs, v => longLine πs cs (permStep π c v)

private theorem longLine_scale {m : ℕ} (πs : List (Fin m → Fin m)) (cs : List ℚ)
    (v : Fin m → ℚ) (s : ℚ) :
    longLine πs cs (fun i => v i / s) = fun i => longLine πs cs v i / s := by
  induction πs generalizing cs v with
  | nil => rfl
  | cons π πs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have hstep : permStep π c (fun i => v i / s) = fun i => permStep π c v i / s := by
        funext i; simp only [permStep]; ring
      simp only [longLine, hstep]
      exact ih cs _

/-- Exact vector-level `Fin m` step for clean soundness proof. -/
def lineStepFin {m : ℕ} (D : ℕ) (n : ℤ) (π : Fin m → Fin m) (w : Fin m → ℤ) : Fin m → ℤ :=
  if n = 0 then w else fun i => (D : ℤ) * w i + n * w (π i)

private theorem lineStepFin_exact {m : ℕ} (D : ℕ) (hD : 0 < D) (n : ℤ) (hnn : 0 ≤ n)
    (π : Fin m → Fin m) (w : Fin m → ℤ) :
    ∃ s : ℚ, 0 < s ∧
      permStep π ((n : ℚ) / (D : ℚ)) (fun i => (w i : ℚ)) =
        fun i => ((lineStepFin D n π w i : ℤ) : ℚ) / s := by
  have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hnq : (0 : ℚ) ≤ n := by exact_mod_cast hnn
  by_cases h0 : n = 0
  · refine ⟨1, by norm_num, ?_⟩
    funext i; simp [lineStepFin, permStep, h0]
  · refine ⟨(D : ℚ) + n, by linarith, ?_⟩
    funext i
    simp only [lineStepFin, h0, ↓reduceIte, permStep, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDq
    have hDplus : (D : ℚ) + n ≠ 0 := by linarith
    field_simp

def replayLineFin {m : ℕ} (D : ℕ) :
    List (Fin m → Fin m) → List ℤ → (Fin m → ℤ) → Option (Fin m → ℤ)
  | [], [], w => some w
  | π :: πs, n :: ns, w =>
    if n < 0 then none
    else replayLineFin D πs ns (lineStepFin D n π w)
  | _, _, _ => none

/-- Soundness of integer root-line replay: a negative final dot product certifies
non-unitarity (`dotFin w (longLine πs cs w) < 0`) in the active root-line representation. -/
theorem replayLineFin_sound {m : ℕ} (D : ℕ) (hD : 0 < D)
    (πs : List (Fin m → Fin m)) (ns : List ℤ) (w w' : Fin m → ℤ)
    (h : replayLineFin D πs ns w = some w') :
    (∀ n ∈ ns, 0 ≤ n) ∧
    ∃ s : ℚ, 0 < s ∧
      longLine πs (ns.map (fun (k : ℤ) => (k : ℚ) / (D : ℚ))) (fun i => (w i : ℚ)) =
        fun i => (w' i : ℚ) / s := by
  induction πs generalizing ns w with
  | nil =>
    cases ns with
    | nil =>
      simp only [replayLineFin, Option.some.injEq] at h
      subst h
      exact ⟨by simp, 1, by norm_num, by funext i; simp [longLine, div_one]⟩
    | cons _ _ => cases h
  | cons π πs ih =>
    cases ns with
    | nil => cases h
    | cons n ns =>
      simp only [replayLineFin] at h
      split at h
      · contradiction
      · rename_i hnotlt
        have hn0 : 0 ≤ n := Int.not_lt.mp hnotlt
        rcases ih ns (lineStepFin D n π w) h with ⟨hns, s2, hs2, hlong⟩
        rcases lineStepFin_exact D hD n hn0 π w with ⟨s1, hs1, hstep⟩
        refine ⟨by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hn0; exact hns x hx,
          s1 * s2, mul_pos hs1 hs2, ?_⟩
        rw [List.map_cons, longLine, hstep, longLine_scale, hlong]
        funext i; ring

theorem negative_of_replayLineFin {m : ℕ} (D : ℕ) (hD : 0 < D)
    (πs : List (Fin m → Fin m)) (ns : List ℤ) (w w' : Fin m → ℤ)
    (h : replayLineFin D πs ns w = some w')
    (hneg : (∑ i : Fin m, w i * w' i) < 0) :
    dotFin (fun i => (w i : ℚ))
      (longLine πs (ns.map (fun (k : ℤ) => (k : ℚ) / (D : ℚ))) (fun i => (w i : ℚ))) < 0 := by
  rcases replayLineFin_sound D hD πs ns w w' h with ⟨_, s, hs, hlong⟩
  unfold dotFin
  rw [hlong]
  have hsum : ∑ i : Fin m, (w i : ℚ) * ((w' i : ℚ) / s) =
      ((∑ i : Fin m, w i * w' i : ℤ) : ℚ) / s := by
    rw [Int.cast_sum, Finset.sum_div]
    congr 1; ext i; rw [Int.cast_mul]; ring
  rw [hsum]
  exact div_neg_of_neg_of_pos (by exact_mod_cast hneg) hs

/-! ### Positive-semidefinite certificate via sum of positive rank-one squares -/

/-- If a matrix `M` equals `∑ k, d_k • (u_k ⊗ u_k)` with every `d_k > 0`,
then the quadratic form `v ↦ vᵀ M v` is nonnegative on all of `ℚ^n`. -/
theorem psd_of_rankOne_sum {n r : ℕ} (M : Fin n → Fin n → ℚ)
    (d : Fin r → ℚ) (u : Fin r → Fin n → ℚ)
    (hd : ∀ k, 0 < d k)
    (hM : ∀ i j, M i j = ∑ k : Fin r, d k * u k i * u k j) :
    ∀ v : Fin n → ℚ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j := by
  intro v
  have hrew : ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j =
      ∑ k : Fin r, d k * (∑ i : Fin n, u k i * v i) ^ 2 := by
    have h1 : ∀ i j, v i * M i j * v j =
        ∑ k : Fin r, d k * (u k i * v i) * (u k j * v j) := by
      intro i j; rw [hM i j, Finset.mul_sum, Finset.sum_mul]
      congr 1; ext k; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    congr 1; ext k
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext i
    congr 1; ext j
    ring
  rw [hrew]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hd k)) (sq_nonneg _)

end DleenMath.ExceptionalUnitarity
