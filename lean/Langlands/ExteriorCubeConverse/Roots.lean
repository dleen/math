import Mathlib

/-!
# Paper 28, Sections 7–9: folded `D_4`, `G_2`, `SL_3`, `SO_4` and the `Spin_8` block kernel

Root-system and lattice layer of Theorem C (the proper-source twisted endoscopic transfer
to `PGSO_8`), formalizing every finite check of `verify_roots.py` and the classification
it supports.

* The `D_4` roots `±e_i ± e_j` (`d4_roots_card`), the simple roots `b, a_1, a_2, a_3`, and the
  twelve positive roots with their simple-root coefficients (`posRoots_spec`).
* Restriction to the triality-invariant torus `S_0` with cocharacter basis `b, A_0`:
  `α = (-1, 2)` short, `β = (2, -3)` long, and the six folded positive roots with orbit sizes
  `3, 1, 3, 3, 1, 1` (`folded_table`); pinned triality preserves each fiber
  (`triality_preserves_fibers`) and short orbits are orthogonal.
* **Elliptic classification** (`twisted_classification`, `ordinary_classification`): for
  every rational phase `φ ∈ ℚ²` at which two independent folded root equations hold, the
  full set of satisfied equations is the whole system, the short `A_2` (twisted) / long
  `A_2` (ordinary), or one of the three orthogonal short–long pairs.  These are Gan's
  three first-stage groups `G_2, SL_3, SO_4` (twisted) and `G_2, PGL_3, SO_4` (ordinary).
* Coroot lattice indices (`isogeny_indices`): long coroots index `1`, short coroots index
  `3`, orthogonal pairs index `2` with integral half-sum — the isogenies
  `\hat H = G_2, PGL_3, (SL_2 × SL_2)/Δμ_2`.
* The cubic Weil action of the cyclic-cubic `SL_3` datum on the `GL_3 × SO_2` Levi, the
  half-integral Spin character `z` and its unique cubic square root.
* The ordinary `4+4` block datum: the phase `(1/2,1/2,0,0)` cuts out `4A_1`, the kernel of
  `SL_2⁴ → Spin_8` is exactly the diagonal sign (`block_kernel`), the dual parity lattices
  (`block_dual_parities`), the `SO_4` component group computation, and inversion has no
  fixed cocharacters (no proper split Levi contains the quadratic composite).
-/

namespace Langlands.ExteriorCubeConverse.Roots

abbrev V4 := ℤ × ℤ × ℤ × ℤ

def dot4 (v w : V4) : ℤ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2.1 * w.2.2.1 + v.2.2.2 * w.2.2.2

def e1 : V4 := (1, 0, 0, 0)
def e2 : V4 := (0, 1, 0, 0)
def e3 : V4 := (0, 0, 1, 0)
def e4 : V4 := (0, 0, 0, 1)

/-- Simple roots `b = e_2 - e_3` (central), `a_1 = e_1 - e_2`, `a_2 = e_3 - e_4`, `a_3 = e_3 + e_4`. -/
def sb : V4 := (0, 1, -1, 0)
def sa1 : V4 := (1, -1, 0, 0)
def sa2 : V4 := (0, 0, 1, -1)
def sa3 : V4 := (0, 0, 1, 1)
def outerSum : V4 := sa1 + sa2 + sa3

/-- All vectors with entries in `{-1, 0, 1}`. -/
def cube3 : List V4 :=
  (do let a ← [-1, 0, 1]; let b ← [-1, 0, 1]; let c ← [-1, 0, 1]; let d ← [-1, 0, 1];
      pure (a, b, c, d))

/-- The `D_4` roots: integer vectors of squared length two (all lie in `cube3`). -/
def d4Roots : List V4 := cube3.filter fun v => dot4 v v = 2

theorem d4_roots_card : d4Roots.length = 24 := by decide

theorem d4_roots_complete (v : V4) (hv : dot4 v v = 2) : v ∈ d4Roots := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [dot4] at hv
  have ha : a ∈ [-1, 0, 1] := by
    have : a * a ≤ 2 := by nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    simp; omega
  have hb : b ∈ [-1, 0, 1] := by
    have : b * b ≤ 2 := by nlinarith [mul_self_nonneg a, mul_self_nonneg c, mul_self_nonneg d]
    have : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    simp; omega
  have hc : c ∈ [-1, 0, 1] := by
    have : c * c ≤ 2 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg d]
    have : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    simp; omega
  have hd : d ∈ [-1, 0, 1] := by
    have : d * d ≤ 2 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    have : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    simp; omega
  simp only [d4Roots, List.mem_filter, cube3, dot4]
  refine ⟨?_, decide_eq_true hv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide

/-- Positive roots with coefficient vectors `(n_b, n_1, n_2, n_3)` on `(b, a_1, a_2, a_3)`. -/
def posRoots : List ((ℕ × ℕ × ℕ × ℕ)) :=
  [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0),
   (1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1),
   (1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1),
   (1, 1, 1, 1), (2, 1, 1, 1)]

def coeffVec (c : ℕ × ℕ × ℕ × ℕ) : V4 :=
  (c.1 : ℤ) • sb + (c.2.1 : ℤ) • sa1 + (c.2.2.1 : ℤ) • sa2 + (c.2.2.2 : ℤ) • sa3

/-- The twelve coefficient vectors give twelve distinct roots, and with their negatives
all `24` roots. -/
theorem posRoots_spec :
    (posRoots.map coeffVec).Nodup ∧ (posRoots.map coeffVec).all (fun v => d4Roots.contains v) ∧
    (posRoots.map coeffVec ++ (posRoots.map coeffVec).map Neg.neg).toFinset =
      d4Roots.toFinset := by decide

/-! ## Restriction to the triality torus -/

def restrict (v : V4) : ℤ × ℤ := (dot4 v sb, dot4 v outerSum)

theorem alpha_beta : restrict sa1 = (-1, 2) ∧ restrict sb = (2, -3) := by decide

/-- Folded label `(n_1 + n_2 + n_3, n_b)`: the folded root `(n_1+n_2+n_3) α + n_b β`. -/
def label (c : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := (c.2.1 + c.2.2.1 + c.2.2.2, c.1)

def fiber (k : ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) := posRoots.filter fun c => label c = k

/-- The six folded positive roots `α, β, α+β, 2α+β, 3α+β, 3α+2β` in the paper's order. -/
def foldedLabels : List (ℕ × ℕ) := [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]

/-- **The folded table** of Section 7.1: orbit sizes `3, 1, 3, 3, 1, 1` and restriction
coordinates `(-1,2), (2,-3), (1,-1), (0,1), (-1,3), (1,0)`. -/
theorem folded_table :
    foldedLabels.map (fun k => (fiber k).length) = [3, 1, 3, 3, 1, 1] ∧
    (∀ c ∈ posRoots, label c ∈ foldedLabels) ∧
    foldedLabels.map (fun k => (fiber k).map (fun c => restrict (coeffVec c))) =
      [[(-1, 2), (-1, 2), (-1, 2)], [(2, -3)], [(1, -1), (1, -1), (1, -1)],
       [(0, 1), (0, 1), (0, 1)], [(-1, 3)], [(1, 0)]] := by decide

/-- Pinned triality fixes `b` and cycles `a_1 → a_2 → a_3 → a_1`. -/
def triality (c : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (c.1, c.2.2.2, c.2.1, c.2.2.1)

theorem triality_preserves_fibers :
    ∀ c ∈ posRoots, triality c ∈ posRoots ∧ label (triality c) = label c := by decide

/-- The three roots in each short orbit are mutually orthogonal. -/
theorem short_orbits_orthogonal : ∀ k ∈ foldedLabels, ∀ c ∈ fiber k, ∀ d ∈ fiber k,
    c ≠ d → dot4 (coeffVec c) (coeffVec d) = 0 := by decide

/-! ## Elliptic classification -/

def longs : List (ℕ × ℕ) := [(0, 1), (3, 1), (3, 2)]
def shorts : List (ℕ × ℕ) := [(1, 0), (1, 1), (2, 1)]

theorem long_short_split :
    (∀ k ∈ longs, (fiber k).length = 1) ∧ (∀ k ∈ shorts, (fiber k).length = 3) := by decide

/-- Ordinary root equation exponents on `(u, t)`: `r(u^b t^{A_0}) = 1`. -/
def ordEq (k : ℕ × ℕ) : ℤ × ℤ :=
  match (fiber k).head? with
  | some c => restrict (coeffVec c)
  | none => (0, 0)

/-- Twisted root equations `r(s)^{|orb r|} = 1` in coordinates `(u, T = t^3)`. -/
def twEq (k : ℕ × ℕ) : ℤ × ℤ :=
  let n : ℤ := (fiber k).length
  ((ordEq k).1 * n, (ordEq k).2 * n / 3)

theorem eq_tables :
    foldedLabels.map ordEq = [(-1, 2), (2, -3), (1, -1), (0, 1), (-1, 3), (1, 0)] ∧
    foldedLabels.map twEq = [(-3, 2), (2, -1), (3, -1), (0, 1), (-1, 1), (1, 0)] ∧
    (∀ k ∈ foldedLabels, 3 ∣ (ordEq k).2 * ((fiber k).length : ℤ)) := by decide

def det2 (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-- Every nonzero `2 × 2` determinant of root equations divides `6`. -/
theorem dets_dvd_six :
    (∀ k ∈ foldedLabels, ∀ l ∈ foldedLabels, det2 (ordEq k) (ordEq l) ≠ 0 →
      det2 (ordEq k) (ordEq l) ∣ 6) ∧
    (∀ k ∈ foldedLabels, ∀ l ∈ foldedLabels, det2 (twEq k) (twEq l) ≠ 0 →
      det2 (twEq k) (twEq l) ∣ 6) := by decide

/-- Root equation `e` holds at the rational phase `φ`: `e · φ ∈ ℤ`. -/
def Holds (e : ℤ × ℤ) (φ : ℚ × ℚ) : Prop := ∃ n : ℤ, (e.1 : ℚ) * φ.1 + e.2 * φ.2 = n

/-- Cramer: two independent integral equations bound the denominator by the determinant. -/
theorem denominator_bound {e f : ℤ × ℤ} {φ : ℚ × ℚ} (he : Holds e φ) (hf : Holds f φ)
    (hd : det2 e f ∣ 6) (_hne : det2 e f ≠ 0) : ∃ i j : ℤ, φ = ((i : ℚ) / 6, (j : ℚ) / 6) := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨n, hn⟩ := hf
  obtain ⟨q, hq⟩ := hd
  have h6 : (6 : ℚ) = ((e.1 : ℚ) * f.2 - e.2 * f.1) * q := by
    have : ((6 : ℤ) : ℚ) = ((det2 e f * q : ℤ) : ℚ) := by rw [hq]
    push_cast [det2] at this; linarith
  refine ⟨q * (f.2 * m - e.2 * n), q * (e.1 * n - f.1 * m), ?_⟩
  obtain ⟨φ1, φ2⟩ := φ
  simp only at hm hn
  have k1 : ((e.1 : ℚ) * f.2 - e.2 * f.1) * φ1 = f.2 * m - e.2 * n := by
    rw [← hm, ← hn]; ring
  have k2 : ((e.1 : ℚ) * f.2 - e.2 * f.1) * φ2 = e.1 * n - f.1 * m := by
    rw [← hm, ← hn]; ring
  ext
  · simp only; push_cast
    rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0), h6]; linear_combination q * k1
  · simp only; push_cast
    rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0), h6]; linear_combination q * k2

theorem holds_grid (e : ℤ × ℤ) (i j : ℤ) :
    Holds e ((i : ℚ) / 6, (j : ℚ) / 6) ↔ ((e.1 * i + e.2 * j : ℤ) : ZMod 6) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((e.1 * i + e.2 * j : ℤ) : ℚ) = 6 * n := by
      push_cast; rw [← hn]; ring
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((e.1 * i + e.2 * j : ℤ) : ℚ) = 6 * n := by exact_mod_cast hn
    push_cast at this
    simp only
    linarith

/-- Satisfied equations at a grid point of `(ℤ/6)²`. -/
def activeGrid (eq : ℕ × ℕ → ℤ × ℤ) (p : ZMod 6 × ZMod 6) : List (ℕ × ℕ) :=
  foldedLabels.filter fun k => ((eq k).1 : ZMod 6) * p.1 + ((eq k).2 : ZMod 6) * p.2 = 0

/-- Two independent equations among `S` (as a Boolean). -/
def fullRankB (eq : ℕ × ℕ → ℤ × ℤ) (S : List (ℕ × ℕ)) : Bool :=
  S.any fun k => S.any fun l => det2 (eq k) (eq l) != 0

def FullRank (eq : ℕ × ℕ → ℤ × ℤ) (S : List (ℕ × ℕ)) : Prop := fullRankB eq S = true

theorem fullRank_iff (eq : ℕ × ℕ → ℤ × ℤ) (S : List (ℕ × ℕ)) :
    FullRank eq S ↔ ∃ k ∈ S, ∃ l ∈ S, det2 (eq k) (eq l) ≠ 0 := by
  simp [FullRank, fullRankB, List.any_eq_true]

/-- The three orthogonal short–long pairs. -/
def orthPairs : List (List (ℕ × ℕ)) := [[(1, 0), (3, 2)], [(1, 1), (3, 1)], [(0, 1), (2, 1)]]

/-- Sum of the roots in a fiber (the orbit-sum coroot direction). -/
def fiberSum (k : ℕ × ℕ) : V4 := (fiber k).foldr (fun c v => coeffVec c + v) 0

/-- The orthogonal short–long pairs are exactly the three listed in `orthPairs`. -/
theorem orthPairs_orthogonal :
    ((shorts.product longs).filter fun p =>
        (fiber p.2).all fun c => dot4 (fiberSum p.1) (coeffVec c) == 0) =
      [((1, 0), (3, 2)), ((1, 1), (3, 1)), ((2, 1), (0, 1))] := by decide

/-- The admissible outcomes of the twisted classification. -/
def twOK (S : List (ℕ × ℕ)) : Bool := S == foldedLabels || S == shorts || orthPairs.contains S
/-- The admissible outcomes of the ordinary classification. -/
def ordOK (S : List (ℕ × ℕ)) : Bool := S == foldedLabels || S == longs || orthPairs.contains S

/-- The 36 grid points of `(ℤ/6)²`. -/
def grid6 : List (ZMod 6 × ZMod 6) :=
  [0, 1, 2, 3, 4, 5].flatMap fun i => [0, 1, 2, 3, 4, 5].map fun j => (i, j)

theorem mem_grid6 : ∀ p : ZMod 6 × ZMod 6, p ∈ grid6 := by decide

/-- Finite grid classification on `(ℤ/6)²`. -/
theorem grid_twisted_all : grid6.all
    (fun p => !fullRankB twEq (activeGrid twEq p) || twOK (activeGrid twEq p)) = true := by
  decide

theorem grid_ordinary_all : grid6.all
    (fun p => !fullRankB ordEq (activeGrid ordEq p) || ordOK (activeGrid ordEq p)) = true := by
  decide

theorem grid_twisted (p : ZMod 6 × ZMod 6) (h : fullRankB twEq (activeGrid twEq p) = true) :
    activeGrid twEq p = foldedLabels ∨ activeGrid twEq p = shorts ∨
      activeGrid twEq p ∈ orthPairs := by
  have := List.all_eq_true.1 grid_twisted_all p (mem_grid6 p)
  simp only [h, Bool.not_true, Bool.false_or, twOK, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at this
  rcases this with (h1 | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem grid_ordinary (p : ZMod 6 × ZMod 6) (h : fullRankB ordEq (activeGrid ordEq p) = true) :
    activeGrid ordEq p = foldedLabels ∨ activeGrid ordEq p = longs ∨
      activeGrid ordEq p ∈ orthPairs := by
  have := List.all_eq_true.1 grid_ordinary_all p (mem_grid6 p)
  simp only [h, Bool.not_true, Bool.false_or, ordOK, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at this
  rcases this with (h1 | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

open Classical in
/-- The satisfied root equations at a rational phase. -/
noncomputable def active (eq : ℕ × ℕ → ℤ × ℤ) (φ : ℚ × ℚ) : List (ℕ × ℕ) :=
  foldedLabels.filter fun k => Holds (eq k) φ

theorem active_eq_grid (eq : ℕ × ℕ → ℤ × ℤ) (i j : ℤ) :
    active eq ((i : ℚ) / 6, (j : ℚ) / 6) = activeGrid eq ((i : ZMod 6), (j : ZMod 6)) := by
  classical
  unfold active activeGrid
  congr 1
  funext k
  simp only [holds_grid]
  push_cast
  rfl

theorem classification_core (eq : ℕ × ℕ → ℤ × ℤ)
    (hdvd : ∀ k ∈ foldedLabels, ∀ l ∈ foldedLabels, det2 (eq k) (eq l) ≠ 0 →
      det2 (eq k) (eq l) ∣ 6)
    (φ : ℚ × ℚ) (hfr : FullRank eq (active eq φ)) :
    ∃ i j : ℤ, active eq φ = activeGrid eq ((i : ZMod 6), (j : ZMod 6)) := by
  classical
  obtain ⟨k, hk, l, hl, hkl⟩ := (fullRank_iff _ _).1 hfr
  simp only [active, List.mem_filter, decide_eq_true_eq] at hk hl
  obtain ⟨i, j, rfl⟩ := denominator_bound hk.2 hl.2 (hdvd k hk.1 l hl.1 hkl) hkl
  exact ⟨i, j, active_eq_grid eq i j⟩

/-- **Twisted elliptic classification** (Section 7.1; Gan §3).  At any rational phase
of the triality torus with two independent satisfied twisted equations, the satisfied set
is all six roots (`H = G_2`), the short `A_2` (`H = SL_3`, `\hat H = PGL_3`) or an orthogonal
short–long pair (`H = SO_4`). -/
theorem twisted_classification (φ : ℚ × ℚ) (h : FullRank twEq (active twEq φ)) :
    active twEq φ = foldedLabels ∨ active twEq φ = shorts ∨ active twEq φ ∈ orthPairs := by
  obtain ⟨i, j, hij⟩ := classification_core twEq dets_dvd_six.2 φ h
  rw [hij] at h ⊢
  exact grid_twisted _ h

/-- **Ordinary elliptic classification for `G_2`** (Section 8.1): the full system, the long
`A_2` (source split `PGL_3`) or an orthogonal pair (`SO_4`). -/
theorem ordinary_classification (φ : ℚ × ℚ) (h : FullRank ordEq (active ordEq φ)) :
    active ordEq φ = foldedLabels ∨ active ordEq φ = longs ∨ active ordEq φ ∈ orthPairs := by
  obtain ⟨i, j, hij⟩ := classification_core ordEq dets_dvd_six.1 φ h
  rw [hij] at h ⊢
  exact grid_ordinary _ h

/-- The representative phases of Gan's table: `(u, t) = (1, 1), (ζ_3, 1), (1, -1)`. -/
theorem representatives :
    activeGrid twEq (0, 0) = foldedLabels ∧ activeGrid twEq (2, 0) = shorts ∧
    activeGrid twEq (0, 3) = [(1, 0), (3, 2)] := by decide

/-! ## Isogenies -/

/-- Coroot coordinates in the basis `(b, A_0)` of the invariant cocharacters: orbit sums. -/
def corootCoords (k : ℕ × ℕ) : ℤ × ℤ :=
  ((fiber k).foldr (fun c s => s + (c.1 : ℤ)) 0, (fiber k).foldr (fun c s => s + (c.2.1 : ℤ)) 0)

theorem coroot_values :
    longs.map corootCoords = [(1, 0), (1, 1), (2, 1)] ∧
    shorts.map corootCoords = [(0, 1), (3, 1), (3, 2)] := by decide

/-- **Lattice indices**: long coroots span (index `1`, `\hat G_2 = G_2`), short coroots have
index `3` (`PGL_3`), each orthogonal pair index `2` with integral half-sum
(`(SL_2 × SL_2)/Δμ_2`). -/
theorem isogeny_indices :
    (Int.gcd (det2 (corootCoords (0, 1)) (corootCoords (3, 1)))
      (Int.gcd (det2 (corootCoords (0, 1)) (corootCoords (3, 2)))
        (det2 (corootCoords (3, 1)) (corootCoords (3, 2)))) = 1) ∧
    (Int.gcd (det2 (corootCoords (1, 0)) (corootCoords (1, 1)))
      (Int.gcd (det2 (corootCoords (1, 0)) (corootCoords (2, 1)))
        (det2 (corootCoords (1, 1)) (corootCoords (2, 1)))) = 3) ∧
    (∀ P ∈ orthPairs, ∀ s ∈ P, ∀ l ∈ P, s ≠ l →
      |det2 (corootCoords s) (corootCoords l)| = 2 ∧
      2 ∣ (corootCoords s).1 + (corootCoords l).1 ∧
      2 ∣ (corootCoords s).2 + (corootCoords l).2) := by decide

/-! ## Fixed roots of the Levi kernels -/

def fixedRoots (cs : List V4) : List V4 := d4Roots.filter fun r => ∀ c ∈ cs, dot4 r c = 0

theorem no_fixed_roots : fixedRoots [sb, outerSum] = [] := by decide

/-- For each folded root the kernel cocharacter cuts out exactly `±` its orbit, so each
rank-one Levi is determined by `S_0` and two opposite root groups. -/
theorem rank_one_levis : ∀ k ∈ foldedLabels,
    (fixedRoots [(ordEq k).2 • sb - (ordEq k).1 • outerSum]).length = 2 * (fiber k).length ∧
    ∀ c ∈ fiber k, coeffVec c ∈ fixedRoots [(ordEq k).2 • sb - (ordEq k).1 • outerSum] := by
  decide

/-! ## The long `A_2` and the cyclic-cubic Weil action in `GL_3 × SO_2` -/

def tripleW : List V4 := [e1, -e2, -e3]

theorem triple_restricts_to_zero : restrict (e1 + -e2 + -e3) = (0, 0) := by decide

/-- Differences of the triple `e_1, -e_2, -e_3`. -/
def tripleDiffs : List V4 := [e1 + e2, e1 + e3, -e2 + e3, -e2 - e1, -e3 - e1, -e3 + e2]

/-- The roots fixed by `⟨e_1 - e_2 - e_3, e_4⟩` are the six differences of the triple
(the `A_2` of `GL_3`), and the long folded roots lie among them. -/
theorem long_A2_in_GL3 :
    (fixedRoots [e1 + -e2 + -e3, e4]).toFinset = tripleDiffs.toFinset ∧
    (∀ k ∈ longs, ∀ c ∈ fiber k, coeffVec c ∈ tripleDiffs) := by decide

/-- The vector representation restricted to `S_0` has exactly two zero weights. -/
theorem vector_zero_weights :
    ([e1, e2, e3, e4, -e1, -e2, -e3, -e4].filter fun v => restrict v = (0, 0)).length = 2 := by
  decide

/-- The cubic Weil action: cycle `e_1 → -e_2 → -e_3 → e_1`, fixing `e_4`. -/
def cubic (w : V4) : V4 :=
  dot4 w e1 • (-e2) + dot4 w (-e2) • (-e3) + dot4 w (-e3) • e1 + dot4 w e4 • e4

theorem cubic_action :
    (∀ r ∈ d4Roots, cubic r ∈ d4Roots) ∧ (∀ v ∈ [e1, e2, e3, e4], cubic (cubic (cubic v)) = v) ∧
    cubic e4 = e4 ∧ cubic (e1 + -e2 + -e3) = e1 + -e2 + -e3 := by decide

/-- The Spin character `z = (det D · t)^{1/2}`: `2z = e_1 - e_2 - e_3 + e_4` has all
coordinates odd (half-integral, not a weight of `SO_8`) and is fixed by the cubic action. -/
theorem spin_character :
    (∀ x ∈ [(e1 + -e2 + -e3 + e4).1, (e1 + -e2 + -e3 + e4).2.1, (e1 + -e2 + -e3 + e4).2.2.1,
      (e1 + -e2 + -e3 + e4).2.2.2], x % 2 = 1) ∧
    cubic (e1 + -e2 + -e3 + e4) = e1 + -e2 + -e3 + e4 := by decide

/-- `z = ε²` is the unique cube root square: `2 · 2 ≡ 1 (mod 3)` uniquely. -/
theorem unique_cubic_square_root : ∀ i : ZMod 3, 2 * i = 1 ↔ i = 2 := by decide

/-! ## The ordinary `4+4` block datum -/

/-- Roots `r` with `r · (1/2,1/2,0,0) ∈ ℤ`, i.e. `r_1 + r_2` even. -/
def blockRoots : List V4 := d4Roots.filter fun r => (r.1 + r.2.1) % 2 = 0

def longBlock : V4 := e1 + e2

/-- The block phase cuts out `4A_1 = ±{a_1, e_1+e_2, a_2, a_3}`, with `e_1 + e_2 = 3α + 2β`
the long factor and `a_1, a_2, a_3` the short orbit `α`. -/
theorem block_roots :
    blockRoots.toFinset = [sa1, longBlock, sa2, sa3, -sa1, -longBlock, -sa2, -sa3].toFinset ∧
    restrict longBlock = (1, 0) ∧ restrict e3 = (-1, 2) ∧ restrict e4 = (0, 0) ∧
    (∀ r ∈ blockRoots, -r ∈ blockRoots) := by decide

/-- `v / 2 ∈ Q(D_4)`: all coordinates even and coordinate sum divisible by four. -/
def halfInD4 (v : V4) : Bool :=
  v.1 % 2 == 0 && v.2.1 % 2 == 0 && v.2.2.1 % 2 == 0 && v.2.2.2 % 2 == 0 &&
    (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 4 == 0

def blockCoroots : List V4 := [sa1, longBlock, sa2, sa3]

def subsetSum (ε : Fin 2 × Fin 2 × Fin 2 × Fin 2) : V4 :=
  (ε.1 : ℤ) • sa1 + (ε.2.1 : ℤ) • longBlock + (ε.2.2.1 : ℤ) • sa2 + (ε.2.2.2 : ℤ) • sa3

/-- **The Spin central kernel of the block datum**: half the sum of a subset of the four
block coroots lies in `Q(D_4)` only for the empty and the full subset, so
`SL_2⁴ → Spin_8` has kernel exactly the diagonal sign `Δμ_2`.  Also the block phase squares
to one in `Spin_8` (twice it lies in `Q(D_4)`). -/
theorem block_kernel :
    (∀ ε, halfInD4 (subsetSum ε) = true ↔ (ε = (0, 0, 0, 0) ∨ ε = (1, 1, 1, 1))) ∧
    halfInD4 ((1, 1, 0, 0) * (2, 2, 2, 2)) = true := by decide

/-- Dual parity lattices: the dual character parities are the even-weight tuples; their
orthogonal is `{0000, 1111}` (common parity), identifying the primal group
`(SO_4 × SO_4)/Δμ_2`. -/
theorem block_dual_parities :
    let par : List (Fin 2 × Fin 2 × Fin 2 × Fin 2) := (do
      let a ← [0, 1]; let b ← [0, 1]; let c ← [0, 1]; let d ← [0, 1]; pure (a, b, c, d))
    let dp := fun (m n : Fin 2 × Fin 2 × Fin 2 × Fin 2) =>
      (m.1 * n.1 + m.2.1 * n.2.1 + m.2.2.1 * n.2.2.1 + m.2.2.2 * n.2.2.2 : Fin 2)
    let dual := par.filter fun m => m.1 + m.2.1 + m.2.2.1 + m.2.2.2 = 0
    let primal := par.filter fun m => ∀ n ∈ dual, dp m n = 0
    primal = [(0, 0, 0, 0), (1, 1, 1, 1)] ∧
      (par.filter fun e => ∀ m ∈ primal, dp e m = 0) = dual := by decide

/-- `SO_4` centralizer components: with phases `a, b_0 ∈ ℤ/4` (eigenvalues `i^a, i^{b_0}`),
sign changes in the two factors modulo the simultaneous sign give an extra component
exactly when `a, b_0` are both odd (`a² = b_0² = -1`). -/
theorem so4_components : ∀ a b0 : ZMod 4,
    ((([(1 : ℤ), -1].product [(1 : ℤ), -1]).filter fun s =>
        ∃ d0 ∈ ([0, 2] : List (ZMod 4)), (s.1 : ZMod 4) * a - a = d0 ∧ (s.2 : ZMod 4) * b0 - b0 = d0).length =
      (([(1 : ℤ), -1].product [(1 : ℤ), -1]).filter fun s =>
        (s.1 : ZMod 4) * a - a = 0 ∧ (s.2 : ZMod 4) * b0 - b0 = 0).length *
        (if a.val % 2 = 1 ∧ b0.val % 2 = 1 then 2 else 1)) := by decide

/-- Inversion preserves the block roots and fixes no nonzero cocharacter: the quadratic
composite lies in no proper split Levi. -/
theorem inversion_no_fixed :
    (∀ r ∈ blockRoots, -r ∈ blockRoots) ∧ (∀ v : V4, -v = v → v = 0) := by
  refine ⟨block_roots.2.2.2.2, fun v hv => ?_⟩
  have : (2 : ℤ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← hv]; exact neg_add_cancel v
  obtain ⟨a, b, c, d⟩ := v
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_eq_zero] at this
  simp only [Prod.mk_eq_zero]
  omega

/-- Clifford similitude norms of the two blocks cancel: `d · d⁻¹ = 1`. -/
theorem similitude_cancels (d : ℚ) (hd : d ≠ 0) : d * d⁻¹ = 1 := mul_inv_cancel₀ hd

end Langlands.ExteriorCubeConverse.Roots






