import DleenMath.AlgebraicBaseComplexity

/-!
# Algebraic carries

Carries use the convention `t * c (j+1) = c j + d j` of Paper 01,
Section 4.  In particular, the base need not be an algebraic integer.

This module proves the algebraic finite carry automaton, the unconditional
common-value/overlap dichotomy in the hyperbolic case, and the general neutral
conjugate nonregularity theorem, without a root-of-unity restriction. It also
proves finite-tail arithmetic, explicit rational carry enumeration, certified
algebraic presentation enumeration, and the base-field tail-height equivalence.

General extension descent is proved at archimedean and finite places by constructing
a finite normal closure, transferring convergent sums between finite completions,
and comparing heights in both directions. The finite unique-return walk catalogue,
its explicit size bound, digit decoding, branch counts, and chunk-to-piece clock
estimates are also proved below.

`RawSchmidtSubspaceTheorem` states the raw number-field linear-forms theorem.
Its fixed-relation consequences and the countable diagonal sequence-ring
construction are proved without a coherence assumption. The remaining bridges
are the full Rauzy-collapse/chunk assembly for a low-complexity infinite word and
the character/product/cut estimates deriving coherence from the raw theorem.
`SubspaceCoherenceInput` remains a separate higher-level conditional interface;
no theorem here identifies it with the raw hypothesis. No new axiom is declared.
-/

namespace DleenMath.AlgebraicBaseComplexity

open scoped BigOperators NNReal

section ClosedCarries

variable {K : Type*} [Field K] {t : K} {m : ℕ} {c d : ℕ → K}

/-- A closed carry path stays in every valuation subring containing its digits.
The two directions of induction handle denominators in the base. -/
theorem closed_carry_mem_valuationSubring (ht : t ≠ 0)
    (hzero : c 0 = 0) (hend : c m = 0)
    (hstep : ∀ j < m, t * c (j + 1) = c j + d j)
    (V : ValuationSubring K) (hd : ∀ j < m, d j ∈ V) :
    ∀ j ≤ m, c j ∈ V := by
  rcases V.mem_or_inv_mem t with h | h
  · have back : ∀ k ≤ m, c (m - k) ∈ V := by
      intro k hk
      induction k with
      | zero => simp [hend]
      | succ k ih =>
        have hk' : k ≤ m := by omega
        have hj : m - (k + 1) < m := by omega
        have heq : c (m - (k + 1)) = t * c (m - k) - d (m - (k + 1)) := by
          have hs := hstep _ hj
          rw [show m - (k + 1) + 1 = m - k by omega] at hs
          linear_combination -hs
        rw [heq]
        exact V.toSubring.sub_mem (V.toSubring.mul_mem h (ih hk')) (hd _ hj)
    intro j hj
    simpa only [Nat.sub_sub_self hj] using back (m - j) (by omega)
  · intro j hj
    induction j with
    | zero => simp [hzero]
    | succ j ih =>
      have heq : c (j + 1) = t⁻¹ * (c j + d j) := by
        rw [← hstep j (by omega), ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
      rw [heq]
      exact V.toSubring.mul_mem h (V.toSubring.add_mem (ih (by omega)) (hd j (by omega)))

/-- Closed carries with integral digits are integral, even for a base with denominators. -/
theorem closed_carry_isIntegral (ht : t ≠ 0)
    (hzero : c 0 = 0) (hend : c m = 0)
    (hstep : ∀ j < m, t * c (j + 1) = c j + d j)
    (hd : ∀ j < m, IsIntegral ℤ (d j)) :
    ∀ j ≤ m, IsIntegral ℤ (c j) := by
  let R : Subring K := (integralClosure ℤ K).toSubring
  intro j hj
  change c j ∈ R
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := R)]
  apply Subring.mem_iInf.mpr
  intro V
  exact closed_carry_mem_valuationSubring ht hzero hend hstep V.1
    (fun i hi => V.2 (hd i hi)) j hj

end ClosedCarries

section ArchimedeanBounds

variable {K : Type*} [Field K] {t : K} {m : ℕ} {c d : ℕ → K}

/-- The forward/backward archimedean carry bound, with the ordinary complex modulus. -/
theorem closed_carry_norm_le (φ : K →+* ℂ) (hne : ‖φ t‖ ≠ 1)
    (hzero : c 0 = 0) (hend : c m = 0)
    (hstep : ∀ j < m, t * c (j + 1) = c j + d j)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd : ∀ j < m, ‖φ (d j)‖ ≤ Δ) :
    ∀ j ≤ m, ‖φ (c j)‖ ≤ Δ / |1 - ‖φ t‖| := by
  let r := ‖φ t‖
  have hr : 0 ≤ r := norm_nonneg _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have habs : |1 - r| = 1 - r := abs_of_pos (by linarith)
    have hB : 0 ≤ Δ / (1 - r) := div_nonneg hΔ (by linarith)
    have hfix : r * (Δ / (1 - r)) + Δ = Δ / (1 - r) := by
      field_simp [show 1 - r ≠ 0 by dsimp [r]; linarith]
      ring
    have back : ∀ k ≤ m, ‖φ (c (m - k))‖ ≤ Δ / (1 - r) := by
      intro k hk
      induction k with
      | zero => simpa [hend] using hB
      | succ k ih =>
        have hj : m - (k + 1) < m := by omega
        have heq : c (m - (k + 1)) = t * c (m - k) - d (m - (k + 1)) := by
          have hs := hstep _ hj
          rw [show m - (k + 1) + 1 = m - k by omega] at hs
          linear_combination -hs
        rw [heq, map_sub, map_mul]
        calc
          ‖φ t * φ (c (m - k)) - φ (d (m - (k + 1)))‖ ≤
              r * ‖φ (c (m - k))‖ + ‖φ (d (m - (k + 1)))‖ := by
            simpa [norm_mul, r] using norm_sub_le (φ t * φ (c (m - k))) _
          _ ≤ r * (Δ / (1 - r)) + Δ :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) hr) (hd _ hj)
          _ = _ := hfix
    intro j hj
    rw [habs]
    simpa only [Nat.sub_sub_self hj] using back (m - j) (by omega)
  · have habs : |1 - r| = r - 1 := by rw [abs_of_neg (by linarith)]; ring
    have hB : 0 ≤ Δ / (r - 1) := div_nonneg hΔ (by linarith)
    have hfix : Δ / (r - 1) + Δ = r * (Δ / (r - 1)) := by
      field_simp [show r - 1 ≠ 0 by dsimp [r]; linarith]
      ring
    intro j hj
    rw [habs]
    induction j with
    | zero => simpa [hzero] using hB
    | succ j ih =>
      have hs := congrArg (fun x => ‖φ x‖) (hstep j (by omega))
      simp only [map_mul, norm_mul, map_add] at hs
      have hb := (norm_add_le (φ (c j)) (φ (d j))).trans
        (add_le_add (ih (by omega)) (hd j (by omega)))
      rw [← hs, hfix] at hb
      exact (mul_le_mul_iff_right₀ (show 0 < r by linarith)).mp hb

/-- The Minkowski carry box, expressed using all complex embeddings. -/
def algebraicCarryBox [NumberField K] (t : K) (Δ : (K →+* ℂ) → ℝ) : Set K :=
  {c | IsIntegral ℤ c ∧ ∀ φ, ‖φ c‖ ≤ Δ φ / |1 - ‖φ t‖|}

/-- Every bounded Minkowski box of algebraic integers is finite. -/
theorem algebraicCarryBox_finite [NumberField K] (t : K) (Δ : (K →+* ℂ) → ℝ) :
    (algebraicCarryBox t Δ).Finite := by
  classical
  let B := Finset.univ.sup' Finset.univ_nonempty (fun φ : K →+* ℂ => Δ φ / |1 - ‖φ t‖|)
  apply (NumberField.Embeddings.finite_of_norm_le K ℂ B).subset
  intro c hc
  exact ⟨hc.1, fun φ => (hc.2 φ).trans
    (Finset.le_sup' (fun ψ : K →+* ℂ => Δ ψ / |1 - ‖ψ t‖|) (Finset.mem_univ φ))⟩

/-- Arithmetic and archimedean bounds for every closed algebraic carry. -/
theorem closed_carry_mem_algebraicCarryBox [NumberField K] (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1)
    (hzero : c 0 = 0) (hend : c m = 0)
    (hstep : ∀ j < m, t * c (j + 1) = c j + d j)
    (hd : ∀ j < m, IsIntegral ℤ (d j))
    {Δ : (K →+* ℂ) → ℝ} (hΔ : ∀ φ, 0 ≤ Δ φ)
    (hbound : ∀ φ j, j < m → ‖φ (d j)‖ ≤ Δ φ) :
    ∀ j ≤ m, c j ∈ algebraicCarryBox t Δ := by
  intro j hj
  exact ⟨closed_carry_isIntegral ht hzero hend hstep hd j hj,
    fun φ => closed_carry_norm_le φ (hhyp φ) hzero hend hstep (hΔ φ) (hbound φ) j hj⟩

end ArchimedeanBounds

section CarryLanguages

variable {K ι : Type*} [Field K]

/-- Synchronous pair letters may be supplied through their digit difference `δ`. -/
def carryValue (t : K) (δ : ι → K) : List ι → K
  | [] => 0
  | a :: w => δ a + t * carryValue t δ w

/-- Read a list from an arbitrary carry. -/
def carryRun (t : K) (δ : ι → K) (c : K) (w : List ι) : K :=
  w.foldl (fun c a => (c + δ a) / t) c

@[simp] theorem carryRun_nil (t : K) (δ : ι → K) (c : K) :
    carryRun t δ c [] = c := rfl

@[simp] theorem carryRun_cons (t : K) (δ : ι → K) (c : K) (a : ι) (w : List ι) :
    carryRun t δ c (a :: w) = carryRun t δ ((c + δ a) / t) w := rfl

/-- Concatenating words composes their affine carry maps. -/
theorem carryRun_append (t : K) (δ : ι → K) (c : K) (u v : List ι) :
    carryRun t δ c (u ++ v) = carryRun t δ (carryRun t δ c u) v :=
  List.foldl_append

/-- The exact prefix identity; no integrality or hyperbolicity is needed. -/
theorem carryRun_identity {t : K} (ht : t ≠ 0) (δ : ι → K) (w : List ι) (c : K) :
    t ^ w.length * carryRun t δ c w = c + carryValue t δ w := by
  induction w generalizing c with
  | nil => simp [carryValue]
  | cons a w ih =>
    rw [List.length_cons, pow_succ, mul_assoc, mul_comm t, ← mul_assoc,
      carryRun_cons, ih, carryValue]
    field_simp
    ring

/-- A fixed suffix has nonzero affine slope, hence separates different carries. -/
theorem carryRun_injective {t : K} (ht : t ≠ 0) (δ : ι → K) (w : List ι) :
    Function.Injective (fun c => carryRun t δ c w) := by
  intro a b hab
  have h := congrArg (fun x => t ^ w.length * x) hab
  rw [carryRun_identity ht, carryRun_identity ht] at h
  exact add_right_cancel h

/-- Equal-value pair language (when `δ (u,v) = u-v`). -/
def carryLanguage (t : K) (δ : ι → K) : Language ι := {w | carryValue t δ w = 0}

/-- The carries lying on some complete accepted path. -/
def closedCarrySet (t : K) (δ : ι → K) : Set K :=
  {c | ∃ u v : List ι, carryRun t δ 0 u = c ∧ carryRun t δ c v = 0}

@[simp] theorem zero_mem_closedCarrySet (t : K) (δ : ι → K) :
    0 ∈ closedCarrySet t δ := ⟨[], [], rfl, rfl⟩

/-- An accepted word ends at carry zero, and conversely. -/
theorem mem_carryLanguage_iff {t : K} (ht : t ≠ 0) (δ : ι → K) (w : List ι) :
    w ∈ carryLanguage t δ ↔ carryRun t δ 0 w = 0 := by
  have h := carryRun_identity ht δ w 0
  simp only [zero_add] at h
  change carryValue t δ w = 0 ↔ _
  rw [← h, mul_eq_zero]
  simp [pow_ne_zero _ ht]

/-- The Myhill--Nerode obstruction in the proof of the neutral-conjugate theorem. -/
theorem closedCarrySet_finite_of_regular {t : K} (ht : t ≠ 0) (δ : ι → K)
    (hregular : (carryLanguage t δ).IsRegular) : (closedCarrySet t δ).Finite := by
  classical
  obtain ⟨σ, hσ, M, hM⟩ := hregular
  choose u v hu hv using fun c : closedCarrySet t δ => c.property
  let f (c : closedCarrySet t δ) := M.eval (u c)
  have hinj : Function.Injective f := by
    intro a b hab
    have ha : u a ++ v a ∈ M.accepts := by
      rw [hM, mem_carryLanguage_iff ht, carryRun_append, hu]
      exact hv a
    have hb : u b ++ v a ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at ha ⊢
      change M.evalFrom (M.eval (u a)) (v a) ∈ M.accept at ha
      change M.evalFrom (M.eval (u b)) (v a) ∈ M.accept
      have hab' : M.eval (u a) = M.eval (u b) := hab
      rwa [← hab']
    rw [hM, mem_carryLanguage_iff ht, carryRun_append, hu] at hb
    exact Subtype.ext ((carryRun_injective ht δ (v a)) ((hv a).trans hb.symm))
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

/-- The carry automaton with a rejecting sink outside a proposed finite vertex set. -/
noncomputable def carryDFA (t : K) (δ : ι → K) (S : Set K) (hzero : 0 ∈ S) :
    DFA ι (Option S) := by
  classical
  exact {
  step q a := q.bind fun c => if h : (c.val + δ a) / t ∈ S then
    some ⟨(c.val + δ a) / t, h⟩ else none
  start := some ⟨0, hzero⟩
  accept := {some ⟨0, hzero⟩} }

private theorem carryDFA_evalFrom_none (t : K) (δ : ι → K) (S : Set K) (hz : 0 ∈ S)
    (w : List ι) : (carryDFA t δ S hz).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem carryDFA_acceptsFrom_iff {t : K} (δ : ι → K) (S : Set K) (hz : 0 ∈ S)
    (hS : closedCarrySet t δ ⊆ S) (w : List ι) (c : S)
    (hreach : ∃ u, carryRun t δ 0 u = c.val) :
    (carryDFA t δ S hz).evalFrom (some c) w = some ⟨0, hz⟩ ↔
      carryRun t δ c.val w = 0 := by
  classical
  induction w generalizing c with
  | nil => simp only [DFA.evalFrom_nil, carryRun_nil, Option.some.injEq, Subtype.ext_iff]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, carryRun_cons]
    by_cases hnext : (c.val + δ a) / t ∈ S
    · have hreach' : ∃ u, carryRun t δ 0 u = (c.val + δ a) / t := by
        obtain ⟨u, hu⟩ := hreach
        exact ⟨u ++ [a], by simp only [carryRun_append, carryRun_cons, carryRun_nil, hu]⟩
      simpa only [carryDFA, Option.bind_some, dite_eq_left hnext] using
        ih ⟨_, hnext⟩ hreach'
    · have hfail : carryRun t δ ((c.val + δ a) / t) w ≠ 0 := by
        intro hw
        apply hnext
        obtain ⟨u, hu⟩ := hreach
        exact hS ⟨u ++ [a], w, by simp only [carryRun_append, carryRun_cons, carryRun_nil, hu], hw⟩
      change (carryDFA t δ S hz).evalFrom
        (if h : (c.val + δ a) / t ∈ S then some ⟨_, h⟩ else none) w = _ ↔ _
      rw [dite_eq_right hnext, carryDFA_evalFrom_none]
      simp [hfail]

/-- Any finite set containing every closed carry recognizes the entire equal-value language. -/
theorem carryLanguage_regular_of_finite_carry_cover {t : K} (ht : t ≠ 0) (δ : ι → K)
    {S : Set K} (hfinite : S.Finite) (hcover : closedCarrySet t δ ⊆ S) :
    (carryLanguage t δ).IsRegular := by
  classical
  have hz : 0 ∈ S := hcover (zero_mem_closedCarrySet t δ)
  let : Fintype S := hfinite.fintype
  apply Language.isRegular_iff.mpr
  refine ⟨Option S, inferInstance, carryDFA t δ S hz, ?_⟩
  ext w
  rw [mem_carryLanguage_iff ht]
  change (carryDFA t δ S hz).evalFrom (some ⟨0, hz⟩) w = some ⟨0, hz⟩ ↔ _
  exact carryDFA_acceptsFrom_iff δ S hz hcover w ⟨0, hz⟩ ⟨[], rfl⟩

/-- Finite carry automata are possible exactly when the set of closed carries is finite. -/
theorem carryLanguage_regular_iff_finite_closedCarrySet {t : K} (ht : t ≠ 0) (δ : ι → K) :
    (carryLanguage t δ).IsRegular ↔ (closedCarrySet t δ).Finite :=
  ⟨closedCarrySet_finite_of_regular ht δ,
    fun h => carryLanguage_regular_of_finite_carry_cover ht δ h Set.Subset.rfl⟩

/-- Prefix carries follow the prescribed edge relation. -/
theorem carryRun_take_step {t : K} (ht : t ≠ 0) (δ : ι → K) (w : List ι)
    {j : ℕ} (hj : j < w.length) :
    t * carryRun t δ 0 (w.take (j + 1)) = carryRun t δ 0 (w.take j) + δ w[j] := by
  rw [List.take_succ_eq_append_getElem hj, carryRun_append]
  simp only [carryRun, List.foldl_cons, List.foldl_nil]
  exact mul_div_cancel₀ _ ht

/-- Every coaccessible carry lies in the number-field Minkowski box. -/
theorem closedCarrySet_subset_algebraicCarryBox [NumberField K] {t : K}
    (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (δ : ι → K)
    (hd : ∀ a, IsIntegral ℤ (δ a)) {Δ : (K →+* ℂ) → ℝ}
    (hΔ : ∀ φ, 0 ≤ Δ φ) (hbound : ∀ φ a, ‖φ (δ a)‖ ≤ Δ φ) :
    closedCarrySet t δ ⊆ algebraicCarryBox t Δ := by
  rintro c ⟨u, v, hu, hv⟩
  let w := u ++ v
  let cs (j : ℕ) := carryRun t δ 0 (w.take j)
  let ds (j : ℕ) := if hj : j < w.length then δ w[j] else 0
  have hzero : cs 0 = 0 := rfl
  have hend : cs w.length = 0 := by
    change carryRun t δ 0 (w.take w.length) = 0
    rw [List.take_length, show w = u ++ v from rfl, carryRun_append, hu, hv]
  have hstep : ∀ j < w.length, t * cs (j + 1) = cs j + ds j := by
    intro j hj
    simpa only [cs, ds, dite_eq_left hj] using carryRun_take_step ht δ w hj
  have hmem := closed_carry_mem_algebraicCarryBox ht hhyp hzero hend hstep
    (fun j hj => by simpa [ds, hj] using hd w[j]) hΔ
    (fun φ j hj => by simpa [ds, hj] using hbound φ w[j])
    u.length (by simp [w])
  simpa [cs, w, hu] using hmem

/-- Theorem 4.1(1): a finite carry automaton for integral digits and a hyperbolic base.
The alphabet may already consist of synchronous digit pairs. -/
theorem hyperbolic_carryLanguage_regular [NumberField K] {t : K}
    (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (δ : ι → K)
    (hd : ∀ a, IsIntegral ℤ (δ a))
    {Δ : (K →+* ℂ) → ℝ} (hΔ : ∀ φ, 0 ≤ Δ φ)
    (hbound : ∀ φ a, ‖φ (δ a)‖ ≤ Δ φ) :
    (carryLanguage t δ).IsRegular :=
  carryLanguage_regular_of_finite_carry_cover ht δ (algebraicCarryBox_finite t Δ)
    (closedCarrySet_subset_algebraicCarryBox ht hhyp δ hd hΔ hbound)

/-- The exact maximum of the digit norms at an embedding (zero for an empty alphabet). -/
noncomputable def algebraicDigitBound [Fintype ι] (δ : ι → K) (φ : K →+* ℂ) : ℝ :=
  ((Finset.univ.sup (fun a => ‖φ (δ a)‖₊) : ℝ≥0) : ℝ)

theorem algebraicDigitBound_nonneg [Fintype ι] (δ : ι → K) (φ : K →+* ℂ) :
    0 ≤ algebraicDigitBound δ φ := NNReal.coe_nonneg _

theorem norm_le_algebraicDigitBound [Fintype ι] (δ : ι → K) (φ : K →+* ℂ) (a : ι) :
    ‖φ (δ a)‖ ≤ algebraicDigitBound δ φ := by
  exact_mod_cast (Finset.le_sup (f := fun a => ‖φ (δ a)‖₊) (Finset.mem_univ a))

/-- The finite-alphabet formulation, with exactly the maximum appearing in Paper 01. -/
theorem hyperbolic_finite_carry_automaton [NumberField K] [Fintype ι] {t : K}
    (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (δ : ι → K)
    (hd : ∀ a, IsIntegral ℤ (δ a)) :
    (algebraicCarryBox t (algebraicDigitBound δ)).Finite ∧
    closedCarrySet t δ ⊆ algebraicCarryBox t (algebraicDigitBound δ) ∧
    (carryLanguage t δ).IsRegular :=
  ⟨algebraicCarryBox_finite _ _,
    closedCarrySet_subset_algebraicCarryBox ht hhyp δ hd
      (algebraicDigitBound_nonneg δ) (norm_le_algebraicDigitBound δ),
    hyperbolic_carryLanguage_regular ht hhyp δ hd
      (algebraicDigitBound_nonneg δ) (norm_le_algebraicDigitBound δ)⟩

/-- A nontrivial accepted word really visits a nonzero carry. -/
theorem exists_nonzero_closedCarry_of_nonzero_digit {t : K} (ht : t ≠ 0) (δ : ι → K)
    (w : List ι) (hw : carryRun t δ 0 w = 0) (hnontriv : ∃ a ∈ w, δ a ≠ 0) :
    ∃ c ∈ closedCarrySet t δ, c ≠ 0 := by
  induction w with
  | nil => simp at hnontriv
  | cons a w ih =>
    by_cases ha : δ a = 0
    · apply ih
      · simpa [ha] using hw
      · obtain ⟨b, hb, hδ⟩ := hnontriv
        exact ⟨b, (List.mem_cons.mp hb).resolve_left (fun h => hδ (h ▸ ha)), hδ⟩
    · exact ⟨δ a / t, ⟨[a], w, by simp [carryRun], by simpa using hw⟩,
        div_ne_zero ha ht⟩

/-- Conversely, visiting a nonzero carry requires a nonzero digit difference. -/
theorem exists_nonzero_digit_of_closedCarry {t : K} (ht : t ≠ 0) (δ : ι → K)
    {c : K} (hc : c ∈ closedCarrySet t δ) (hne : c ≠ 0) :
    ∃ w, w ∈ carryLanguage t δ ∧ ∃ a ∈ w, δ a ≠ 0 := by
  obtain ⟨u, v, hu, hv⟩ := hc
  refine ⟨u ++ v, (mem_carryLanguage_iff ht δ _).mpr ?_, ?_⟩
  · rw [carryRun_append, hu, hv]
  · by_contra! hzero
    have hrun : carryRun t δ 0 u = 0 := by
      have hall : ∀ a ∈ u, δ a = 0 := fun a ha => hzero a (List.mem_append_left _ ha)
      clear hu hzero
      induction u with
      | nil => rfl
      | cons a u ih =>
        rw [carryRun_cons, hall a List.mem_cons_self]
        simpa using ih (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    exact hne (hu.symm.trans hrun)

/-- The nontrivial closed-walk criterion, valid over any field. -/
theorem exact_overlap_iff_nonzero_closedCarry {t : K} (ht : t ≠ 0) (δ : ι → K) :
    (∃ w, w ∈ carryLanguage t δ ∧ ∃ a ∈ w, δ a ≠ 0) ↔
      ∃ c ∈ closedCarrySet t δ, c ≠ 0 := by
  constructor
  · rintro ⟨w, hw, hnontriv⟩
    exact exists_nonzero_closedCarry_of_nonzero_digit ht δ w
      ((mem_carryLanguage_iff ht δ w).mp hw) hnontriv
  · rintro ⟨c, hc, hne⟩
    exact exists_nonzero_digit_of_closedCarry ht δ hc hne

/-- The bounded-vertex version of the closed-walk criterion from Theorem 4.1. -/
theorem hyperbolic_exact_overlap_iff_nonzero_closedCarry [NumberField K] [Fintype ι]
    {t : K} (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (δ : ι → K)
    (hd : ∀ a, IsIntegral ℤ (δ a)) :
    (∃ w, w ∈ carryLanguage t δ ∧ ∃ a ∈ w, δ a ≠ 0) ↔
      ∃ c ∈ algebraicCarryBox t (algebraicDigitBound δ),
        c ∈ closedCarrySet t δ ∧ c ≠ 0 := by
  rw [exact_overlap_iff_nonzero_closedCarry ht δ]
  constructor
  · rintro ⟨c, hc, hne⟩
    exact ⟨c, (hyperbolic_finite_carry_automaton ht hhyp δ hd).2.1 hc, hc, hne⟩
  · rintro ⟨c, _, hc, hne⟩
    exact ⟨c, hc, hne⟩

/-- The automaton recording whether a nonzero digit difference has appeared. -/
noncomputable def nonzeroDigitDFA (δ : ι → K) : DFA ι Bool := by
  classical
  exact { step := fun q a => q || decide (δ a ≠ 0), start := false, accept := {true} }

private theorem nonzeroDigitDFA_evalFrom (δ : ι → K) (w : List ι) (q : Bool) :
    (nonzeroDigitDFA δ).evalFrom q w = true ↔ q = true ∨ ∃ a ∈ w, δ a ≠ 0 := by
  classical
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    simp only [nonzeroDigitDFA, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    grind

/-- The language of words containing a nonzero digit difference is regular. -/
theorem nonzero_digit_language_regular (δ : ι → K) :
    Language.IsRegular ({w | ∃ a ∈ w, δ a ≠ 0} : Language ι) := by
  refine ⟨Bool, inferInstance, nonzeroDigitDFA δ, ?_⟩
  ext w
  change (nonzeroDigitDFA δ).evalFrom false w = true ↔ ∃ a ∈ w, δ a ≠ 0
  simpa using nonzeroDigitDFA_evalFrom δ w false

/-- The sublanguage restricted to distinct synchronous pairs. -/
def distinctCarryLanguage (t : K) (δ : ι → K) : Language ι :=
  carryLanguage t δ ⊓ {w | ∃ a ∈ w, δ a ≠ 0}

/-- Restricting the finite carry automaton to distinct pairs preserves regularity. -/
theorem distinctCarryLanguage_regular_of_regular {t : K} (δ : ι → K)
    (h : (carryLanguage t δ).IsRegular) : (distinctCarryLanguage t δ).IsRegular :=
  h.inf (nonzero_digit_language_regular δ)

private theorem carryValue_eq_zero_of_zero_digits (t : K) (δ : ι → K) (w : List ι)
    (h : ∀ a ∈ w, δ a = 0) : carryValue t δ w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [carryValue, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp

/-- Removing the diagonal pairs cannot hide the infinite-state obstruction. -/
theorem carryLanguage_regular_of_distinct_regular (t : K) (δ : ι → K)
    (h : (distinctCarryLanguage t δ).IsRegular) : (carryLanguage t δ).IsRegular := by
  have hzero := (nonzero_digit_language_regular δ).compl
  convert h.add hzero using 1
  ext w
  change carryValue t δ w = 0 ↔
    (carryValue t δ w = 0 ∧ ∃ a ∈ w, δ a ≠ 0) ∨ ¬ ∃ a ∈ w, δ a ≠ 0
  constructor
  · intro hw
    by_cases hn : ∃ a ∈ w, δ a ≠ 0
    · exact Or.inl ⟨hw, hn⟩
    · exact Or.inr hn
  · rintro (h | h)
    · exact h.1
    · apply carryValue_eq_zero_of_zero_digits
      simpa only [not_exists, not_and, not_not] using h

/-- Nonregularity holds for both the full language and the distinct-pair language. -/
theorem not_regular_both_of_infinite_closedCarrySet {t : K} (ht : t ≠ 0) (δ : ι → K)
    (h : (closedCarrySet t δ).Infinite) :
    ¬ (carryLanguage t δ).IsRegular ∧ ¬ (distinctCarryLanguage t δ).IsRegular := by
  have hfull : ¬ (carryLanguage t δ).IsRegular :=
    fun hr => h (closedCarrySet_finite_of_regular ht δ hr)
  exact ⟨hfull, fun hd => hfull (carryLanguage_regular_of_distinct_regular t δ hd)⟩

/-- Digit differences for synchronous pairs over an arbitrary finite algebraic alphabet. -/
def algebraicPairDifference (A : Finset K) (p : A × A) : K := p.1.val - p.2.val

/-- Theorem 4.1(1), explicitly for the full and distinct equal-value pair languages. -/
theorem hyperbolic_pair_languages_regular [NumberField K] {t : K}
    (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (A : Finset K)
    (hA : ∀ a ∈ A, IsIntegral ℤ a) :
    (carryLanguage t (algebraicPairDifference A)).IsRegular ∧
      (distinctCarryLanguage t (algebraicPairDifference A)).IsRegular := by
  have h := (hyperbolic_finite_carry_automaton ht hhyp (algebraicPairDifference A)
    (fun p => (hA p.1.val p.1.property).sub (hA p.2.val p.2.property))).2.2
  exact ⟨h, distinctCarryLanguage_regular_of_regular _ h⟩

/-- Infinitely many closed carries force nonregularity. -/
theorem not_regular_of_infinite_closedCarrySet {t : K} (ht : t ≠ 0) (δ : ι → K)
    (hinfinite : (closedCarrySet t δ).Infinite) : ¬ (carryLanguage t δ).IsRegular := by
  exact fun h => hinfinite (closedCarrySet_finite_of_regular ht δ h)

/-- A neutral root of unity already gives infinitely many closed carries.
This is the root-of-unity case of the neutral-place construction. -/
theorem infinite_closedCarrySet_of_root_of_unity [CharZero K] {t : K}
    (ht : t ≠ 0) {q : ℕ} (hq : 0 < q) (hpow : t ^ q = 1) (δ : ι → K)
    (plus minus zero : ι) (hplus : δ plus = 1) (hminus : δ minus = -1) (hzero : δ zero = 0) :
    (closedCarrySet t δ).Infinite := by
  let block (a : ι) := a :: List.replicate (q - 1) zero
  have hvalzero : ∀ n : ℕ, carryValue t δ (List.replicate n zero) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, carryValue, hzero, ih]
  have hblock (a : ι) (c : K) : carryRun t δ c (block a) = c + δ a := by
    have h := carryRun_identity ht δ (block a) c
    have hlen : (block a).length = q := by simp [block]; omega
    rw [hlen, hpow, one_mul] at h
    simpa [block, carryValue, hvalzero] using h
  let reps (n : ℕ) (a : ι) := (List.replicate n (block a)).flatten
  have hreps (n : ℕ) (a : ι) (c : K) :
      carryRun t δ c (reps n a) = c + (n : K) * δ a := by
    induction n generalizing c with
    | zero => simp [reps]
    | succ n ih =>
      simp only [reps, List.replicate_succ, List.flatten_cons, carryRun_append]
      rw [hblock, ih]
      push_cast
      ring
  have hmem (n : ℕ) : (n : K) ∈ closedCarrySet t δ := by
    refine ⟨reps n plus, reps n minus, ?_, ?_⟩
    · simp [hreps, hplus]
    · simp [hreps, hminus]
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    (by rintro _ ⟨n, rfl⟩; exact hmem n)

/-- Both overlap languages are nonregular when the base is a root of unity. -/
theorem root_of_unity_pair_languages_nonregular [CharZero K] {t : K}
    (ht : t ≠ 0) {q : ℕ} (hq : 0 < q) (hpow : t ^ q = 1) :
    ¬ (carryLanguage t (fun p : Fin 2 × Fin 2 => (p.1.val : K) - p.2.val)).IsRegular ∧
    ¬ (distinctCarryLanguage t (fun p : Fin 2 × Fin 2 => (p.1.val : K) - p.2.val)).IsRegular := by
  apply not_regular_both_of_infinite_closedCarrySet ht
  exact infinite_closedCarrySet_of_root_of_unity ht hq hpow _
    (1, 0) (0, 1) (0, 0) (by norm_num) (by norm_num) (by norm_num)

end CarryLanguages

section AlgebraicWords

variable {K : Type*} [Field K]

/-- Word value at an arbitrary field element. -/
def wordValAt (t : K) {m : ℕ} (U : Fin m → K) : K :=
  ∑ j : Fin m, U j * t ^ j.val

/-- Exact overlaps for an arbitrary finite alphabet in a field. -/
def HasExactOverlapAt (t : K) (A : Finset K) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∃ U V : Fin m → K,
    (∀ j, U j ∈ A) ∧ (∀ j, V j ∈ A) ∧ U ≠ V ∧ wordValAt t U = wordValAt t V

def algebraicBlockCode {m : ℕ} (hm : 1 ≤ m) (U V : Fin m → K) (w : ℕ → Bool) (k : ℕ) : K :=
  if w (k / m) then U ⟨k % m, Nat.mod_lt _ hm⟩ else V ⟨k % m, Nat.mod_lt _ hm⟩

omit [Field K] in
theorem algebraicBlockCode_aligned {m : ℕ} (hm : 1 ≤ m) (U V : Fin m → K) (w : ℕ → Bool)
    (i : ℕ) (j : Fin m) :
    algebraicBlockCode hm U V w (i * m + j.val) = if w i then U j else V j := by
  have hdiv : (i * m + j.val) / m = i := by
    rw [Nat.mul_comm i m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i * m + j.val) % m = j.val := Nat.mul_add_mod_of_lt j.isLt
  have hj : (⟨(i * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
  rw [algebraicBlockCode, hdiv, hj]

omit [Field K] in
theorem not_eventuallyPeriodic_algebraicBlockCode {m : ℕ} (hm : 1 ≤ m) {U V : Fin m → K}
    (hUV : U ≠ V) {w : ℕ → Bool} (hw : ¬ EventuallyPeriodic w) :
    ¬ EventuallyPeriodic (algebraicBlockCode hm U V w) := by
  rintro ⟨N, p, hp, hperiod⟩
  apply hw
  refine ⟨N, p, hp, fun i hi => ?_⟩
  have hmul (k : ℕ) (hk : N ≤ k) (l : ℕ) :
      algebraicBlockCode hm U V w (k + l * p) = algebraicBlockCode hm U V w k := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hperiod _ (by omega), ih]
  have hblocks (j : Fin m) :
      (if w (i + p) then U j else V j) = if w i then U j else V j := by
    rw [← algebraicBlockCode_aligned hm, ← algebraicBlockCode_aligned hm]
    rw [show (i + p) * m + j.val = (i * m + j.val) + m * p by ring]
    exact hmul _ (hi.trans ((Nat.le_mul_of_pos_right i hm).trans (Nat.le_add_right _ _))) m
  cases hl : w (i + p) <;> cases hr : w i
  · rfl
  · exact (hUV (funext (fun j => by simpa [hl, hr] using (hblocks j).symm))).elim
  · exact (hUV (funext (fun j => by simpa [hl, hr] using hblocks j))).elim
  · rfl

omit [Field K] in
theorem factorComplexity_algebraicBlockCode_le {m : ℕ} (hm : 1 ≤ m) (U V : Fin m → K)
    (w : ℕ → Bool) (n : ℕ) :
    factorComplexity (algebraicBlockCode hm U V w) n ≤ m * factorComplexity w (n + 1) := by
  classical
  have hinput := Set.toFinite (factorSet w (n + 1))
  let input := hinput.toFinset
  let read (r : Fin m) (v : Fin (n + 1) → Bool) (j : Fin n) : K :=
    let q : Fin (n + 1) := ⟨(r.val + j.val) / m, by
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      have h := Nat.le_mul_of_pos_right n hm
      rw [Nat.succ_mul]
      omega⟩
    let s : Fin m := ⟨(r.val + j.val) % m, Nat.mod_lt _ hm⟩
    if v q then U s else V s
  let cover := (Finset.univ ×ˢ input).image (fun p : Fin m × (Fin (n + 1) → Bool) =>
    read p.1 p.2)
  have hcover : factorSet (algebraicBlockCode hm U V w) n ⊆ (↑cover : Set (Fin n → K)) := by
    rintro _ ⟨i, rfl⟩
    change factor (algebraicBlockCode hm U V w) i n ∈ cover
    apply Finset.mem_image.mpr
    let r : Fin m := ⟨i % m, Nat.mod_lt _ hm⟩
    refine ⟨(r, factor w (i / m) (n + 1)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, hinput.mem_toFinset.mpr ⟨_, rfl⟩⟩, ?_⟩
    funext j
    have hsplit : i + j.val = m * (i / m) + (i % m + j.val) := by
      have := Nat.mod_add_div i m
      omega
    have hdiv : (i + j.val) / m = i / m + (i % m + j.val) / m := by
      rw [hsplit, Nat.mul_add_div hm]
    have hmod : (i + j.val) % m = (i % m + j.val) % m := by
      rw [hsplit, Nat.mul_add_mod_self_left]
    simp only [read, factor, algebraicBlockCode, hdiv, hmod, r]
    rfl
  calc
    factorComplexity (algebraicBlockCode hm U V w) n ≤ cover.card := by
      simpa only [factorComplexity, Set.ncard_coe_finset] using
        Set.ncard_le_ncard hcover cover.finite_toSet
    _ ≤ (Finset.univ ×ˢ input).card := Finset.card_image_le
    _ = m * factorComplexity w (n + 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card,
        factorComplexity]

theorem eventually_periodic_of_no_algebraic_overlap_and_finite_tails {t : K} {A : Finset K}
    {a : ℕ → K} {X : ℕ → K} {S : Finset K}
    (hno : ¬ HasExactOverlapAt t A) (ha : ∀ n, a n ∈ A) (hX : ∀ n, X n ∈ S)
    (htail : ∀ n m, X n - t ^ m * X (n + m) = wordValAt t (factor a n m)) :
    EventuallyPeriodic a := by
  classical
  apply eventuallyPeriodic_of_bounded_factors (B := S.card ^ 2)
  intro m
  let values := (S ×ˢ S).image (fun p => p.1 - t ^ m * p.2)
  have hmaps : Set.MapsTo (wordValAt t) (factorSet a m) (values : Set K) := by
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨(X i, X (i + m)), Finset.mem_product.mpr ⟨hX _, hX _⟩,
      htail i m⟩
  have hinj : Set.InjOn (wordValAt t) (factorSet a m) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
    cases m with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      by_contra hne
      exact hno ⟨m + 1, by omega, _, _, fun _ => ha _, fun _ => ha _, hne, heq⟩
  refine ⟨values.finite_toSet.of_injOn hmaps hinj, ?_⟩
  calc
    factorComplexity a m ≤ (values : Set K).ncard :=
      Set.ncard_le_ncard_of_injOn _ hmaps hinj values.finite_toSet
    _ ≤ S.card ^ 2 := by
      simpa only [Set.ncard_coe_finset, values, Finset.card_product, pow_two] using
        (Finset.card_image_le (s := S ×ˢ S) (f := fun p => p.1 - t ^ m * p.2))

/-- Equal blocks have the same geometric block sum in every contracting completion. -/
theorem hasSum_algebraicBlockCode {F : Type*} [NormedField F] [CompleteSpace F]
    (φ : K →+* F) {t : K} (ht : ‖φ t‖ < 1) {m : ℕ} (hm : 1 ≤ m)
    {A : Finset K} {U V : Fin m → K} (hval : wordValAt t U = wordValAt t V)
    {w : ℕ → Bool} (ha : ∀ j, algebraicBlockCode hm U V w j ∈ A) :
    HasSum (fun j : ℕ => φ (algebraicBlockCode hm U V w j) * (φ t) ^ j)
      (φ (wordValAt t U / (1 - t ^ m))) := by
  classical
  let value : F := φ (wordValAt t U)
  let f (j : ℕ) : F := φ (algebraicBlockCode hm U V w j) * (φ t) ^ j
  have hs : Summable f := by
    let B : ℝ := ∑ d ∈ A, ‖φ d‖
    refine ((hasSum_geometric_of_lt_one (norm_nonneg (φ t)) ht).mul_left B).summable.of_norm_bounded ?_
    intro j
    dsimp only [f]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun d : K => ‖φ d‖)
        (fun d _ => norm_nonneg (φ d)) (ha j)) (pow_nonneg (norm_nonneg _) j)
  let : NeZero m := ⟨by omega⟩
  let e : (Σ _ : ℕ, Fin m) ≃ ℕ :=
    (Equiv.sigmaEquivProd ℕ (Fin m)).trans (Nat.divModEquiv m).symm
  have hindex (i : ℕ) (j : Fin m) : e ⟨i, j⟩ = i * m + j.val := rfl
  have hblock (i : ℕ) :
      HasSum (fun j : Fin m => (f ∘ e) ⟨i, j⟩) (value * ((φ t) ^ m) ^ i) := by
    let W : Fin m → K := if w i then U else V
    have hdecode (j : Fin m) : algebraicBlockCode hm U V w (e ⟨i, j⟩) = W j := by
      rw [hindex, algebraicBlockCode_aligned]
      cases hw : w i <;> simp [W, hw]
    have hvalue : wordValAt t W = wordValAt t U := by
      cases hw : w i <;> simp [W, hw, hval]
    have hsum : (∑ j : Fin m, (f ∘ e) ⟨i, j⟩) = value * ((φ t) ^ m) ^ i := by
      rw [show value = φ (wordValAt t W) by simp only [value, hvalue]]
      simp only [wordValAt, map_sum, map_mul, map_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply, f]
      rw [hdecode, hindex, pow_add, Nat.mul_comm i m, pow_mul]
      ring
    rw [← hsum]
    exact hasSum_fintype _
  have hgeom := (hasSum_geometric_of_norm_lt_one
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by omega : m ≠ 0))).mul_left value
  have hsum : HasSum f (value * (1 - (φ t) ^ m)⁻¹) :=
    e.hasSum_iff.mp (hgeom.sigma_of_hasSum hblock (e.summable_iff.mpr hs))
  simpa [f, value, div_eq_mul_inv] using hsum

/-- The elementary overlap witness in Theorem 4.1(2), over any field.
The same field element is its sum in every contracting complete normed field. -/
theorem exists_aperiodic_linear_complexity_common_value_of_algebraic_overlap
    {t : K} {A : Finset K} (hoverlap : HasExactOverlapAt t A) :
    ∃ (a : ℕ → K) (α : K), (∀ j, a j ∈ A) ∧ ¬ EventuallyPeriodic a ∧
      (∃ C D : ℕ, ∀ n, factorComplexity a n ≤ C * n + D) ∧
      ∀ (F : Type*) [NormedField F] [CompleteSpace F] (φ : K →+* F),
        ‖φ t‖ < 1 → HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ α) := by
  obtain ⟨m, hm, U, V, hU, hV, hUV, hval⟩ := hoverlap
  let a := algebraicBlockCode hm U V powTwoWord
  have ha (j : ℕ) : a j ∈ A := by
    dsimp [a, algebraicBlockCode]
    split
    · exact hU _
    · exact hV _
  refine ⟨a, wordValAt t U / (1 - t ^ m), ha,
    not_eventuallyPeriodic_algebraicBlockCode hm hUV powTwoWord_not_eventuallyPeriodic,
    ⟨3 * m, 4 * m, fun n => ?_⟩, ?_⟩
  · calc
      factorComplexity a n ≤ m * factorComplexity powTwoWord (n + 1) :=
        factorComplexity_algebraicBlockCode_le hm U V powTwoWord n
      _ ≤ m * (3 * (n + 1) + 1) :=
        Nat.mul_le_mul_left m (powTwoWord_factorComplexity_le (n + 1) (by omega))
      _ = 3 * m * n + 4 * m := by ring
  · intro F _ _ φ ht
    exact hasSum_algebraicBlockCode φ ht hm hval ha

/-- The list and indexed-word conventions for positional evaluation agree. -/
theorem carryValue_ofFn {ι : Type*} (t : K) (δ : ι → K) {m : ℕ} (w : Fin m → ι) :
    carryValue t δ (List.ofFn w) = ∑ j : Fin m, δ (w j) * t ^ j.val := by
  induction m with
  | zero => simp [carryValue]
  | succ m ih =>
    rw [List.ofFn_succ, carryValue, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

/-- The overlap predicate is exactly the nontrivial synchronous pair language. -/
theorem hasExactOverlapAt_iff_pair_language {t : K} (A : Finset K) :
    HasExactOverlapAt t A ↔
      ∃ w, w ∈ carryLanguage t (algebraicPairDifference A) ∧
        ∃ a ∈ w, algebraicPairDifference A a ≠ 0 := by
  constructor
  · rintro ⟨m, hm, U, V, hU, hV, hUV, hval⟩
    let w (j : Fin m) : A × A := (⟨U j, hU j⟩, ⟨V j, hV j⟩)
    refine ⟨List.ofFn w, ?_, ?_⟩
    · change carryValue t (algebraicPairDifference A) (List.ofFn w) = 0
      rw [carryValue_ofFn]
      simp only [algebraicPairDifference, w, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hval
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hUV
      exact ⟨w j, List.mem_ofFn.mpr ⟨j, rfl⟩, sub_ne_zero.mpr hj⟩
  · rintro ⟨w, hw, p, hp, hne⟩
    let U (j : Fin w.length) : K := w[j.val].1.val
    let V (j : Fin w.length) : K := w[j.val].2.val
    have hlen : 1 ≤ w.length := by
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hp)
      omega
    refine ⟨w.length, hlen, U, V, (fun j => w[j.val].1.property),
      (fun j => w[j.val].2.property), ?_, ?_⟩
    · intro heq
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp
      apply hne
      change p.1.val - p.2.val = 0
      rw [← hget]
      exact sub_eq_zero.mpr (congrFun heq ⟨j, hj⟩)
    · have hlist : List.ofFn (fun j : Fin w.length => w[j.val]) = w := List.ofFn_getElem
      change carryValue t (algebraicPairDifference A) w = 0 at hw
      rw [← hlist, carryValue_ofFn] at hw
      simpa only [wordValAt, U, V, algebraicPairDifference, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero] using hw

/-- Theorem 4.1's exact-overlap criterion with the paper's indexed-word definition. -/
theorem hyperbolic_exact_overlap_iff [NumberField K] {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (A : Finset K)
    (hA : ∀ a ∈ A, IsIntegral ℤ a) :
    HasExactOverlapAt t A ↔
      ∃ c ∈ algebraicCarryBox t (algebraicDigitBound (algebraicPairDifference A)),
        c ∈ closedCarrySet t (algebraicPairDifference A) ∧ c ≠ 0 := by
  rw [hasExactOverlapAt_iff_pair_language]
  exact hyperbolic_exact_overlap_iff_nonzero_closedCarry ht hhyp (algebraicPairDifference A)
    (fun p => (hA p.1.val p.1.property).sub (hA p.2.val p.2.property))

/-- The elementary golden-ratio overlap `100 = 011` depends only on `1 = t+t²`. -/
theorem golden_ratio_exact_overlap [CharZero K] [DecidableEq K] {t : K} (ht : 1 = t + t ^ 2) :
    HasExactOverlapAt t ({0, 1} : Finset K) := by
  classical
  refine ⟨3, by omega, ![1, 0, 0], ![0, 1, 1], ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp
  · intro h
    have he := congrFun h 0
    norm_num at he
  · simpa [wordValAt, Fin.sum_univ_succ] using ht

/-- The elementary redundant integer-base control `10 = 02` in base two. -/
theorem integer_base_two_redundant_overlap : HasExactOverlap 2 1 ({0, 1, 2} : Finset ℤ) := by
  refine ⟨2, by omega, ![1, 0], ![0, 2], ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp
  · intro j; fin_cases j <;> simp
  · intro h
    have he := congrFun h 0
    norm_num at he
  · norm_num [wordVal, Fin.sum_univ_two]

end AlgebraicWords

section NeutralConstruction

/-- A finite lag filter. Integer indices let zero extension handle both endpoints. -/
def neutralLag {F : Type*} [Field F] (t : F) (b : ℤ → F) (n : ℤ) (k : ℕ) : F :=
  ∑ i ∈ Finset.range k, b (n - (k : ℤ) + i) * t ^ i

private theorem neutralLag_succ {F : Type*} [Field F] (t : F) (b : ℤ → F)
    (n : ℤ) (k : ℕ) :
    neutralLag t b n (k + 1) = b (n - k - 1) + t * neutralLag t b n k := by
  rw [neutralLag, Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, pow_zero, mul_one]
  rw [neutralLag, Finset.mul_sum]
  have heq (i : ℕ) : n - ((k : ℤ) + 1) + ((i : ℤ) + 1) = n - k + i := by omega
  simp only [heq, pow_succ]
  have hbase : n - ((k : ℤ) + 1) = n - k - 1 := by omega
  rw [hbase, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem neutralLag_step {F : Type*} [Field F] (t : F) (b : ℤ → F)
    (n : ℤ) (k : ℕ) :
    t * neutralLag t b (n + 1) k - neutralLag t b n k = b n * t ^ k - b (n - k) := by
  induction k with
  | zero => simp [neutralLag]
  | succ k ih =>
    rw [neutralLag_succ, neutralLag_succ, pow_succ]
    push_cast
    have hidx : n + 1 - (k : ℤ) - 1 = n - k := by omega
    rw [hidx]
    have hidx' : n - ((k : ℤ) + 1) = n - k - 1 := by omega
    rw [hidx']
    linear_combination t * ih

/-- The carry associated to a cofactor sequence and an integer relation for the base. -/
def neutralCarry {F : Type*} [Field F] (t : F) (p : ℕ → ℤ) (d : ℕ)
    (b : ℤ → F) (n : ℤ) : F :=
  -∑ k ∈ Finset.range (d + 1), (p k : F) * neutralLag t b n k

/-- Multiplication by the vanishing polynomial gives the exact carry recurrence. -/
theorem neutralCarry_step {F : Type*} [Field F] (t : F) (p : ℕ → ℤ) (d : ℕ)
    (hroot : ∑ k ∈ Finset.range (d + 1), (p k : F) * t ^ k = 0)
    (b : ℤ → F) (n : ℤ) :
    t * neutralCarry t p d b (n + 1) = neutralCarry t p d b n +
      ∑ k ∈ Finset.range (d + 1), (p k : F) * b (n - k) := by
  have hlag (k : ℕ) := neutralLag_step t b n k
  have hsum : (∑ k ∈ Finset.range (d + 1), (p k : F) *
      (t * neutralLag t b (n + 1) k - neutralLag t b n k)) =
      b n * (∑ k ∈ Finset.range (d + 1), (p k : F) * t ^ k) -
        ∑ k ∈ Finset.range (d + 1), (p k : F) * b (n - k) := by
    simp only [hlag, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hroot, mul_zero, zero_sub] at hsum
  dsimp [neutralCarry]
  have hcomm : (∑ k ∈ Finset.range (d + 1), (p k : F) *
      (t * neutralLag t b (n + 1) k)) =
      t * ∑ k ∈ Finset.range (d + 1), (p k : F) * neutralLag t b (n + 1) k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  rw [hcomm] at hsum
  linear_combination -hsum

/-- The tent envelope used in the neutral-place proof. -/
def neutralTent (L : ℕ) (j : ℤ) : ℝ := max 0 ((L : ℝ) - |(j : ℝ) - L|)

private theorem neutralTent_lipschitz (L : ℕ) (j k : ℤ) :
    |neutralTent L j - neutralTent L k| ≤ |((j - k : ℤ) : ℝ)| := by
  dsimp [neutralTent]
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  rw [show (L : ℝ) - |(j : ℝ) - L| - ((L : ℝ) - |(k : ℝ) - L|) =
    -(|(j : ℝ) - L| - |(k : ℝ) - L|) by ring, abs_neg]
  convert abs_abs_sub_abs_le_abs_sub ((j : ℝ) - L) ((k : ℝ) - L) using 1
  push_cast
  congr 1
  ring

private theorem neutralTent_zero_left (L : ℕ) {j : ℤ} (hj : j ≤ 0) :
    neutralTent L j = 0 := by
  have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
  rw [neutralTent, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) L])]
  exact max_eq_left (by linarith)

private theorem neutralTent_zero_right (L : ℕ) {j : ℤ} (hj : 2 * (L : ℤ) ≤ j) :
    neutralTent L j = 0 := by
  have hj' : 2 * (L : ℝ) ≤ j := by exact_mod_cast hj
  rw [neutralTent, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])]
  exact max_eq_left (by linarith)

private theorem neutralTent_rising (L : ℕ) {j : ℤ} (hj : 0 ≤ j) (hjL : j ≤ L) :
    neutralTent L j = j := by
  have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hjL' : (j : ℝ) ≤ L := by exact_mod_cast hjL
  rw [neutralTent, abs_of_nonpos (by linarith)]
  have heq : (L : ℝ) - -((j : ℝ) - L) = j := by ring
  rw [heq, max_eq_right hj']

/-- Complex coefficients before and after rounding to Gaussian integers. -/
noncomputable def neutralIdeal (τ : ℂ) (L : ℕ) (j : ℤ) : ℂ :=
  (neutralTent L j : ℂ) * τ ^ (-j)

noncomputable def neutralRounded (τ : ℂ) (L : ℕ) (j : ℤ) : ℂ :=
  (⌊(neutralIdeal τ L j).re⌋ : ℂ) + Complex.I * (⌊(neutralIdeal τ L j).im⌋ : ℂ)

private theorem neutralRounded_error (τ : ℂ) (L : ℕ) (j : ℤ) :
    ‖neutralRounded τ L j - neutralIdeal τ L j‖ ≤ 2 := by
  have hf (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one x]
    · linarith [Int.floor_le x]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (hf (neutralIdeal τ L j).re) (hf (neutralIdeal τ L j).im)
  norm_num only [one_add_one_eq_two] at h
  simpa [neutralRounded] using h

private theorem neutralRounded_digit_error {τ : ℂ} (hτ : ‖τ‖ = 1)
    (L : ℕ) (n : ℤ) (k : ℕ) :
    ‖neutralRounded τ L (n - k) -
      (neutralTent L n : ℂ) * τ ^ (-n) * τ ^ k‖ ≤ (k : ℝ) + 2 := by
  have ht : τ ≠ 0 := by intro h; simp [h] at hτ
  have hpow : τ ^ (-(n - (k : ℤ))) = τ ^ (-n) * τ ^ k := by
    rw [show -(n - (k : ℤ)) = -n + k by omega, zpow_add₀ ht, zpow_natCast]
  have hdiff : ‖neutralIdeal τ L (n - k) -
      (neutralTent L n : ℂ) * τ ^ (-n) * τ ^ k‖ ≤ (k : ℝ) := by
    rw [neutralIdeal, hpow]
    have heq : (neutralTent L (n - k) : ℂ) * (τ ^ (-n) * τ ^ k) -
        (neutralTent L n : ℂ) * τ ^ (-n) * τ ^ k =
        ((neutralTent L (n - k) - neutralTent L n : ℝ) : ℂ) * (τ ^ (-n) * τ ^ k) := by
      push_cast
      ring
    rw [heq, norm_mul, norm_mul, norm_zpow, norm_pow, hτ]
    simp only [one_zpow, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h := neutralTent_lipschitz L (n - k) n
    simpa using h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (neutralIdeal τ L (n - k)) _).trans
    (by linarith [neutralRounded_error τ L (n - k)])

/-- The rounded product coefficients have a bound independent of tent length. -/
theorem neutralRounded_convolution_bound {τ : ℂ} (hτ : ‖τ‖ = 1)
    (p : ℕ → ℤ) (d : ℕ)
    (hroot : ∑ k ∈ Finset.range (d + 1), (p k : ℂ) * τ ^ k = 0)
    (L : ℕ) (n : ℤ) :
    ‖∑ k ∈ Finset.range (d + 1), (p k : ℂ) * neutralRounded τ L (n - k)‖ ≤
      ∑ k ∈ Finset.range (d + 1), |(p k : ℝ)| * ((k : ℝ) + 2) := by
  have heq : (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * neutralRounded τ L (n - k)) =
      ∑ k ∈ Finset.range (d + 1), (p k : ℂ) *
        (neutralRounded τ L (n - k) - (neutralTent L n : ℂ) * τ ^ (-n) * τ ^ k) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hz : (∑ k ∈ Finset.range (d + 1),
        (p k : ℂ) * ((neutralTent L n : ℂ) * τ ^ (-n) * τ ^ k)) = 0 := by
      calc
        _ = ((neutralTent L n : ℂ) * τ ^ (-n)) *
            (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * τ ^ k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = 0 := by rw [hroot, mul_zero]
    rw [hz, sub_zero]
  rw [heq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (neutralRounded_digit_error hτ L n k) (abs_nonneg _)

private theorem neutralRounded_peak_term {τ : ℂ} (hτ : ‖τ‖ = 1)
    {L k i : ℕ} (hk : k ≤ L) (hi : i < k) :
    ‖neutralRounded τ L ((L : ℤ) - k + i) * τ ^ i -
      (L : ℂ) * τ ^ ((k : ℤ) - L)‖ ≤ (k : ℝ) + 2 := by
  have ht : τ ≠ 0 := by intro h; simp [h] at hτ
  let j : ℤ := (L : ℤ) - k + i
  have hj : 0 ≤ j := by dsimp [j]; omega
  have hjL : j ≤ L := by dsimp [j]; omega
  have htent : neutralTent L j = j := neutralTent_rising L hj hjL
  have hpow : τ ^ (-j) * τ ^ i = τ ^ ((k : ℤ) - L) := by
    rw [← zpow_natCast, ← zpow_add₀ ht]
    congr 1
    dsimp [j]
    omega
  have heq : neutralRounded τ L j * τ ^ i - (L : ℂ) * τ ^ ((k : ℤ) - L) =
      (neutralRounded τ L j - neutralIdeal τ L j) * τ ^ i +
        ((j : ℂ) - L) * τ ^ ((k : ℤ) - L) := by
    dsimp [neutralIdeal]
    rw [htent, Complex.ofReal_intCast]
    linear_combination (j : ℂ) * hpow
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow, norm_zpow, hτ]
  simp only [one_pow, one_zpow, mul_one]
  have hjbound : ‖(j : ℂ) - L‖ ≤ (k : ℝ) := by
    rw [← Int.cast_natCast L, ← Int.cast_sub, Complex.norm_intCast]
    have hlow : -(k : ℤ) ≤ j - L := by dsimp [j]; omega
    have hhigh : j - L ≤ (k : ℤ) := by omega
    exact_mod_cast (abs_le.mpr ⟨hlow, hhigh⟩)
  linarith [neutralRounded_error τ L j]

private theorem neutralRounded_peak_lag {τ : ℂ} (hτ : ‖τ‖ = 1)
    {L k : ℕ} (hk : k ≤ L) :
    ‖neutralLag τ (neutralRounded τ L) L k -
      (k : ℂ) * ((L : ℂ) * τ ^ ((k : ℤ) - L))‖ ≤ (k : ℝ) * ((k : ℝ) + 2) := by
  have heq : neutralLag τ (neutralRounded τ L) L k -
      (k : ℂ) * ((L : ℂ) * τ ^ ((k : ℤ) - L)) =
      ∑ i ∈ Finset.range k, (neutralRounded τ L ((L : ℤ) - k + i) * τ ^ i -
        (L : ℂ) * τ ^ ((k : ℤ) - L)) := by
    simp [neutralLag, Finset.sum_sub_distrib, nsmul_eq_mul]
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range k, ((k : ℝ) + 2) :=
      Finset.sum_le_sum (fun i hi => neutralRounded_peak_term hτ hk (Finset.mem_range.mp hi))
    _ = _ := by simp; ring

/-- The central carry grows linearly up to an error independent of tent length. -/
theorem neutralRounded_carry_bound {τ : ℂ} (hτ : ‖τ‖ = 1) (p : ℕ → ℤ)
    {d L : ℕ} (hL : d ≤ L) :
    ‖neutralCarry τ p d (neutralRounded τ L) L +
      (L : ℂ) * τ ^ (-(L : ℤ)) *
        (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * k * τ ^ k)‖ ≤
      ∑ k ∈ Finset.range (d + 1), |(p k : ℝ)| * ((k : ℝ) * ((k : ℝ) + 2)) := by
  have ht : τ ≠ 0 := by intro h; simp [h] at hτ
  have hmain : (∑ k ∈ Finset.range (d + 1),
      (p k : ℂ) * ((k : ℂ) * ((L : ℂ) * τ ^ ((k : ℤ) - L)))) =
      (L : ℂ) * τ ^ (-(L : ℤ)) *
        (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * k * τ ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (k : ℤ) - L = -(L : ℤ) + k by omega, zpow_add₀ ht, zpow_natCast]
    ring
  have heq : neutralCarry τ p d (neutralRounded τ L) L +
      (L : ℂ) * τ ^ (-(L : ℤ)) *
        (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * k * τ ^ k) =
      -(∑ k ∈ Finset.range (d + 1), (p k : ℂ) *
        (neutralLag τ (neutralRounded τ L) L k -
          (k : ℂ) * ((L : ℂ) * τ ^ ((k : ℤ) - L)))) := by
    rw [← hmain]
    simp [neutralCarry, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq, norm_neg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left
    (neutralRounded_peak_lag hτ ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hL))
    (abs_nonneg _)

private theorem neutralCarry_map {F G : Type*} [Field F] [Field G] (φ : F →+* G)
    (t : F) (p : ℕ → ℤ) (d : ℕ) (b : ℤ → F) (n : ℤ) :
    φ (neutralCarry t p d b n) = neutralCarry (φ t) p d (fun j => φ (b j)) n := by
  simp [neutralCarry, neutralLag]

private theorem neutralCarry_add {F : Type*} [Field F] (t : F) (p : ℕ → ℤ) (d : ℕ)
    (b c : ℤ → F) (n : ℤ) :
    neutralCarry t p d (fun j => b j + c j) n =
      neutralCarry t p d b n + neutralCarry t p d c n := by
  simp [neutralCarry, neutralLag, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem neutralCarry_mul {F : Type*} [Field F] (t : F) (p : ℕ → ℤ) (d : ℕ)
    (a : F) (b : ℤ → F) (n : ℤ) :
    neutralCarry t p d (fun j => a * b j) n = a * neutralCarry t p d b n := by
  dsimp [neutralCarry, neutralLag]
  simp only [mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def boundedIntegerPair (M : ℕ) (z : ℤ) (hz : |z| ≤ M) : Fin (M + 1) × Fin (M + 1) :=
  (⟨z.toNat, by have := (abs_le.mp hz).2; omega⟩,
   ⟨(-z).toNat, by have := (abs_le.mp hz).1; omega⟩)

private theorem boundedIntegerPair_difference {F : Type*} [Field F] (M : ℕ) (z : ℤ)
    (hz : |z| ≤ M) :
    ((boundedIntegerPair M z hz).1.val : F) - (boundedIntegerPair M z hz).2.val = (z : F) := by
  change (z.toNat : F) - ((-z).toNat : F) = (z : F)
  have h : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
  simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun z : ℤ => (z : F)) h

private theorem carryRun_ofFn_recurrence {F ι : Type*} [Field F] {t : F}
    (ht : t ≠ 0) (δ : ι → F) (a : ℕ → ι) (c : ℕ → F) (m : ℕ)
    (hstep : ∀ j < m, t * c (j + 1) = c j + δ (a j)) :
    ∀ n ≤ m, carryRun t δ (c 0) (List.ofFn (fun j : Fin n => a j.val)) = c n := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, carryRun_append]
    change carryRun t δ (carryRun t δ (c 0) (List.ofFn (fun j : Fin n => a j.val)))
      [a n] = c (n + 1)
    rw [ih (by omega), carryRun_cons, carryRun_nil]
    apply (div_eq_iff ht).mpr
    linear_combination -(hstep n (by omega))

/-- Any bounded integer closed path can be read as pairs over `0,...,M`. -/
theorem closedCarrySet_mem_of_bounded_integer_path {K : Type*} [Field K]
    {t : K} (ht : t ≠ 0) (M m : ℕ) (c : ℕ → K) (e : ℕ → ℤ)
    (hzero : c 0 = 0) (hend : c m = 0)
    (hstep : ∀ j < m, t * c (j + 1) = c j + (e j : K))
    (hbound : ∀ j < m, |e j| ≤ M) :
    ∀ n ≤ m, c n ∈ closedCarrySet t
      (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val) := by
  let δ (a : Fin (M + 1) × Fin (M + 1)) : K := (a.1.val : K) - a.2.val
  let a (j : ℕ) := if hj : j < m then boundedIntegerPair M (e j) (hbound j hj) else (0, 0)
  have hdiff (j : ℕ) (hj : j < m) : δ (a j) = (e j : K) := by
    simp only [a, dite_eq_left hj, δ]
    exact boundedIntegerPair_difference M (e j) (hbound j hj)
  have hsteps (j : ℕ) (hj : j < m) : t * c (j + 1) = c j + δ (a j) := by
    rw [hdiff j hj]
    exact hstep j hj
  intro n hn
  refine ⟨List.ofFn (fun j : Fin n => a j.val),
    List.ofFn (fun j : Fin (m - n) => a (n + j.val)), ?_, ?_⟩
  · simpa only [hzero] using carryRun_ofFn_recurrence ht δ a c m hsteps n hn
  · have hseg := carryRun_ofFn_recurrence ht δ (fun j => a (n + j)) (fun j => c (n + j))
      (m - n) (fun j hj => by simpa only [Nat.add_assoc] using hsteps (n + j) (by omega))
      (m - n) le_rfl
    simpa only [Nat.add_zero, Nat.add_sub_of_le hn, hend] using hseg

private theorem neutralCarry_endpoint {K : Type*} [Field K] (t : K) (p : ℕ → ℤ)
    (d L : ℕ) (b : ℤ → K) (hb : ∀ j, j ≤ 0 ∨ 2 * (L : ℤ) ≤ j → b j = 0) :
    neutralCarry t p d b 0 = 0 ∧ neutralCarry t p d b (2 * L + d + 1) = 0 := by
  constructor <;> apply neg_eq_zero.mpr <;> apply Finset.sum_eq_zero
  · intro k hk
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i hi
    rw [hb _ (Or.inl (by have := Finset.mem_range.mp hi; omega)), zero_mul]
  · intro k hk
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i hi
    rw [hb _ (Or.inr (by have := Finset.mem_range.mp hk; omega)), zero_mul]

/-- The neutral construction for any integer relation having a simple unit-circle root.
In particular the root need not be a root of unity. -/
theorem neutral_infinite_closed_carries_of_relation {K : Type*} [Field K]
    (φ : K →+* ℂ) {t : K} (hτ : ‖φ t‖ = 1) (p : ℕ → ℤ) (d : ℕ)
    (hroot : ∑ k ∈ Finset.range (d + 1), (p k : K) * t ^ k = 0)
    (hderiv : (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * k * (φ t) ^ k) ≠ 0) :
    ∃ M : ℕ, (closedCarrySet t
      (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val)).Infinite := by
  classical
  let τ := φ t
  have ht : t ≠ 0 := by intro h; simp [h] at hτ
  have hrootτ : ∑ k ∈ Finset.range (d + 1), (p k : ℂ) * τ ^ k = 0 := by
    simpa [τ] using congrArg φ hroot
  let B : ℝ := ∑ k ∈ Finset.range (d + 1), |(p k : ℝ)| * ((k : ℝ) + 2)
  let M : ℕ := ⌈B⌉₊
  have hBM : B ≤ (M : ℝ) := Nat.le_ceil B
  let δ (a : Fin (M + 1) × Fin (M + 1)) : K := (a.1.val : K) - a.2.val
  refine ⟨M, ?_⟩
  intro hfinite
  obtain ⟨R, hR⟩ := (hfinite.image (fun c => ‖φ c‖)).bddAbove
  have hR' : ∀ c ∈ closedCarrySet t δ, ‖φ c‖ ≤ R := by
    intro c hc
    exact hR ⟨c, hc, rfl⟩
  let D : ℂ := ∑ k ∈ Finset.range (d + 1), (p k : ℂ) * k * τ ^ k
  let E : ℝ := ∑ k ∈ Finset.range (d + 1), |(p k : ℝ)| * ((k : ℝ) * ((k : ℝ) + 2))
  have hD : 0 < ‖D‖ := norm_pos_iff.mpr hderiv
  obtain ⟨N, hN⟩ := exists_nat_gt ((E + 2 * R) / ‖D‖)
  let L := max N d
  have hL : d ≤ L := le_max_right _ _
  have hlarge : E + 2 * R < (L : ℝ) * ‖D‖ := by
    have hNL : (N : ℝ) ≤ L := by exact_mod_cast (le_max_left N d)
    exact (div_lt_iff₀ hD).mp (hN.trans_le hNL)
  let bR (j : ℤ) : ℤ := ⌊(neutralIdeal τ L j).re⌋
  let bI (j : ℤ) : ℤ := ⌊(neutralIdeal τ L j).im⌋
  let e (b : ℤ → ℤ) (n : ℤ) : ℤ := ∑ k ∈ Finset.range (d + 1), p k * b (n - k)
  have hbound (n : ℤ) : |e bR n| ≤ M ∧ |e bI n| ≤ M := by
    let z := ∑ k ∈ Finset.range (d + 1), (p k : ℂ) * neutralRounded τ L (n - k)
    have hz : ‖z‖ ≤ B := neutralRounded_convolution_bound hτ p d hrootτ L n
    have hre : z.re = (e bR n : ℝ) := by
      simp [z, e, bR, neutralRounded, Complex.mul_re]
    have him : z.im = (e bI n : ℝ) := by
      simp [z, e, bI, neutralRounded, Complex.mul_im]
    have hr := ((Complex.abs_re_le_norm z).trans hz).trans hBM
    have hi := ((Complex.abs_im_le_norm z).trans hz).trans hBM
    rw [hre] at hr
    rw [him] at hi
    constructor
    · exact_mod_cast hr
    · exact_mod_cast hi
  have hbR (j : ℤ) (hj : j ≤ 0 ∨ 2 * (L : ℤ) ≤ j) : bR j = 0 := by
    have htent := hj.elim (neutralTent_zero_left L) (neutralTent_zero_right L)
    simp [bR, neutralIdeal, htent]
  have hbI (j : ℤ) (hj : j ≤ 0 ∨ 2 * (L : ℤ) ≤ j) : bI j = 0 := by
    have htent := hj.elim (neutralTent_zero_left L) (neutralTent_zero_right L)
    simp [bI, neutralIdeal, htent]
  have hmem (b : ℤ → ℤ) (hb : ∀ j, j ≤ 0 ∨ 2 * (L : ℤ) ≤ j → b j = 0)
      (he : ∀ n : ℤ, |e b n| ≤ M) :
      neutralCarry t p d (fun j => (b j : K)) L ∈ closedCarrySet t δ := by
    have hend := neutralCarry_endpoint t p d L (fun j => (b j : K))
      (fun j hj => by rw [hb j hj, Int.cast_zero])
    apply closedCarrySet_mem_of_bounded_integer_path ht M (2 * L + d + 1)
      (fun n => neutralCarry t p d (fun j => (b j : K)) n) (fun n => e b n)
      hend.1 (by convert hend.2 using 1; push_cast; rfl) ?_ (fun j _ => he j) L (by omega)
    intro j _
    have h := neutralCarry_step t p d hroot (fun n => (b n : K)) (j : ℤ)
    simpa [e] using h
  let cR := neutralCarry t p d (fun j => (bR j : K)) L
  let cI := neutralCarry t p d (fun j => (bI j : K)) L
  have hcR : cR ∈ closedCarrySet t δ := hmem bR hbR (fun n => (hbound n).1)
  have hcI : cI ∈ closedCarrySet t δ := hmem bI hbI (fun n => (hbound n).2)
  have hcombine : neutralCarry τ p d (neutralRounded τ L) L = φ cR + Complex.I * φ cI := by
    have hr := neutralCarry_map φ t p d (fun j => (bR j : K)) (L : ℤ)
    have hi := neutralCarry_map φ t p d (fun j => (bI j : K)) (L : ℤ)
    simp only [map_intCast] at hr hi
    rw [show φ cR = _ from hr, show φ cI = _ from hi,
      ← neutralCarry_mul, ← neutralCarry_add]
    rfl
  have hc : ‖neutralCarry τ p d (neutralRounded τ L) L‖ ≤ 2 * R := by
    rw [hcombine]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [hR' cR hcR, hR' cI hcI])
  have herr : ‖neutralCarry τ p d (neutralRounded τ L) L + (L : ℂ) * τ ^ (-(L : ℤ)) * D‖ ≤ E :=
    neutralRounded_carry_bound hτ p hL
  have hpow : ‖(L : ℂ) * τ ^ (-(L : ℤ)) * D‖ = (L : ℝ) * ‖D‖ := by
    rw [norm_mul, norm_mul, norm_natCast, norm_zpow, hτ]
    simp
  have htri := norm_sub_le (neutralCarry τ p d (neutralRounded τ L) L +
    (L : ℂ) * τ ^ (-(L : ℤ)) * D) (neutralCarry τ p d (neutralRounded τ L) L)
  rw [add_sub_cancel_left, hpow] at htri
  linarith

private theorem neutral_weighted_derivative (P : Polynomial ℤ) (τ : ℂ) :
    (∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * k * τ ^ k) =
      τ * P.derivative.eval₂ (Int.castRingHom ℂ) τ := by
  have hs : P.derivative.eval₂ (Int.castRingHom ℂ) τ =
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k : ℂ) * k * τ ^ (k - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_natCast, map_mul, map_natCast]
    exact P.sum_over_range (fun k => by simp)
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring

private theorem neutral_integerNormalization_eval {G : Type*} [Field G] [CharZero G]
    {P : Polynomial ℤ} {Q : Polynomial ℚ} {a : ℤ}
    (hP : P.map (algebraMap ℤ ℚ) = a • Q) (x : G) :
    P.eval₂ (Int.castRingHom G) x = (a : G) * Q.eval₂ (algebraMap ℚ G) x := by
  have h := congrArg (Polynomial.eval₂RingHom (algebraMap ℚ G) x) hP
  rw [map_zsmul, zsmul_eq_mul] at h
  change (P.map (algebraMap ℤ ℚ)).eval₂ (algebraMap ℚ G) x = _ at h
  rw [Polynomial.eval₂_map] at h
  have hcomp : (algebraMap ℚ G).comp (algebraMap ℤ ℚ) = Int.castRingHom G := Subsingleton.elim _ _
  rw [hcomp] at h
  exact h

/-- Every algebraic number in a number field has an integer relation whose
conjugate on the unit circle is a simple root. Denominators are cleared explicitly. -/
theorem neutral_integer_relation {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {t : K} (hτ : ‖φ t‖ = 1) :
    ∃ (p : ℕ → ℤ) (d : ℕ),
      (∑ k ∈ Finset.range (d + 1), (p k : K) * t ^ k = 0) ∧
      (∑ k ∈ Finset.range (d + 1), (p k : ℂ) * k * (φ t) ^ k) ≠ 0 := by
  classical
  let Q := minpoly ℚ t
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q
  obtain ⟨a, ha, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q
  change P.map (algebraMap ℤ ℚ) = a • Q at hP
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hQ : Q.eval₂ (algebraMap ℚ K) t = 0 := minpoly.aeval ℚ t
  have hQτ : Q.eval₂ (algebraMap ℚ ℂ) (φ t) = 0 := by
    have heq : minpoly ℚ (φ t) = Q := minpoly.algHom_eq φ.toRatAlgHom φ.injective t
    rw [← heq]
    exact minpoly.aeval ℚ (φ t)
  have hsep : Q.Separable := Algebra.IsSeparable.isSeparable ℚ t
  have hdQ : Q.derivative.eval₂ (algebraMap ℚ ℂ) (φ t) ≠ 0 :=
    hsep.eval₂_derivative_ne_zero _ hQτ
  have hdP : P.derivative.eval₂ (Int.castRingHom ℂ) (φ t) ≠ 0 := by
    have hmap : P.derivative.map (algebraMap ℤ ℚ) = a • Q.derivative := by
      rw [← Polynomial.derivative_map, hP, Polynomial.derivative_smul]
    have heq := neutral_integerNormalization_eval hmap (φ t)
    rw [heq]
    exact mul_ne_zero (by exact_mod_cast ha0) hdQ
  refine ⟨P.coeff, P.natDegree, ?_, ?_⟩
  · have h := neutral_integerNormalization_eval hP t
    rw [hQ, mul_zero] at h
    simpa only [Polynomial.eval₂_eq_sum_range, Int.coe_castRingHom] using h
  · rw [neutral_weighted_derivative]
    exact mul_ne_zero (by intro h; simp [h] at hτ) hdP

/-- Theorem 4.2: any unit-circle conjugate forces infinitely many closed carries,
including conjugates that are not roots of unity. -/
theorem neutral_conjugate_infinite_closed_carries {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {t : K} (hτ : ‖φ t‖ = 1) :
    ∃ M : ℕ, (closedCarrySet t
      (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val)).Infinite := by
  obtain ⟨p, d, hroot, hderiv⟩ := neutral_integer_relation φ hτ
  exact neutral_infinite_closed_carries_of_relation φ hτ p d hroot hderiv

/-- Theorem 4.2, for both the full and the distinct synchronous overlap languages. -/
theorem neutral_conjugate_pair_languages_nonregular {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {t : K} (hτ : ‖φ t‖ = 1) :
    ∃ M : ℕ,
      ¬ (carryLanguage t
        (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val)).IsRegular ∧
      ¬ (distinctCarryLanguage t
        (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val)).IsRegular := by
  obtain ⟨M, hM⟩ := neutral_conjugate_infinite_closed_carries φ hτ
  exact ⟨M, not_regular_both_of_infinite_closedCarrySet
    (by intro h; simp [h] at hτ) _ hM⟩

end NeutralConstruction

section LocalTails

open Filter
open scoped Topology

variable {K : Type*} [Field K]

/-- The tail recurrence, with digits indexed starting at zero. -/
noncomputable def algebraicTailState (t : K) (a : ℕ → K) (α : K) : ℕ → K
  | 0 => α
  | n + 1 => (algebraicTailState t a α n - a n) / t

@[simp] theorem algebraicTailState_zero (t : K) (a : ℕ → K) (α : K) :
    algebraicTailState t a α 0 = α := rfl

@[simp] theorem algebraicTailState_step {t : K} (ht : t ≠ 0) (a : ℕ → K) (α : K) (n : ℕ) :
    t * algebraicTailState t a α (n + 1) = algebraicTailState t a α n - a n := by
  exact mul_div_cancel₀ _ ht

/-- The recurrence agrees with the normalized remainder in the paper. -/
theorem algebraicTailState_identity {t : K} (ht : t ≠ 0) (a : ℕ → K) (α : K) (n : ℕ) :
    t ^ n * algebraicTailState t a α n = α - ∑ j ∈ Finset.range n, a j * t ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, algebraicTailState_step ht, mul_sub, ih, Finset.sum_range_succ]
    ring

/-- A pair of tail states determines the value of the intervening block. -/
theorem algebraicTailState_block {t : K} (ht : t ≠ 0) (a : ℕ → K) (α : K) (n m : ℕ) :
    algebraicTailState t a α n - t ^ m * algebraicTailState t a α (n + m) =
      wordValAt t (factor a n m) := by
  have hsum : algebraicTailState t a α n - t ^ m * algebraicTailState t a α (n + m) =
      ∑ j ∈ Finset.range m, a (n + j) * t ^ j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, show n + (m + 1) = (n + m) + 1 by omega,
        algebraicTailState_step ht, mul_sub, Finset.sum_range_succ]
      linear_combination ih
  change _ = ∑ j : Fin m, a (n + j.val) * t ^ j.val
  exact hsum.trans (Fin.sum_univ_eq_sum_range (fun j : ℕ => a (n + j) * t ^ j) m).symm

/-- A common sum shifts to the sum of every tail. -/
theorem hasSum_tails_of_recurrence {F : Type*} [NormedField F]
    {t : K} (ht : t ≠ 0) (φ : K →+* F) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (hs : HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ (X 0))) :
    ∀ n, HasSum (fun j : ℕ => φ (a (n + j)) * (φ t) ^ j) (φ (X n)) := by
  have hφt : φ t ≠ 0 := by simpa using φ.injective.ne ht
  intro n
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    have hh := ((hasSum_nat_add_iff' 1).mpr ih).div_const (φ t)
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero] at hh
    convert hh using 1
    · funext j
      rw [show n + 1 + j = n + (j + 1) by omega, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hφt]
    · apply (eq_div_iff hφt).mpr
      have h := congrArg φ (hstep n)
      simpa [mul_comm] using h

/-- Uniform norm bound for a contracting tail, using its actual local sum. -/
theorem norm_tails_le_of_contracting {F : Type*} [NormedField F]
    {t : K} (ht : t ≠ 0) (φ : K →+* F) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (hs : HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ (X 0)))
    (hcontract : ‖φ t‖ < 1) {B : ℝ} (hB : ∀ n, ‖φ (a n)‖ ≤ B) :
    ∀ n, ‖φ (X n)‖ ≤ B / (1 - ‖φ t‖) := by
  intro n
  apply (hasSum_tails_of_recurrence ht φ a X hstep hs n).norm_le_of_bounded
    (by simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (norm_nonneg (φ t)) hcontract).mul_left B)
  intro j
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg (norm_nonneg _) j)

/-- Forward recurrence bounds the tails at an expanding archimedean place. -/
theorem norm_tails_le_of_expanding {F : Type*} [NormedField F]
    {t : K} (φ : K →+* F) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (hexpand : 1 < ‖φ t‖) {B : ℝ} (hB : ∀ n, ‖φ (a n)‖ ≤ B) :
    ∀ n, ‖φ (X n)‖ ≤ max ‖φ (X 0)‖ (B / (‖φ t‖ - 1)) := by
  let C := max ‖φ (X 0)‖ (B / (‖φ t‖ - 1))
  have hBC : B ≤ C * (‖φ t‖ - 1) :=
    (div_le_iff₀ (show 0 < ‖φ t‖ - 1 by linarith)).mp (le_max_right _ _)
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hs := congrArg (fun x => ‖φ x‖) (hstep n)
    simp only [map_mul, norm_mul, map_sub] at hs
    have h := (norm_sub_le (φ (X n)) (φ (a n))).trans (add_le_add ih (hB n))
    rw [← hs] at h
    change ‖φ (X (n + 1))‖ ≤ C
    nlinarith [norm_nonneg (φ (X (n + 1)))]

/-- Coherence at precisely the contracting infinite and finite places of a number field. -/
structure HasCommonLocalValue [NumberField K] (t : K) (a : ℕ → K) (α : K) : Prop where
  archimedean : ∀ φ : K →+* ℂ, ‖φ t‖ < 1 →
    HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ α)
  nonarchimedean : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
    ‖NumberField.FinitePlace.embedding v t‖ < 1 →
    HasSum (fun j : ℕ => NumberField.FinitePlace.embedding v (a j) *
      (NumberField.FinitePlace.embedding v t) ^ j) (NumberField.FinitePlace.embedding v α)

/-- In an ultrametric completion, integral digits give integral contracting tails. -/
theorem norm_tails_le_one_of_contracting_ultrametric {F : Type*} [NormedField F]
    [IsUltrametricDist F] {t : K} (ht : t ≠ 0) (φ : K →+* F) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (hs : HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ (X 0)))
    (hcontract : ‖φ t‖ < 1) (ha : ∀ n, ‖φ (a n)‖ ≤ 1) :
    ∀ n, ‖φ (X n)‖ ≤ 1 := by
  intro n
  rw [← (hasSum_tails_of_recurrence ht φ a X hstep hs n).tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro j
  rw [norm_mul, norm_pow]
  calc
    _ ≤ 1 * 1 := mul_le_mul (ha _) (pow_le_one₀ (norm_nonneg _) hcontract.le)
      (pow_nonneg (norm_nonneg _) j) zero_le_one
    _ = 1 := one_mul _

/-- At a noncontracting ultrametric place, the forward recurrence preserves integrality. -/
theorem norm_tails_le_one_of_noncontracting_ultrametric {F : Type*} [NormedField F]
    [IsUltrametricDist F] {t : K} (φ : K →+* F) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (hnoncontract : 1 ≤ ‖φ t‖) (ha : ∀ n, ‖φ (a n)‖ ≤ 1) (hzero : ‖φ (X 0)‖ ≤ 1) :
    ∀ n, ‖φ (X n)‖ ≤ 1 := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
    have hs := congrArg (fun x => ‖φ x‖) (hstep n)
    simp only [map_mul, norm_mul, map_sub] at hs
    have hb : ‖φ (X n) - φ (a n)‖ ≤ 1 := by
      simpa only [sub_eq_add_neg, norm_neg] using
        (IsUltrametricDist.norm_add_le_max (φ (X n)) (-φ (a n))).trans
          (max_le ih (by simpa using ha n))
    rw [← hs] at hb
    nlinarith [norm_nonneg (φ (X (n + 1)))]

private theorem integral_norm_finitePlace [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {x : K} (hx : IsIntegral ℤ x) : ‖NumberField.FinitePlace.embedding v x‖ ≤ 1 :=
  NumberField.FinitePlace.norm_le_one K v ⟨x, hx⟩

/-- The local criterion for algebraic integrality, in terms of the actual finite completions. -/
theorem isIntegral_of_finitePlace_norm_le_one [NumberField K] {x : K}
    (hx : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ‖NumberField.FinitePlace.embedding v x‖ ≤ 1) : IsIntegral ℤ x := by
  have hval (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
      v.valuation K x ≤ 1 := by
    have h := hx v
    rw [NumberField.FinitePlace.norm_embedding'] at h
    apply (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp
    exact_mod_cast h
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := NumberField.RingOfIntegers K) K x hval
  rw [← hy]
  exact NumberField.RingOfIntegers.isIntegral_coe y

/-- Common contracting values and an integral initial state keep all tails integral. -/
theorem isIntegral_tails_of_common_local_value [NumberField K] {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : ∀ n, IsIntegral ℤ (a n)) (hzero : IsIntegral ℤ (X 0))
    (hcommon : HasCommonLocalValue t a (X 0)) : ∀ n, IsIntegral ℤ (X n) := by
  intro n
  apply isIntegral_of_finitePlace_norm_le_one
  intro v
  by_cases hv : ‖NumberField.FinitePlace.embedding v t‖ < 1
  · exact norm_tails_le_one_of_contracting_ultrametric ht _ a X hstep
      (hcommon.nonarchimedean v hv) hv (fun j => integral_norm_finitePlace v (ha j)) n
  · exact norm_tails_le_one_of_noncontracting_ultrametric _ a X hstep (le_of_not_gt hv)
      (fun j => integral_norm_finitePlace v (ha j)) (integral_norm_finitePlace v hzero) n

/-- Hyperbolicity and coherence give a uniform bound at every archimedean embedding. -/
theorem archimedean_tails_bounded_of_common_local_value [NumberField K] {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hcommon : HasCommonLocalValue t a (X 0)) :
    ∃ B : ℝ, ∀ φ : K →+* ℂ, ∀ n, ‖φ (X n)‖ ≤ B := by
  classical
  have hlocal (φ : K →+* ℂ) : ∃ B : ℝ, ∀ n, ‖φ (X n)‖ ≤ B := by
    obtain ⟨C, hC⟩ := (ha.image (fun x => ‖φ x‖)).bddAbove
    have hC' (n : ℕ) : ‖φ (a n)‖ ≤ C := hC ⟨a n, ⟨n, rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne (hhyp φ) with hlt | hgt
    · exact ⟨C / (1 - ‖φ t‖), norm_tails_le_of_contracting ht φ a X hstep
        (hcommon.archimedean φ hlt) hlt hC'⟩
    · exact ⟨_, norm_tails_le_of_expanding φ a X hstep hgt hC'⟩
  choose B hB using hlocal
  refine ⟨Finset.univ.sup' Finset.univ_nonempty B, fun φ n => (hB φ n).trans ?_⟩
  exact Finset.le_sup' B (Finset.mem_univ φ)

/-- The integral-initial-state case of the common-value-to-finite-tails implication. -/
theorem finite_tails_of_common_local_value_integral_initial [NumberField K] {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hint : ∀ n, IsIntegral ℤ (a n))
    (hzero : IsIntegral ℤ (X 0)) (hcommon : HasCommonLocalValue t a (X 0)) :
    (Set.range X).Finite := by
  obtain ⟨B, hB⟩ := archimedean_tails_bounded_of_common_local_value ht hhyp a X hstep ha hcommon
  apply (NumberField.Embeddings.finite_of_norm_le K ℂ B).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨isIntegral_tails_of_common_local_value ht a X hstep hint hzero hcommon n, fun φ => hB φ n⟩

/-- Coherence is preserved when all digits and the common value are multiplied together. -/
theorem HasCommonLocalValue.mul [NumberField K] {t : K} {a : ℕ → K} {α : K}
    (h : HasCommonLocalValue t a α) (c : K) :
    HasCommonLocalValue t (fun n => c * a n) (c * α) := by
  constructor
  · intro φ ht
    simpa [map_mul, mul_assoc] using (h.archimedean φ ht).mul_left (φ c)
  · intro v ht
    simpa [map_mul, mul_assoc] using
      (h.nonarchimedean v ht).mul_left (NumberField.FinitePlace.embedding v c)

/-- Common local values give finite tails for any initial element of the number field.
An integer multiple clears its denominator before the integral local argument. -/
theorem finite_tails_of_common_local_value [NumberField K] {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hint : ∀ n, IsIntegral ℤ (a n))
    (hcommon : HasCommonLocalValue t a (X 0)) : (Set.range X).Finite := by
  have hαalg : IsAlgebraic ℤ (X 0) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (X 0))
  obtain ⟨c, hc, hcint⟩ := hαalg.exists_integral_multiple
  have hcK : (c : K) ≠ 0 := by exact_mod_cast hc
  have hscaled := finite_tails_of_common_local_value_integral_initial ht hhyp
    (fun n => (c : K) * a n) (fun n => (c : K) * X n)
    (fun n => by linear_combination (c : K) * hstep n)
    (by
      apply (ha.image (fun x => (c : K) * x)).subset
      rintro _ ⟨n, rfl⟩
      exact ⟨a n, ⟨n, rfl⟩, rfl⟩)
    (fun n => (isIntegral_intCast (R := ℤ) c).mul (hint n))
    (by simpa only [zsmul_eq_mul] using hcint) (hcommon.mul (c : K))
  apply hscaled.of_injOn (f := fun x => (c : K) * x)
  · rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · intro x _ y _ hxy
    exact mul_left_cancel₀ hcK hxy

/-- Theorem 4.1(2), finite tails from actual common sums in all contracting completions. -/
theorem algebraicTailState_range_finite [NumberField K] {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (a : ℕ → K) (α : K)
    (ha : (Set.range a).Finite) (hint : ∀ n, IsIntegral ℤ (a n))
    (hcommon : HasCommonLocalValue t a α) :
    (Set.range (algebraicTailState t a α)).Finite :=
  finite_tails_of_common_local_value ht hhyp a (algebraicTailState t a α)
    (algebraicTailState_step ht a α) ha hint hcommon

/-- The no-overlap direction of Theorem 4.1(2), with no finite-tail assumption. -/
theorem eventually_periodic_of_no_overlap_and_common_local_value [NumberField K] {t : K}
    (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (A : Finset K)
    (hA : ∀ x ∈ A, IsIntegral ℤ x) {a : ℕ → K} (ha : ∀ n, a n ∈ A)
    (hno : ¬ HasExactOverlapAt t A) {α : K} (hcommon : HasCommonLocalValue t a α) :
    EventuallyPeriodic a := by
  classical
  have hrange : (Set.range a).Finite := A.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact ha n)
  have htfinite := algebraicTailState_range_finite ht hhyp a α hrange (fun n => hA _ (ha n)) hcommon
  exact eventually_periodic_of_no_algebraic_overlap_and_finite_tails hno ha
    (fun n => htfinite.mem_toFinset.mpr ⟨n, rfl⟩) (algebraicTailState_block ht a α)

end LocalTails

section CarryEnumeration

/-- The rational carry vertices are an explicitly computable integer interval. -/
def rationalCarryVertices (P Q : ℕ) (A : Finset ℤ) : Finset ℤ :=
  Finset.Icc (-(diffBound P Q A : ℤ)) (diffBound P Q A : ℤ)

/-- Compute the complete finite edge list by testing digit differences. -/
def rationalCarryEdges (P Q : ℕ) (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (rationalCarryVertices P Q A ×ˢ rationalCarryVertices P Q A).filter
    (fun b => (P : ℤ) * b.1 - (Q : ℤ) * b.2 ∈ A.image₂ (fun u v => u - v) A)

/-- The computed edge list is sound and complete. -/
theorem mem_rationalCarryEdges_iff (P Q : ℕ) (A : Finset ℤ) (b b' : ℤ) :
    (b, b') ∈ rationalCarryEdges P Q A ↔
      b ∈ rationalCarryVertices P Q A ∧ b' ∈ rationalCarryVertices P Q A ∧
        OverlapEdge P Q A b b' := by
  simp only [rationalCarryEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_image₂]
  change (_ ∧ _) ∧ (∃ u ∈ A, ∃ v ∈ A, u - v = _) ↔ _ ∧ _ ∧
    (∃ u ∈ A, ∃ v ∈ A, _ = u - v)
  grind

/-- The finite enumeration contains exactly the vertices allowed by the rational carry bound. -/
theorem mem_rationalCarryVertices_iff {P Q : ℕ} (hQP : Q < P) (A : Finset ℤ) (b : ℤ) :
    b ∈ rationalCarryVertices P Q A ↔ |b| * ((P : ℤ) - Q) ≤ maxDiff A :=
  (overlap_vertex_iff_mem_Icc hQP A b).symm

/-- Enumerate all integer-coordinate vectors in a supplied executable presentation. -/
def algebraicCarryCandidates {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (e : (ι → ℤ) ≃ NumberField.RingOfIntegers K) (H : ι → ℕ) :
    Finset (NumberField.RingOfIntegers K) :=
  (Fintype.piFinset (fun i => Finset.Icc (-(H i : ℤ)) (H i : ℤ))).map e.toEmbedding

/-- Candidate enumeration is exact for the supplied integer coordinate bounds. -/
theorem mem_algebraicCarryCandidates_iff {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (e : (ι → ℤ) ≃ NumberField.RingOfIntegers K) (H : ι → ℕ)
    (x : NumberField.RingOfIntegers K) :
    x ∈ algebraicCarryCandidates e H ↔ ∀ i, |e.symm x i| ≤ (H i : ℤ) := by
  simp [algebraicCarryCandidates, abs_le]

/-- Filter a finite candidate list with an exact algebraic membership test. -/
def enumerateAlgebraicCarries {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (e : (ι → ℤ) ≃ NumberField.RingOfIntegers K) (H : ι → ℕ)
    (test : NumberField.RingOfIntegers K → Bool) : Finset (NumberField.RingOfIntegers K) :=
  (algebraicCarryCandidates e H).filter (fun x => test x = true)

/-- Effective enumeration for an executable integral-coordinate presentation,
a certified coordinate enclosure, and an exact membership test. -/
theorem enumerateAlgebraicCarries_correct {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (t : K) (Δ : (K →+* ℂ) → ℝ)
    (e : (ι → ℤ) ≃ NumberField.RingOfIntegers K) (H : ι → ℕ)
    (test : NumberField.RingOfIntegers K → Bool)
    (htest : ∀ x, test x = true ↔ (x : K) ∈ algebraicCarryBox t Δ)
    (hH : ∀ x : NumberField.RingOfIntegers K,
      (x : K) ∈ algebraicCarryBox t Δ → ∀ i, |e.symm x i| ≤ (H i : ℤ))
    (x : NumberField.RingOfIntegers K) :
    x ∈ enumerateAlgebraicCarries e H test ↔ (x : K) ∈ algebraicCarryBox t Δ := by
  rw [enumerateAlgebraicCarries, Finset.mem_filter, mem_algebraicCarryCandidates_iff, htest]
  exact ⟨And.right, fun hx => ⟨hH x hx, hx⟩⟩

end CarryEnumeration

section ElementaryCutLemmas

/-- Exact affine telescope (equation (2.2) in the paper), before any height estimates. -/
theorem powered_block_telescope {K : Type*} [Field K] (Y ξ U : ℕ → K)
    (hU : U 0 = 1)
    (hblock : ∀ j, U j * Y j - U (j + 1) * Y (j + 1) = (U j - U (j + 1)) * ξ j)
    (m : ℕ) :
    Y 0 - ξ 0 - ∑ j ∈ Finset.range m, (ξ (j + 1) - ξ j) * U (j + 1) =
      U (m + 1) * (Y (m + 1) - ξ m) := by
  induction m with
  | zero =>
    have h := hblock 0
    rw [hU, one_mul] at h
    simp only [Finset.sum_range_zero, sub_zero, zero_add]
    linear_combination h
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih + hblock (m + 1)

/-- The clock lower bound confines every surviving term to a uniformly bounded cut window. -/
theorem bounded_distance_from_cut {c A W lm lj : ℝ} (hc : 0 < c) {m j : ℕ}
    (hclock : c * ((m - j : ℕ) : ℝ) - A ≤ lm - lj)
    (hwidth : lm - lj ≤ W) : m - j ≤ ⌈(W + A) / c⌉₊ := by
  have hb : ((m - j : ℕ) : ℝ) ≤ (W + A) / c :=
    (le_div_iff₀ hc).mpr (by nlinarith)
  exact_mod_cast hb.trans (Nat.le_ceil ((W + A) / c))

/-- A contracting embedding rules out all positive-order roots of unity. -/
theorem pow_ne_one_of_contracting_embedding {K F : Type*} [Field K] [NormedField F]
    {t : K} (φ : K →+* F) (ht : ‖φ t‖ < 1) {m : ℕ} (hm : 0 < m) : t ^ m ≠ 1 := by
  intro h
  have hh := congrArg (fun x => ‖φ x‖) h
  simp only [map_pow, norm_pow, map_one, norm_one] at hh
  exact (pow_lt_one₀ (norm_nonneg _) ht hm.ne').ne hh

end ElementaryCutLemmas

section ConditionalDichotomies

open Filter
open scoped Topology

/-- Failure of the full complexity limit, the finite-lower-linear-complexity alternative. -/
def FiniteLowerLinearComplexity {α : Type*} (a : ℕ → α) : Prop :=
  ¬ Tendsto (fun n : ℕ => (factorComplexity a n : ℝ) / n) atTop atTop

/-- A global linear complexity bound implies finite lower linear complexity. -/
theorem finiteLowerLinearComplexity_of_linear_bound {α : Type*} (a : ℕ → α) {C D : ℕ}
    (hbound : ∀ n, factorComplexity a n ≤ C * n + D) : FiniteLowerLinearComplexity a := by
  intro hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hlim) ((C : ℝ) + D + 1))
  let n := max N 1
  have hn : 1 ≤ n := le_max_right _ _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hupper : (factorComplexity a n : ℝ) / n ≤ (C : ℝ) + D := by
    apply (div_le_iff₀ hn0).mpr
    have hnat : factorComplexity a n ≤ (C + D) * n := by
      have hD : D ≤ D * n := Nat.le_mul_of_pos_right D hn
      nlinarith [hbound n]
    exact_mod_cast hnat
  have hlower := hN n (le_max_left _ _)
  linarith

/-- Explicit conditional interface for the coherence consequence of the paper's
Subspace-Theorem argument. This structure is an input, not an axiom declaration
or a claimed formalization of the Subspace Theorem itself. -/
structure SubspaceCoherenceInput (K F : Type*) [Field K] [NumberField K]
    [NormedField F] [CompleteSpace F] [Algebra K F] : Prop where
  coherent : ∀ (t : K) (_ : t ≠ 0) (A : Finset K) (a : ℕ → K),
    (∀ n, a n ∈ A) → FiniteLowerLinearComplexity a →
    ‖algebraMap K F t‖ < 1 → ∀ z : F,
    HasSum (fun j : ℕ => algebraMap K F (a j) * (algebraMap K F t) ^ j) z →
    IsAlgebraic K z → ∃ α : K, HasCommonLocalValue t a α ∧ algebraMap K F α = z

/-- Theorem 4.1(3), conditional on the explicitly supplied coherence input,
at any chosen contracting place. All finite-tail arithmetic is proved above. -/
theorem no_overlap_iff_low_complexity_transcendence {K F : Type*}
    [Field K] [NumberField K] [NormedField F] [CompleteSpace F] [Algebra K F]
    (H : SubspaceCoherenceInput K F) {t : K} (ht : t ≠ 0)
    (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1) (A : Finset K)
    (hA : ∀ x ∈ A, IsIntegral ℤ x) (hcontract : ‖algebraMap K F t‖ < 1) :
    (¬ HasExactOverlapAt t A) ↔
      ∀ a : ℕ → K, (∀ n, a n ∈ A) → ¬ EventuallyPeriodic a →
        FiniteLowerLinearComplexity a → ∀ z : F,
        HasSum (fun j : ℕ => algebraMap K F (a j) * (algebraMap K F t) ^ j) z →
        Transcendental K z := by
  constructor
  · intro hno a ha haper hlow z hsum halg
    obtain ⟨α, hcommon, _⟩ := H.coherent t ht A a ha hlow hcontract z hsum halg
    exact haper (eventually_periodic_of_no_overlap_and_common_local_value ht hhyp A hA ha hno hcommon)
  · intro hproperty hoverlap
    obtain ⟨a, α, ha, haper, ⟨C, D, hlinear⟩, hsum⟩ :=
      exists_aperiodic_linear_complexity_common_value_of_algebraic_overlap hoverlap
    exact hproperty a ha haper (finiteLowerLinearComplexity_of_linear_bound a hlinear)
      (algebraMap K F α) (hsum F (algebraMap K F) hcontract) (isAlgebraic_algebraMap α)

/-- The polynomial separation input used by the greedy part of the paper.
No algebraic or Subspace-Theorem conclusion is silently assumed. -/
structure GreedyPolynomialSeparation (β x : ℝ) where
  constant : ℝ
  exponent : ℝ
  constant_pos : 0 < constant
  separated : ∀ M i j : ℕ, 1 ≤ i → i < j → j ≤ M + 1 →
    greedyState β x i ≠ greedyState β x j →
    constant * ((M : ℝ) + 2) ^ (-exponent) ≤ |greedyState β x i - greedyState β x j|

/-- The exact eventual-periodicity/complexity-limit dichotomy from polynomial separation. -/
theorem greedy_dichotomy_of_polynomial_separation {β x : ℝ} (hβ : 1 < β)
    (H : GreedyPolynomialSeparation β x) :
    EventuallyPeriodic (greedyDigit β x) ∨
      Tendsto (fun n : ℕ => (factorComplexity (greedyDigit β x) n : ℝ) / n) atTop atTop := by
  by_cases hp : EventuallyPeriodic (greedyDigit β x)
  · exact Or.inl hp
  · exact Or.inr (greedy_real_complexity_tendsto_infty_of_height_lower
      hβ hp H.constant_pos H.separated)

end ConditionalDichotomies

section LogarithmicTailHeight

open Filter Height
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

private theorem norm_tails_le_of_neutral (φ : K →+* ℂ) {t : K} (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n) (hunit : ‖φ t‖ = 1)
    {B : ℝ} (hB : ∀ n, ‖φ (a n)‖ ≤ B) :
    ∀ n, ‖φ (X n)‖ ≤ ‖φ (X 0)‖ + n * B := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := congrArg (fun x => ‖φ x‖) (hstep n)
    simp only [map_mul, norm_mul, hunit, one_mul, map_sub] at hs
    have hb := (norm_sub_le (φ (X n)) (φ (a n))).trans (add_le_add ih (hB n))
    rw [← hs] at hb
    push_cast
    linarith

/-- Without hyperbolicity, neutral embeddings permit at most linear tail growth. -/
theorem archimedean_tails_linear_bound_of_common_local_value {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hcommon : HasCommonLocalValue t a (X 0)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ φ : K →+* ℂ, ∀ n, ‖φ (X n)‖ ≤ C * ((n : ℝ) + 1) := by
  classical
  have hlocal (φ : K →+* ℂ) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ n, ‖φ (X n)‖ ≤ C * ((n : ℝ) + 1) := by
    obtain ⟨B, hB⟩ := (ha.image (fun x => ‖φ x‖)).bddAbove
    have hB' (n : ℕ) : ‖φ (a n)‖ ≤ B := hB ⟨a n, ⟨n, rfl⟩, rfl⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
    rcases lt_trichotomy ‖φ t‖ 1 with hlt | heq | hgt
    · let C := max (B / (1 - ‖φ t‖)) 1
      refine ⟨C, le_max_right _ _, fun n => ?_⟩
      have h := norm_tails_le_of_contracting ht φ a X hstep (hcommon.archimedean φ hlt) hlt hB' n
      have hBC : B / (1 - ‖φ t‖) ≤ C := le_max_left _ _
      have hC0 : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · let C := max (‖φ (X 0)‖ + B) 1
      refine ⟨C, le_max_right _ _, fun n => ?_⟩
      have h := norm_tails_le_of_neutral φ a X hstep heq hB' n
      have hC : ‖φ (X 0)‖ + B ≤ C := le_max_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg (φ (X 0))]
    · let C := max (max ‖φ (X 0)‖ (B / (‖φ t‖ - 1))) 1
      refine ⟨C, le_max_right _ _, fun n => ?_⟩
      have h := norm_tails_le_of_expanding φ a X hstep hgt hB' n
      have hBC : max ‖φ (X 0)‖ (B / (‖φ t‖ - 1)) ≤ C := le_max_left _ _
      have hC0 : 0 ≤ C := zero_le_one.trans (le_max_right _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  choose C hC hbound using hlocal
  let B := max (Finset.univ.sup' Finset.univ_nonempty C) 1
  refine ⟨B, le_max_right _ _, fun φ n => (hbound φ n).trans ?_⟩
  apply mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Finset.le_sup' C (Finset.mem_univ φ)).trans (le_max_left _ _)

private theorem logHeight_integral_le_of_embedding_bound {x : K} (hx : IsIntegral ℤ x)
    {B : ℝ} (hB : 1 ≤ B) (hbound : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B) :
    logHeight₁ x ≤ (totalWeight K : ℝ) * Real.log B := by
  classical
  have hfin (v : NumberField.FinitePlace K) : max (v x) 1 = 1 := by
    apply max_eq_right
    rw [← NumberField.FinitePlace.norm_embedding_eq]
    exact integral_norm_finitePlace _ hx
  have hmul : mulHeight₁ x ≤ B ^ totalWeight K := by
    rw [NumberField.mulHeight₁_eq, finprod_congr hfin, finprod_one, mul_one]
    rw [NumberField.totalWeight_eq_sum_mult, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀
    · intro v _; positivity
    · intro v _
      apply pow_le_pow_left₀ (by positivity)
      apply max_le _ hB
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      exact hbound _
  have hlog := Real.log_le_log (mulHeight₁_pos x) hmul
  simpa only [← logHeight₁_eq_log_mulHeight₁, Real.log_pow] using hlog

/-- The elementary `(2) → (3)` height estimate for a common value in the base field,
first with integral initial state. Mathlib's unnormalized logarithmic height is used;
normalizing by the fixed field degree only changes the constants. -/
theorem logarithmic_tail_height_integral_initial {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hint : ∀ n, IsIntegral ℤ (a n))
    (hzero : IsIntegral ℤ (X 0)) (hcommon : HasCommonLocalValue t a (X 0)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ n, logHeight₁ (X n) ≤ A + B * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, hbound⟩ := archimedean_tails_linear_bound_of_common_local_value ht a X hstep ha hcommon
  refine ⟨(totalWeight K : ℝ) * Real.log C, totalWeight K,
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hC), Nat.cast_nonneg _, fun n => ?_⟩
  have hCn : 1 ≤ C * ((n : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := logHeight_integral_le_of_embedding_bound
    (isIntegral_tails_of_common_local_value ht a X hstep hint hzero hcommon n) hCn (fun φ => hbound φ n)
  have hn : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by linarith : C ≠ 0) (by positivity)] at h
  nlinarith [Nat.cast_nonneg (α := ℝ) (totalWeight K)]

/-- The elementary common-value-to-logarithmic-height bound, with denominators cleared. -/
theorem logarithmic_tail_height_of_common_local_value {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite)
    (hcommon : HasCommonLocalValue t a (X 0)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ n, logHeight₁ (X n) ≤ A + B * Real.log ((n : ℝ) + 2) := by
  classical
  let : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)⟩
  obtain ⟨c, hc, hcint⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (insert (X 0) ha.toFinset)
  have hcK : (c : K) ≠ 0 := by exact_mod_cast hc
  have hscaled := logarithmic_tail_height_integral_initial ht
    (fun n => (c : K) * a n) (fun n => (c : K) * X n)
    (fun n => by linear_combination (c : K) * hstep n)
    (by
      apply (ha.image (fun x => (c : K) * x)).subset
      rintro _ ⟨n, rfl⟩
      exact ⟨a n, ⟨n, rfl⟩, rfl⟩)
    (fun n => by
      simpa only [zsmul_eq_mul] using hcint (a n)
        (Finset.mem_insert_of_mem (ha.mem_toFinset.mpr ⟨n, rfl⟩)))
    (by simpa only [zsmul_eq_mul] using hcint (X 0) (Finset.mem_insert_self _ _))
    (hcommon.mul (c : K))
  obtain ⟨A, B, hA, hB, hbound⟩ := hscaled
  refine ⟨A + logHeight₁ (c : K), B, add_nonneg hA (zero_le_logHeight₁ _), hB, fun n => ?_⟩
  have h := logHeight₁_mul_le ((c : K)⁻¹) ((c : K) * X n)
  rw [inv_mul_cancel_left₀ hcK, logHeight₁_inv] at h
  linarith [hbound n]

/-- The analytic `(3) → (1)` implication; in fact the whole height quotient tends to zero. -/
theorem tendsto_div_nat_zero_of_logarithmic_bound {H : ℕ → ℝ} (hH : ∀ n, 0 ≤ H n)
    {A B : ℝ} (hbound : ∀ n, H n ≤ A + B * Real.log ((n : ℝ) + 2)) :
    Tendsto (fun n : ℕ => H n / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hfac : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / n) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (2 : ℝ)).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hlog' : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) := by
    have heq (n : ℕ) : Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) *
        (((n : ℝ) + 2) / n) = Real.log ((n : ℝ) + 2) / n :=
      div_mul_div_cancel₀ (by positivity)
    simpa only [heq, zero_mul] using hlog.mul hfac
  have hup : Tendsto (fun n : ℕ => A / n + B * (Real.log ((n : ℝ) + 2) / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat A).add (hlog'.const_mul B)
  apply squeeze_zero (fun n => div_nonneg (hH n) (Nat.cast_nonneg n)) ?_ hup
  intro n
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hbound n) (Nat.cast_nonneg n)

/-- Common local values imply a sublinear height quotient, without any Subspace-Theorem input. -/
theorem common_local_value_sublinear_tail_height {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hcommon : HasCommonLocalValue t a (X 0)) :
    Tendsto (fun n : ℕ => logHeight₁ (X n) / n) atTop (𝓝 0) := by
  obtain ⟨A, B, _, _, hbound⟩ := logarithmic_tail_height_of_common_local_value ht a X hstep ha hcommon
  exact tendsto_div_nat_zero_of_logarithmic_bound (fun n => zero_le_logHeight₁ (X n)) hbound

/-- The `O(log(n+2))` assertion, with the finite-alphabet denominator clearing included. -/
theorem common_local_value_logarithmic_tail_height {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (hcommon : HasCommonLocalValue t a (X 0)) :
    (fun n : ℕ => logHeight₁ (X n)) =O[atTop] (fun n : ℕ => Real.log ((n : ℝ) + 2)) := by
  obtain ⟨A, B, hA, _, hbound⟩ := logarithmic_tail_height_of_common_local_value ht a X hstep ha hcommon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (A / Real.log 2 + B)
  apply Eventually.of_forall
  intro n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_logHeight₁ _),
    abs_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
  have hn : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA' : A ≤ A / Real.log 2 * Real.log ((n : ℝ) + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hn (div_nonneg hA hlog2.le)
    rwa [div_mul_cancel₀ A hlog2.ne'] at hmul
  nlinarith [hbound n]

end LogarithmicTailHeight

section HeightLocalSeparation

open Filter Height
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

private theorem infinitePlace_le_mulHeight (v : NumberField.InfinitePlace K) (x : K) :
    v x ≤ mulHeight₁ x := by
  classical
  let f (w : NumberField.InfinitePlace K) : ℝ := max (w x) 1 ^ w.mult
  have hf (w : NumberField.InfinitePlace K) : 1 ≤ f w := one_le_pow₀ (le_max_right _ _)
  have hv : v x ≤ f v := by
    apply (le_max_left (v x) 1).trans
    exact le_self_pow₀ (le_max_right _ _) v.mult_ne_zero
  have hp : f v ≤ ∏ w : NumberField.InfinitePlace K, f w := by
    have h := Finset.le_prod_max_one (Finset.mem_univ v) f
    simpa only [max_eq_left (hf _)] using h
  rw [NumberField.mulHeight₁_eq]
  exact (hv.trans hp).trans (le_mul_of_one_le_right (by positivity)
    (one_le_finprod (fun _ => le_max_right _ _)))

private theorem finitePlace_le_mulHeight (v : NumberField.FinitePlace K) (x : K) :
    v x ≤ mulHeight₁ x := by
  classical
  let f (w : NumberField.FinitePlace K) : ℝ := max (w x) 1
  have hf : f.HasFiniteMulSupport := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f, Function.HasFiniteMulSupport]
    · have := NumberField.FinitePlace.hasFiniteMulSupport hx
      fun_prop
  let g (w : NumberField.FinitePlace K) : ℝ := if w = v then f v else 1
  have hsub : Function.mulSupport g ⊆ ({v} : Set (NumberField.FinitePlace K)) := by
    intro w hw
    by_contra hne
    have hwne : w ≠ v := by simpa only [Set.mem_singleton_iff] using hne
    exact hw (by simp [g, hwne])
  have hg : g.HasFiniteMulSupport := (Set.finite_singleton v).subset hsub
  have hprod : (∏ᶠ w, g w) = f v := by
    rw [finprod_eq_finsetProd_of_mulSupport_subset g (s := {v}) (by simpa using hsub)]
    simp [g]
  have hp : f v ≤ ∏ᶠ w, f w := by
    have h := finprod_le_finprod₀ hg (fun w => by dsimp [g, f]; positivity) hf (fun w => ?_)
    · simpa only [hprod] using h
    · dsimp [g]
      split_ifs with h
      · subst w; rfl
      · exact le_max_right _ _
  rw [NumberField.mulHeight₁_eq]
  exact ((le_max_left (v x) 1).trans hp).trans (le_mul_of_one_le_left
    (finprod_nonneg (fun w => zero_le_one.trans (le_max_right (w x) 1))) (Finset.one_le_prod₀ (fun _ _ => one_le_pow₀ (le_max_right _ _))))

/-- The actual archimedean embedding is bounded by the multiplicative height. -/
theorem embedding_norm_le_mulHeight (φ : K →+* ℂ) (x : K) : ‖φ x‖ ≤ mulHeight₁ x :=
  infinitePlace_le_mulHeight (NumberField.InfinitePlace.mk φ) x

/-- The actual finite completion embedding is bounded by the multiplicative height. -/
theorem finite_embedding_norm_le_mulHeight
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : K) :
    ‖NumberField.FinitePlace.embedding v x‖ ≤ mulHeight₁ x := by
  simpa only [NumberField.FinitePlace.mk_apply] using finitePlace_le_mulHeight (NumberField.FinitePlace.mk v) x

/-- Sublinear height along a subsequence kills the normalized remainders
at any contracting norm bounded by the field height. -/
theorem normalized_remainders_tendsto_zero {F : Type*} [NormedField F]
    {t : K} (ht : t ≠ 0) (φ : K →+* F) (hcontract : ‖φ t‖ < 1) (X : ℕ → K)
    (hcontrol : ∀ x : K, ‖φ x‖ ≤ mulHeight₁ x) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => φ (t ^ u n * X (u n))) atTop (𝓝 0) := by
  have hr0 : 0 < ‖φ t‖ := norm_pos_iff.mpr (by simpa using φ.injective.ne ht)
  let c := -Real.log ‖φ t‖ / 2
  have hc : 0 < c := by dsimp [c]; linarith [Real.log_neg hr0 hcontract]
  have hq : Real.exp (Real.log ‖φ t‖ + c) < 1 := by
    rw [Real.exp_lt_one_iff]
    dsimp [c]
    linarith [Real.log_neg hr0 hcontract]
  have hgeom : Tendsto (fun n : ℕ => (Real.exp (Real.log ‖φ t‖ + c)) ^ u n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq).comp hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hgeom
  filter_upwards [(tendsto_order.1 hheight).2 c hc, hu.eventually (eventually_gt_atTop 0)] with n hn hn0
  have hnR : (0 : ℝ) < u n := by exact_mod_cast hn0
  have hb : logHeight₁ (X (u n)) ≤ c * (u n : ℝ) := ((div_lt_iff₀ hnR).mp hn).le
  have heq : ‖φ t‖ ^ u n * mulHeight₁ (X (u n)) =
      Real.exp ((u n : ℝ) * Real.log ‖φ t‖ + logHeight₁ (X (u n))) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hr0, logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (mulHeight₁_pos _)]
  calc
    ‖φ (t ^ u n * X (u n))‖ = ‖φ t‖ ^ u n * ‖φ (X (u n))‖ := by simp
    _ ≤ ‖φ t‖ ^ u n * mulHeight₁ (X (u n)) :=
      mul_le_mul_of_nonneg_left (hcontrol _) (pow_nonneg (norm_nonneg _) _)
    _ = _ := heq
    _ ≤ Real.exp ((u n : ℝ) * (Real.log ‖φ t‖ + c)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = (Real.exp (Real.log ‖φ t‖ + c)) ^ u n := Real.exp_nat_mul _ _

omit [NumberField K] in
/-- The finite-prefix remainder identity for any sequence satisfying the tail recurrence. -/
theorem tail_recurrence_identity {t : K} (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n) (n : ℕ) :
    t ^ n * X n = X 0 - ∑ j ∈ Finset.range n, a j * t ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, hstep, mul_sub, ih, Finset.sum_range_succ]
    ring

/-- Sublinear tail height along any cofinal subsequence forces the actual local sum
at a contracting embedding to equal the initial state. -/
theorem hasSum_of_sublinear_tail_height {F : Type*} [NormedField F] [CompleteSpace F]
    {t : K} (ht : t ≠ 0) (φ : K →+* F) (hcontract : ‖φ t‖ < 1) (a X : ℕ → K)
    (hstep : ∀ n, t * X (n + 1) = X n - a n) (ha : (Set.range a).Finite)
    (hcontrol : ∀ x : K, ‖φ x‖ ≤ mulHeight₁ x) (u : ℕ → ℕ)
    (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    HasSum (fun j : ℕ => φ (a j) * (φ t) ^ j) (φ (X 0)) := by
  obtain ⟨B, hB⟩ := (ha.image (fun x => ‖φ x‖)).bddAbove
  have hB' (n : ℕ) : ‖φ (a n)‖ ≤ B := hB ⟨a n, ⟨n, rfl⟩, rfl⟩
  have hs : Summable (fun j : ℕ => φ (a j) * (φ t) ^ j) := by
    apply ((hasSum_geometric_of_lt_one (norm_nonneg (φ t)) hcontract).mul_left B).summable.of_norm_bounded
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hB' n) (pow_nonneg (norm_nonneg _) n)
  have hrem := normalized_remainders_tendsto_zero ht φ hcontract X hcontrol u hu hheight
  have hprefix := (tendsto_const_nhds (x := φ (X 0))).sub (hs.hasSum.tendsto_sum_nat.comp hu)
  have heq (n : ℕ) : φ (t ^ u n * X (u n)) =
      φ (X 0) - ∑ j ∈ Finset.range (u n), φ (a j) * (φ t) ^ j := by
    rw [tail_recurrence_identity a X hstep]
    simp
  have hzero : φ (X 0) - ∑' j : ℕ, φ (a j) * (φ t) ^ j = 0 :=
    tendsto_nhds_unique hprefix (by simpa only [heq, Function.comp_apply] using hrem)
  rw [sub_eq_zero] at hzero
  exact hzero ▸ hs.hasSum

/-- The base-field coherence implication: no contracting place can disagree with
an initial state in `K` if the tail height is sublinear along a subsequence. -/
theorem common_local_value_of_sublinear_tail_height {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    HasCommonLocalValue t a (X 0) := by
  constructor
  · intro φ hφ
    exact hasSum_of_sublinear_tail_height ht φ hφ a X hstep ha
      (embedding_norm_le_mulHeight φ) u hu hheight
  · intro v hv
    exact hasSum_of_sublinear_tail_height ht _ hv a X hstep ha
      (finite_embedding_norm_le_mulHeight v) u hu hheight

/-- Elementary three-way tail-height equivalence when the initial value lies in `K`.
The first condition uses the explicit cofinal-subsequence form of sublinear height. -/
theorem base_field_tail_height_equivalence {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) :
    ((∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) ↔
      HasCommonLocalValue t a (X 0)) ∧
    (HasCommonLocalValue t a (X 0) ↔
      (fun n : ℕ => logHeight₁ (X n)) =O[atTop] (fun n : ℕ => Real.log ((n : ℝ) + 2))) := by
  constructor
  · constructor
    · rintro ⟨u, hu, hh⟩
      exact common_local_value_of_sublinear_tail_height ht a X hstep ha u hu hh
    · intro h
      exact ⟨id, tendsto_id, common_local_value_sublinear_tail_height ht a X hstep ha h⟩
  · constructor
    · exact common_local_value_logarithmic_tail_height ht a X hstep ha
    · intro h
      obtain ⟨C, hC⟩ := h.bound
      have hbound : ∀ᶠ n : ℕ in atTop,
          logHeight₁ (X n) ≤ C * Real.log ((n : ℝ) + 2) := by
        filter_upwards [hC] with n hn
        have hnlog : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
        simpa only [Real.norm_eq_abs, abs_of_nonneg (zero_le_logHeight₁ _),
          abs_of_nonneg hnlog] using hn
      have hsub : Tendsto (fun n : ℕ => logHeight₁ (X n) / n) atTop (𝓝 0) := by
        have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / n) atTop (𝓝 0) :=
          tendsto_div_nat_zero_of_logarithmic_bound
            (fun n => Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            (A := 0) (B := 1) (fun n => by simp)
        apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg
          (zero_le_logHeight₁ _) (Nat.cast_nonneg n))) ?_ (by simpa using hlog.const_mul C)
        filter_upwards [hbound] with n hn
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hn (Nat.cast_nonneg n)
      exact common_local_value_of_sublinear_tail_height ht a X hstep ha id tendsto_id hsub

/-- The Galois descent step of `(1) → (2)` at an archimedean contracting place.
The tail height is measured in the given finite Galois number field. -/
theorem galois_descent_of_sublinear_tail_height {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite) (φ : L →+* ℂ) (hcontract : ‖φ (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => φ (algebraMap K L (a j)) *
      (φ (algebraMap K L t)) ^ j) (φ (X 0))) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    X 0 ∈ Set.range (algebraMap K L) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (X 0)).mpr
  intro g
  let ψ : L →+* ℂ := φ.comp g.toRingHom
  have htL : algebraMap K L t ≠ 0 := by simpa using (algebraMap K L).injective.ne ht
  have hψ : ‖ψ (algebraMap K L t)‖ < 1 := by simpa [ψ] using hcontract
  have hrange : (Set.range (fun n => algebraMap K L (a n))).Finite := by
    apply (ha.image (algebraMap K L)).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨a n, ⟨n, rfl⟩, rfl⟩
  have hg := hasSum_of_sublinear_tail_height htL ψ hψ
    (fun n => algebraMap K L (a n)) X hstep hrange
    (embedding_norm_le_mulHeight ψ) u hu hheight
  have heq : φ (g (X 0)) = φ (X 0) := by
    have hg' : HasSum (fun j : ℕ => φ (algebraMap K L (a j)) *
        (φ (algebraMap K L t)) ^ j) (φ (g (X 0))) := by simpa [ψ] using hg
    exact hg'.unique hs
  exact φ.injective heq

end HeightLocalSeparation

section ShortFirstReturns

/-- A period of the first full period block propagates through the whole word
when it divides that block length. -/
theorem period_of_prefix_period_divisor {α : Type*} {w : List α} {p g : ℕ}
    (hp : 0 < p) (hg : 0 < g) (hplen : p ≤ w.length) (hdiv : g ∣ p)
    (hperiod : w.HasPeriod p) (hprefix : (w.take p).HasPeriod g) : w.HasPeriod g := by
  rw [List.hasPeriod_iff_forall_getElem?_mod]
  intro i hi
  have himodp : i % p < p := Nat.mod_lt _ hp
  have himodg : i % g < p := (Nat.mod_lt _ hg).trans_le (Nat.le_of_dvd hp hdiv)
  calc
    w[i]? = w[i % p]? := (hperiod.getElem?_mod p i w hi).symm
    _ = (w.take p)[i % p]? := (List.getElem?_take_of_lt himodp).symm
    _ = (w.take p)[(i % p) % g]? :=
      (hprefix.getElem?_mod g (i % p) (w.take p) (by simpa [List.length_take, min_eq_left hplen])).symm
    _ = w[i % g]? := by rw [Nat.mod_mod_of_dvd i hdiv, List.getElem?_take_of_lt himodg]

/-- If the prefix has a dividing period, minimality of the first return forces equality. -/
theorem first_return_eq_dividing_period {α : Type*} {w : List α} {q p g : ℕ}
    (hp : 0 < p) (hg : 0 < g) (hpq : p ≤ q) (hlen : q + p ≤ w.length)
    (hdiv : g ∣ p) (hperiod : w.HasPeriod p) (hprefix : (w.take q).HasPeriod g)
    (hfirst : ∀ s, 0 < s → s < p → (w.drop s).take q ≠ w.take q) : p = g := by
  have hgp : g ≤ p := Nat.le_of_dvd hp hdiv
  have hsmall : (w.take p).HasPeriod g := by
    have h := hprefix.infix (List.take_prefix p (w.take q)).isInfix
    simpa only [List.take_take, min_eq_left hpq] using h
  have hgperiod := period_of_prefix_period_divisor hp hg (by omega) hdiv hperiod hsmall
  have hreturn : (w.drop g).take q = w.take q := by
    apply ((hgperiod.drop_prefix g).take q).eq_of_length
    simp only [List.length_take, List.length_drop]
    rw [min_eq_left (by omega : q ≤ w.length - g), min_eq_left (by omega : q ≤ w.length)]
  have hpg : p ≤ g := by
    by_contra! h
    exact hfirst g hg h hreturn
  exact le_antisymm hpg hgp

/-- The Fine--Wilf first-return uniqueness step in the powered-block decomposition.
Two occurrences of one length-`q` factor cannot have different short first-return lengths. -/
theorem short_first_return_lengths_unique {α : Type*} {w₁ w₂ : List α} {q p r : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hshort : p + r ≤ q)
    (hlen₁ : q + p ≤ w₁.length) (hlen₂ : q + r ≤ w₂.length)
    (hprefix : w₁.take q = w₂.take q) (hper₁ : w₁.HasPeriod p) (hper₂ : w₂.HasPeriod r)
    (hfirst₁ : ∀ s, 0 < s → s < p → (w₁.drop s).take q ≠ w₁.take q)
    (hfirst₂ : ∀ s, 0 < s → s < r → (w₂.drop s).take q ≠ w₂.take q) : p = r := by
  have hpV := hper₁.infix (List.take_prefix q w₁).isInfix
  have hrV : (w₁.take q).HasPeriod r := by
    rw [hprefix]
    exact hper₂.infix (List.take_prefix q w₂).isInfix
  have hg : 0 < p.gcd r := Nat.gcd_pos_of_pos_left r hp
  have hgV : (w₁.take q).HasPeriod (p.gcd r) := hpV.gcd hrV (by
    rw [List.length_take, min_eq_left (by omega : q ≤ w₁.length)]
    omega)
  have hp' := first_return_eq_dividing_period hp hg (by omega) hlen₁
    (Nat.gcd_dvd_left p r) hper₁ hgV hfirst₁
  have hr' := first_return_eq_dividing_period hr hg (by omega) hlen₂
    (Nat.gcd_dvd_right p r) hper₂ (by rw [← hprefix]; exact hgV) hfirst₂
  exact hp'.trans hr'.symm

end ShortFirstReturns

section PackagedCarryDichotomy

/-- The unconditional hyperbolic overlap/common-value equivalence in Theorem 4.1(2).
The overlap witness has a global linear factor-complexity bound. -/
theorem hyperbolic_overlap_iff_aperiodic_common_value {K : Type*} [Field K] [NumberField K]
    {t : K} (ht : t ≠ 0) (hhyp : ∀ φ : K →+* ℂ, ‖φ t‖ ≠ 1)
    (A : Finset K) (hA : ∀ x ∈ A, IsIntegral ℤ x) :
    HasExactOverlapAt t A ↔
      ∃ (a : ℕ → K) (α : K), (∀ n, a n ∈ A) ∧ ¬ EventuallyPeriodic a ∧
        (∃ C D : ℕ, ∀ n, factorComplexity a n ≤ C * n + D) ∧ HasCommonLocalValue t a α := by
  constructor
  · rintro ⟨m, hm, U, V, hU, hV, hUV, hval⟩
    let a := algebraicBlockCode hm U V powTwoWord
    have ha (n : ℕ) : a n ∈ A := by
      dsimp [a, algebraicBlockCode]
      split
      · exact hU _
      · exact hV _
    refine ⟨a, wordValAt t U / (1 - t ^ m), ha,
      not_eventuallyPeriodic_algebraicBlockCode hm hUV powTwoWord_not_eventuallyPeriodic,
      ⟨3 * m, 4 * m, fun n => ?_⟩, ?_⟩
    · calc
        factorComplexity a n ≤ m * factorComplexity powTwoWord (n + 1) :=
          factorComplexity_algebraicBlockCode_le hm U V powTwoWord n
        _ ≤ m * (3 * (n + 1) + 1) :=
          Nat.mul_le_mul_left m (powTwoWord_factorComplexity_le (n + 1) (by omega))
        _ = 3 * m * n + 4 * m := by ring
    · constructor
      · intro φ hφ
        exact hasSum_algebraicBlockCode φ hφ hm hval ha
      · intro v hv
        exact hasSum_algebraicBlockCode (NumberField.FinitePlace.embedding v) hv hm hval ha
  · rintro ⟨a, α, ha, haper, _, hcommon⟩
    by_contra hno
    exact haper (eventually_periodic_of_no_overlap_and_common_local_value ht hhyp A hA ha hno hcommon)

/-- The neutral-conjugate theorem in the reciprocal-base convention `t = β⁻¹`. -/
theorem neutral_beta_pair_languages_nonregular {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) {β : K} (hβ : ‖φ β‖ = 1) :
    ∃ M : ℕ,
      ¬ (carryLanguage β⁻¹
        (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val)).IsRegular ∧
      ¬ (distinctCarryLanguage β⁻¹
        (fun a : Fin (M + 1) × Fin (M + 1) => (a.1.val : K) - a.2.val)).IsRegular := by
  apply neutral_conjugate_pair_languages_nonregular φ
  simp [hβ]

end PackagedCarryDichotomy

section LiminfCoherence

open Filter Height
open scoped Topology ENNReal

variable {K : Type*} [Field K] [NumberField K]

/-- The liminf-zero formulation, in the nonnegative extended reals to avoid the
junk real-valued liminf of a sequence diverging to infinity. -/
theorem common_local_value_of_liminf_height_zero {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite)
    (hzero : liminf (fun n : ℕ => ENNReal.ofReal (logHeight₁ (X n) / n)) atTop = 0) :
    HasCommonLocalValue t a (X 0) := by
  obtain ⟨u, hh, hu⟩ := exists_seq_tendsto_liminf
    (u := fun n : ℕ => ENNReal.ofReal (logHeight₁ (X n) / n)) (f := atTop)
  rw [hzero] at hh
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hh
  have heq (n : ℕ) : (ENNReal.ofReal (logHeight₁ (X (u n)) / u n)).toReal =
      logHeight₁ (X (u n)) / u n :=
    ENNReal.toReal_ofReal (div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _))
  apply common_local_value_of_sublinear_tail_height ht a X hstep ha u hu
  simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using hreal

/-- The liminf-zero/common-value equivalence for a value in the base number field. -/
theorem base_field_coherence_iff_liminf_height_zero {t : K} (ht : t ≠ 0)
    (a X : ℕ → K) (hstep : ∀ n, t * X (n + 1) = X n - a n)
    (ha : (Set.range a).Finite) :
    HasCommonLocalValue t a (X 0) ↔
      liminf (fun n : ℕ => ENNReal.ofReal (logHeight₁ (X n) / n)) atTop = 0 := by
  constructor
  · intro hcommon
    have hreal := common_local_value_sublinear_tail_height ht a X hstep ha hcommon
    have hext : Tendsto (fun n : ℕ => ENNReal.ofReal (logHeight₁ (X n) / n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact hext.liminf_eq
  · exact common_local_value_of_liminf_height_zero ht a X hstep ha

end LiminfCoherence

section ExtensionHeightComparison

open Filter Height
open scoped Topology

private theorem logHeight_le_from_bounded_denominator {K : Type*} [Field K] [NumberField K]
    (x : K) {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : n ≠ 0) (hnB : (n : ℝ) ≤ B)
    (hint : IsIntegral ℤ ((n : K) * x))
    (hbound : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ B) :
    logHeight₁ x ≤ (3 * totalWeight K : ℕ) * Real.log B := by
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have hybound (φ : K →+* ℂ) : ‖φ ((n : K) * x)‖ ≤ B ^ 2 := by
    rw [map_mul, map_natCast, norm_mul, norm_natCast]
    calc
      (n : ℝ) * ‖φ x‖ ≤ (n : ℝ) * B := mul_le_mul_of_nonneg_left (hbound φ) (Nat.cast_nonneg n)
      _ ≤ B * B := mul_le_mul_of_nonneg_right hnB (zero_le_one.trans hB)
      _ = B ^ 2 := (pow_two _).symm
  have hy := logHeight_integral_le_of_embedding_bound hint (one_le_pow₀ hB) hybound
  have hnheight : logHeight₁ (n : K) ≤ (totalWeight K : ℝ) * Real.log B :=
    logHeight_integral_le_of_embedding_bound (isIntegral_natCast n) hB
      (fun φ => by simpa using hnB)
  have h := logHeight₁_mul_le ((n : K)⁻¹) ((n : K) * x)
  rw [inv_mul_cancel_left₀ hnK, logHeight₁_inv] at h
  rw [Real.log_pow] at hy
  change logHeight₁ ((n : K) * x) ≤ (totalWeight K : ℝ) * ((2 : ℝ) * Real.log B) at hy
  push_cast
  linarith

/-- A uniform polynomial height comparison for arbitrary embeddings of number fields.
A bounded denominator avoids needing invariance of the chosen height normalization. -/
theorem logHeight_map_le {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (x : K) :
    logHeight₁ (f x) ≤ (3 * totalWeight L : ℕ) * logHeight₁ x := by
  obtain ⟨n, hn, hnH, hnint⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hyint : IsIntegral ℤ ((n : L) * f x) := by
    simpa using hnint.map f.toIntAlgHom
  have hbound (φ : L →+* ℂ) : ‖φ (f x)‖ ≤ mulHeight₁ x :=
    embedding_norm_le_mulHeight (φ.comp f) x
  exact logHeight_le_from_bounded_denominator (f x) (one_le_mulHeight₁ x) hn hnH hyint hbound

/-- Sublinear tail height is preserved under arbitrary number-field embeddings. -/
theorem sublinear_tail_height_map {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (X : ℕ → K) (u : ℕ → ℕ)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => logHeight₁ (f (X (u n))) / u n) atTop (𝓝 0) := by
  have hb (n : ℕ) : logHeight₁ (f (X (u n))) / u n ≤
      ((3 * totalWeight L : ℕ) : ℝ) * (logHeight₁ (X (u n)) / u n) := by
    simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right (logHeight_map_le f (X (u n))) (Nat.cast_nonneg (u n))
  exact squeeze_zero (fun n => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)) hb
    (by simpa using hheight.const_mul ((3 * totalWeight L : ℕ) : ℝ))

/-- Galois descent at any contracting complete normed place, including finite places.
The physical embedding alone needs the local height bound; conjugates use the proved
number-field height comparison. -/
theorem galois_descent_at_normed_place {K L F : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [NormedField F] [CompleteSpace F] {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite) (φ : L →+* F) (hcontrol : ∀ x : L, ‖φ x‖ ≤ mulHeight₁ x)
    (hcontract : ‖φ (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => φ (algebraMap K L (a j)) *
      (φ (algebraMap K L t)) ^ j) (φ (X 0)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    X 0 ∈ Set.range (algebraMap K L) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (X 0)).mpr
  intro g
  have htL : algebraMap K L t ≠ 0 := by simpa using (algebraMap K L).injective.ne ht
  have hrange : (Set.range (fun n => algebraMap K L (a n))).Finite := by
    apply (ha.image (algebraMap K L)).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨a n, ⟨n, rfl⟩, rfl⟩
  have hconjstep (n : ℕ) : algebraMap K L t * g (X (n + 1)) =
      g (X n) - algebraMap K L (a n) := by simpa using congrArg g (hstep n)
  have hg := hasSum_of_sublinear_tail_height htL φ hcontract
    (fun n => algebraMap K L (a n)) (fun n => g (X n)) hconjstep hrange hcontrol u hu
    (sublinear_tail_height_map g.toRingHom X u hheight)
  exact φ.injective (hg.unique hs)

/-- The finite-completion descent theorem, with no archimedean-place restriction. -/
theorem galois_descent_at_finite_place {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hcontract : ‖NumberField.FinitePlace.embedding v (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => NumberField.FinitePlace.embedding v (algebraMap K L (a j)) *
      (NumberField.FinitePlace.embedding v (algebraMap K L t)) ^ j)
      (NumberField.FinitePlace.embedding v (X 0)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    X 0 ∈ Set.range (algebraMap K L) :=
  galois_descent_at_normed_place ht a X hstep ha _
    (finite_embedding_norm_le_mulHeight v) hcontract hs u hu hheight

end ExtensionHeightComparison

section FiniteCompletionExtension

open Filter Height IsDedekindDomain
open scoped Topology

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]

/-- Extend the field embedding to finite completions at primes lying over one another. -/
noncomputable def finiteCompletionMap
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers M)) [w.asIdeal.LiesOver v.asIdeal] :
    v.adicCompletion L →+* w.adicCompletion M :=
  ((HeightOneSpectrum.adicCompletion.equiv M w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation L)) (WithVal (w.valuation M)))
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := L) (L := M) v w).continuous)).comp
    (HeightOneSpectrum.adicCompletion.equiv L v).toRingHom

/-- The completion map is continuous for the actual adic topologies. -/
theorem continuous_finiteCompletionMap
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers M)) [w.asIdeal.LiesOver v.asIdeal] :
    Continuous (finiteCompletionMap v w) := by
  apply (HeightOneSpectrum.adicCompletion.continuous_ofCompletion M w).comp
  apply Continuous.comp _ (HeightOneSpectrum.adicCompletion.continuous_toCompletion L v)
  exact UniformSpace.Completion.continuous_map

/-- The continuous map of finite completions extends the given number-field embedding. -/
@[simp] theorem finiteCompletionMap_embedding
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers M)) [w.asIdeal.LiesOver v.asIdeal] (x : L) :
    finiteCompletionMap v w (NumberField.FinitePlace.embedding v x) =
      NumberField.FinitePlace.embedding w (algebraMap L M x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.map
    (algebraMap (WithVal (v.valuation L)) (WithVal (w.valuation M)))
    ((WithVal.toVal (v.valuation L) x : WithVal (v.valuation L)) :
      UniformSpace.Completion (WithVal (v.valuation L))) = _
  rw [UniformSpace.Completion.map_coe
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := L) (L := M) v w)]
  rfl

/-- A contracting base remains contracting in a finite completion above it. -/
theorem finite_completion_contracting_liesOver
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers M)) [w.asIdeal.LiesOver v.asIdeal]
    {t : L} (ht : ‖NumberField.FinitePlace.embedding v t‖ < 1) :
    ‖NumberField.FinitePlace.embedding w (algebraMap L M t)‖ < 1 := by
  have h := NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v w t
  simp only [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply] at h
  rw [h]
  apply pow_lt_one₀ (norm_nonneg _) ht
  exact (mul_pos (w.asIdeal.ramificationIdx_pos (NumberField.RingOfIntegers L))
    (w.asIdeal.inertiaDeg_pos (NumberField.RingOfIntegers L))).ne'

/-- Convergent digit sums transfer to every finite completion above the physical place. -/
theorem hasSum_finite_completion_liesOver
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers M)) [w.asIdeal.LiesOver v.asIdeal]
    (a : ℕ → L) (t α : L)
    (hs : HasSum (fun n : ℕ => NumberField.FinitePlace.embedding v (a n) *
      (NumberField.FinitePlace.embedding v t) ^ n) (NumberField.FinitePlace.embedding v α)) :
    HasSum (fun n : ℕ => NumberField.FinitePlace.embedding w (algebraMap L M (a n)) *
      (NumberField.FinitePlace.embedding w (algebraMap L M t)) ^ n)
      (NumberField.FinitePlace.embedding w (algebraMap L M α)) := by
  have h := hs.map (finiteCompletionMap v w).toAddMonoidHom (continuous_finiteCompletionMap v w)
  simpa only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Function.comp_def, map_mul, map_pow,
    finiteCompletionMap_embedding] using h

end FiniteCompletionExtension

section RawSubspaceTheorem

open Filter Height
open scoped Topology

/-- All normalized number-field places, represented before raising archimedean
absolute values to their local multiplicities. -/
abbrev ArithmeticPlace (K : Type*) [Field K] [NumberField K] :=
  NumberField.InfinitePlace K ⊕ NumberField.FinitePlace K

/-- Ordinary modulus at infinity, residue-norm absolute value at finite places. -/
noncomputable def arithmeticPlaceValue {K : Type*} [Field K] [NumberField K]
    (v : ArithmeticPlace K) (x : K) : ℝ :=
  match v with
  | Sum.inl v => v x
  | Sum.inr v => v x

noncomputable def arithmeticPlaceWeight {K : Type*} [Field K] [NumberField K] (v : ArithmeticPlace K) : ℕ :=
  match v with
  | Sum.inl v => v.mult
  | Sum.inr _ => 1

/-- The local supremum norm of a projective vector. -/
noncomputable def arithmeticLocalSup {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (v : ArithmeticPlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, arithmeticPlaceValue v (x i)

/-- The usual homogeneous Subspace-Theorem product. Local degree factors are
included as exponents, consistently with `Height.mulHeight` on the number field. -/
noncomputable def schmidtProduct {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (S : Finset (ArithmeticPlace K))
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K)) (x : Fin n → K) : ℝ :=
  ∏ v ∈ S, (∏ i : Fin n, arithmeticPlaceValue v (forms v i x) / arithmeticLocalSup v x) ^
    arithmeticPlaceWeight v

/-- Raw projective Schmidt Subspace Theorem over a number field.
The sole input concerns fixed independent linear forms and a finite set of places;
no word complexity, tail height, descent, or coherence conclusion occurs in it.
The unnormalized local-degree convention raises both sides of the usual normalized
statement to the fixed field degree and leaves the exponent `n+ε` unchanged. -/
structure RawSchmidtSubspaceTheorem (K : Type*) [Field K] [NumberField K] : Prop where
  cover : ∀ (n : ℕ), 2 ≤ n → ∀ (S : Finset (ArithmeticPlace K)),
    (∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S) →
    ∀ (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K)),
    (∀ v ∈ S, LinearIndependent K (forms v)) → ∀ ε : ℝ, 0 < ε →
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        schmidtProduct S forms x < mulHeight x ^ (-(n : ℝ) - ε) → ∃ W ∈ T, x ∈ W

/-- The raw theorem produces one fixed nonzero linear relation on infinitely many
members of any eventually admissible sequence. -/
theorem rawSchmidt_frequently_linear_relation {K : Type*} [Field K] [NumberField K]
    (H : RawSchmidtSubspaceTheorem K) {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (ArithmeticPlace K)) (hS : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (hforms : ∀ v ∈ S, LinearIndependent K (forms v)) {ε : ℝ} (hε : 0 < ε)
    (z : ℕ → Fin n → K) (hz : ∀ᶠ i in atTop, z i ≠ 0)
    (hsmall : ∀ᶠ i in atTop, schmidtProduct S forms (z i) < mulHeight (z i) ^ (-(n : ℝ) - ε)) :
    ∃ ℓ : (Fin n → K) →ₗ[K] K, ℓ ≠ 0 ∧ ∃ᶠ i in atTop, ℓ (z i) = 0 := by
  classical
  obtain ⟨T, hproper, hcover⟩ := H.cover n hn S hS forms hforms ε hε
  have hcovered : ∀ᶠ i in atTop, ∃ W ∈ T, z i ∈ W := by
    filter_upwards [hz, hsmall] with i hi hs
    exact hcover (z i) hi hs
  obtain ⟨W, hWT, hWfreq⟩ := T.frequently_exists.mp hcovered.frequently
  obtain ⟨ℓ, hℓ, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hproper W hWT))
  exact ⟨ℓ, hℓ, hWfreq.mono (fun i hi => hker hi)⟩

/-- Diagonal zero/nonzero stabilization upgrades the fixed relation to eventual equality,
which is the exact logical use of the Subspace Theorem in formal vanishing. -/
theorem rawSchmidt_eventually_linear_relation {K : Type*} [Field K] [NumberField K]
    (H : RawSchmidtSubspaceTheorem K) {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (ArithmeticPlace K)) (hS : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (hforms : ∀ v ∈ S, LinearIndependent K (forms v)) {ε : ℝ} (hε : 0 < ε)
    (z : ℕ → Fin n → K) (hz : ∀ᶠ i in atTop, z i ≠ 0)
    (hsmall : ∀ᶠ i in atTop, schmidtProduct S forms (z i) < mulHeight (z i) ^ (-(n : ℝ) - ε))
    (hstable : ∀ ℓ : (Fin n → K) →ₗ[K] K,
      (∀ᶠ i in atTop, ℓ (z i) = 0) ∨ (∀ᶠ i in atTop, ℓ (z i) ≠ 0)) :
    ∃ ℓ : (Fin n → K) →ₗ[K] K, ℓ ≠ 0 ∧ ∀ᶠ i in atTop, ℓ (z i) = 0 := by
  obtain ⟨ℓ, hℓ, hfreq⟩ := rawSchmidt_frequently_linear_relation H hn S hS forms hforms hε z hz hsmall
  refine ⟨ℓ, hℓ, ?_⟩
  rcases hstable ℓ with hzero | hne
  · exact hzero
  · exact (hfreq.and_eventually hne).exists.elim (fun _ h => (h.2 h.1).elim)

/-- Fixed character/basis independence contradicts the small-product conclusion of
Schmidt's theorem; this lemma assumes no coherence consequence. -/
theorem rawSchmidt_not_eventually_small_of_independent {K : Type*} [Field K] [NumberField K]
    (H : RawSchmidtSubspaceTheorem K) {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (ArithmeticPlace K)) (hS : ∀ v : NumberField.InfinitePlace K, Sum.inl v ∈ S)
    (forms : ArithmeticPlace K → Fin n → ((Fin n → K) →ₗ[K] K))
    (hforms : ∀ v ∈ S, LinearIndependent K (forms v)) {ε : ℝ} (hε : 0 < ε)
    (z : ℕ → Fin n → K) (hz : ∀ᶠ i in atTop, z i ≠ 0)
    (hindependent : ∀ ℓ : (Fin n → K) →ₗ[K] K, ℓ ≠ 0 → ∀ᶠ i in atTop, ℓ (z i) ≠ 0) :
    ¬ ∀ᶠ i in atTop, schmidtProduct S forms (z i) < mulHeight (z i) ^ (-(n : ℝ) - ε) := by
  intro hsmall
  obtain ⟨ℓ, hℓ, hfreq⟩ := rawSchmidt_frequently_linear_relation H hn S hS forms hforms hε z hz hsmall
  exact (hfreq.and_eventually (hindependent ℓ hℓ)).exists.elim (fun _ h => h.2 h.1)

end RawSubspaceTheorem

section ReverseHeightComparison

open Filter Height
open scoped Topology

/-- Every complex embedding of a number field extends across a number-field embedding. -/
theorem exists_complex_embedding_extension {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (f : K →+* L) (φ : K →+* ℂ) :
    ∃ ψ : L →+* ℂ, ψ.comp f = φ := by
  let : Algebra K L := f.toAlgebra
  let : Algebra K ℂ := φ.toAlgebra
  let ψ : L →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, ?_⟩
  ext x
  exact ψ.commutes x

/-- A reverse polynomial height comparison, proved by extending the archimedean
embeddings and reflecting algebraic integrality. -/
theorem logHeight_le_map {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (x : K) :
    logHeight₁ x ≤ (3 * totalWeight K : ℕ) * logHeight₁ (f x) := by
  obtain ⟨n, hn, hnB, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (f x)
  have hxint : IsIntegral ℤ ((n : K) * x) := by
    apply (isIntegral_algHom_iff f.toIntAlgHom f.injective).mp
    simpa using hint
  have hbound (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ (f x) := by
    obtain ⟨ψ, hψ⟩ := exists_complex_embedding_extension f φ
    have h := embedding_norm_le_mulHeight ψ (f x)
    simpa only [← RingHom.comp_apply, hψ] using h
  exact logHeight_le_from_bounded_denominator x (one_le_mulHeight₁ _) hn hnB hxint hbound

/-- Sublinear heights can also be reflected back from an extension field. -/
theorem sublinear_tail_height_of_map {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (X : ℕ → K) (u : ℕ → ℕ)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (f (X (u n))) / u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0) := by
  have hb (n : ℕ) : logHeight₁ (X (u n)) / u n ≤
      ((3 * totalWeight K : ℕ) : ℝ) * (logHeight₁ (f (X (u n))) / u n) := by
    simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right (logHeight_le_map f (X (u n))) (Nat.cast_nonneg (u n))
  exact squeeze_zero (fun n => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)) hb
    (by simpa using hheight.const_mul ((3 * totalWeight K : ℕ) : ℝ))

end ReverseHeightComparison

section DescentFromArbitraryExtension

open Filter Height IsDedekindDomain
open scoped Topology

/-- A field embedding commutes with the tail recurrence once the initial state agrees. -/
theorem algebraicTailState_map_eq {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, f t * X (n + 1) = X n - f (a n))
    {α : K} (hα : f α = X 0) : ∀ n, f (algebraicTailState t a α n) = X n := by
  have htL : f t ≠ 0 := by simpa using f.injective.ne ht
  intro n
  induction n with
  | zero => exact hα
  | succ n ih =>
    apply mul_left_cancel₀ htL
    have h := congrArg f (algebraicTailState_step ht a α n)
    simp only [map_mul, map_sub] at h
    rw [ih] at h
    rw [hstep n]
    exact h

/-- There is a finite place above each finite place in a number-field extension. -/
theorem exists_finite_place_above {L M : Type*} [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra L M]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    ∃ w : HeightOneSpectrum (NumberField.RingOfIntegers M), w.asIdeal.LiesOver v.asIdeal := by
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := NumberField.RingOfIntegers M) v.asIdeal
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hP.isPrime, hPv⟩
  exact ⟨⟨P, hP.isPrime, hP0⟩, hPv⟩

/-- Descent from an arbitrary extension inside a chosen Galois envelope, at a finite place. -/
theorem descent_in_galois_envelope_at_finite_place {K L M : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] [IsGalois K M]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hcontract : ‖NumberField.FinitePlace.embedding v (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => NumberField.FinitePlace.embedding v (algebraMap K L (a j)) *
      (NumberField.FinitePlace.embedding v (algebraMap K L t)) ^ j)
      (NumberField.FinitePlace.embedding v (X 0)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    X 0 ∈ Set.range (algebraMap K L) := by
  obtain ⟨w, hw⟩ := exists_finite_place_above (M := M) v
  let : w.asIdeal.LiesOver v.asIdeal := hw
  have hstepM (n : ℕ) : algebraMap K M t * algebraMap L M (X (n + 1)) =
      algebraMap L M (X n) - algebraMap K M (a n) := by
    simpa [← IsScalarTower.algebraMap_apply K L M] using congrArg (algebraMap L M) (hstep n)
  have hcontractM : ‖NumberField.FinitePlace.embedding w (algebraMap K M t)‖ < 1 := by
    simpa only [← IsScalarTower.algebraMap_apply K L M] using
      finite_completion_contracting_liesOver v w hcontract
  have hsM := hasSum_finite_completion_liesOver v w
    (fun n => algebraMap K L (a n)) (algebraMap K L t) (X 0) hs
  have hheightM := sublinear_tail_height_map (algebraMap L M) X u hheight
  have hdesc := galois_descent_at_finite_place ht a (fun n => algebraMap L M (X n)) hstepM ha
    w hcontractM (by simpa only [← IsScalarTower.algebraMap_apply K L M] using hsM) u hu hheightM
  obtain ⟨α, hα⟩ := hdesc
  refine ⟨α, (algebraMap L M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply K L M]
  exact hα

/-- General finite-place descent. A finite normal closure and a lying-over prime
are constructed inside the proof; neither is an additional hypothesis. -/
theorem descent_at_finite_place {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hcontract : ‖NumberField.FinitePlace.embedding v (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => NumberField.FinitePlace.embedding v (algebraMap K L (a j)) *
      (NumberField.FinitePlace.embedding v (algebraMap K L t)) ^ j)
      (NumberField.FinitePlace.embedding v (X 0)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    X 0 ∈ Set.range (algebraMap K L) := by
  let : Normal K (AlgebraicClosure L) :=
    { isAlgebraic := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := L) x).restrictScalars K
      splits' := fun _ => IsAlgClosed.splits _ }
  let M := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let : NumberField M := NumberField.of_module_finite K M
  let : IsGalois K M := { }
  exact descent_in_galois_envelope_at_finite_place (M := M) ht a X hstep ha v hcontract hs u hu hheight

/-- Once a sublinear-height extension tail descends, all contracting base-field
places have the same value. This step uses the proved reverse height comparison. -/
theorem common_local_value_after_descent {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite) {α : K} (hα : algebraMap K L α = X 0)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    HasCommonLocalValue t a α := by
  let Y := algebraicTailState t a α
  have hmap (n : ℕ) : algebraMap K L (Y n) = X n :=
    algebraicTailState_map_eq (algebraMap K L) ht a X hstep hα n
  have hh : Tendsto (fun n : ℕ => logHeight₁ (algebraMap K L (Y (u n))) / u n) atTop (𝓝 0) := by
    simpa only [hmap] using hheight
  exact common_local_value_of_sublinear_tail_height ht a Y (algebraicTailState_step ht a α)
    ha u hu (sublinear_tail_height_of_map (algebraMap K L) Y u hh)

/-- The complete finite-place coherence/descent consequence of sublinear tail height. -/
theorem finite_place_coherence_of_sublinear_height {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hcontract : ‖NumberField.FinitePlace.embedding v (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => NumberField.FinitePlace.embedding v (algebraMap K L (a j)) *
      (NumberField.FinitePlace.embedding v (algebraMap K L t)) ^ j)
      (NumberField.FinitePlace.embedding v (X 0)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    ∃ α : K, algebraMap K L α = X 0 ∧ HasCommonLocalValue t a α := by
  obtain ⟨α, hα⟩ := descent_at_finite_place ht a X hstep ha v hcontract hs u hu hheight
  exact ⟨α, hα, common_local_value_after_descent ht a X hstep ha hα u hu hheight⟩

end DescentFromArbitraryExtension

section DiagonalStabilization

open Filter
open scoped Topology

/-- A single cofinal subsequence simultaneously stabilizes a countable family of
zero/nonzero tests. This is the diagonal extraction used before formal vanishing. -/
theorem exists_stabilizing_subsequence {J : Type*} [Countable J] (P : J → ℕ → Prop) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ j : J,
      (∀ᶠ n in atTop, P j (u n)) ∨ (∀ᶠ n in atTop, ¬ P j (u n)) := by
  classical
  let : TopologicalSpace Bool := ⊥
  let : DiscreteTopology Bool := ⟨rfl⟩
  let b (n : ℕ) (j : J) : Bool := decide (P j n)
  obtain ⟨v, u, hu, hlim⟩ := CompactSpace.tendsto_subseq b
  refine ⟨u, hu, fun j => ?_⟩
  have hcoord : Tendsto (fun n => b (u n) j) atTop (𝓝 (v j)) :=
    (continuous_apply j).tendsto v |>.comp hlim
  have heq : ∀ᶠ n in atTop, b (u n) j = v j :=
    hcoord.eventually (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton (v j)))
  cases hv : v j with
  | false =>
    apply Or.inr
    filter_upwards [heq] with n hn
    intro hP
    simp [b, hv, hP] at hn
  | true => exact Or.inl (by simpa only [b, hv, decide_eq_true_eq] using heq)

/-- All polynomial relations in countably many number-field inputs can be
simultaneously stabilized, without presupposing their vanishing. -/
theorem exists_polynomial_stabilizing_subsequence {K J : Type*}
    [Field K] [NumberField K] [Countable J] (x : ℕ → J → K) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ P : MvPolynomial J K,
      (∀ᶠ n in atTop, MvPolynomial.eval (x (u n)) P = 0) ∨
      (∀ᶠ n in atTop, MvPolynomial.eval (x (u n)) P ≠ 0) := by
  let : Countable K := Countable.of_moduleFinite (R := ℚ)
  exact exists_stabilizing_subsequence (fun P n => MvPolynomial.eval (x n) P = 0)

/-- Eventual equality of polynomial sequences, before passing to a fraction field. -/
def eventualVanishingIdeal {K J : Type*} [Field K] (x : ℕ → J → K) : Ideal (MvPolynomial J K) where
  carrier := {P | ∀ᶠ n in atTop, MvPolynomial.eval (x n) P = 0}
  zero_mem' := Eventually.of_forall (fun _ => map_zero _)
  add_mem' := by
    intro P Q hP hQ
    filter_upwards [hP, hQ] with n hn hn'
    simp only [map_add, hn, hn', zero_add]
  smul_mem' := by
    intro P Q hQ
    filter_upwards [hQ] with n hn
    simp only [smul_eq_mul, map_mul, hn, mul_zero]

/-- Stabilized polynomial zero/nonzero tests make the eventual quotient an integral domain. -/
theorem eventualVanishingIdeal_isPrime {K J : Type*} [Field K] (x : ℕ → J → K)
    (hstable : ∀ P : MvPolynomial J K,
      (∀ᶠ n in atTop, MvPolynomial.eval (x n) P = 0) ∨
      (∀ᶠ n in atTop, MvPolynomial.eval (x n) P ≠ 0)) :
    (eventualVanishingIdeal x).IsPrime := by
  constructor
  · intro htop
    have h : (1 : MvPolynomial J K) ∈ eventualVanishingIdeal x := by rw [htop]; trivial
    obtain ⟨n, hn⟩ := h.exists
    exact one_ne_zero (by simpa only [map_one] using hn)
  · intro P Q hPQ
    rcases hstable P with hP | hP
    · exact Or.inl hP
    rcases hstable Q with hQ | hQ
    · exact Or.inr hQ
    have hbad : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hPQ, hP, hQ] with n hn hnP hnQ
      exact (mul_ne_zero hnP hnQ) (by simpa only [map_mul] using hn)
    exact hbad.exists.elim (fun _ h => h.elim)

/-- The diagonal sequence ring required in the proof of formal vanishing exists. -/
theorem exists_prime_eventual_sequence_ideal {K J : Type*}
    [Field K] [NumberField K] [Countable J] (x : ℕ → J → K) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (eventualVanishingIdeal (fun n => x (u n))).IsPrime := by
  obtain ⟨u, hu, hstable⟩ := exists_polynomial_stabilizing_subsequence x
  exact ⟨u, hu, eventualVanishingIdeal_isPrime _ hstable⟩

end DiagonalStabilization

section GeneralExtensionCoherence

open Filter Height IsDedekindDomain
open scoped Topology ENNReal

/-- Archimedean descent from an arbitrary number-field extension, using a constructed
finite normal closure and extension of the physical complex embedding. -/
theorem descent_at_archimedean_place {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite) (φ : L →+* ℂ) (hcontract : ‖φ (algebraMap K L t)‖ < 1)
    (hs : HasSum (fun j : ℕ => φ (algebraMap K L (a j)) *
      (φ (algebraMap K L t)) ^ j) (φ (X 0)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    X 0 ∈ Set.range (algebraMap K L) := by
  let : Normal K (AlgebraicClosure L) :=
    { isAlgebraic := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := L) x).restrictScalars K
      splits' := fun _ => IsAlgClosed.splits _ }
  let M := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let : NumberField M := NumberField.of_module_finite K M
  let : IsGalois K M := { }
  obtain ⟨ψ, hψ⟩ := exists_complex_embedding_extension (algebraMap L M) φ
  have hψx (x : L) : ψ (algebraMap L M x) = φ x := RingHom.congr_fun hψ x
  have hstepM (n : ℕ) : algebraMap K M t * algebraMap L M (X (n + 1)) =
      algebraMap L M (X n) - algebraMap K M (a n) := by
    simpa [← IsScalarTower.algebraMap_apply K L M] using congrArg (algebraMap L M) (hstep n)
  have hcontractM : ‖ψ (algebraMap K M t)‖ < 1 := by
    simpa only [IsScalarTower.algebraMap_apply K L M, hψx] using hcontract
  have hsM : HasSum (fun j : ℕ => ψ (algebraMap K M (a j)) *
      (ψ (algebraMap K M t)) ^ j) (ψ (algebraMap L M (X 0))) := by
    simpa only [IsScalarTower.algebraMap_apply K L M, hψx] using hs
  have hdesc := galois_descent_of_sublinear_tail_height ht a
    (fun n => algebraMap L M (X n)) hstepM ha ψ hcontractM hsM u hu
    (sublinear_tail_height_map (algebraMap L M) X u hheight)
  obtain ⟨α, hα⟩ := hdesc
  refine ⟨α, (algebraMap L M).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply K L M]
  exact hα

/-- The initial extension value is the digit sum at one genuine contracting place. -/
def HasPhysicalLocalValue {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (t : K) (a : ℕ → K) (α : L) : Prop :=
  (∃ φ : L →+* ℂ, ‖φ (algebraMap K L t)‖ < 1 ∧
    HasSum (fun n : ℕ => φ (algebraMap K L (a n)) * (φ (algebraMap K L t)) ^ n) (φ α)) ∨
  (∃ v : HeightOneSpectrum (NumberField.RingOfIntegers L),
    ‖NumberField.FinitePlace.embedding v (algebraMap K L t)‖ < 1 ∧
    HasSum (fun n : ℕ => NumberField.FinitePlace.embedding v (algebraMap K L (a n)) *
      (NumberField.FinitePlace.embedding v (algebraMap K L t)) ^ n)
      (NumberField.FinitePlace.embedding v α))

/-- Full extension descent and coherence from sublinear tail height at any physical place. -/
theorem extension_coherence_of_sublinear_tail_height {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite) (hphysical : HasPhysicalLocalValue t a (X 0))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hheight : Tendsto (fun n : ℕ => logHeight₁ (X (u n)) / u n) atTop (𝓝 0)) :
    ∃ α : K, algebraMap K L α = X 0 ∧ HasCommonLocalValue t a α := by
  have hdesc : X 0 ∈ Set.range (algebraMap K L) := by
    rcases hphysical with ⟨φ, hφ, hs⟩ | ⟨v, hv, hs⟩
    · exact descent_at_archimedean_place ht a X hstep ha φ hφ hs u hu hheight
    · exact descent_at_finite_place ht a X hstep ha v hv hs u hu hheight
  obtain ⟨α, hα⟩ := hdesc
  exact ⟨α, hα, common_local_value_after_descent ht a X hstep ha hα u hu hheight⟩

/-- The paper's liminf-zero descent/coherence implication for arbitrary number-field extensions. -/
theorem extension_coherence_of_liminf_height_zero {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {t : K} (ht : t ≠ 0) (a : ℕ → K) (X : ℕ → L)
    (hstep : ∀ n, algebraMap K L t * X (n + 1) = X n - algebraMap K L (a n))
    (ha : (Set.range a).Finite) (hphysical : HasPhysicalLocalValue t a (X 0))
    (hzero : liminf (fun n : ℕ => ENNReal.ofReal (logHeight₁ (X n) / n)) atTop = 0) :
    ∃ α : K, algebraMap K L α = X 0 ∧ HasCommonLocalValue t a α := by
  obtain ⟨u, hh, hu⟩ := exists_seq_tendsto_liminf
    (u := fun n : ℕ => ENNReal.ofReal (logHeight₁ (X n) / n)) (f := atTop)
  rw [hzero] at hh
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hh
  have heq (n : ℕ) : (ENNReal.ofReal (logHeight₁ (X (u n)) / u n)).toReal =
      logHeight₁ (X (u n)) / u n :=
    ENNReal.toReal_ofReal (div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _))
  exact extension_coherence_of_sublinear_tail_height ht a X hstep ha hphysical u hu
    (by simpa only [Function.comp_def, heq, ENNReal.toReal_zero] using hreal)

end GeneralExtensionCoherence

section PoweredCatalogueWords

/-- A first-return word contains its distinguished source once, at the beginning. -/
def FirstReturnWord {E V : Type*} (src : E → V) (v : V) (r : List E) : Prop :=
  ∃ e s, r = e :: s ∧ src e = v ∧ ∀ a ∈ s, src a ≠ v

/-- Equality of every pair of first-return arc words with the same source,
restricted to returns that actually occur in the given short walk. -/
def UniqueFirstReturnWords {E V : Type*} (src : E → V) (w : List E) : Prop :=
  ∀ (u r : List E) (e : E) (s u' r' : List E) (e' : E) (s' : List E),
    w = u ++ r ++ e :: s → w = u' ++ r' ++ e' :: s' →
    FirstReturnWord src (src e) r → FirstReturnWord src (src e') r' → src e = src e' → r = r'

/-- Unique first returns pass to a suffix. -/
theorem UniqueFirstReturnWords.suffix {E V : Type*} {src : E → V} {w s p : List E}
    (h : UniqueFirstReturnWords src w) (hw : w = p ++ s) : UniqueFirstReturnWords src s := by
  intro u r e v u' r' e' v' he he' hr hr' hsrc
  apply h (p ++ u) r e v (p ++ u') r' e' v' ?_ ?_ hr hr' hsrc
  · rw [hw, he]
    simp only [List.append_assoc]
  · rw [hw, he']
    simp only [List.append_assoc]

private theorem split_at_first_match {E : Type*} (P : E → Prop) (w : List E)
    (h : ∃ e ∈ w, P e) :
    ∃ a e b, w = a ++ e :: b ∧ (∀ x ∈ a, ¬ P x) ∧ P e := by
  classical
  induction w with
  | nil => simp at h
  | cons e w ih =>
    by_cases he : P e
    · exact ⟨[], e, w, rfl, by simp, he⟩
    · obtain ⟨a, f, b, hw, ha, hf⟩ := ih (by
        obtain ⟨f, hf, hPf⟩ := h
        exact ⟨f, (List.mem_cons.mp hf).resolve_left (fun hfe => he (hfe ▸ hPf)), hPf⟩)
      exact ⟨e :: a, f, b, by simp only [hw, List.cons_append], by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he
        · exact ha x hx, hf⟩

/-- Locate the first repeated source. Both the preceding path and the return root
are simple, so the catalogue depends only on the finite branch alphabet. -/
theorem first_repeated_source_decomposition {E V : Type*} (src : E → V) (w : List E)
    (h : ¬ (w.map src).Nodup) :
    ∃ u r e s, w = u ++ r ++ e :: s ∧ r ≠ [] ∧
      ((u ++ r).map src).Nodup ∧ FirstReturnWord src (src e) r := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w e ih =>
    by_cases hw : (w.map src).Nodup
    · have he : src e ∈ w.map src := by
        by_contra hne
        apply h
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hw, by simp, ?_⟩
        intro a ha b hb hab
        have hb' : b = src e := by simpa using hb
        exact hne ((hab.trans hb') ▸ ha)
      obtain ⟨b, hb, hbe⟩ := List.mem_map.mp he
      obtain ⟨u, s, rfl⟩ := List.mem_iff_append.mp hb
      have hrs : ((b :: s).map src).Nodup :=
        (List.nodup_append.mp (by simpa only [List.map_append] using hw)).2.1
      refine ⟨u, b :: s, e, [], by simp [List.append_assoc], by simp, hw, ?_⟩
      refine ⟨b, s, rfl, hbe, fun a ha h => ?_⟩
      exact (List.nodup_cons.mp hrs).1 (List.mem_map.mpr ⟨a, ha, h.trans hbe.symm⟩)
    · obtain ⟨u, r, e', s, hr, hn, hsimple, hreturn⟩ := ih hw
      exact ⟨u, r, e', s ++ [e], by simp [hr, List.append_assoc], hn, hsimple, hreturn⟩

/-- Repeat a finite root word without changing the letter alphabet. -/
def wordPower {E : Type*} (r : List E) (k : ℕ) : List E := (List.replicate k r).flatten

@[simp] theorem wordPower_zero {E : Type*} (r : List E) : wordPower r 0 = [] := rfl
@[simp] theorem wordPower_succ {E : Type*} (r : List E) (k : ℕ) :
    wordPower r (k + 1) = r ++ wordPower r k := by simp [wordPower, List.replicate_succ]

/-- Collect every repeated copy of a first-return root through the last visit.
The remaining suffix omits that source, which makes induction on branch count possible. -/
theorem collect_first_return_powers {E V : Type*} {src : E → V} {w r : List E}
    (hunique : UniqueFirstReturnWords src w) {v : V} (hr : FirstReturnWord src v r)
    (u₀ : List E) (e₀ : E) (s₀ : List E)
    (hw₀ : w = u₀ ++ r ++ e₀ :: s₀) (he₀ : src e₀ = v)
    (e : E) (s p : List E) (hw : w = p ++ e :: s) (he : src e = v) :
    ∃ k e' s', e :: s = wordPower r k ++ e' :: s' ∧ src e' = v ∧ ∀ a ∈ s', src a ≠ v := by
  classical
  have go (n : ℕ) : ∀ (e : E) (s p : List E), (e :: s).length = n →
      w = p ++ e :: s → src e = v →
      ∃ k e' s', e :: s = wordPower r k ++ e' :: s' ∧ src e' = v ∧ ∀ a ∈ s', src a ≠ v := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro e s p hn hw he
      by_cases hlast : ∀ a ∈ s, src a ≠ v
      · exact ⟨0, e, s, rfl, he, hlast⟩
      · push Not at hlast
        obtain ⟨a, b, q, hs, ha, hb⟩ := split_at_first_match (fun e => src e = v) s hlast
        have hcur : w = p ++ (e :: a) ++ b :: q := by rw [hw, hs]; simp [List.append_assoc]
        have hreturn : FirstReturnWord src (src b) (e :: a) :=
          ⟨e, a, rfl, he.trans hb.symm, fun x hx => by simpa only [hb] using ha x hx⟩
        have hr' : FirstReturnWord src (src e₀) r := by simpa only [he₀] using hr
        have hroot : r = e :: a :=
          hunique u₀ r e₀ s₀ p (e :: a) b q hw₀ hcur hr' hreturn (he₀.trans hb.symm)
        have hsmall : (b :: q).length < n := by
          simp only [List.length_cons] at hn ⊢
          rw [hs] at hn
          simp only [List.length_append, List.length_cons] at hn
          omega
        obtain ⟨k, e', q', hq, he', htail⟩ := ih _ hsmall b q (p ++ r) rfl
          (by simpa only [hroot, List.append_assoc] using hcur) hb
        refine ⟨k + 1, e', q', ?_, he', htail⟩
        rw [wordPower_succ, List.append_assoc, ← hq, hroot, hs]
        simp only [List.cons_append]
  exact go _ e s p rfl hw he

/-- Evaluate a finite list of powered pieces. -/
def expandWordPowers {E : Type*} (ps : List (List E × ℕ)) : List E :=
  (ps.map (fun p => wordPower p.1 p.2)).flatten

@[simp] theorem expandWordPowers_nil {E : Type*} : expandWordPowers ([] : List (List E × ℕ)) = [] := rfl
@[simp] theorem expandWordPowers_cons {E : Type*} (r : List E) (k : ℕ) (ps : List (List E × ℕ)) :
    expandWordPowers ((r, k) :: ps) = wordPower r k ++ expandWordPowers ps := rfl

/-- The finite-walk powered catalogue construction. A walk with unique first returns
splits into at most `3|B|+1` powers of simple roots, with no nested loop parameters. -/
theorem powered_decomposition_of_unique_first_returns {E V : Type*} [DecidableEq V]
    (src : E → V) (B : Finset V) (w : List E) (hunique : UniqueFirstReturnWords src w)
    (hletters : ∀ e ∈ w, src e ∈ B) :
    ∃ ps : List (List E × ℕ), expandWordPowers ps = w ∧ ps.length ≤ 3 * B.card + 1 ∧
      ∀ p ∈ ps, p.1 ≠ [] ∧ (p.1.map src).Nodup ∧ 0 < p.2 ∧ ∀ e ∈ p.1, src e ∈ B := by
  classical
  have go (N : ℕ) : ∀ B : Finset V, B.card = N → ∀ w : List E,
      UniqueFirstReturnWords src w → (∀ e ∈ w, src e ∈ B) →
      ∃ ps : List (List E × ℕ), expandWordPowers ps = w ∧ ps.length ≤ 3 * B.card + 1 ∧
        ∀ p ∈ ps, p.1 ≠ [] ∧ (p.1.map src).Nodup ∧ 0 < p.2 ∧ ∀ e ∈ p.1, src e ∈ B := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro B hcard w hunique hletters
      by_cases hw0 : w = []
      · exact ⟨[], by simp [hw0], by simp, by simp⟩
      by_cases hsimple : (w.map src).Nodup
      · refine ⟨[(w, 1)], by simp, by simp, ?_⟩
        intro p hp
        have hp' : p = (w, 1) := by simpa using hp
        subst p
        exact ⟨hw0, hsimple, by omega, hletters⟩
      obtain ⟨u, r, e, s, hw, hr0, hprefix, hreturn⟩ := first_repeated_source_decomposition src w hsimple
      obtain ⟨k, e', s', hcollect, he', hlast⟩ := collect_first_return_powers hunique hreturn
        u e s hw rfl e s (u ++ r) (by simpa only [List.append_assoc] using hw) rfl
      have hw' : w = u ++ wordPower r (k + 1) ++ e' :: s' := by
        rw [hw, hcollect, wordPower_succ]
        simp only [List.append_assoc]
      have hsrc : src e ∈ B := hletters e (by rw [hw]; simp)
      have htailB (x : E) (hx : x ∈ s') : src x ∈ B.erase (src e) := by
        apply Finset.mem_erase.mpr
        refine ⟨hlast x hx, hletters x ?_⟩
        rw [hw']
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      have htailunique : UniqueFirstReturnWords src s' :=
        hunique.suffix (p := u ++ wordPower r (k + 1) ++ [e'])
          (by simpa only [List.append_assoc, List.singleton_append] using hw')
      have hlt : (B.erase (src e)).card < N := by
        have := Finset.card_erase_lt_of_mem hsrc
        omega
      obtain ⟨ps, hps, hplen, hroots⟩ := ih _ hlt (B.erase (src e)) rfl s' htailunique htailB
      have hrootsB : ∀ p ∈ ps, p.1 ≠ [] ∧ (p.1.map src).Nodup ∧ 0 < p.2 ∧
          ∀ x ∈ p.1, src x ∈ B := by
        intro p hp
        obtain ⟨hn, hs, hk, hb⟩ := hroots p hp
        exact ⟨hn, hs, hk, fun x hx => (Finset.mem_erase.mp (hb x hx)).2⟩
      have hprefix' : (u.map src).Nodup ∧ (r.map src).Nodup := by
        rw [List.map_append, List.nodup_append] at hprefix
        exact ⟨hprefix.1, hprefix.2.1⟩
      have huB (x : E) (hx : x ∈ u) : src x ∈ B :=
        hletters x (by rw [hw]; simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inl hx))
      have hrB (x : E) (hx : x ∈ r) : src x ∈ B :=
        hletters x (by rw [hw]; simp only [List.mem_append, List.mem_cons]; exact Or.inl (Or.inr hx))
      have heB (x : E) (hx : x ∈ [e']) : src x ∈ B := by
        have hx' : x = e' := by simpa using hx
        subst x
        exact he'.symm ▸ hsrc
      by_cases hu0 : u = []
      · refine ⟨(r, k + 1) :: ([e'], 1) :: ps, ?_, ?_, ?_⟩
        · simpa only [expandWordPowers_cons, hps, wordPower_succ, wordPower_zero, List.append_nil,
            hu0, List.nil_append, List.singleton_append, List.append_assoc] using hw'.symm
        · simp only [List.length_cons]
          have := Finset.card_erase_lt_of_mem hsrc
          omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hr0, hprefix'.2, by omega, hrB⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨by simp, by simp, by omega, heB⟩
          · exact hrootsB p hp
      · refine ⟨(u, 1) :: (r, k + 1) :: ([e'], 1) :: ps, ?_, ?_, ?_⟩
        · simpa only [expandWordPowers_cons, hps, wordPower_succ, wordPower_zero, List.append_nil,
            List.singleton_append, List.append_assoc] using hw'.symm
        · simp only [List.length_cons]
          have := Finset.card_erase_lt_of_mem hsrc
          omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hu0, hprefix'.1, by omega, huB⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hr0, hprefix'.2, by omega, hrB⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨by simp, by simp, by omega, heB⟩
          · exact hrootsB p hp
  exact go B.card B rfl w hunique hletters

/-- An executable catalogue of all arc words of length at most the branch count. -/
def boundedWordCatalogue (E : Type*) [Fintype E] [DecidableEq E] (N : ℕ) : Finset (List E) :=
  Finset.univ.biUnion (fun k : Fin (N + 1) =>
    (Finset.univ : Finset (Fin k.val → E)).image List.ofFn)

theorem mem_boundedWordCatalogue_iff {E : Type*} [Fintype E] [DecidableEq E]
    (N : ℕ) (w : List E) : w ∈ boundedWordCatalogue E N ↔ w.length ≤ N := by
  constructor
  · intro hw
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hk
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ k.isLt
  · intro hw
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨w.length, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨fun j : Fin w.length => w[j.val], Finset.mem_univ _, List.ofFn_getElem⟩

/-- Every simple branch root belongs to the same finite catalogue. -/
theorem simple_root_mem_catalogue {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src : E → V) (B : Finset V) (r : List E) (hsimple : (r.map src).Nodup)
    (hletters : ∀ e ∈ r, src e ∈ B) : r ∈ boundedWordCatalogue E B.card := by
  apply (mem_boundedWordCatalogue_iff _ _).mpr
  have hs : (r.map src).toFinset ⊆ B := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact hletters e he
  simpa only [List.toFinset_card_of_nodup hsimple, List.length_map] using Finset.card_le_card hs

/-- Uniform finite powered catalogue for short unique-return walks. The number
of roots and pieces depends only on the finite branch/arc alphabets. -/
theorem finite_powered_catalogue {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (src : E → V) (B : Finset V) (w : List E) (hunique : UniqueFirstReturnWords src w)
    (hletters : ∀ e ∈ w, src e ∈ B) :
    ∃ ps : List (List E × ℕ), expandWordPowers ps = w ∧ ps.length ≤ 3 * B.card + 1 ∧
      ∀ p ∈ ps, p.1 ∈ boundedWordCatalogue E B.card ∧ p.1 ≠ [] ∧ 0 < p.2 := by
  obtain ⟨ps, hps, hlen, hroots⟩ := powered_decomposition_of_unique_first_returns src B w hunique hletters
  refine ⟨ps, hps, hlen, fun p hp => ?_⟩
  obtain ⟨hn, hs, hk, hb⟩ := hroots p hp
  exact ⟨simple_root_mem_catalogue src B p.1 hs hb, hn, hk⟩

/-- Explicit uniform bound for the number of root words in the catalogue. -/
theorem card_boundedWordCatalogue_le (E : Type*) [Fintype E] [DecidableEq E] (N : ℕ) :
    (boundedWordCatalogue E N).card ≤ ∑ k ∈ Finset.range (N + 1), Fintype.card E ^ k := by
  calc
    _ ≤ ∑ k : Fin (N + 1),
        ((Finset.univ : Finset (Fin k.val → E)).image List.ofFn).card := Finset.card_biUnion_le
    _ ≤ ∑ k : Fin (N + 1), Fintype.card E ^ k.val := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin k.val → E))) (f := List.ofFn))
    _ = _ := Fin.sum_univ_eq_sum_range (fun k => Fintype.card E ^ k) (N + 1)

/-- Replace each collapsed arc by its original digit word. -/
def decodeArcWord {E α : Type*} (code : E → List α) (w : List E) : List α := w.flatMap code

@[simp] theorem decodeArcWord_append {E α : Type*} (code : E → List α) (u v : List E) :
    decodeArcWord code (u ++ v) = decodeArcWord code u ++ decodeArcWord code v := List.flatMap_append

theorem decodeArcWord_wordPower {E α : Type*} (code : E → List α) (r : List E) (k : ℕ) :
    decodeArcWord code (wordPower r k) = wordPower (decodeArcWord code r) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPower_succ, decodeArcWord_append, ih, wordPower_succ]

theorem decodeArcWord_expand {E α : Type*} (code : E → List α) (ps : List (List E × ℕ)) :
    expandWordPowers (ps.map (fun p => (decodeArcWord code p.1, p.2))) =
      decodeArcWord code (expandWordPowers ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨r, k⟩
    simp only [List.map_cons, expandWordPowers_cons, decodeArcWord_append, decodeArcWord_wordPower, ih]

theorem decodeArcWord_nonempty {E α : Type*} (code : E → List α)
    (hcode : ∀ e, code e ≠ []) {r : List E} (hr : r ≠ []) : decodeArcWord code r ≠ [] := by
  cases r with
  | nil => exact (hr rfl).elim
  | cons e r =>
    intro h
    exact hcode e (List.append_eq_nil_iff.mp h).1

theorem decodeArcWord_length_le {E α : Type*} (code : E → List α) (L : ℕ)
    (hcode : ∀ e, (code e).length ≤ L) (r : List E) :
    (decodeArcWord code r).length ≤ r.length * L := by
  induction r with
  | nil => simp [decodeArcWord]
  | cons e r ih =>
    change (code e ++ decodeArcWord code r).length ≤ (e :: r).length * L
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (hcode e) ih |>.trans_eq (Nat.add_comm _ _)

/-- Decode the finite powered catalogue back to digit words. The root-length bound
is the branch count times the maximum collapsed-arc length. -/
theorem decoded_finite_powered_catalogue {E V α : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq α]
    (src : E → V) (B : Finset V) (code : E → List α) (L : ℕ)
    (hcode : ∀ e, code e ≠ []) (hcodeL : ∀ e, (code e).length ≤ L)
    (w : List E) (hunique : UniqueFirstReturnWords src w) (hletters : ∀ e ∈ w, src e ∈ B) :
    ∃ ps : List (List α × ℕ), expandWordPowers ps = decodeArcWord code w ∧
      ps.length ≤ 3 * B.card + 1 ∧ ∀ p ∈ ps,
        p.1 ∈ (boundedWordCatalogue E B.card).image (decodeArcWord code) ∧
          p.1 ≠ [] ∧ 0 < p.2 ∧ p.1.length ≤ B.card * L := by
  obtain ⟨ps, hps, hlen, hroots⟩ := finite_powered_catalogue src B w hunique hletters
  refine ⟨ps.map (fun p => (decodeArcWord code p.1, p.2)), ?_, by simpa using hlen, ?_⟩
  · rw [decodeArcWord_expand, hps]
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hcat, hr0, hk⟩ := hroots r hr
    refine ⟨Finset.mem_image.mpr ⟨r.1, hcat, rfl⟩, decodeArcWord_nonempty code hcode hr0, hk, ?_⟩
    exact (decodeArcWord_length_le code L hcodeL r.1).trans
      (Nat.mul_le_mul_right L ((mem_boundedWordCatalogue_iff _ _).mp hcat))

end PoweredCatalogueWords

section PoweredClock

/-- Ragged chunk decompositions with at most `J` pieces per chunk inherit the
paper's two-sided clock. The two boundary chunks account for the constant `2`. -/
theorem powered_clock_of_chunk_bounds (u : ℕ → ℝ) (chunk : ℕ → ℕ) {J : ℕ} (hJ : 0 < J)
    {q U : ℝ} (hq : 0 ≤ q)
    (hpiece : ∀ n, u (n + 1) - u n ≤ U * q)
    (hcount : ∀ j l, j < l → l - j ≤ J * ((chunk l - chunk j) + 1))
    (hfull : ∀ j l, j < l → q * (((chunk l - chunk j - 1 : ℕ) : ℝ)) ≤ u l - u j)
    {j l : ℕ} (hjl : j < l) :
    (((l - j : ℕ) : ℝ) / J - 2) * q ≤ u l - u j ∧
      u l - u j ≤ U * q * ((l - j : ℕ) : ℝ) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hcount' : ((l - j : ℕ) : ℝ) ≤ (J : ℝ) * (((chunk l - chunk j - 1 : ℕ) : ℝ) + 2) := by
    have haux : chunk l - chunk j + 1 ≤ chunk l - chunk j - 1 + 2 := by omega
    have h := (hcount j l hjl).trans (Nat.mul_le_mul_left J haux)
    exact_mod_cast h
  have hquot : ((l - j : ℕ) : ℝ) / J - 2 ≤ ((chunk l - chunk j - 1 : ℕ) : ℝ) := by
    have h := (div_le_iff₀ hJR).mpr (by nlinarith :
      ((l - j : ℕ) : ℝ) ≤ ((((chunk l - chunk j - 1 : ℕ) : ℝ) + 2) * J))
    linarith
  refine ⟨(mul_le_mul_of_nonneg_right hquot hq).trans (by simpa [mul_comm] using hfull j l hjl), ?_⟩
  have hspan (k : ℕ) : u (j + k) - u j ≤ U * q * (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hpiece (j + k)
      rw [show j + k + 1 = j + (k + 1) by omega] at h
      push_cast
      nlinarith
  simpa only [Nat.add_sub_of_le hjl.le] using hspan (l - j)

end PoweredClock

section RauzyCounting

/-- The out-degree of a vertex for a finite surjective edge-to-source map. -/
def sourceDegree {E V : Type*} [Fintype E] [DecidableEq V] (src : E → V) (v : V) : ℕ :=
  Fintype.card {e : E // src e = v}

/-- The two combinatorial counts used before collapsing a Rauzy graph:
there are at most `s = |E|-|V|` branches and at most `2s` outgoing branch arcs. -/
theorem branching_and_arc_count_le {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (src : E → V) (hsurj : Function.Surjective src) :
    let B := Finset.univ.filter (fun v : V => 1 < sourceDegree src v)
    B.card ≤ Fintype.card E - Fintype.card V ∧
      (∑ v ∈ B, sourceDegree src v) ≤ 2 * (Fintype.card E - Fintype.card V) := by
  classical
  let B := Finset.univ.filter (fun v : V => 1 < sourceDegree src v)
  have hdeg (v : V) : 1 ≤ sourceDegree src v := by
    obtain ⟨e, he⟩ := hsurj v
    have : Nonempty {e : E // src e = v} := ⟨⟨e, he⟩⟩
    exact Fintype.card_pos_iff.mpr this
  have hsum : (∑ v : V, sourceDegree src v) = Fintype.card E := by
    simpa only [sourceDegree, Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv src)
  have hbalance : (∑ v : V, (sourceDegree src v - 1)) + Fintype.card V = Fintype.card E := by
    calc
      _ = ∑ v : V, (sourceDegree src v - 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = ∑ v : V, sourceDegree src v := Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hdeg v))
      _ = _ := hsum
  have hexcess : (∑ v : V, (sourceDegree src v - 1)) = Fintype.card E - Fintype.card V := by omega
  have hbranches : B.card ≤ Fintype.card E - Fintype.card V := by
    calc
      _ = ∑ v : V, if 1 < sourceDegree src v then 1 else 0 := by
        simp [B]
      _ ≤ ∑ v : V, (sourceDegree src v - 1) := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs <;> omega
      _ = _ := hexcess
  have hbranchbalance : (∑ v ∈ B, (sourceDegree src v - 1)) + B.card =
      ∑ v ∈ B, sourceDegree src v := by
    calc
      _ = ∑ v ∈ B, (sourceDegree src v - 1 + 1) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hdeg v))
  have hbranchexcess : (∑ v ∈ B, (sourceDegree src v - 1)) ≤
      Fintype.card E - Fintype.card V := by
    rw [← hexcess]
    dsimp only [B]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro v _
    split_ifs <;> omega
  exact ⟨hbranches, by dsimp only [B] at *; omega⟩

/-- Averaging the complexity increments gives a scale in the upper half of `[0,N]`
with uniformly bounded branching excess. -/
theorem exists_small_complexity_increment (p : ℕ → ℕ) {N C : ℕ} (hN : 2 ≤ N)
    (hbound : p N ≤ C * N) :
    ∃ q : ℕ, N / 2 ≤ q ∧ q < N ∧ p (q + 1) - p q ≤ 2 * C := by
  by_contra! hbad
  have hgrowth (k : ℕ) (hk : k ≤ N - N / 2) :
      p (N / 2) + (2 * C + 1) * k ≤ p (N / 2 + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hq : N / 2 + k < N := by omega
      have h := hbad (N / 2 + k) (by omega) hq
      have hi := ih (by omega)
      have hs : (2 * C + 1) * (k + 1) = (2 * C + 1) * k + (2 * C + 1) := by ring
      rw [hs]
      rw [show N / 2 + (k + 1) = (N / 2 + k) + 1 by omega]
      omega
  have h := hgrowth (N - N / 2) le_rfl
  rw [Nat.add_sub_of_le (by omega : N / 2 ≤ N)] at h
  have hhalf : N ≤ 2 * (N - N / 2) := by omega
  have hpos : 0 < N - N / 2 := by omega
  nlinarith

end RauzyCounting

end DleenMath.AlgebraicBaseComplexity
