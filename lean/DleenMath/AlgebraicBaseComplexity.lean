import Mathlib

/-! # Factor complexity, rational overlaps, and greedy expansions -/

namespace DleenMath.AlgebraicBaseComplexity

open Filter
open scoped BigOperators Topology

section Factors

variable {α : Type*}

/-- The length-`m` word beginning at position `i`. -/
def factor (a : ℕ → α) (i m : ℕ) : Fin m → α := fun j => a (i + j.val)

def factorSet (a : ℕ → α) (m : ℕ) : Set (Fin m → α) :=
  Set.range (fun i => factor a i m)

/-- For a finite factor set, this is the number of distinct factors. -/
noncomputable def factorComplexity (a : ℕ → α) (m : ℕ) : ℕ :=
  (factorSet a m).ncard

def EventuallyPeriodic (a : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, a (n + p) = a n

def BoundedFactorComplexity (a : ℕ → α) (B : ℕ) : Prop :=
  ∀ m, (factorSet a m).Finite ∧ factorComplexity a m ≤ B

private theorem pigeonhole_values {f : ℕ → α} {S : Finset α} {k : ℕ}
    (hS : S.card ≤ k) (hf : ∀ i, f i ∈ S) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  have hcard : S.card < (Finset.range (k + 1)).card := by simpa using Nat.lt_succ_of_le hS
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun i _ => hf i)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨i, j, hlt, by omega, heq⟩
  · exact ⟨j, i, hlt, by omega, heq.symm⟩

/-- A cover by at most `k` words forces a repetition among starts from `0` through `k`. -/
theorem pigeonhole_equal_factor_of_complexity {a : ℕ → α} {m k : ℕ}
    {S : Finset (Fin m → α)} (hS : S.card ≤ k) (ha : ∀ i, factor a i m ∈ S) :
    ∃ i j, i < j ∧ j ≤ k ∧ factor a i m = factor a j m :=
  pigeonhole_values hS ha

/-- At a plateau of factor complexity every observed word has a unique right extension. -/
theorem eventuallyPeriodic_of_bounded_factors {a : ℕ → α} {B : ℕ}
    (h : BoundedFactorComplexity a B) : EventuallyPeriodic a := by
  let words (m : ℕ) := (h m).1.toFinset
  have hmem (m : ℕ) (w : Fin m → α) : w ∈ words m ↔ ∃ i, factor a i m = w := by
    simp [words, factorSet]
  let dropLast (m : ℕ) (w : Fin (m + 1) → α) : Fin m → α := fun j => w j.castSucc
  have hprefix (m i : ℕ) : dropLast m (factor a i (m + 1)) = factor a i m := rfl
  have hmaps (m : ℕ) : Set.MapsTo (dropLast m) (words (m + 1)) (words m) := by
    intro w hw
    obtain ⟨i, rfl⟩ := (hmem _ _).mp hw
    exact (hmem _ _).mpr ⟨i, (hprefix m i).symm⟩
  have hsurj (m : ℕ) : Set.SurjOn (dropLast m) (words (m + 1)) (words m) := by
    intro w hw
    obtain ⟨i, rfl⟩ := (hmem _ _).mp hw
    exact ⟨factor a i (m + 1), (hmem _ _).mpr ⟨i, rfl⟩, hprefix m i⟩
  have hcard (m : ℕ) : (words m).card ≤ B :=
    (Set.ncard_eq_toFinset_card _ (h m).1).symm ▸ (h m).2
  have hmono (m : ℕ) : (words m).card ≤ (words (m + 1)).card :=
    Finset.card_le_card_of_surjOn _ (hsurj m)
  obtain ⟨m, _, heq⟩ : ∃ m ≤ B, (words m).card = (words (m + 1)).card := by
    by_contra! hne
    have hgrowth (m : ℕ) (hm : m ≤ B + 1) : m ≤ (words m).card := by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt := lt_of_le_of_ne (hmono m) (hne m (by omega))
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hlt)
    exact (Nat.not_succ_le_self B) ((hgrowth (B + 1) le_rfl).trans (hcard (B + 1)))
  have hext := Finset.injOn_of_surjOn_of_card_le _ (hmaps m) (hsurj m) heq.ge
  obtain ⟨i, j, hij, _, hfirst⟩ :=
    pigeonhole_equal_factor_of_complexity (hcard m) (fun i => (hmem _ _).mpr ⟨i, rfl⟩)
  let p := j - i
  have hip : i + p = j := Nat.add_sub_of_le hij.le
  have hblocks (n : ℕ) (hin : i ≤ n) : factor a n m = factor a (n + p) m := by
    induction n, hin using Nat.le_induction with
    | base => simpa only [hip] using hfirst
    | succ n hin ih =>
        have hl := hext ((hmem _ _).mpr ⟨n, rfl⟩) ((hmem _ _).mpr ⟨n + p, rfl⟩)
          ((hprefix m n).trans (ih.trans (hprefix m (n + p)).symm))
        funext k
        simpa [factor, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          congrFun hl k.succ
  refine ⟨i, p, Nat.sub_pos_of_lt hij, fun n hn => ?_⟩
  have hl := hext ((hmem _ _).mpr ⟨n, rfl⟩) ((hmem _ _).mpr ⟨n + p, rfl⟩)
    ((hprefix m n).trans ((hblocks n hn).trans (hprefix m (n + p)).symm))
  simpa [factor] using (congrFun hl (0 : Fin (m + 1))).symm

end Factors

section BlockCoding

/-- The binary word with ones at the powers of two. -/
def powTwoWord (k : ℕ) : Bool := decide (∃ j : Fin (k + 1), k = 2 ^ j.val)

private theorem powTwoWord_eq_true (k : ℕ) :
    powTwoWord k = true ↔ ∃ j : ℕ, k = 2 ^ j := by
  simp only [powTwoWord, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j.val, hj⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.le_succ _)⟩, rfl⟩

/-- After any power of two, the next one is at least that far away. -/
private theorem powTwoWord_gap {i j : ℕ} (hij : i < j)
    (hi : powTwoWord i = true) (hj : powTwoWord j = true) : i ≤ j - i := by
  obtain ⟨a, rfl⟩ := (powTwoWord_eq_true _).mp hi
  obtain ⟨b, rfl⟩ := (powTwoWord_eq_true _).mp hj
  have hab := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hij
  have hnext := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 1 ≤ b by omega)
  rw [pow_succ] at hnext
  omega

/-- Every proposed period eventually fits in a gap between ones. -/
theorem powTwoWord_not_eventuallyPeriodic : ¬ EventuallyPeriodic powTwoWord := by
  rintro ⟨N, p, hp, hperiod⟩
  have hk : N + p < 2 ^ (N + p) := Nat.lt_pow_self (by decide)
  have htrue : powTwoWord (2 ^ (N + p)) = true :=
    (powTwoWord_eq_true _).mpr ⟨N + p, rfl⟩
  have hnext := (hperiod (2 ^ (N + p)) (by omega)).trans htrue
  have hgap := powTwoWord_gap (by omega) htrue hnext
  omega

/-- Before the first power at least `n` there are fewer than `2n` starts.
After that point each length-`n` factor has at most one true entry. -/
theorem powTwoWord_factorComplexity_le (n : ℕ) (hn : 1 ≤ n) :
    factorComplexity powTwoWord n ≤ 3 * n + 1 := by
  classical
  let k := Nat.clog 2 n
  have hlarge : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hsmall : 2 ^ k < 2 * n := by
    by_cases h : n = 1
    · simp [k, h]
    have hn' : 1 < n := by omega
    have hp : 2 ^ (k - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn'
    have hk : k ≠ 0 := by
      intro hz
      simp [hz] at hlarge
      omega
    have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    omega
  let early := (Finset.range (2 ^ k)).image (fun i => factor powTwoWord i n)
  let sparse (x : Option (Fin n)) (j : Fin n) : Bool := decide (x = some j)
  let late := Finset.univ.image sparse
  have hcover : factorSet powTwoWord n ⊆ (↑(early ∪ late) : Set (Fin n → Bool)) := by
    rintro _ ⟨i, rfl⟩
    change factor powTwoWord i n ∈ early ∪ late
    by_cases hi : i < 2 ^ k
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    by_cases h : ∃ j : Fin n, powTwoWord (i + j.val) = true
    · obtain ⟨j, hj⟩ := h
      refine ⟨some j, Finset.mem_univ _, ?_⟩
      funext l
      change decide (some j = some l) = powTwoWord (i + l.val)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Option.some.injEq]
      refine ⟨fun e => e ▸ hj, fun hl => Fin.ext ?_⟩
      rcases lt_trichotomy j.val l.val with hlt | heq | hlt
      · have := powTwoWord_gap (by omega) hj hl
        omega
      · exact heq
      · have := powTwoWord_gap (by omega) hl hj
        omega
    · refine ⟨none, Finset.mem_univ _, ?_⟩
      funext l
      simpa [sparse, factor] using (Bool.eq_false_iff.mpr (fun hl => h ⟨l, hl⟩)).symm
  have hearly : early.card ≤ 2 ^ k := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hlate : late.card ≤ n + 1 := by
    simpa [late] using (Finset.card_image_le (s := Finset.univ) (f := sparse))
  calc
    factorComplexity powTwoWord n ≤ (early ∪ late).card := by
      simpa only [factorComplexity, Set.ncard_coe_finset] using
        Set.ncard_le_ncard hcover (early ∪ late).finite_toSet
    _ ≤ early.card + late.card := Finset.card_union_le _ _
    _ ≤ 3 * n + 1 := by omega

/-- Read the selected block at the offset given by the remainder modulo its length. -/
def blockCode {m : ℕ} (hm : 1 ≤ m) (U V : Fin m → ℤ) (w : ℕ → Bool) (k : ℕ) : ℤ :=
  if w (k / m) then U ⟨k % m, Nat.mod_lt _ hm⟩ else V ⟨k % m, Nat.mod_lt _ hm⟩

private theorem blockCode_aligned {m : ℕ} (hm : 1 ≤ m) (U V : Fin m → ℤ) (w : ℕ → Bool)
    (i : ℕ) (j : Fin m) :
    blockCode hm U V w (i * m + j.val) = if w i then U j else V j := by
  have hdiv : (i * m + j.val) / m = i := by
    rw [Nat.mul_comm i m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i * m + j.val) % m = j.val := Nat.mul_add_mod_of_lt j.isLt
  have hj : (⟨(i * m + j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = j := Fin.ext hmod
  rw [blockCode, hdiv, hj]

private theorem not_eventuallyPeriodic_blockCode {m : ℕ} (hm : 1 ≤ m) {U V : Fin m → ℤ}
    (hUV : U ≠ V) {w : ℕ → Bool} (hw : ¬ EventuallyPeriodic w) :
    ¬ EventuallyPeriodic (blockCode hm U V w) := by
  rintro ⟨N, p, hp, hperiod⟩
  apply hw
  refine ⟨N, p, hp, fun i hi => ?_⟩
  have hmul (k : ℕ) (hk : N ≤ k) (l : ℕ) :
      blockCode hm U V w (k + l * p) = blockCode hm U V w k := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hperiod _ (by omega), ih]
  have hblocks (j : Fin m) :
      (if w (i + p) then U j else V j) = if w i then U j else V j := by
    rw [← blockCode_aligned hm, ← blockCode_aligned hm]
    rw [show (i + p) * m + j.val = (i * m + j.val) + m * p by ring]
    exact hmul _ (hi.trans ((Nat.le_mul_of_pos_right i hm).trans (Nat.le_add_right _ _))) m
  cases hl : w (i + p) <;> cases hr : w i
  · rfl
  · exact (hUV (funext (fun j => by simpa [hl, hr] using (hblocks j).symm))).elim
  · exact (hUV (funext (fun j => by simpa [hl, hr] using hblocks j))).elim
  · rfl

private theorem factorComplexity_blockCode_le {m : ℕ} (hm : 1 ≤ m) (U V : Fin m → ℤ)
    (w : ℕ → Bool) (n : ℕ) :
    factorComplexity (blockCode hm U V w) n ≤ m * factorComplexity w (n + 1) := by
  classical
  have hinput := Set.toFinite (factorSet w (n + 1))
  let input := hinput.toFinset
  let read (r : Fin m) (v : Fin (n + 1) → Bool) (j : Fin n) : ℤ :=
    let q : Fin (n + 1) := ⟨(r.val + j.val) / m, by
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      have h := Nat.le_mul_of_pos_right n hm
      rw [Nat.succ_mul]
      omega⟩
    let s : Fin m := ⟨(r.val + j.val) % m, Nat.mod_lt _ hm⟩
    if v q then U s else V s
  let cover := (Finset.univ ×ˢ input).image (fun p : Fin m × (Fin (n + 1) → Bool) =>
    read p.1 p.2)
  have hcover : factorSet (blockCode hm U V w) n ⊆ (↑cover : Set (Fin n → ℤ)) := by
    rintro _ ⟨i, rfl⟩
    change factor (blockCode hm U V w) i n ∈ cover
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
    simp only [read, factor, blockCode, hdiv, hmod, r]
    rfl
  calc
    factorComplexity (blockCode hm U V w) n ≤ cover.card := by
      simpa only [factorComplexity, Set.ncard_coe_finset] using
        Set.ncard_le_ncard hcover cover.finite_toSet
    _ ≤ (Finset.univ ×ˢ input).card := Finset.card_image_le
    _ = m * factorComplexity w (n + 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card,
        factorComplexity]

end BlockCoding

section Overlaps

open Polynomial

/-- Evaluation of a finite word at the contracting ratio `Q / P`. -/
def wordVal (P Q : ℕ) {m : ℕ} (U : Fin m → ℤ) : ℚ :=
  ∑ j : Fin m, (U j : ℚ) * ((Q : ℚ) / P) ^ j.val

def HasExactOverlap (P Q : ℕ) (A : Finset ℤ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∃ U V : Fin m → ℤ,
    (∀ j, U j ∈ A) ∧ (∀ j, V j ∈ A) ∧ U ≠ V ∧ wordVal P Q U = wordVal P Q V

/-- The diameter of an alphabet, with diameter zero for the empty alphabet. -/
def maxDiff (A : Finset ℤ) : ℤ :=
  ((A.image₂ (fun u v => (u - v).natAbs) A).sup id : ℕ)

/-- Radius of the finite carry graph for `Q < P`. -/
def diffBound (P Q : ℕ) (A : Finset ℤ) : ℕ :=
  (maxDiff A / ((P : ℤ) - Q)).toNat

def OverlapEdge (P Q : ℕ) (A : Finset ℤ) (b b' : ℤ) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, (P : ℤ) * b - (Q : ℤ) * b' = u - v

/-- A closed walk based at zero which visits a nonzero vertex. -/
def OverlapCycle (P Q : ℕ) (A : Finset ℤ) : Prop :=
  ∃ (m : ℕ) (b : ℕ → ℤ), 1 ≤ m ∧ b 0 = 0 ∧ b m = 0 ∧
    (∃ j < m, b j ≠ 0) ∧ (∀ j < m, OverlapEdge P Q A (b j) (b (j + 1))) ∧
    (∀ j ≤ m, |b j| * ((P : ℤ) - Q) ≤ maxDiff A)

/-- The carry bound cuts out the integer interval of radius `diffBound P Q A`. -/
theorem overlap_vertex_iff_mem_Icc {P Q : ℕ} (hQP : Q < P) (A : Finset ℤ) (b : ℤ) :
    |b| * ((P : ℤ) - Q) ≤ maxDiff A ↔
      b ∈ Finset.Icc (-(diffBound P Q A : ℤ)) (diffBound P Q A : ℤ) := by
  have hgap : 0 < (P : ℤ) - Q := sub_pos.mpr (by exact_mod_cast hQP)
  have hΔ : 0 ≤ maxDiff A := Int.natCast_nonneg _
  rw [Finset.mem_Icc, ← abs_le, diffBound, Int.toNat_of_nonneg (Int.ediv_nonneg hΔ hgap.le)]
  exact (Int.le_ediv_iff_mul_le hgap).symm

private noncomputable def differencePolynomial {m : ℕ} (U V : Fin m → ℤ) : ℤ[X] :=
  ∑ j : Fin m, monomial j.val (U j - V j)

private theorem differencePolynomial_coeff {m : ℕ} (U V : Fin m → ℤ) (j : Fin m) :
    (differencePolynomial U V).coeff j.val = U j - V j := by
  classical
  rw [differencePolynomial, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [coeff_monomial, (show k.val ≠ j.val from fun h => hkj (Fin.ext h))]
  · simp

private theorem differencePolynomial_eval {P Q m : ℕ} (U V : Fin m → ℤ) :
    aeval ((Q : ℚ) / P) (differencePolynomial U V) = wordVal P Q U - wordVal P Q V := by
  simp [differencePolynomial, aeval_monomial, wordVal, Finset.sum_sub_distrib]

private theorem integer_carries_of_overlap {P Q m : ℕ} (hP : 0 < P)
    (hcop : Nat.Coprime P Q) {U V : Fin m → ℤ} (hUV : U ≠ V)
    (hval : wordVal P Q U = wordVal P Q V) :
    ∃ b : ℕ → ℤ, b 0 = 0 ∧ b m = 0 ∧
      ∀ j : Fin m, (P : ℤ) * b j.val - (Q : ℤ) * b (j.val + 1) = U j - V j := by
  let f := differencePolynomial U V
  let g : ℤ[X] := C (P : ℤ) * X - C (Q : ℤ)
  have hPz : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hPr : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hgprim : g.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hcoeff := (C_dvd_iff_dvd_coeff r g).mp hr
    have hrP : r ∣ (P : ℤ) := by simpa [g, C_mul_X_eq_monomial] using hcoeff 1
    have hrQ : r ∣ (Q : ℤ) := by simpa [g, C_mul_X_eq_monomial] using hcoeff 0
    exact hcop.isCoprime.isUnit_of_dvd' hrP hrQ
  have hgdeg : g.natDegree = 1 := by
    dsimp [g]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X _ hPz
    · change (C (Q : ℤ)).natDegree < (C (P : ℤ) * X).natDegree
      rw [natDegree_C, natDegree_C_mul_X _ hPz]
      omega
  have hr : (X - C ((Q : ℚ) / P)) ∣ f.map (algebraMap ℤ ℚ) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    exact (differencePolynomial_eval U V).trans (sub_eq_zero.mpr hval)
  have hgmap : g.map (algebraMap ℤ ℚ) = C (P : ℚ) * (X - C ((Q : ℚ) / P)) := by
    have hconst : C (P : ℚ) * C ((Q : ℚ) / P) = C (Q : ℚ) := by
      rw [← C_mul, mul_div_cancel₀ _ hPr]
    dsimp only [g]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_C, mul_sub, hconst]
    simp only [map_natCast]
  obtain ⟨q, hq⟩ : g ∣ f := by
    exact (hgprim.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr (by
      rw [hgmap]
      exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hPr)).mul_left_dvd.mpr hr)
  have hfne : f ≠ 0 := by
    intro hf
    apply hUV
    funext j
    exact sub_eq_zero.mp ((differencePolynomial_coeff U V j).symm.trans
      (by change f.coeff j.val = 0; rw [hf, coeff_zero]))
  have hqne : q ≠ 0 := by
    intro hzero
    exact hfne (by simp [hq, hzero])
  have hfdeg : f.natDegree ≤ m - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (by have := j.isLt; omega)
  have hqdeg : q.natDegree + 1 ≤ m - 1 := by
    simpa [hq, natDegree_mul hgprim.ne_zero hqne, hgdeg, Nat.add_comm] using hfdeg
  let b : ℕ → ℤ
    | 0 => 0
    | n + 1 => q.coeff n
  have hm : m ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨b, rfl, coeff_eq_zero_of_natDegree_lt (by omega), fun j => ?_⟩
  have hc := congrArg (fun p : ℤ[X] => p.coeff j.val) hq
  rw [differencePolynomial_coeff U V j] at hc
  cases hj : j.val with
  | zero =>
      rw [hj] at hc
      simpa [g, b, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero] using hc.symm
  | succ l =>
      rw [hj] at hc
      simpa [g, b, sub_mul, mul_assoc, coeff_sub, coeff_X_mul, coeff_C_mul] using hc.symm

private theorem carry_step {P Q : ℕ} {A : Finset ℤ} {b b' : ℤ}
    (hP : 0 < (P : ℤ)) (hgap : 0 ≤ (P : ℤ) - Q) (hedge : OverlapEdge P Q A b b') :
    (|b| * ((P : ℤ) - Q)) * P ≤
      maxDiff A * ((P : ℤ) - Q) + (Q : ℤ) * (|b'| * ((P : ℤ) - Q)) := by
  obtain ⟨u, hu, v, hv, heq⟩ := hedge
  have hd : |u - v| ≤ maxDiff A := by
    rw [← Int.natCast_natAbs, maxDiff, Int.ofNat_le]
    exact Finset.le_sup (f := id)
      (Finset.mem_image₂_of_mem (f := fun u v : ℤ => (u - v).natAbs) hu hv)
  have hsum : (P : ℤ) * b = u - v + (Q : ℤ) * b' := by linarith
  have hstep : (P : ℤ) * |b| ≤ maxDiff A + (Q : ℤ) * |b'| := by
    calc
      (P : ℤ) * |b| = |(P : ℤ) * b| := by rw [abs_mul, abs_of_pos hP]
      _ ≤ |u - v| + |(Q : ℤ) * b'| := hsum ▸ abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg Q)]; gcongr
  linarith only [mul_le_mul_of_nonneg_right hstep hgap]

private theorem carry_bound {P Q m : ℕ} {A : Finset ℤ} {b : ℕ → ℤ}
    (hQP : Q < P) (hm : b m = 0)
    (hedge : ∀ j < m, OverlapEdge P Q A (b j) (b (j + 1))) :
    ∀ j ≤ m, |b j| * ((P : ℤ) - Q) ≤ maxDiff A := by
  have hgap : 0 < (P : ℤ) - Q := sub_pos.mpr (by exact_mod_cast hQP)
  have hP : 0 < (P : ℤ) := by exact_mod_cast (show 0 < P by omega)
  have hQ : 0 ≤ (Q : ℤ) := by positivity
  intro j hj
  refine Nat.decreasingInduction (motive := fun j _ => |b j| * ((P : ℤ) - Q) ≤ maxDiff A)
    ?_ ?_ hj
  · intro k hk ih
    apply le_of_mul_le_mul_right _ hP
    linarith only [carry_step hP hgap.le (hedge k hk), mul_le_mul_of_nonneg_left ih hQ]
  · rw [hm, abs_zero, zero_mul]
    exact Int.natCast_nonneg _

/-- In the finite backward recurrence the terminal zero starts strictly below the
geometric bound, and a positive `Q` preserves that strict inequality. -/
theorem overlap_carry_strict_bound {P Q m : ℕ} {A : Finset ℤ} {b : ℕ → ℤ}
    (hQ : 1 ≤ Q) (hQP : Q < P) (hΔ : 0 < maxDiff A) (hm : b m = 0)
    (hedge : ∀ j < m, OverlapEdge P Q A (b j) (b (j + 1))) :
    ∀ j ≤ m, |b j| * ((P : ℤ) - Q) < maxDiff A := by
  have hgap : 0 < (P : ℤ) - Q := sub_pos.mpr (by exact_mod_cast hQP)
  have hP : 0 < (P : ℤ) := by exact_mod_cast (show 0 < P by omega)
  have hQ' : 0 < (Q : ℤ) := by exact_mod_cast hQ
  intro j hj
  refine Nat.decreasingInduction (motive := fun j _ => |b j| * ((P : ℤ) - Q) < maxDiff A)
    ?_ (by simpa [hm]) hj
  intro k hk ih
  apply lt_of_mul_lt_mul_right _ hP.le
  linarith only [carry_step hP hgap.le (hedge k hk), mul_lt_mul_of_pos_left ih hQ']

/-- Exact overlaps are precisely nontrivial closed walks in the finite carry graph. -/
theorem exact_overlap_iff_nonzero_cycle {P Q : ℕ} {A : Finset ℤ}
    (hQP : Q < P) (hcop : Nat.Coprime P Q) :
    HasExactOverlap P Q A ↔ OverlapCycle P Q A := by
  have hP : 0 < P := by omega
  have hPr : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  constructor
  · rintro ⟨m, hm, U, V, hU, hV, hUV, hval⟩
    obtain ⟨b, h0, hb, hrec⟩ := integer_carries_of_overlap hP hcop hUV hval
    have hedge (j : ℕ) (hj : j < m) : OverlapEdge P Q A (b j) (b (j + 1)) :=
      ⟨U ⟨j, hj⟩, hU _, V ⟨j, hj⟩, hV _, hrec ⟨j, hj⟩⟩
    refine ⟨m, b, hm, h0, hb, ?_, hedge, carry_bound hQP hb hedge⟩
    by_contra! hz
    apply hUV
    funext j
    have hnext : b (j.val + 1) = 0 := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
      · exact hz _ hlt
      · rw [show j.val + 1 = m from heq, hb]
    exact sub_eq_zero.mp (by simpa [hz _ j.isLt, hnext] using (hrec j).symm)
  · rintro ⟨m, b, hm, h0, hb, ⟨k, hkm, hk⟩, hedge, _⟩
    choose U hU V hV hrec using fun j : Fin m => hedge j.val j.isLt
    refine ⟨m, hm, U, V, hU, hV, ?_, ?_⟩
    · intro heq
      have hz (j : ℕ) (hj : j ≤ m) : b j = 0 := by
        refine Nat.decreasingInduction (motive := fun j _ => b j = 0) ?_ hb hj
        intro j hj ih
        have h := hrec ⟨j, hj⟩
        simp [ih, heq] at h
        exact h.resolve_left (by exact_mod_cast hP.ne')
      exact hk (hz k hkm.le)
    · let t : ℚ := Q / (P : ℚ)
      let c (j : ℕ) : ℚ := (P : ℚ) * (b j : ℚ) * t ^ j
      apply sub_eq_zero.mp
      simp only [wordVal, ← Finset.sum_sub_distrib, ← sub_mul]
      calc
        (∑ j : Fin m, ((U j : ℚ) - V j) * t ^ j.val) =
            ∑ j : Fin m, (c j.val - c (j.val + 1)) := by
          apply Finset.sum_congr rfl
          intro j _
          have h : (P : ℚ) * (b j.val : ℚ) - (Q : ℚ) * (b (j.val + 1) : ℚ) =
              (U j : ℚ) - V j := by exact_mod_cast hrec j
          rw [← h]
          simp only [c, pow_succ, t]
          field_simp
        _ = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => c j - c (j + 1))]
          calc
            _ = -(∑ j ∈ Finset.range m, (c (j + 1) - c j)) := by
              rw [← Finset.sum_neg_distrib]
              simp only [neg_sub]
            _ = 0 := by rw [Finset.sum_range_sub]; simp [c, h0, hb]

/-- Pairwise distinct residues modulo the denominator of `Q / P` forbid exact overlaps. -/
theorem no_overlap_of_distinct_mod_P {P Q : ℕ} {A : Finset ℤ}
    (hQP : Q < P) (hcop : Nat.Coprime P Q)
    (hres : ∀ u ∈ A, ∀ v ∈ A, u ≡ v [ZMOD (P : ℤ)] → u = v) :
    ¬ HasExactOverlap P Q A := by
  intro h
  obtain ⟨m, b, _, _, hm, ⟨k, hkm, hk⟩, hedge, _⟩ :=
    (exact_overlap_iff_nonzero_cycle hQP hcop).mp h
  have hP : (P : ℤ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
  have hz (j : ℕ) (hj : j ≤ m) : b j = 0 := by
    refine Nat.decreasingInduction (motive := fun j _ => b j = 0) ?_ hm hj
    intro j hj ih
    obtain ⟨u, hu, v, hv, heq⟩ := hedge j hj
    rw [ih, mul_zero, sub_zero] at heq
    have hmod : v ≡ u [ZMOD (P : ℤ)] := Int.modEq_iff_dvd.mpr ⟨b j, heq.symm⟩
    rwa [hres v hv u hu hmod, sub_self, mul_eq_zero, or_iff_right hP] at heq
  exact hk (hz k hkm.le)

/-- Pairwise distinct residues modulo the numerator of `Q / P` forbid exact overlaps. -/
theorem no_overlap_of_distinct_mod_Q {P Q : ℕ} {A : Finset ℤ}
    (hQ : 1 ≤ Q) (hQP : Q < P) (hcop : Nat.Coprime P Q)
    (hres : ∀ u ∈ A, ∀ v ∈ A, u ≡ v [ZMOD (Q : ℤ)] → u = v) :
    ¬ HasExactOverlap P Q A := by
  intro h
  obtain ⟨m, b, _, h0, _, ⟨k, hkm, hk⟩, hedge, _⟩ :=
    (exact_overlap_iff_nonzero_cycle hQP hcop).mp h
  have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  have hz (j : ℕ) (hj : j ≤ m) : b j = 0 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      obtain ⟨u, hu, v, hv, heq⟩ := hedge j (by omega)
      rw [ih (by omega), mul_zero, zero_sub, ← mul_neg] at heq
      have hmod : v ≡ u [ZMOD (Q : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-b (j + 1), heq.symm⟩
      rwa [hres v hv u hu hmod, sub_self, mul_eq_zero, or_iff_right hQ', neg_eq_zero] at heq
  exact hk (hz k hkm.le)

theorem alphabet_012_no_overlap_two_thirds : ¬ HasExactOverlap 3 2 ({0, 1, 2} : Finset ℤ) := by
  apply no_overlap_of_distinct_mod_P (by decide) (by decide)
  intro u hu v hv h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all [Int.ModEq]

/-- The same alphabet has a repeated residue modulo the numerator of `2 / 3`. -/
theorem alphabet_012_repeated_residue_mod_two :
    ∃ u ∈ ({0, 1, 2} : Finset ℤ), ∃ v ∈ ({0, 1, 2} : Finset ℤ), u ≠ v ∧ u ≡ v [ZMOD 2] :=
  ⟨0, by decide, 2, by decide, by decide, by decide⟩

private theorem alphabet_013_block_values :
    wordVal 3 2 (![1, 3] : Fin 2 → ℤ) = 3 ∧ wordVal 3 2 (![3, 0] : Fin 2 → ℤ) = 3 := by
  norm_num [wordVal, Fin.sum_univ_two]

theorem alphabet_013_overlap_control : HasExactOverlap 3 2 ({0, 1, 3} : Finset ℤ) := by
  refine ⟨2, by decide, ![1, 3], ![3, 0], ?_, ?_, ?_,
    alphabet_013_block_values.1.trans alphabet_013_block_values.2.symm⟩
  · intro j
    fin_cases j <;> decide
  · intro j
    fin_cases j <;> decide
  · intro h
    have := congrFun h (0 : Fin 2)
    norm_num at this

/-- The common value obtained by repeating either block in the overlapping pair. -/
theorem alphabet_013_periodic_block_value :
    wordVal 3 2 (![1, 3] : Fin 2 → ℤ) / (1 - ((2 : ℚ) / 3) ^ 2) = 27 / 5 ∧
    wordVal 3 2 (![3, 0] : Fin 2 → ℤ) / (1 - ((2 : ℚ) / 3) ^ 2) = 27 / 5 := by
  norm_num [alphabet_013_block_values.1, alphabet_013_block_values.2]

private theorem hasSum_blockCode {P Q m : ℕ} {A : Finset ℤ} (hQP : Q < P)
    (hm : 1 ≤ m) {U V : Fin m → ℤ} (hval : wordVal P Q U = wordVal P Q V)
    {w : ℕ → Bool} (ha : ∀ j, blockCode hm U V w j ∈ A) :
    HasSum (fun j : ℕ => (blockCode hm U V w j : ℝ) * ((Q : ℝ) / P) ^ j)
      ((wordVal P Q U / (1 - ((Q : ℚ) / P) ^ m) : ℚ) : ℝ) := by
  let t : ℝ := (Q : ℝ) / P
  let value : ℝ := wordVal P Q U
  let f (j : ℕ) : ℝ := (blockCode hm U V w j : ℝ) * t ^ j
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t < 1 := (div_lt_one (by exact_mod_cast (show 0 < P by omega))).mpr
    (by exact_mod_cast hQP)
  have hs : Summable f := by
    let B : ℝ := ∑ d ∈ A, |(d : ℝ)|
    refine ((hasSum_geometric_of_lt_one ht₀ ht₁).mul_left B).summable.of_norm_bounded ?_
    intro j
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht₀ j)]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun d : ℤ => |(d : ℝ)|)
        (fun d _ => abs_nonneg (d : ℝ)) (ha j)) (pow_nonneg ht₀ j)
  let : NeZero m := ⟨by omega⟩
  let e : (Σ _ : ℕ, Fin m) ≃ ℕ := (Equiv.sigmaEquivProd ℕ (Fin m)).trans (Nat.divModEquiv m).symm
  have hindex (i : ℕ) (j : Fin m) : e ⟨i, j⟩ = i * m + j.val := rfl
  have hblock (i : ℕ) :
      HasSum (fun j : Fin m => (f ∘ e) ⟨i, j⟩) (value * (t ^ m) ^ i) := by
    let W : Fin m → ℤ := if w i then U else V
    have hdecode (j : Fin m) : blockCode hm U V w (e ⟨i, j⟩) = W j := by
      rw [hindex, blockCode_aligned]
      cases hw : w i <;> simp [W, hw]
    have hvalue : wordVal P Q W = wordVal P Q U := by
      cases hw : w i <;> simp [W, hw, hval]
    have hvalReal (W : Fin m → ℤ) : (wordVal P Q W : ℝ) = ∑ j : Fin m, (W j : ℝ) * t ^ j.val := by
      simp [wordVal, t]
    have hsum : (∑ j : Fin m, (f ∘ e) ⟨i, j⟩) = value * (t ^ m) ^ i := by
      rw [show value = (wordVal P Q W : ℝ) by simp only [value, hvalue], hvalReal, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply, f]
      rw [hdecode, hindex, pow_add, Nat.mul_comm i m, pow_mul]
      ring
    rw [← hsum]
    exact hasSum_fintype _
  have hgeom := (hasSum_geometric_of_lt_one (pow_nonneg ht₀ m)
    (pow_lt_one₀ ht₀ ht₁ (by omega : m ≠ 0))).mul_left value
  have hsum : HasSum f (value * (1 - t ^ m)⁻¹) :=
    e.hasSum_iff.mp (hgeom.sigma_of_hasSum hblock (e.summable_iff.mpr hs))
  simpa [f, value, t, div_eq_mul_inv] using hsum

/-- Two distinct blocks with equal value give an aperiodic word of globally linear
factor complexity whose real sum is their common periodic-block value. -/
theorem exists_aperiodic_linear_complexity_common_val_of_overlap {P Q : ℕ} {A : Finset ℤ}
    (hQP : Q < P) (hoverlap : HasExactOverlap P Q A) :
    ∃ (a : ℕ → ℤ) (α : ℚ), (∀ j, a j ∈ A) ∧ ¬ EventuallyPeriodic a ∧
      (∃ C D : ℕ, ∀ n, factorComplexity a n ≤ C * n + D) ∧
      HasSum (fun j : ℕ => (a j : ℝ) * ((Q : ℝ) / P) ^ j) (α : ℝ) := by
  obtain ⟨m, hm, U, V, hU, hV, hUV, hval⟩ := hoverlap
  let a := blockCode hm U V powTwoWord
  have ha (j : ℕ) : a j ∈ A := by
    dsimp [a, blockCode]
    split
    · exact hU _
    · exact hV _
  refine ⟨a, wordVal P Q U / (1 - ((Q : ℚ) / P) ^ m), ha,
    not_eventuallyPeriodic_blockCode hm hUV powTwoWord_not_eventuallyPeriodic,
    ⟨3 * m, 4 * m, fun n => ?_⟩, hasSum_blockCode hQP hm hval ha⟩
  calc
    factorComplexity a n ≤ m * factorComplexity powTwoWord (n + 1) :=
      factorComplexity_blockCode_le hm U V powTwoWord n
    _ ≤ m * (3 * (n + 1) + 1) :=
      Nat.mul_le_mul_left m (powTwoWord_factorComplexity_le (n + 1) (by omega))
    _ = 3 * m * n + 4 * m := by ring

/-- In the absence of overlaps, a pair of tail states determines the intervening word. -/
theorem eventually_periodic_of_no_overlap_and_finite_tails {P Q : ℕ} {A : Finset ℤ}
    {a : ℕ → ℤ} {X : ℕ → ℚ} {S : Finset ℚ}
    (hno : ¬ HasExactOverlap P Q A) (ha : ∀ n, a n ∈ A) (hX : ∀ n, X n ∈ S)
    (htail : ∀ n m, X n - ((Q : ℚ) / P) ^ m * X (n + m) = wordVal P Q (factor a n m)) :
    EventuallyPeriodic a := by
  apply eventuallyPeriodic_of_bounded_factors (B := S.card ^ 2)
  intro m
  let values := (S ×ˢ S).image (fun p => p.1 - ((Q : ℚ) / P) ^ m * p.2)
  have hmaps : Set.MapsTo (wordVal P Q) (factorSet a m) (values : Set ℚ) := by
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨(X i, X (i + m)), Finset.mem_product.mpr ⟨hX _, hX _⟩,
      htail i m⟩
  have hinj : Set.InjOn (wordVal P Q) (factorSet a m) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ heq
    cases m with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      by_contra hne
      exact hno ⟨m + 1, by omega, _, _, fun _ => ha _, fun _ => ha _, hne, heq⟩
  refine ⟨values.finite_toSet.of_injOn hmaps hinj, ?_⟩
  calc
    factorComplexity a m ≤ (values : Set ℚ).ncard :=
      Set.ncard_le_ncard_of_injOn _ hmaps hinj values.finite_toSet
    _ ≤ S.card ^ 2 := by
      simpa only [Set.ncard_coe_finset, values, Finset.card_product, pow_two] using
        (Finset.card_image_le (s := S ×ˢ S) (f := fun p => p.1 - ((Q : ℚ) / P) ^ m * p.2))

end Overlaps

section Greedy

/-- The greedy remainder after `n` steps from any real initial state. -/
noncomputable def greedyState (β x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => β * greedyState β x₀ n - ⌊β * greedyState β x₀ n⌋

noncomputable def greedyDigit (β x₀ : ℝ) (n : ℕ) : ℤ :=
  ⌊β * greedyState β x₀ n⌋

private theorem greedyState_bounds (β x₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ greedyState β x₀ n ∧ greedyState β x₀ n < 1 := by
  cases n with
  | zero => omega
  | succ n =>
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem greedy_difference {β x₀ : ℝ} {i j n : ℕ}
    (h : factor (greedyDigit β x₀) i n = factor (greedyDigit β x₀) j n) :
    greedyState β x₀ (i + n) - greedyState β x₀ (j + n) =
      β ^ n * (greedyState β x₀ i - greedyState β x₀ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprefix : factor (greedyDigit β x₀) i n = factor (greedyDigit β x₀) j n := by
      funext k
      exact congrFun h k.castSucc
    have hd : greedyDigit β x₀ (i + n) = greedyDigit β x₀ (j + n) :=
      congrFun h (Fin.last n)
    change (β * greedyState β x₀ (i + n) - (greedyDigit β x₀ (i + n) : ℝ)) -
        (β * greedyState β x₀ (j + n) - (greedyDigit β x₀ (j + n) : ℝ)) = _
    rw [hd, pow_succ', mul_assoc, ← ih hprefix]
    ring

/-- Equal digit blocks make the distance between their initial states at most `β⁻ⁿ`. -/
theorem greedy_equal_factor_dist_le {β x₀ : ℝ} (hβ : 1 < β) {i j n : ℕ}
    (hi : 1 ≤ i) (hij : i < j)
    (h : factor (greedyDigit β x₀) i n = factor (greedyDigit β x₀) j n) :
    |greedyState β x₀ i - greedyState β x₀ j| ≤ β ^ (-(n : ℤ)) := by
  have hβ₀ : 0 < β := by linarith
  have hi' := greedyState_bounds β x₀ (n := i + n) (by omega)
  have hj' := greedyState_bounds β x₀ (n := j + n) (by omega)
  have hdist : |greedyState β x₀ (i + n) - greedyState β x₀ (j + n)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hi'.1, hj'.2], by linarith [hi'.2, hj'.1]⟩
  rw [greedy_difference h, abs_mul, abs_of_nonneg (pow_nonneg hβ₀.le _)] at hdist
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact (le_div_iff₀ (pow_pos hβ₀ _)).mpr (by simpa [mul_comm] using hdist)

private theorem eventuallyPeriodic_of_greedy_state_eq {β x₀ : ℝ} {i j : ℕ}
    (hij : i < j) (heq : greedyState β x₀ i = greedyState β x₀ j) :
    EventuallyPeriodic (greedyDigit β x₀) := by
  let p := j - i
  have hp : i + p = j := Nat.add_sub_of_le hij.le
  have hstates (n : ℕ) (hn : i ≤ n) : greedyState β x₀ (n + p) = greedyState β x₀ n := by
    induction n, hn using Nat.le_induction with
    | base => simpa only [hp] using heq.symm
    | succ n hn ih =>
      rw [show n + 1 + p = n + p + 1 by omega]
      change Int.fract (β * greedyState β x₀ (n + p)) = Int.fract (β * greedyState β x₀ n)
      rw [ih]
  exact ⟨i, p, Nat.sub_pos_of_lt hij, fun n hn => by simp only [greedyDigit, hstates n hn]⟩

/-- A repeated greedy state gives a periodic tail of digits. -/
theorem greedy_states_injective_of_not_eventually_periodic {β x₀ : ℝ}
    (h : ¬ EventuallyPeriodic (greedyDigit β x₀)) : Function.Injective (greedyState β x₀) := by
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact h (eventuallyPeriodic_of_greedy_state_eq hij heq)
  · exact h (eventuallyPeriodic_of_greedy_state_eq hji heq.symm)

private theorem greedy_state_eq_of_eventual_digit_period {β x₀ : ℝ} (hβ : 1 < β)
    {N p : ℕ} (hp : 0 < p) (hd : ∀ n ≥ N, greedyDigit β x₀ (n + p) = greedyDigit β x₀ n)
    {i : ℕ} (hi : 1 ≤ i) (hNi : N ≤ i) :
    greedyState β x₀ i = greedyState β x₀ (i + p) := by
  have hbound (n : ℕ) :
      |greedyState β x₀ i - greedyState β x₀ (i + p)| ≤ β ^ (-(n : ℤ)) := by
    apply greedy_equal_factor_dist_le hβ hi (by omega)
    funext k
    change greedyDigit β x₀ (i + k.val) = greedyDigit β x₀ (i + p + k.val)
    rw [show i + p + k.val = i + k.val + p by omega]
    exact (hd _ (by omega)).symm
  have hlim : Tendsto (fun n : ℕ => β ^ (-(n : ℤ))) atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ β⁻¹)
        (inv_lt_one_of_one_lt₀ hβ)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim hbound) (abs_nonneg _)))

private noncomputable def greedyNumerator (P Q : ℕ) (r : ℤ) (s : ℕ) : ℕ → ℤ
  | 0 => r
  | n + 1 => (P : ℤ) * greedyNumerator P Q r s n -
    greedyDigit ((P : ℝ) / Q) ((r : ℝ) / s) n * (s : ℤ) * (Q : ℤ) ^ (n + 1)

private theorem greedyNumerator_eq {P Q s : ℕ} (r : ℤ) (hQ : 0 < Q) (hs : 0 < s) (n : ℕ) :
    greedyState ((P : ℝ) / Q) ((r : ℝ) / s) n * ((s : ℝ) * (Q : ℝ) ^ n) =
      (greedyNumerator P Q r s n : ℝ) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  induction n with
  | zero => simp [greedyNumerator, greedyState, hs']
  | succ n ih =>
    rw [greedyNumerator, greedyState]
    change (((P : ℝ) / Q) * greedyState ((P : ℝ) / Q) ((r : ℝ) / s) n -
        (greedyDigit ((P : ℝ) / Q) ((r : ℝ) / s) n : ℝ)) *
      ((s : ℝ) * (Q : ℝ) ^ (n + 1)) = _
    push_cast
    rw [← ih, pow_succ]
    field_simp [hQ']

/-- A prime dividing the base denominator persists in the remainder denominators.
The seed can have any positive denominator, provided the prime does not divide its numerator. -/
theorem greedy_rational_not_eventually_periodic {P Q ℓ s : ℕ} {r : ℤ}
    (hQ : 2 ≤ Q) (hQP : Q < P) (hcop : Nat.Coprime P Q) (hℓ : ℓ.Prime) (hℓQ : ℓ ∣ Q)
    (hs : 1 ≤ s) (hr : ¬ (ℓ : ℤ) ∣ r) :
    ¬ EventuallyPeriodic (greedyDigit ((P : ℝ) / Q) ((r : ℝ) / s)) := by
  have hQ₀ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ₀
  have hβ : 1 < (P : ℝ) / Q := (one_lt_div hQr).mpr (by exact_mod_cast hQP)
  have hℓP : ¬ (ℓ : ℤ) ∣ (P : ℤ) :=
    fun hd => (hℓ.coprime_iff_not_dvd.mp (hcop.symm.of_dvd_left hℓQ)) (by exact_mod_cast hd)
  have hℓQ' : (ℓ : ℤ) ∣ (Q : ℤ) := by exact_mod_cast hℓQ
  have hnum (n : ℕ) : ¬ (ℓ : ℤ) ∣ greedyNumerator P Q r s n := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [greedyNumerator, dvd_sub_left]
      · exact fun hd => ((Nat.prime_iff_prime_int.mp hℓ).dvd_mul.mp hd).elim hℓP ih
      · exact dvd_mul_of_dvd_right (hℓQ'.trans (dvd_pow_self _ (by omega))) _
  rintro ⟨N, p, hp, hperiod⟩
  have heq := greedy_state_eq_of_eventual_digit_period hβ hp hperiod
    (i := N + 1) (by omega) (by omega)
  have hreal : (greedyNumerator P Q r s (N + 1 + p) : ℝ) =
      (greedyNumerator P Q r s (N + 1) : ℝ) * (Q : ℝ) ^ p := by
    rw [← greedyNumerator_eq r hQ₀ hs, ← greedyNumerator_eq r hQ₀ hs, heq, pow_add]
    ring
  have hint : greedyNumerator P Q r s (N + 1 + p) =
      greedyNumerator P Q r s (N + 1) * (Q : ℤ) ^ p := by exact_mod_cast hreal
  exact hnum _ (hint ▸ dvd_mul_of_dvd_right (hℓQ'.trans (dvd_pow_self _ hp.ne')) _)

/-- The greedy rational-base expansion of unity is aperiodic when `2 ≤ Q < P`. -/
theorem greedy_one_rational_base_not_eventually_periodic {P Q : ℕ}
    (hQ : 2 ≤ Q) (hQP : Q < P) (hcop : Nat.Coprime P Q) :
    ¬ EventuallyPeriodic (greedyDigit ((P : ℝ) / Q) 1) := by
  obtain ⟨ℓ, hℓ, hdiv⟩ := Nat.exists_prime_and_dvd (n := Q) (by omega)
  have hr : ¬ (ℓ : ℤ) ∣ (1 : ℤ) := (Nat.prime_iff_prime_int.mp hℓ).not_dvd_one
  simpa using greedy_rational_not_eventually_periodic (r := 1) (s := 1)
    hQ hQP hcop hℓ hdiv (by decide) hr

/-- The greedy map at base `5/2` fixes `2/3` and emits a constant digit word. -/
theorem greedy_five_halves_two_thirds_control (n : ℕ) :
    greedyState (5 / 2) (2 / 3) n = 2 / 3 ∧ greedyDigit (5 / 2) (2 / 3) n = 1 := by
  have hfloor : ⌊(5 / 2 : ℝ) * (2 / 3)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  have hstate (k : ℕ) : greedyState (5 / 2) (2 / 3) k = 2 / 3 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [greedyState, ih, hfloor]; norm_num
  exact ⟨hstate n, by simpa only [greedyDigit, hstate] using hfloor⟩

private theorem greedy_factors_finite {β x₀ : ℝ} (hβ : 1 < β) (n : ℕ) :
    (factorSet (greedyDigit β x₀) n).Finite := by
  let digits := insert (greedyDigit β x₀ 0) (Finset.Icc (0 : ℤ) ⌊β⌋)
  have hd (i : ℕ) : greedyDigit β x₀ i ∈ digits := by
    by_cases hi : i = 0
    · subst i
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hs := greedyState_bounds β x₀ (n := i) (by omega)
      have hβ₀ : 0 < β := by linarith
      exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg hβ₀.le hs.1),
        Int.floor_mono (by simpa using mul_le_mul_of_nonneg_left hs.2.le hβ₀.le)⟩
  refine (Fintype.piFinset fun _ : Fin n => digits).finite_toSet.subset ?_
  rintro _ ⟨i, rfl⟩
  exact Fintype.mem_piFinset.mpr (fun k => hd (i + k.val))

/-- Repetition among the first `p(n) + 1` positive starts yields a pointwise bound. -/
theorem greedy_factorComplexity_exp_lower_of_height_lower {β x₀ c K : ℝ}
    (hβ : 1 < β) (haper : ¬ EventuallyPeriodic (greedyDigit β x₀)) (hc : 0 < c)
    (hsep : ∀ M i j : ℕ, 1 ≤ i → i < j → j ≤ M + 1 →
      greedyState β x₀ i ≠ greedyState β x₀ j →
      c * ((M : ℝ) + 2) ^ (-K) ≤ |greedyState β x₀ i - greedyState β x₀ j|)
    (n : ℕ) :
    c * ((factorComplexity (greedyDigit β x₀) n : ℝ) + 2) ^ (-max K 1) ≤ β ^ (-(n : ℤ)) := by
  let M := factorComplexity (greedyDigit β x₀) n
  have hfinite := greedy_factors_finite (x₀ := x₀) hβ n
  have hcount : hfinite.toFinset.card ≤ M := (Set.ncard_eq_toFinset_card _ hfinite).ge
  have hshift (i : ℕ) : factor (fun k => greedyDigit β x₀ (k + 1)) i n =
      factor (greedyDigit β x₀) (i + 1) n := by
    funext k
    exact congrArg (greedyDigit β x₀) (Nat.add_right_comm i k.val 1)
  have hmem (i : ℕ) : factor (fun k => greedyDigit β x₀ (k + 1)) i n ∈ hfinite.toFinset :=
    hfinite.mem_toFinset.mpr ⟨i + 1, (hshift i).symm⟩
  obtain ⟨i, j, hij, hj, heq⟩ := pigeonhole_equal_factor_of_complexity hcount hmem
  have hblocks : factor (greedyDigit β x₀) (i + 1) n = factor (greedyDigit β x₀) (j + 1) n := by
    simpa only [hshift] using heq
  have hstates : greedyState β x₀ (i + 1) ≠ greedyState β x₀ (j + 1) :=
    (greedy_states_injective_of_not_eventually_periodic haper).ne (by omega)
  calc
    c * ((M : ℝ) + 2) ^ (-max K 1) ≤ c * ((M : ℝ) + 2) ^ (-K) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
          (neg_le_neg (le_max_left K 1))) hc.le
    _ ≤ |greedyState β x₀ (i + 1) - greedyState β x₀ (j + 1)| :=
      hsep M (i + 1) (j + 1) (by omega) (by omega) (by omega) hstates
    _ ≤ β ^ (-(n : ℤ)) := greedy_equal_factor_dist_le hβ (by omega) (by omega) hblocks

private theorem eventually_gt_slope_of_exp_lower {β x₀ c L : ℝ}
    (hβ : 1 < β) (hc : 0 < c) (hL : 0 ≤ L)
    (hbound : ∀ n : ℕ,
      c * ((factorComplexity (greedyDigit β x₀) n : ℝ) + 2) ^ (-L) ≤ β ^ (-(n : ℤ)))
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * n < (factorComplexity (greedyDigit β x₀) n : ℝ) := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hexp (n : ℕ) : Real.exp (-Real.log β * (n : ℝ)) = β ^ (-(n : ℤ)) := by
    rw [neg_mul, mul_comm (Real.log β), Real.exp_neg, Real.exp_nat_mul, Real.exp_log hβ₀,
      zpow_neg, zpow_natCast]
  have hlim : Tendsto (fun n : ℕ => (C + 2) ^ L * ((n : ℝ) ^ L * β ^ (-(n : ℤ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, hexp, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero L (Real.log β) (Real.log_pos hβ)).comp
        tendsto_natCast_atTop_atTop).const_mul ((C + 2) ^ L)
  filter_upwards [(tendsto_order.1 hlim).2 c hc, eventually_ge_atTop (1 : ℕ)] with n hn hn₀
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  let M : ℝ := factorComplexity (greedyDigit β x₀) n
  have hM : 0 < M + 2 := by dsimp [M]; positivity
  have h := hbound n
  change c * (M + 2) ^ (-L) ≤ β ^ (-(n : ℤ)) at h
  rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hM L)] at h
  by_contra! hsmall
  have hlinear : M + 2 ≤ (C + 2) * n := by
    change M ≤ C * n at hsmall
    linarith
  apply hn.not_ge
  calc
    c ≤ β ^ (-(n : ℤ)) * (M + 2) ^ L := h
    _ ≤ β ^ (-(n : ℤ)) * (((C + 2) * n) ^ L) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le hlinear hL) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ C + 2) (Nat.cast_nonneg n)]; ring

/-- Polynomial state separation gives eventual domination of every positive linear factor count. -/
theorem greedy_factorComplexity_eventually_gt_mul_of_height_lower {β x₀ c K : ℝ}
    (hβ : 1 < β) (haper : ¬ EventuallyPeriodic (greedyDigit β x₀)) (hc : 0 < c)
    (hsep : ∀ M i j : ℕ, 1 ≤ i → i ≤ M + 1 → 1 ≤ j → j ≤ M + 1 →
      greedyState β x₀ i ≠ greedyState β x₀ j →
      c * ((M + 2 : ℕ) : ℝ) ^ (-K) ≤ |greedyState β x₀ i - greedyState β x₀ j|)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * n < (factorComplexity (greedyDigit β x₀) n : ℝ) := by
  refine eventually_gt_slope_of_exp_lower hβ hc (zero_le_one.trans (le_max_right K 1))
    (greedy_factorComplexity_exp_lower_of_height_lower hβ haper hc ?_) C hC
  intro M i j hi hij hj hne
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hsep M i j hi (by omega) (by omega) hj hne

/-- Polynomial separation suffices for the complexity limit for arbitrary real initial states.
After the first greedy step every state lies in `[0, 1)`. -/
theorem greedy_real_complexity_tendsto_infty_of_height_lower {β x₀ c K : ℝ}
    (hβ : 1 < β) (haper : ¬ EventuallyPeriodic (greedyDigit β x₀)) (hc : 0 < c)
    (hsep : ∀ M i j : ℕ, 1 ≤ i → i < j → j ≤ M + 1 →
      greedyState β x₀ i ≠ greedyState β x₀ j →
      c * ((M : ℝ) + 2) ^ (-K) ≤ |greedyState β x₀ i - greedyState β x₀ j|) :
    Tendsto (fun n : ℕ => (factorComplexity (greedyDigit β x₀) n : ℝ) / n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  have hslope := eventually_gt_slope_of_exp_lower hβ hc (zero_le_one.trans (le_max_right K 1))
    (greedy_factorComplexity_exp_lower_of_height_lower hβ haper hc hsep)
    (max C 1) (zero_lt_one.trans_le (le_max_right C 1))
  filter_upwards [hslope, eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  exact (le_max_left C 1).trans
    ((lt_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn₀)).mpr hn).le

/-- The factor complexity divided by the length tends to infinity under polynomial separation. -/
theorem greedy_complexity_tendsto_infty_of_height_lower {β x₀ c K : ℝ}
    (hβ : 1 < β) (haper : ¬ EventuallyPeriodic (greedyDigit β x₀)) (hc : 0 < c)
    (hsep : ∀ M i j : ℕ, 1 ≤ i → i ≤ M + 1 → 1 ≤ j → j ≤ M + 1 →
      greedyState β x₀ i ≠ greedyState β x₀ j →
      c * ((M + 2 : ℕ) : ℝ) ^ (-K) ≤ |greedyState β x₀ i - greedyState β x₀ j|) :
    Tendsto (fun n : ℕ => (factorComplexity (greedyDigit β x₀) n : ℝ) / n) atTop atTop := by
  apply greedy_real_complexity_tendsto_infty_of_height_lower hβ haper hc
  intro M i j hi hij hj hne
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hsep M i j hi (by omega) (by omega) hj hne

end Greedy

end DleenMath.AlgebraicBaseComplexity
