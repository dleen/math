import Langlands.SyracuseMeasureBook
import Langlands.SyracuseExtendedRootCertData

/-!
# Extended Periodic-Root Exclusion via the 5-Gap Mod-729 Certificate

`Langlands.SyracuseMeasureBook` excludes eventually periodic admissible 3-adic
codings with period mean at most `51/50 = 1.02` using a 3-gap mod-81 surplus
certificate (`R = 161/120`).

This module verifies a kernel-checked **5-gap mod-729 certificate** at base
`R = 69/50 = 1.38` over excess `d ∈ [6, 24]` using linear-time 1-step dynamic
programming over base-3 radix trees (`TernTree`) with zero `native_decide`.

As a consequence, every eventually periodic admissible 3-adic coding with period
mean at most **`11/10 = 1.10`** (`10 * wordClock v ≤ 11 * v.length` — a 5×
expansion of the margin past 1) has exponential surplus at clock `2*m` or
`2*m+1`, and **cannot** be a record minimum root of `SyracuseMeasureBook`.
-/

namespace Langlands.SyracuseExtendedRootExclusion

open Finset Filter Topology Langlands.SyracuseMeasureBook

/-! ### Linear-time list helpers for fast kernel-checked DP -/

private def addLists : List ℕ → List ℕ → List ℕ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addLists as bs

private lemma addLists_getD (as bs : List ℕ) (d : ℕ) :
    (addLists as bs).getD d 0 = as.getD d 0 + bs.getD d 0 := by
  induction as generalizing bs d with
  | nil => simp [addLists]
  | cons a as ih =>
    cases bs with
    | nil => simp [addLists]
    | cons b bs =>
      cases d with
      | zero => simp [addLists]
      | succ d => simpa [addLists] using ih bs d

private def addShift : ℕ → List ℕ → List ℕ → List ℕ
  | 0, src, acc => addLists src acc
  | s + 1, src, [] => 0 :: addShift s src []
  | s + 1, src, a :: acc => a :: addShift s src acc

private lemma addShift_getD (s : ℕ) (src acc : List ℕ) (d : ℕ) :
    (addShift s src acc).getD d 0 =
      acc.getD d 0 + if s ≤ d then src.getD (d - s) 0 else 0 := by
  induction s generalizing acc d with
  | zero =>
    simpa [addShift, Nat.add_comm] using addLists_getD src acc d
  | succ s ih =>
    cases acc with
    | nil =>
      cases d with
      | zero => simp [addShift]
      | succ d =>
        have h := ih [] d
        simp only [addShift, List.getD_cons_succ, List.getD_nil, zero_add] at h ⊢
        simpa [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using h
    | cons a acc =>
      cases d with
      | zero => simp [addShift]
      | succ d =>
        have h := ih acc d
        simp only [addShift, List.getD_cons_succ] at h ⊢
        simpa [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using h

private def rowEqN : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], [] => true
  | n + 1, [], b :: bs => (b == 0) && rowEqN n [] bs
  | n + 1, a :: as, [] => (a == 0) && rowEqN n as []
  | n + 1, a :: as, b :: bs => (a == b) && rowEqN n as bs

private lemma rowEqN_spec {n : ℕ} {as bs : List ℕ} (h : rowEqN n as bs = true)
    {d : ℕ} (hd : d < n) : as.getD d 0 = bs.getD d 0 := by
  induction n generalizing as bs d with
  | zero => omega
  | succ n ih =>
    cases as with
    | nil =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        simp only [rowEqN, Bool.and_eq_true, beq_iff_eq] at h
        cases d with
        | zero => simp [h.1]
        | succ d => simpa using ih h.2 (by omega)
    | cons a as =>
      cases bs with
      | nil =>
        simp only [rowEqN, Bool.and_eq_true, beq_iff_eq] at h
        cases d with
        | zero => simp [h.1]
        | succ d => simpa using ih h.2 (by omega)
      | cons b bs =>
        simp only [rowEqN, Bool.and_eq_true, beq_iff_eq] at h
        cases d with
        | zero => simp [h.1]
        | succ d => simpa using ih h.2 (by omega)

/-- Linear-time 1-step DP transition using incremental `p = 2^(i+1) % mod`. -/
private def stepLoop (k mod b : ℕ) (prev : TernTree (List ℕ)) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | n + 1, i, p, acc =>
      let y := p * b
      let acc' := if y % 3 = 1 then addShift i (prev.get (k + 1) (y / 3)) acc else acc
      stepLoop k mod b prev n (i + 1) ((2 * p) % mod) acc'

private def stepRow (k : ℕ) (prev : TernTree (List ℕ)) (b : ℕ) : List ℕ :=
  if b % 3 = 0 then []
  else stepLoop k (3 ^ (k + 2)) b prev 25 0 (2 % 3 ^ (k + 2)) []

private lemma range_succ_cons (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append]
    simp

private lemma stepLoop_getD (k mod b : ℕ) (prev : TernTree (List ℕ))
    (n i p : ℕ) (acc : List ℕ) (d : ℕ)
    (hp : p = 2 ^ (i + 1) % mod) (hmod : mod = 3 ^ (k + 2)) :
    (stepLoop k mod b prev n i p acc).getD d 0 =
      acc.getD d 0 + ((List.range n).map fun j =>
        let idx := i + j
        let y := (2 ^ (idx + 1) % 3 ^ (k + 2)) * b
        if y % 3 = 1 then
          if idx ≤ d then (prev.get (k + 1) (y / 3)).getD (d - idx) 0 else 0
        else 0).sum := by
  induction n generalizing i p acc with
  | zero => simp [stepLoop]
  | succ n ih =>
    simp only [stepLoop]
    have hp' : (2 * p) % mod = 2 ^ (i + 1 + 1) % mod := by
      rw [hp, Nat.mul_mod_mod, show 2 * 2 ^ (i + 1) = 2 ^ (i + 1 + 1) by ring]
    rw [ih (i + 1) ((2 * p) % mod) _ hp']
    rw [range_succ_cons, List.map_cons, List.sum_cons, List.map_map]
    have htail :
        ((List.range n).map ((fun j =>
          let idx := i + j
          let y := (2 ^ (idx + 1) % 3 ^ (k + 2)) * b
          if y % 3 = 1 then
            if idx ≤ d then (prev.get (k + 1) (y / 3)).getD (d - idx) 0 else 0
          else 0) ∘ (· + 1))).sum =
        ((List.range n).map fun j =>
          let idx := i + 1 + j
          let y := (2 ^ (idx + 1) % 3 ^ (k + 2)) * b
          if y % 3 = 1 then
            if idx ≤ d then (prev.get (k + 1) (y / 3)).getD (d - idx) 0 else 0
          else 0).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, show i + (x + 1) = i + 1 + x by omega]
    rw [htail]
    subst hmod
    rw [hp]
    dsimp only
    simp only [Nat.add_zero]
    by_cases hy : 2 ^ (i + 1) % 3 ^ (k + 2) * b % 3 = 1
    · simp only [hy, ↓reduceIte, addShift_getD]
      omega
    · simp only [hy, ↓reduceIte]
      omega

private lemma stepRow_getD (k : ℕ) (prev : TernTree (List ℕ)) (b : ℕ) {d : ℕ} (hd : d ≤ 24)
    (hprev : ∀ r e, e ≤ 24 → (prev.get (k + 1) r).getD e 0 = admissibleCount k r e) :
    (stepRow k prev b).getD d 0 = admissibleCount (k + 1) b d := by
  unfold stepRow
  by_cases hb3 : b % 3 = 0
  · simp only [hb3, ↓reduceIte, List.getD_nil, admissibleCount]
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hmul : (2 ^ (i + 1) * b) % 3 = 0 := by rw [Nat.mul_mod, hb3]; simp
    simp [hmul]
  · simp only [hb3, ↓reduceIte]
    rw [stepLoop_getD k (3 ^ (k + 2)) b prev 25 0 (2 % 3 ^ (k + 2)) [] d rfl rfl]
    dsimp only
    simp only [List.getD_nil, Nat.zero_add]
    have hsplit : List.range 25 =
        List.range (d + 1) ++ (List.range (25 - (d + 1))).map (· + (d + 1)) := by
      have h1 : 25 = (d + 1) + (25 - (d + 1)) := by omega
      conv_lhs => rw [h1, List.range_add]
      congr 1; apply List.map_congr_left; intro x _; omega
    rw [hsplit, List.map_append, List.sum_append]
    have htail : ((List.range (25 - (d + 1))).map (· + (d + 1)) |>.map fun j =>
        let y := (2 ^ (j + 1) % 3 ^ (k + 2)) * b
        if y % 3 = 1 then if j ≤ d then (prev.get (k + 1) (y / 3)).getD (d - j) 0 else 0 else 0).sum = 0 := by
      rw [List.map_map]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      dsimp only [Function.comp_apply]
      have hgt : ¬ (j + (d + 1) ≤ d) := by omega
      simp [hgt]
    rw [htail, add_zero]
    simp only [admissibleCount]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have hpow_mod : 2 ^ (i + 1) % 3 ^ (k + 2) ≡ 2 ^ (i + 1) [MOD 3 ^ (k + 2)] := Nat.mod_mod _ _
    have hy_mod : (2 ^ (i + 1) % 3 ^ (k + 2)) * b ≡ 2 ^ (i + 1) * b [MOD 3 ^ (k + 2)] :=
      hpow_mod.mul_right b
    have hy3 : ((2 ^ (i + 1) % 3 ^ (k + 2)) * b) % 3 = (2 ^ (i + 1) * b) % 3 :=
      hy_mod.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero _))
    rw [hy3]
    by_cases h1 : 2 ^ (i + 1) * b % 3 = 1
    · simp only [h1, hi_le, ↓reduceIte]
      rw [hprev _ _ (by omega)]
      apply admissibleCount_congr
      change _ / 3 % 3 ^ (k + 1) = _ / 3 % 3 ^ (k + 1)
      have hdiv_eq (n : ℕ) : (n / 3) % 3 ^ (k + 1) = (n % 3 ^ (k + 2)) / 3 := by
        have hpow : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        rw [hpow, Nat.mul_comm 3 (3 ^ (k + 1)), ← Nat.mod_mul_left_div_self,
          Nat.mul_comm (3 ^ (k + 1)) 3]
      rw [hdiv_eq, hdiv_eq, hy_mod]
    · simp only [h1, ↓reduceIte]

private lemma TernTree.get_mod {α : Type} (k : ℕ) (t : TernTree α) (b : ℕ) :
    t.get k (b % 3 ^ k) = t.get k b := by
  induction k generalizing t b with
  | zero =>
    cases t <;> rfl
  | succ k ih =>
    cases t with
    | leaf a => rfl
    | node t0 t1 t2 =>
      simp only [TernTree.get]
      have h3 : (b % 3 ^ (k + 1)) % 3 = b % 3 :=
        Nat.mod_mod_of_dvd b (dvd_pow_self 3 (Nat.succ_ne_zero k))
      have hdiv : (b % 3 ^ (k + 1)) / 3 = (b / 3) % 3 ^ k := by
        rw [pow_succ', Nat.mul_comm 3 (3 ^ k), Nat.mod_mul_left_div_self]
      rw [h3, hdiv]
      split <;> exact ih _ _

private def checkRange (n : ℕ) (p : ℕ → Bool) : Bool :=
  let rec go : ℕ → Bool
    | 0 => true
    | m + 1 => p m && go m
  go n

private lemma checkRange_spec {n : ℕ} {p : ℕ → Bool} (h : checkRange n p = true)
    {b : ℕ} (hb : b < n) : p b = true := by
  unfold checkRange at h
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkRange.go, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private def checkTree0 : Bool :=
  checkRange 3 fun b =>
    rowEqN 25 (certTree0.get 1 b) [if b % 3 ≠ 0 then 1 else 0]

private def checkStep (k : ℕ) (prev cur : TernTree (List ℕ)) : Bool :=
  checkRange (3 ^ (k + 2)) fun b =>
    rowEqN 25 (cur.get (k + 2) b) (stepRow k prev b)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkTree0_true : checkTree0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkStep0_true : checkStep 0 certTree0 certTree1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkStep1_true : checkStep 1 certTree1 certTree2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkStep2_true : checkStep 2 certTree2 certTree3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checkStep3_true : checkStep 3 certTree3 certTree4 = true := by decide +kernel

private lemma certTree0_spec (b d : ℕ) (hd : d ≤ 24) :
    (certTree0.get 1 b).getD d 0 = admissibleCount 0 b d := by
  rw [← TernTree.get_mod 1 certTree0 b]
  have hrow := rowEqN_spec (checkRange_spec checkTree0_true (Nat.mod_lt b (by decide))) (d := d) (by omega)
  rw [show 3 ^ 1 = 3 by decide, hrow]
  cases d with
  | zero => simp [admissibleCount]
  | succ d => simp [admissibleCount]

private lemma certStep_spec {k : ℕ} {prev cur : TernTree (List ℕ)}
    (hstep : checkStep k prev cur = true)
    (hprev : ∀ r e, e ≤ 24 → (prev.get (k + 1) r).getD e 0 = admissibleCount k r e)
    (b d : ℕ) (hd : d ≤ 24) :
    (cur.get (k + 2) b).getD d 0 = admissibleCount (k + 1) b d := by
  rw [← TernTree.get_mod (k + 2) cur b]
  have hrow := rowEqN_spec
    (checkRange_spec hstep (Nat.mod_lt b (by positivity))) (d := d) (by omega)
  rw [hrow, stepRow_getD k prev (b % 3 ^ (k + 2)) hd hprev]
  exact admissibleCount_congr (Nat.mod_mod b (3 ^ (k + 2))) d

private lemma certTree4_spec (b d : ℕ) (hd : d ≤ 24) :
    (certTree4.get 5 b).getD d 0 = admissibleCount 4 b d := by
  have h1 := certStep_spec checkStep0_true certTree0_spec
  have h2 := certStep_spec checkStep1_true h1
  have h3 := certStep_spec checkStep2_true h2
  exact certStep_spec checkStep3_true h3 b d hd

/-- Specification of the 5-gap weighted row at base `69/50`. -/
def fiveGapRow69 (b : ℕ) : ℕ :=
  ((List.range 19).map fun j =>
    let d := j + 6
    admissibleCount 5 b d * 50 ^ d * 69 ^ (24 - d)).sum

private def dotProd : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotProd as bs

private lemma dotProd_eq_sum (as bs : List ℕ) :
    dotProd as bs = ((List.range bs.length).map fun j => as.getD j 0 * bs.getD j 0).sum := by
  induction bs generalizing as with
  | nil => cases as <;> rfl
  | cons b bs ih =>
    cases as with
    | nil =>
      simp only [dotProd, List.length_cons, range_succ_cons, List.map_cons, List.sum_cons,
        List.getD_nil, zero_mul, zero_add]
      symm
      rw [List.map_map]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp
    | cons a as =>
      simp only [dotProd, List.length_cons, range_succ_cons, List.map_cons, List.sum_cons,
        List.getD_cons_zero]
      rw [ih as, List.map_map]
      congr 2

/-- Precomputed weight vector `[50^6*69^18, ..., 50^24*69^0]`. -/
private def weights69Lit : List ℕ :=
  [19638289560959562960429382341569390625000000,
   14230644609390987652485059667803906250000000,
   10312061311152889603250043237539062500000000,
   7472508196487601161775393650390625000000000,
   5414861011947537073750285253906250000000000,
   3923812327498215270833540039062500000000000,
   2843342266303054544082275390625000000000000,
   2060392946596416336291503906250000000000000,
   1493038367098852417602539062500000000000000,
   1081911860216559722900390625000000000000000,
   783994101606202697753906250000000000000000,
   568111667830581665039062500000000000000000,
   411675121616363525390625000000000000000000,
   298315305519104003906250000000000000000000,
   216170511245727539062500000000000000000000,
   156645298004150390625000000000000000000000,
   113511085510253906250000000000000000000000,
   82254409790039062500000000000000000000000,
   59604644775390625000000000000000000000000]

set_option maxRecDepth 20000 in
private theorem weights69Lit_eq :
    weights69Lit = (List.range 19).map fun j => 50 ^ (j + 6) * 69 ^ (18 - j) := by
  unfold weights69Lit
  have h19 : List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  rw [h19]
  simp only [List.map_cons, List.map_nil]
  norm_num

private def target69Lit : ℕ := 135637000670178176410246734932581577148578721

private theorem target69Lit_eq : target69Lit = 69 ^ 24 := by
  unfold target69Lit; norm_num

private def fiveGapRow69With (t4 : TernTree (List ℕ)) (b : ℕ) : ℕ :=
  dotProd ((stepRow 4 t4 b).drop 6) weights69Lit

private def fiveGapRow69Fast (b : ℕ) : ℕ :=
  fiveGapRow69With certTree4 b

private lemma fiveGapRow69With_eq (t4 : TernTree (List ℕ))
    (ht4 : ∀ r e, e ≤ 24 → (t4.get 5 r).getD e 0 = admissibleCount 4 r e) (b : ℕ) :
    fiveGapRow69With t4 b = fiveGapRow69 b := by
  unfold fiveGapRow69With fiveGapRow69
  rw [dotProd_eq_sum, weights69Lit_eq, List.length_map, List.length_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hj19 : j < 19 := List.mem_range.mp hj
  dsimp only
  have hdrop : ((stepRow 4 t4 b).drop 6).getD j 0 = (stepRow 4 t4 b).getD (j + 6) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
  have hw : ((List.range 19).map fun k => 50 ^ (k + 6) * 69 ^ (18 - k)).getD j 0 =
      50 ^ (j + 6) * 69 ^ (18 - j) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj19]
    rfl
  rw [hdrop, stepRow_getD 4 t4 b (by omega) ht4, hw,
    show 24 - (j + 6) = 18 - j by omega, mul_assoc]

private lemma fiveGapRow69Fast_eq (b : ℕ) : fiveGapRow69Fast b = fiveGapRow69 b :=
  fiveGapRow69With_eq certTree4 certTree4_spec b

private def checkStep5 : Bool :=
  checkRange 27 fun a =>
    checkRange 27 fun c =>
      let b := 27 * a + c
      if b % 3 ≠ 0 then target69Lit < fiveGapRow69Fast b else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem checkStep5_true : checkStep5 = true := by decide +kernel

/-- **Kernel-checked 5-gap mod-729 certificate at base `69/50`:** for every
residue `b` coprime to `3`, the weighted 5-gap admissible count over excess
`d ∈ [6, 24]` strictly exceeds `69^24`. -/
theorem mod729_five_gap_certificate {b : ℕ} (hb : b % 3 ≠ 0) :
    69 ^ 24 < fiveGapRow69 b := by
  have hlt : b % 729 < 729 := Nat.mod_lt b (by decide)
  have houter := checkRange_spec checkStep5_true (b := (b % 729) / 27) (by omega)
  have hres := checkRange_spec houter (b := (b % 729) % 27) (Nat.mod_lt _ (by decide))
  have hrecon : 27 * ((b % 729) / 27) + (b % 729) % 27 = b % 729 := Nat.div_add_mod (b % 729) 27
  dsimp only at hres
  rw [hrecon] at hres
  have hb' : (b % 729) % 3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd b (by decide : 3 ∣ 729)]
  simp only [hb', ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hres
  have hres' : 69 ^ 24 < fiveGapRow69 (b % 729) := by
    rwa [← target69Lit_eq, ← fiveGapRow69Fast_eq]
  have hcongr : b % 729 ≡ b [MOD 3 ^ (5 + 1)] := by
    change b % 3 ^ 6 ≡ b [MOD 3 ^ 6]
    exact Nat.mod_mod _ _
  have heq : fiveGapRow69 (b % 729) = fiveGapRow69 b := by
    unfold fiveGapRow69
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    dsimp only
    rw [admissibleCount_congr hcongr]
  rwa [heq] at hres'

/-! ### General `k`-gap admissible block enumeration -/

private def enumBlocksK : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, b, d => if b % 3 ≠ 0 ∧ d = 0 then [[]] else []
  | k + 1, b, d => (List.range (d + 1)).flatMap fun i =>
      let y := 2 ^ (i + 1) * b
      if y % 3 = 1 then (enumBlocksK k (y / 3) (d - i)).map (List.cons (i + 1)) else []

private lemma enumBlocksK_length (k b d : ℕ) :
    (enumBlocksK k b d).length = admissibleCount k b d := by
  induction k generalizing b d with
  | zero => simp [enumBlocksK, admissibleCount]; split <;> rfl
  | succ k ih =>
    rw [enumBlocksK, admissibleCount, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp
    split <;> simp [ih]

private lemma enumBlocksK_nodup (k b d : ℕ) : (enumBlocksK k b d).Nodup := by
  induction k generalizing b d with
  | zero => unfold enumBlocksK; split <;> simp
  | succ k ih =>
    rw [enumBlocksK, List.nodup_flatMap]
    constructor
    · intro i _
      dsimp
      split
      · exact (ih _ _).map List.cons_injective
      · simp
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ hij
      dsimp [Function.onFun]
      split <;> split <;> simp_all [List.disjoint_left, List.mem_map, Ne.symm hij]

private lemma enumBlocksK_spec {k b d : ℕ} {w : List ℕ} (hw : w ∈ enumBlocksK k b d)
    (x : ℤ_[3]) (hx : PadicInt.toZModPow (k + 1) x = (b : ZMod (3 ^ (k + 1)))) :
    w.length = k ∧ wordClock w = k + d ∧ Positive w ∧
      ∃ z : ℤ_[3], IsUnit z ∧ x = applySyracuseSim w z := by
  induction k generalizing b d w x with
  | zero =>
    simp only [enumBlocksK] at hw
    split at hw
    · rename_i h
      simp only [List.mem_singleton] at hw
      subst w
      refine ⟨rfl, by simp [wordClock, h.2], by simp [Positive], x, ?_, rfl⟩
      by_contra hy
      obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hy)
      rw [hu, map_mul, map_natCast] at hx
      have he : ((3 : ZMod 3) * _ = (b : ZMod 3)) := hx
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at he
      exact h.1 ((ZMod.natCast_eq_zero_iff b 3).mp he.symm |> Nat.mod_eq_zero_of_dvd)
    · simp at hw
  | succ k ih =>
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_range] at hi
    dsimp only at hw
    split at hw
    · rename_i hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      let y := 2 ^ (i + 1) * b
      have hc : 2 ^ (i + 1) * x - (y : ℤ_[3]) ∈ RingHom.ker (PadicInt.toZModPow (k + 2)) := by
        simp [RingHom.mem_ker, map_ofNat, hx, y]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hc
      obtain ⟨t, ht⟩ := hc
      let z : ℤ_[3] := (y / 3 : ℕ) + (3 : ℤ_[3]) ^ (k + 1) * t
      have hz : PadicInt.toZModPow (k + 1) z = (y / 3 : ℕ) := by
        have h0 : (3 : ZMod (3 ^ (k + 1))) ^ (k + 1) = 0 := by exact_mod_cast ZMod.natCast_self _
        simp [z, map_ofNat, h0]
      obtain ⟨hl, hs, hp, v, hv, hz'⟩ := ih hu z hz
      refine ⟨by simp [hl], by change i + 1 + wordClock u = _; omega,
        by simpa [Positive] using hp, v, hv, ?_⟩
      change x = phi (i + 1) (applySyracuseSim u v)
      rw [← hz']
      apply mul_left_cancel₀ (a := (2 : ℤ_[3]) ^ (i + 1)) (pow_ne_zero _ (by norm_num))
      rw [phi_spec]
      have hdiv : (y : ℤ_[3]) = 1 + 3 * ((y / 3 : ℕ) : ℤ_[3]) := by
        exact_mod_cast (show y = 1 + 3 * (y / 3) by
          have := Nat.mod_add_div y 3; change y % 3 = 1 at hy; omega)
      dsimp [z]
      rw [pow_succ] at ht
      linear_combination ht + hdiv
    · simp at hw

/-- The 5-gap admissible blocks of excess `d` at a ternary unit root `x`. -/
noncomputable def blocks5 (x : ℤ_[3]) (d : ℕ) : Finset (List ℕ) :=
  (enumBlocksK 5 (PadicInt.toZModPow 6 x).val d).toFinset

lemma blocks5_spec {x : ℤ_[3]} {d : ℕ} {w : List ℕ} (hw : w ∈ blocks5 x d) :
    w.length = 5 ∧ wordClock w = 5 + d ∧ Positive w ∧
      ∃ z : ℤ_[3], IsUnit z ∧ x = applySyracuseSim w z := by
  apply enumBlocksK_spec (List.mem_toFinset.mp hw)
  simp

private lemma blocks5_card (x : ℤ_[3]) (d : ℕ) :
    (blocks5 x d).card = admissibleCount 5 (PadicInt.toZModPow 6 x).val d := by
  rw [blocks5, List.toFinset_card_of_nodup (enumBlocksK_nodup ..), enumBlocksK_length]

private noncomputable abbrev R5 : ℝ := 69 / 50

/-- Every ternary unit root has 5-gap weighted block sum strictly exceeding `1`
at base `R5 = 69/50`. -/
theorem blocks5_weight_lower {x : ℤ_[3]} (hx : IsUnit x) :
    (1 : ℝ) < ∑ j ∈ Finset.range 19, ((blocks5 x (j + 6)).card : ℝ) * R5⁻¹ ^ (j + 6) := by
  let b := (PadicInt.toZModPow 6 x).val
  have hcop := ZMod.val_coe_unit_coprime ((hx.map (PadicInt.toZModPow 6)).unit)
  have hb : b % 3 ≠ 0 := by
    have H : b.Coprime (3 ^ 6) := by simpa [b] using hcop
    exact Nat.Prime.not_dvd_one (p := 3) (by decide) ∘ fun h => by
      have h' := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide : 3 ∣ 3 ^ 6)
      rwa [show b.gcd (3 ^ 6) = 1 from H] at h'
  have H := mod729_five_gap_certificate hb
  have he : fiveGapRow69 b =
      ∑ j ∈ Finset.range 19, admissibleCount 5 b (j + 6) * 50 ^ (j + 6) * 69 ^ (24 - (j + 6)) := by
    unfold fiveGapRow69
    generalize (fun j : ℕ =>
      admissibleCount 5 b (j + 6) * 50 ^ (j + 6) * 69 ^ (24 - (j + 6))) = f
    generalize (19 : ℕ) = n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [he] at H
  have hp (j : ℕ) (hj : j ∈ Finset.range 19) :
      R5⁻¹ ^ (j + 6) * (69 : ℝ) ^ 24 = (50 : ℝ) ^ (j + 6) * 69 ^ (24 - (j + 6)) := by
    have h69 : (69 : ℝ) ^ 24 = 69 ^ (j + 6) * 69 ^ (24 - (j + 6)) := by
      rw [← pow_add, Nat.add_sub_of_le (by simp at hj; omega)]
    rw [h69]
    have hR5 : R5⁻¹ = (50 : ℝ) / 69 := by norm_num [R5]
    rw [hR5, div_pow]
    field_simp
  rw [← mul_lt_mul_iff_left₀ (by norm_num : 0 < (69 : ℝ) ^ 24), one_mul, Finset.sum_mul]
  calc
    (69 : ℝ) ^ 24 < (∑ j ∈ Finset.range 19,
        admissibleCount 5 b (j + 6) * 50 ^ (j + 6) * 69 ^ (24 - (j + 6)) : ℕ) := by
      exact_mod_cast H
    _ = ∑ j ∈ Finset.range 19,
        ((blocks5 x (j + 6)).card : ℝ) * (50 ^ (j + 6) * 69 ^ (24 - (j + 6))) := by
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [blocks5_card, mul_assoc]
    _ = ∑ j ∈ Finset.range 19, ((blocks5 x (j + 6)).card : ℝ) * R5⁻¹ ^ (j + 6) * 69 ^ 24 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← hp j hj]
      ring

/-! ### Stopping tree and periodic padding for 5-gap blocks -/

private def Valid5 (x : ℤ_[3]) (w : List ℕ) : Prop :=
  Positive w ∧ ∃ y : ℤ_[3], IsUnit y ∧ x = applySyracuseSim w y

open Classical in
private noncomputable def terminal5 (x : ℤ_[3]) (w : List ℕ) : ℤ_[3] :=
  if h : ∃ y : ℤ_[3], IsUnit y ∧ x = applySyracuseSim w y then h.choose else 0

private lemma terminal5_spec {x w} (h : Valid5 x w) :
    IsUnit (terminal5 x w) ∧ x = applySyracuseSim w (terminal5 x w) := by
  simp only [terminal5, h.2, ↓reduceDIte]
  exact h.2.choose_spec

private lemma valid5_append {x u v} (hu : Valid5 x u) (hv : Valid5 (terminal5 x u) v) :
    Valid5 x (u ++ v) := by
  obtain ⟨y, hy, he⟩ := hv.2
  refine ⟨fun a ha => (List.mem_append.mp ha).elim (hu.1 a) (hv.1 a), y, hy, ?_⟩
  rw [(terminal5_spec hu).2, he]
  simp [applySyracuseSim, List.foldr_append]

private def joinWords5 (U : Finset (List ℕ)) (V : List ℕ → Finset (List ℕ)) : Finset (List ℕ) :=
  U.biUnion fun u => (V u).image (u ++ ·)

private lemma mem_joinWords5 {U : Finset (List ℕ)} {V : List ℕ → Finset (List ℕ)} {w : List ℕ} :
    w ∈ joinWords5 U V ↔ ∃ u ∈ U, ∃ v ∈ V u, u ++ v = w := by simp [joinWords5]

private lemma sum_joinWords5 {U : Finset (List ℕ)} (V : List ℕ → Finset (List ℕ)) {k : ℕ}
    (h : ∀ u ∈ U, u.length = k) (f : List ℕ → ℝ) :
    ∑ w ∈ joinWords5 U V, f w = ∑ u ∈ U, ∑ v ∈ V u, f (u ++ v) := by
  rw [joinWords5, sum_biUnion]
  · apply sum_congr rfl
    intro u _
    exact sum_image (fun _ _ _ _ he => List.append_cancel_left he)
  · intro u hu v hv huv
    apply disjoint_left.mpr
    rintro w hw hv'
    obtain ⟨a, _, rfl⟩ := mem_image.mp hw
    obtain ⟨b, _, he⟩ := mem_image.mp hv'
    exact huv ((List.append_inj he ((h v hv).trans (h u hu).symm)).1.symm)

private noncomputable def fives (x : ℤ_[3]) := (range 19).biUnion fun j => blocks5 x (j + 6)

private lemma five_spec {x w} (h : w ∈ fives x) :
    w.length = 5 ∧ 11 ≤ wordClock w ∧ wordClock w ≤ 29 ∧ Valid5 x w := by
  obtain ⟨j, hj, h⟩ := mem_biUnion.mp h
  obtain ⟨hl, ht, hp, hy⟩ := blocks5_spec h
  exact ⟨hl, by omega, by simp at hj; omega, hp, hy⟩

private lemma five_weight {x : ℤ_[3]} (hx : IsUnit x) :
    1 ≤ ∑ w ∈ fives x, R5⁻¹ ^ (wordClock w - 5) := by
  rw [fives, sum_biUnion]
  · apply (blocks5_weight_lower hx).le.trans
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun w hw => by rw [(blocks5_spec hw).2.1]; simp)
  · intro i _ j _ hij
    exact disjoint_left.mpr fun w h₁ h₂ => hij (by
      have := (blocks5_spec h₁).2.1; have := (blocks5_spec h₂).2.1; omega)

private noncomputable def groups5 (x : ℤ_[3]) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | P + 1 => joinWords5 (fives x) fun u => groups5 (terminal5 x u) P

private lemma group5_spec {x : ℤ_[3]} (hx : IsUnit x) {P w} (hw : w ∈ groups5 x P) :
    w.length = 5 * P ∧ 11 * P ≤ wordClock w ∧ wordClock w ≤ 29 * P ∧ Valid5 x w := by
  induction P generalizing x w with
  | zero =>
    have h : w = [] := by simpa [groups5] using hw
    subst w
    exact ⟨rfl, by decide, by decide, by simp [Positive], x, hx, rfl⟩
  | succ P ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_joinWords5.mp hw
    obtain ⟨huL, hu₁, hu₂, huV⟩ := five_spec hu
    obtain ⟨hvL, hv₁, hv₂, hvV⟩ := ih (terminal5_spec huV).1 hv
    refine ⟨by simp [huL, hvL]; omega, ?_, ?_, valid5_append huV hvV⟩ <;>
      simp only [wordClock, List.sum_append] at * <;> omega

private lemma group5_weight {x : ℤ_[3]} (hx : IsUnit x) (P : ℕ) :
    1 ≤ ∑ w ∈ groups5 x P, R5⁻¹ ^ (wordClock w - 5 * P) := by
  induction P generalizing x with
  | zero => simp [groups5, wordClock]
  | succ P ih =>
    rw [groups5, sum_joinWords5 _ (fun u hu => (five_spec hu).1)]
    refine (five_weight hx).trans (sum_le_sum fun u hu => ?_)
    obtain ⟨_, hu₁, _, huV⟩ := five_spec hu
    have hy := (terminal5_spec huV).1
    apply (le_mul_of_one_le_right (by positivity) (ih hy)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have hv₁ := (group5_spec hy hv).2.1
    rw [← pow_add]
    exact le_of_eq (congrArg (R5⁻¹ ^ ·) (by simp only [wordClock, List.sum_append] at *; omega))

private lemma stopped_family5 {P A : ℕ} (hP : 0 < P) (hA : P ≤ A) (ha : 10 * A ≤ 11 * P)
    (T : ℕ) (x : ℤ_[3]) (hx : IsUnit x) :
    ∃ S : Finset (List ℕ), R5 ^ T ≤ S.card ∧ ∀ w ∈ S, Valid5 x w ∧ ∃ j : ℕ,
      w.length = 5 * P * j ∧ 11 * P * j ≤ wordClock w ∧
      5 * A * j + T ≤ wordClock w ∧ wordClock w ≤ 5 * A * j + T + (if T = 0 then 0 else 24 * P) := by
  classical
  induction T using Nat.strong_induction_on generalizing x with
  | ind T ih =>
    by_cases hT : T = 0
    · subst T
      refine ⟨{[]}, by simp, ?_⟩
      intro w hw
      obtain rfl := mem_singleton.mp hw
      exact ⟨⟨by simp [Positive], x, hx, rfl⟩, 0, by simp [wordClock]⟩
    let U := groups5 x P
    let cost := fun u : List ℕ => wordClock u - 5 * A
    have hc (u : List ℕ) (hu : u ∈ U) : 0 < cost u ∧ cost u ≤ 24 * P := by
      have H := group5_spec hx hu
      dsimp [cost]; omega
    have child (u : List ℕ) (hu : u ∈ U) := ih (T - cost u) (by have := hc _ hu; omega)
      (terminal5 x u) (terminal5_spec (group5_spec hx hu).2.2.2).1
    let V := fun u => if hu : u ∈ U then (child u hu).choose else ∅
    have hV u (hu : u ∈ U) : R5 ^ (T - cost u) ≤ (V u).card := by
      simpa [V, hu] using (child u hu).choose_spec.1
    refine ⟨joinWords5 U V, ?_, ?_⟩
    · have he : ((joinWords5 U V).card : ℝ) = ∑ u ∈ U, ((V u).card : ℝ) := by
        simpa using sum_joinWords5 V (fun u hu => (group5_spec hx hu).1) (fun _ => (1 : ℝ))
      rw [he]
      apply (le_mul_of_one_le_right (by positivity : 0 ≤ R5 ^ T) (group5_weight hx P)).trans
      rw [mul_sum]
      refine sum_le_sum fun u hu => le_trans ?_ (hV u hu)
      have hstep : cost u ≤ wordClock u - 5 * P := by dsimp [cost]; omega
      have hneg := pow_le_pow_of_le_one (by norm_num [R5] : 0 ≤ R5⁻¹) (by norm_num [R5]) hstep
      apply (mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ R5 ^ T)).trans
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num [R5]) _), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num [R5]) (by omega)
    · intro w hw
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_joinWords5.mp hw
      obtain ⟨huL, hu₁, hu₂, huV⟩ := group5_spec hx hu
      obtain ⟨hvV, j, hL, hv₁, hv₂, hv₃⟩ := (child u hu).choose_spec.2 v (by simpa [V, hu] using hv)
      refine ⟨valid5_append huV hvV, j + 1, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, huL, hL]; ring
      all_goals
        have hcost := hc u hu
        simp only [wordClock, List.sum_append, Nat.mul_add, Nat.mul_one, cost] at *
      · omega
      · omega
      · by_cases h : T < u.sum - 5 * A
        · have hzero : T - cost u = 0 := Nat.sub_eq_zero_of_le h.le
          simp only [cost, wordClock] at hzero
          simp [hzero] at hv₃
          simp [hT]; omega
        · simp [hT]; split at hv₃ <;> omega

private def addLast5 (w : List ℕ) (h : ℕ) : List ℕ :=
  match w.reverse with
  | [] => []
  | e :: u => u.reverse ++ [e + h]

private lemma addLast5_snoc (u : List ℕ) (e h : ℕ) : addLast5 (u ++ [e]) h = u ++ [e + h] := by
  simp [addLast5]

private lemma addLast5_inj (h : ℕ) : Function.Injective (fun w => addLast5 w h) := by
  intro u v he
  induction u using List.reverseRecOn <;> induction v using List.reverseRecOn <;>
    simp_all [addLast5, List.append_eq_nil_iff]

private lemma shift_even5 (e h : ℕ) (y : ℤ_[3]) : ∃ z, phi e y = phi (e + 2 * h) z := by
  induction h with
  | zero => exact ⟨y, by simp⟩
  | succ h ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨4 * z + 1, hz.trans ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ_[3]) ^ (e + 2 * (h + 1))) (pow_ne_zero _ (by norm_num))
    rw [phi_spec, show e + 2 * (h + 1) = 2 + (e + 2 * h) by omega, pow_add, mul_assoc, phi_spec]
    ring

private lemma addLast5_spec {w : List ℕ} {x : ℤ_[3]} (hw : w ≠ []) (hp : Positive w)
    (hc : wordCompat w.length w x) (h : ℕ) :
    (addLast5 w (2 * h)).length = w.length ∧ wordClock (addLast5 w (2 * h)) = wordClock w + 2 * h ∧
      Positive (addLast5 w (2 * h)) ∧ wordCompat w.length (addLast5 w (2 * h)) x := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u e _ =>
    have he : 0 < e := hp _ (by simp)
    obtain ⟨y, hy⟩ := (wordCompat_iff_exists _ x).mp hc
    obtain ⟨z, hz⟩ := shift_even5 e h y
    rw [addLast5_snoc]
    refine ⟨by simp, by simp [wordClock, add_assoc], ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a (List.mem_append_left _ ha)
      · simp only [List.mem_singleton] at ha; omega
    · have heq : x = applySyracuseSim (u ++ [e + 2 * h]) z := by
        simpa [applySyracuseSim, List.foldr_append, hz] using hy
      simpa only [List.length_append, List.length_singleton] using (wordCompat_iff_exists _ x).mpr ⟨z, heq⟩

private lemma tuple_of_word5 {m : ℕ} (w : List ℕ) (hl : w.length = m) :
    ∃ a : Fin m → ℕ, List.ofFn a = w := by subst m; exact ⟨w.get, List.ofFn_get w⟩

private lemma padded_count5 {x : ℤ_[3]} {m : ℕ} (hm : 0 < m) {S : Finset (List ℕ)}
    (hpad : ∀ w ∈ S, ∃ u : List ℕ, (u ++ w).length = m ∧ wordClock (u ++ w) ≤ 2 * m ∧
      Positive (u ++ w) ∧ wordCompat m (u ++ w) x) :
    S.card ≤ (m + 1) * (2 * m + 1) * (countClock m (2 * m) x + countClock m (2 * m + 1) x) := by
  classical
  let pad := fun w => if h : w ∈ S then (hpad w h).choose else []
  let W := fun w => pad w ++ w
  have spec w (hw : w ∈ S) : (W w).length = m ∧ wordClock (W w) ≤ 2 * m ∧ Positive (W w) ∧
      wordCompat m (W w) x := by simpa [W, pad, hw] using (hpad w hw).choose_spec
  let J := fun w => (2 * m + 1 - wordClock (W w)) / 2
  let V := fun w => addLast5 (W w) (2 * J w)
  have Vspec w (hw : w ∈ S) : (V w).length = m ∧
      (wordClock (V w) = 2 * m ∨ wordClock (V w) = 2 * m + 1) ∧ Positive (V w) ∧ wordCompat m (V w) x := by
    obtain ⟨hl, ht, hp, hc⟩ := spec w hw
    have hne : W w ≠ [] := fun h => by simp [h] at hl; omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := addLast5_spec hne hp (hl ▸ hc) (J w)
    refine ⟨h₁.trans hl, ?_, h₃, hl ▸ h₄⟩
    change wordClock (addLast5 _ _) = _ ∨ _
    dsimp only [V]
    rw [h₂]; dsimp [J]; omega
  let a := fun w => if hw : w ∈ S then (tuple_of_word5 _ (Vspec w hw).1).choose else fun _ : Fin m => 0
  have ha w (hw : w ∈ S) : List.ofFn (a w) = V w := by
    simpa [a, hw] using (tuple_of_word5 _ (Vspec w hw).1).choose_spec
  let U := clockWords m (2 * m) x ∪ clockWords m (2 * m + 1) x
  let A := (range (m + 1) ×ˢ range (2 * m + 1)) ×ˢ U
  have he : S.card ≤ A.card := by
    apply card_le_card_of_injOn (fun w => ((w.length, wordClock (W w)), a w))
    · intro w hw
      obtain ⟨hl, ht, _, _⟩ := spec w hw
      obtain ⟨_, hc, hp, hx⟩ := Vspec w hw
      have hL : w.length ≤ m := by simp only [W, List.length_append] at hl; omega
      change ((w.length, wordClock (W w)), a w) ∈ A
      refine mem_product.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hL), mem_range.mpr (Nat.lt_succ_of_le ht)⟩, ?_⟩
      have hmem : a w ∈ clockWords m (wordClock (V w)) x := by
        rw [mem_clockWords, ← Fin.sum_ofFn, ha w hw]
        refine ⟨rfl, ?_, hx⟩
        exact List.forall_mem_ofFn_iff.mp (ha w hw ▸ hp)
      rcases hc with hc | hc
      · exact mem_union_left _ (hc ▸ hmem)
      · exact mem_union_right _ (hc ▸ hmem)
    · intro u hu v hv he
      obtain ⟨⟨hl, ht⟩, hc⟩ := Prod.mk.inj he |>.imp_left Prod.mk.inj
      have hV := (ha u hu).symm.trans ((congrArg List.ofFn hc).trans (ha v hv))
      have hJ : J u = J v := by simp [J, ht]
      change addLast5 (W u) (2 * J u) = addLast5 (W v) (2 * J v) at hV
      rw [hJ] at hV
      have hW := addLast5_inj _ hV
      have hP : (pad u).length = (pad v).length := by
        have H := congrArg List.length hW
        simp only [W, List.length_append] at H; omega
      exact (List.append_inj hW hP).2
  apply he.trans
  simp only [A, card_product, card_range]
  exact Nat.mul_le_mul_left _ (card_union_le _ _)

private def repeatWord5 (v : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => v ++ repeatWord5 v k

private lemma repeat5_spec {v : List ℕ} (hp : Positive v) {y : ℤ_[3]}
    (hy : y = applySyracuseSim v y) (k : ℕ) :
    (repeatWord5 v k).length = v.length * k ∧ wordClock (repeatWord5 v k) = wordClock v * k ∧
      Positive (repeatWord5 v k) ∧ y = applySyracuseSim (repeatWord5 v k) y := by
  induction k with
  | zero => simp [repeatWord5, wordClock, Positive, applySyracuseSim]
  | succ k ih =>
    obtain ⟨hl, ht, hp', hy'⟩ := ih
    refine ⟨by simp [repeatWord5, hl, Nat.mul_succ, add_comm],
      by simp [repeatWord5, wordClock] at ht ⊢; rw [ht]; ring,
      fun e he => (List.mem_append.mp he).elim (hp e) (hp' e), ?_⟩
    simpa only [repeatWord5, applySyracuseSim, List.foldr_append] using
      hy.trans (congrArg (applySyracuseSim v) hy')

/-! ### Extended periodic root class and main exclusion theorems -/

/-- Eventually periodic admissible ternary coding with period mean at most `p / q`. -/
def SlowPeriodicAt (p q : ℕ) (x : ℤ_[3]) : Prop :=
  ∃ u v : List ℕ, ∃ y : ℤ_[3], Positive u ∧ Positive v ∧ v ≠ [] ∧ IsUnit y ∧
    x = applySyracuseSim u y ∧ y = applySyracuseSim v y ∧ q * wordClock v ≤ p * v.length

/-- The new `11/10 = 1.10` periodic class strictly subsumes `SlowPeriodic` (`51/50 = 1.02`). -/
theorem slowPeriodic_implies_slowPeriodicAt_11_10 {x : ℤ_[3]} (hx : SlowPeriodic x) :
    SlowPeriodicAt 11 10 x := by
  obtain ⟨u, v, y, hu, hv, hne, hy, hx, hyFix, ha⟩ := hx
  exact ⟨u, v, y, hu, hv, hne, hy, hx, hyFix, by omega⟩

/-- Integer stopping budget for periodic codings with period mean at most `11/10`. -/
theorem extended_slowPeriodic_count {x : ℤ_[3]} (hx : SlowPeriodicAt 11 10 x) :
    ∃ K : ℕ, ∀ᶠ m : ℕ in atTop, ∃ T : ℕ, 9 * m ≤ 10 * T + K ∧
      R5 ^ T ≤ (m + 1) * (2 * m + 1) * (countClock m (2 * m) x + countClock m (2 * m + 1) x) := by
  obtain ⟨u, v, y, hu, hv, hne, hy, hx, hyFix, ha⟩ := hx
  let P := v.length
  let A := wordClock v
  let B := 2 * P - A
  let C := wordClock u + A + 24 * P
  have hP : 0 < P := List.length_pos_iff.mpr hne
  have hA : P ≤ A := length_le_wordClock hv
  change 10 * A ≤ 11 * P at ha
  have hB : 0 < B := by dsimp [B]; omega
  have hBsum : B + A = 2 * P := by dsimp [B]; omega
  have hBmargin : 9 * P ≤ 10 * B := by omega
  refine ⟨10 * C + 9 * (u.length + P), ?_⟩
  filter_upwards [eventually_ge_atTop (u.length + P * (C + 1))] with m hm
  let Q := (m - u.length) / P
  let Z := (m - u.length) % P
  have hZ : Z < P := Nat.mod_lt _ hP
  have hQ : C + 1 ≤ Q := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.mul_comm]; omega)
  have hBQ : C ≤ B * Q := by nlinarith
  have hm' : m = u.length + P * Q + Z := by
    have H := Nat.mod_add_div (m - u.length) P
    change Z + P * Q = m - u.length at H
    omega
  let T := B * Q - C
  have hT : T + C = B * Q := Nat.sub_add_cancel hBQ
  let f := v.take Z
  let z := applySyracuseSim (v.drop Z) y
  have hf : f.length = Z := by simp [f, List.length_take, show Z ≤ v.length from hZ.le]
  have hclock : wordClock f ≤ A := by
    have H := congrArg wordClock (List.take_append_drop Z v)
    simp only [wordClock, List.sum_append] at H
    dsimp [f, A, wordClock]; omega
  have hzf : y = applySyracuseSim f z := by
    change y = List.foldr phi (List.foldr phi y (v.drop Z)) (v.take Z)
    rw [← List.foldr_append, List.take_append_drop]; exact hyFix
  have hz : IsUnit z := by
    cases H : v.drop Z with
    | nil => simpa [z, H, applySyracuseSim] using hy
    | cons a w => simpa [z, H, applySyracuseSim] using phi_isUnit a (applySyracuseSim w y)
  obtain ⟨S, hS, hwords⟩ := stopped_family5 hP hA ha T z hz
  refine ⟨T, ?_, hS.trans ?_⟩
  · have h := Nat.mul_le_mul_right Q hBmargin
    nlinarith only [h, hm', hT, hZ.le]
  · have hcnt := padded_count5 (x := x) (S := S) (m := m) (by nlinarith : 0 < m)
    suffices h : ∀ w ∈ S, ∃ a : List ℕ, (a ++ w).length = m ∧ wordClock (a ++ w) ≤ 2 * m ∧
        Positive (a ++ w) ∧ wordCompat m (a ++ w) x by exact_mod_cast hcnt h
    intro w hw
    obtain ⟨hvalid, j, hLen, hlo, h₁, h₂⟩ := hwords w hw
    have hhi : wordClock w ≤ 5 * A * j + T + 24 * P := by split at h₂ <;> omega
    have hfit : 5 * j ≤ Q := by
      apply Nat.le_of_mul_le_mul_left (c := B) _ hB
      have hEq : (B + A) * j = 2 * P * j := by rw [hBsum]
      dsimp [C] at hT
      nlinarith only [hlo, hhi, hEq, hT, Nat.zero_le (P * j), Nat.zero_le A, Nat.zero_le (wordClock u)]
    let I := Q - 5 * j
    have hI : I + 5 * j = Q := Nat.sub_add_cancel hfit
    let a := u ++ repeatWord5 v I ++ f
    obtain ⟨hl, ht, hp, hyI⟩ := repeat5_spec hv hyFix I
    have hfpos : Positive f := fun e he => hv e (List.mem_of_mem_take he)
    have hL : (a ++ w).length = m := by
      simp only [a, List.length_append, hl, hf, hLen]
      nlinarith only [congrArg (P * ·) hI, hm']
    have hW : wordClock (a ++ w) ≤ 2 * m := by
      have hsum : A * Q + B * Q = 2 * P * Q := by rw [← Nat.add_mul, Nat.add_comm A B, hBsum]
      simp only [a, wordClock, List.sum_append] at *
      dsimp only [C, wordClock] at hT
      change u.sum + (repeatWord5 v I).sum + f.sum + w.sum ≤ 2 * m
      change (repeatWord5 v I).sum = A * I at ht
      apply le_trans (b := 2 * P * Q)
      · nlinarith only [ht, hclock, hT, hhi, hsum, congrArg (A * ·) hI]
      · nlinarith only [hm', Nat.zero_le u.length, Nat.zero_le Z]
    refine ⟨a, hL, hW, ?_, ?_⟩
    · intro e he
      simp only [a, List.mem_append] at he
      exact he.elim (fun h => h.elim (fun h => h.elim (hu _) (hp _)) (hfpos _)) (hvalid.1 _)
    · obtain ⟨t, _, hwt⟩ := hvalid.2
      have H : x = applySyracuseSim (a ++ w) t := by
        calc
          _ = applySyracuseSim u (applySyracuseSim (repeatWord5 v I)
                (applySyracuseSim f (applySyracuseSim w t))) :=
            hx.trans (congrArg (applySyracuseSim u) (hyI.trans (congrArg (applySyracuseSim (repeatWord5 v I))
              (hzf.trans (congrArg (applySyracuseSim f) hwt)))))
          _ = _ := by simp [a, applySyracuseSim, List.foldr_append]
      exact hL ▸ (wordCompat_iff_exists _ _).mpr ⟨t, H⟩

/-- **Extended dense-rational surplus exclusion:** every eventually periodic
admissible 3-adic coding with period mean at most `11/10 = 1.10` has exponential
surplus at clock `2*m` or `2*m+1` on every sufficiently large level. -/
theorem extended_dense_rational_surplus_exclusion {x : ℤ_[3]} (hx : SlowPeriodicAt 11 10 x) :
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ m : ℕ in atTop, c ≤
      (max (exactClockDensity m (2 * m) x) (exactClockDensity m (2 * m + 1) x)) ^ (1 / (m : ℝ)) := by
  obtain ⟨K, hK⟩ := extended_slowPeriodic_count hx
  let q : ℝ := 3 / 4 * R5 ^ (9 / 10 : ℝ)
  let C : ℝ := R5 ^ ((K : ℝ) / 10)
  have hR : 1 < R5 := by norm_num [R5]
  have hR0 := zero_lt_one.trans hR
  have hC : 0 < C := Real.rpow_pos_of_pos hR0 _
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq : 1 < q := by
    by_contra! h
    have H := pow_le_pow_left₀ hq0.le h 10
    have he : (R5 ^ (9 / 10 : ℝ)) ^ 10 = R5 ^ (9 : ℕ) := by
      rw [← Real.rpow_mul_natCast hR0.le]; norm_num
    norm_num [q, mul_pow, he, R5] at H
  obtain ⟨c, hc, hcq⟩ := exists_between hq
  have hc0 := zero_lt_one.trans hc
  have hdec := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) 2
    (r₁ := c) (r₂ := q) (by simpa [Real.norm_eq_abs, abs_of_pos hc0] using hcq)
  have hsmall := hdec.bound (show 0 < (18 * C)⁻¹ by positivity)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hK, hsmall, eventually_gt_atTop 0] with m hT hsm hm
  obtain ⟨T, hbudget, hnum⟩ := hT
  let M := max (exactClockDensity m (2 * m) x) (exactClockDensity m (2 * m + 1) x)
  have h0 : exactClockDensity m (2 * m) x = (3 / 4 : ℝ) ^ m * countClock m (2 * m) x := by
    rw [exactClockDensity, pow_mul, ← mul_pow]; norm_num
  have h1 : exactClockDensity m (2 * m + 1) x = (3 / 4 : ℝ) ^ m * (countClock m (2 * m + 1) x : ℝ) / 2 := by
    rw [exactClockDensity, pow_succ, pow_mul, ← mul_assoc, ← mul_pow]; norm_num; ring
  have hM : 0 ≤ M := (by rw [h0]; positivity : 0 ≤ exactClockDensity m (2 * m) x).trans (le_max_left ..)
  have hN : (3 / 4 : ℝ) ^ m * ((countClock m (2 * m) x : ℝ) + countClock m (2 * m + 1) x) ≤ 3 * M := by
    have ha : exactClockDensity m (2 * m) x ≤ M := le_max_left ..
    have hb : exactClockDensity m (2 * m + 1) x ≤ M := le_max_right ..
    rw [h0] at ha; rw [h1] at hb
    linarith
  have hRT : (R5 ^ (9 / 10 : ℝ)) ^ m ≤ C * R5 ^ T := by
    dsimp only [C]
    rw [← Real.rpow_mul_natCast hR0.le, ← Real.rpow_natCast R5 T, ← Real.rpow_add hR0]
    apply Real.rpow_le_rpow_of_exponent_le hR.le
    have H : (9 : ℝ) * m ≤ 10 * T + K := by exact_mod_cast hbudget
    linarith
  have hQ : q ^ m ≤ 18 * C * (m : ℝ) ^ 2 * M := by
    dsimp [q]
    rw [mul_pow]
    calc
      _ ≤ (3 / 4 : ℝ) ^ m * (C * ((m + 1) * (2 * m + 1) * (countClock m (2 * m) x + countClock m (2 * m + 1) x))) := by
        apply mul_le_mul_of_nonneg_left (hRT.trans (mul_le_mul_of_nonneg_left hnum hC.le)) (by positivity)
      _ = C * ((m : ℝ) + 1) * (2 * m + 1) * ((3 / 4 : ℝ) ^ m * ((countClock m (2 * m) x : ℝ) + countClock m (2 * m + 1) x)) := by ring
      _ ≤ C * (m + 1) * (2 * m + 1) * (3 * M) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ 18 * C * (m : ℝ) ^ 2 * M := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hp : ((m : ℝ) + 1) * (2 * m + 1) ≤ 6 * (m : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (by positivity : 0 ≤ 4 * (m : ℝ) + 1)]
        nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 3 * C * M by positivity)]
  have hsm' : (m : ℝ) ^ 2 * c ^ m ≤ (18 * C)⁻¹ * q ^ m := by
    simpa [Real.norm_eq_abs, abs_of_pos hc0, abs_of_pos hq0] using hsm
  have hcm : c ^ m ≤ M := by
    apply le_of_mul_le_mul_left (a := (18 * C * (m : ℝ) ^ 2)) _ (by positivity)
    calc
      _ = 18 * C * ((m : ℝ) ^ 2 * c ^ m) := by ring
      _ ≤ 18 * C * ((18 * C)⁻¹ * q ^ m) := mul_le_mul_of_nonneg_left hsm' (by positivity)
      _ = q ^ m := by field_simp
      _ ≤ _ := hQ
  simpa [M, one_div, Real.pow_rpow_inv_natCast hc0.le hm.ne'] using
    Real.rpow_le_rpow (pow_nonneg hc0.le m) hcm (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))

/-- **Extended record-root exclusion:** no eventually periodic admissible 3-adic
coding with period mean at most `11/10 = 1.10` can be a record minimum root of
`SyracuseMeasureBook`. -/
theorem extended_slowPeriodic_not_record {x : ℤ_[3]} (hx : SlowPeriodicAt 11 10 x) :
    ¬ ∀ j > 0, fairLongDensity j x ≤ (14 / 5 : ℝ) * L_H ^ j := by
  intro h
  obtain ⟨c, hc, he⟩ := extended_dense_rational_surplus_exclusion hx
  have hc0 := zero_lt_one.trans hc
  obtain ⟨m, ⟨hm, hgap⟩, hm0⟩ :=
    ((he.and ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually_gt_atTop (21 / 5 : ℝ))).and
      (eventually_gt_atTop 0)).exists
  let M := max (exactClockDensity m (2 * m) x) (exactClockDensity m (2 * m + 1) x)
  have hnon : 0 ≤ M :=
    (by unfold exactClockDensity; positivity : 0 ≤ exactClockDensity m (2 * m) x).trans (le_max_left ..)
  have hwin₀ : 2 * m ∈ Finset.Icc (2 * m) (6 * m) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hwin₁ : 2 * m + 1 ∈ Finset.Icc (2 * m) (6 * m) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hD : M ≤ D m x := max_le (Finset.le_sup' (fun t => exactClockDensity m t x) hwin₀)
    (Finset.le_sup' (fun t => exactClockDensity m t x) hwin₁)
  have H := pow_le_pow_left₀ hc0.le hm m
  change c ^ m ≤ (M ^ (1 / (m : ℝ))) ^ m at H
  rw [one_div, Real.rpow_inv_natCast_pow hnon hm0.ne'] at H
  have hLH_pos : 0 < L_H := mul_pos (by norm_num)
    (retained_rate_and_root (r := 1 / 2) (by norm_num) (by norm_num) (by decide : 2 ≤ 2)).1
  have hLH_le : L_H ≤ 1 := by
    obtain ⟨_, hrate, _⟩ :=
      retained_rate_and_root (r := 1 / 2) (d := 2) (by norm_num) (by norm_num) (by decide)
    have hmul : Tendsto (fun m : ℕ => 3 * retainedMinimum (1 / 2) 2 m ^ (1 / (m : ℝ)))
        atTop (𝓝 L_H) := by
      simpa [L_H] using hrate.const_mul 3
    have hlim : Tendsto (fun m : ℕ => (3 / 2 : ℝ) ^ (1 / (m : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).rpow
        tendsto_one_div_atTop_nhds_zero_nat (.inl (by norm_num))
    apply le_of_tendsto_of_tendsto hmul hlim
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hpos : 0 ≤ retainedMinimum (1 / 2) 2 (n + 1) := by
      obtain ⟨u, hu⟩ :=
        retainedMinimum_attained (r := 1 / 2) (by norm_num) (by norm_num) 2 (n + 1)
      rw [← hu]
      exact (retained_pos (by norm_num) (by norm_num) (by decide) (n + 1) u.isUnit).le
    have hmean := retainedMinimum_mean_le (r := 1 / 2) (by norm_num) (by norm_num) 2 n
    have hle : (3 : ℝ) ^ (n + 1) * retainedMinimum (1 / 2) 2 (n + 1) ≤ 3 / 2 := by
      rw [pow_succ]
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
    rw [Real.mul_rpow (by positivity) hpos, one_div,
      Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 3) (Nat.succ_ne_zero n)] at hrpow
    simpa [one_div] using hrpow
  have hupper : L_H ^ m ≤ 1 := pow_le_one₀ hLH_pos.le hLH_le
  linarith only [H, hgap, hD, D_le_fairLong m x, h m hm0, hupper]

end Langlands.SyracuseExtendedRootExclusion
