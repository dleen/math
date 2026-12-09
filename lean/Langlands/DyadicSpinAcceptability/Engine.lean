import Mathlib

/-!
# Exact list matrices over ℤ[√d] / 4

An entry (a, b) denotes (a + b √d) / 4.  Products are computed exactly
over the integers; `mulOk` checks that the resulting numerators are divisible
by four, so that the normalized product is again a list matrix of this form.
All certificates in this development are reduced to Boolean checks about
these lists, and the lemmas below transport them to genuine real matrices.
-/

namespace DyadicSpinAcceptability

abbrev Entry := ℤ × ℤ
abbrev QM := List (List Entry)

/-- Entry lookup with zero padding. -/
def get (A : QM) (i j : ℕ) : Entry := (A.getD i []).getD j (0, 0)

/-- The real number denoted by an entry. -/
noncomputable def val (d : ℕ) (x : Entry) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt d) / 4

/-- The real matrix denoted by a list matrix. -/
noncomputable def ev (d n : ℕ) (A : QM) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => val d (get A i j)

/-- Product of numerators in ℤ[√d]. -/
def emul (d : ℤ) (x y : Entry) : Entry := (x.1 * y.1 + d * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

/-- Unnormalized (i, j) entry of a product (scale 16). -/
def raw (d : ℤ) (n : ℕ) (A B : QM) (i j : ℕ) : Entry :=
  ((List.range n).map fun k => emul d (get A i k) (get B k j)).sum

def div4 (x : Entry) : Entry := (x.1 / 4, x.2 / 4)

def divOk (x : Entry) : Bool := x.1 % 4 == 0 && x.2 % 4 == 0

def tab (n : ℕ) (f : ℕ → ℕ → Entry) : QM :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

/-- Normalized product. -/
def mmul (d : ℤ) (n : ℕ) (A B : QM) : QM := tab n fun i j => div4 (raw d n A B i j)

/-- Divisibility certificate for `mmul`. -/
def mulOk (d : ℤ) (n : ℕ) (A B : QM) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => divOk (raw d n A B i j)

def madd (n : ℕ) (A B : QM) : QM := tab n fun i j => get A i j + get B i j
def mneg (n : ℕ) (A : QM) : QM := tab n fun i j => -get A i j
def mT (n : ℕ) (A : QM) : QM := tab n fun i j => get A j i
def mone (n : ℕ) : QM := tab n fun i j => if i = j then (4, 0) else (0, 0)
/-- Scalar matrix with diagonal entry x. -/
def mscal (n : ℕ) (x : Entry) : QM := tab n fun i j => if i = j then x else (0, 0)

/-- Every row is present and has length n. -/
def wf (n : ℕ) (A : QM) : Bool := A.length == n && A.all fun r => r.length == n

theorem get_tab {n : ℕ} (f : ℕ → ℕ → Entry) {i j : ℕ} (hi : i < n) (hj : j < n) :
    get (tab n f) i j = f i j := by
  simp [get, tab, List.getD_eq_getElem?_getD, hi, hj]

theorem ev_tab {d n : ℕ} (f : ℕ → ℕ → Entry) :
    ev d n (tab n f) = Matrix.of fun (i j : Fin n) => val d (f i j) := by
  funext i j
  simp [ev, get_tab f i.isLt j.isLt]

theorem val_add (d : ℕ) (x y : Entry) : val d (x + y) = val d x + val d y := by
  simp [val, Prod.fst_add, Prod.snd_add]; ring

theorem val_neg (d : ℕ) (x : Entry) : val d (-x) = -val d x := by
  simp [val, Prod.fst_neg, Prod.snd_neg]; ring

theorem val_zero (d : ℕ) : val d (0, 0) = 0 := by simp [val]

theorem val_four (d : ℕ) : val d (4, 0) = 1 := by simp [val]

/-- Value at scale 16. -/
noncomputable def val16 (d : ℕ) (x : Entry) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt d) / 16

theorem val16_emul (d : ℕ) (x y : Entry) : val16 d (emul d x y) = val d x * val d y := by
  have h : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  simp only [val16, emul, val]
  push_cast
  linear_combination (-(x.2 : ℝ) * y.2 / 16) * h

theorem val16_sum (d : ℕ) (l : List Entry) : val16 d l.sum = (l.map (val16 d)).sum := by
  induction l with
  | nil => simp [val16]
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons, ← ih]
    simp [val16, Prod.fst_add, Prod.snd_add]; ring

theorem val_div4 (d : ℕ) (x : Entry) (h : divOk x = true) : val d (div4 x) = val16 d x := by
  simp only [divOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : ((x.1 / 4 : ℤ) : ℝ) = (x.1 : ℝ) / 4 := by
    rw [Int.cast_div (Int.dvd_of_emod_eq_zero h1) (by norm_num)]; norm_num
  have e2 : ((x.2 / 4 : ℤ) : ℝ) = (x.2 : ℝ) / 4 := by
    rw [Int.cast_div (Int.dvd_of_emod_eq_zero h2) (by norm_num)]; norm_num
  simp only [val, div4, val16, e1, e2]; ring

theorem list_sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem ev_mmul {d n : ℕ} (A B : QM) (h : mulOk d n A B = true) :
    ev d n (mmul d n A B) = ev d n A * ev d n B := by
  ext i j
  simp only [mulOk, List.all_eq_true, List.mem_range] at h
  rw [mmul, ev_tab, Matrix.mul_apply, Matrix.of_apply]
  rw [val_div4 _ _ (h i i.isLt j j.isLt), raw, val16_sum, List.map_map, list_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [Function.comp, val16_emul, ev]

theorem ev_madd {d n : ℕ} (A B : QM) : ev d n (madd n A B) = ev d n A + ev d n B := by
  ext i j; rw [madd, ev_tab]; simp [val_add, ev]

theorem ev_mneg {d n : ℕ} (A : QM) : ev d n (mneg n A) = -ev d n A := by
  ext i j; rw [mneg, ev_tab]; simp [val_neg, ev]

theorem ev_mT {d n : ℕ} (A : QM) : ev d n (mT n A) = (ev d n A).transpose := by
  ext i j; rw [mT, ev_tab]; simp [ev]

theorem ev_mone {d n : ℕ} : ev d n (mone n) = 1 := by
  ext i j
  rw [mone, ev_tab]
  by_cases h : i = j
  · subst h; simp [val_four]
  · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [this, h, val_zero]

theorem ev_mscal {d n : ℕ} (x : Entry) :
    ev d n (mscal n x) = val d x • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [mscal, ev_tab]
  by_cases h : i = j
  · subst h; simp
  · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [this, h, val_zero]

/-! ## Injectivity when √d is irrational -/

theorem val_injective {d : ℕ} (hd : Irrational (Real.sqrt d)) : Function.Injective (val d) := by
  intro x y h
  simp only [val] at h
  have h' : ((x.1 - y.1 : ℤ) : ℝ) + ((x.2 - y.2 : ℤ) : ℝ) * Real.sqrt d = 0 := by
    push_cast; linarith
  by_cases h2 : x.2 = y.2
  · have : ((x.1 - y.1 : ℤ) : ℝ) = 0 := by simpa [h2] using h'
    have h1 : x.1 = y.1 := by
      have : x.1 - y.1 = 0 := by exact_mod_cast this
      omega
    exact Prod.ext h1 h2
  · exfalso
    have hne : ((x.2 - y.2 : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr h2
    have : Real.sqrt d = (-((x.1 - y.1 : ℤ) : ℝ)) / ((x.2 - y.2 : ℤ) : ℝ) := by
      field_simp; linarith
    exact hd ⟨(-(x.1 - y.1 : ℚ)) / (x.2 - y.2 : ℚ), by rw [this]; push_cast; ring⟩

theorem get_eq_getElem (A : QM) {i j : ℕ} (hi : i < A.length) (hj : j < (A[i]).length) :
    get A i j = A[i][j] := by
  simp [get, List.getD_eq_getElem?_getD, hi, hj]

theorem ev_injOn {d n : ℕ} (hd : Irrational (Real.sqrt d)) {A B : QM}
    (hA : wf n A = true) (hB : wf n B = true) (h : ev d n A = ev d n B) : A = B := by
  simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hA hB
  obtain ⟨hAl, hAr⟩ := hA
  obtain ⟨hBl, hBr⟩ := hB
  apply List.ext_getElem (by rw [hAl, hBl])
  intro i hi hi'
  have hrA : (A[i]).length = n := hAr _ (List.getElem_mem hi)
  have hrB : (B[i]).length = n := hBr _ (List.getElem_mem hi')
  apply List.ext_getElem (by rw [hrA, hrB])
  intro j hj hj'
  have hin : i < n := hAl ▸ hi
  have hjn : j < n := hrA ▸ hj
  have := congrFun (congrFun h ⟨i, hin⟩) ⟨j, hjn⟩
  simp only [ev] at this
  have := val_injective hd this
  rwa [get_eq_getElem A hi hj, get_eq_getElem B hi' hj'] at this

/-! ## Closure certificates -/

/-- A parent certificate: element t+1 equals generator g times element p ≤ t. -/
def parentOk (d : ℤ) (n : ℕ) (gens L : List QM) (t : ℕ) (gp : ℕ × ℕ) : Bool :=
  decide (gp.2 ≤ t) && decide (gp.1 < gens.length) &&
    mulOk d n (gens.getD gp.1 []) (L.getD gp.2 []) &&
    mmul d n (gens.getD gp.1 []) (L.getD gp.2 []) == L.getD (t + 1) []

/-- Complete certificate that L is the monoid generated by gens. -/
def closureCert (d : ℤ) (n : ℕ) (gens L : List QM) (parents : List (ℕ × ℕ)) : Bool :=
  L.head? == some (mone n) && parents.length + 1 == L.length &&
    (List.range parents.length).all (fun t => parentOk d n gens L t (parents.getD t (0, 0))) &&
    gens.all (fun g => L.all fun x => mulOk d n g x && L.contains (mmul d n g x))

theorem closureCert_spec {d n : ℕ} {gens L : List QM} {parents : List (ℕ × ℕ)}
    (h : closureCert d n gens L parents = true) :
    ((Submonoid.closure (ev d n '' {g | g ∈ gens}) : Set (Matrix (Fin n) (Fin n) ℝ)) =
      ev d n '' {x | x ∈ L}) := by
  simp only [closureCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hhead, hlen⟩, hpar⟩, hclos⟩ := h
  apply Set.Subset.antisymm
  · let S : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
      { carrier := {M | ∀ N ∈ ev d n '' {x | x ∈ L}, M * N ∈ ev d n '' {x | x ∈ L}}
        mul_mem' := by
          intro a b ha hb N hN
          rw [Set.mem_ofPred_eq] at ha hb
          rw [mul_assoc]; exact ha _ (hb _ hN)
        one_mem' := by intro N hN; simpa using hN }
    have hgen : ev d n '' {g | g ∈ gens} ⊆ S := by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
      obtain ⟨hok, hmem⟩ := hclos g hg x hx
      exact ⟨_, hmem, ev_mmul g x hok⟩
    intro M hM
    have hMS : M ∈ S := (Submonoid.closure_le.mpr hgen) hM
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ ev d n '' {x | x ∈ L} :=
      ⟨mone n, List.mem_of_mem_head? hhead, ev_mone⟩
    simpa using hMS 1 h1
  · have key : ∀ t, ∀ ht : t < L.length,
        ev d n L[t] ∈ Submonoid.closure (ev d n '' {g | g ∈ gens}) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        cases t with
        | zero =>
          have : L[0] = mone n := by
            cases L with
            | nil => simp at ht
            | cons a l => simpa using hhead
          rw [this, ev_mone]; exact Submonoid.one_mem _
        | succ t =>
          have htp : t < parents.length := by omega
          have hp := hpar t htp
          simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
          obtain ⟨⟨⟨hle, hglt⟩, hok⟩, heq⟩ := hp
          have hpl : (parents.getD t (0, 0)).2 < L.length := by omega
          have hLt : L.getD (t + 1) [] = L[t+1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
          have hLp : L.getD (parents.getD t (0, 0)).2 [] = L[(parents.getD t (0, 0)).2] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpl]; rfl
          have hG : gens.getD (parents.getD t (0, 0)).1 [] = gens[(parents.getD t (0, 0)).1] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hglt]; rfl
          rw [hLt] at heq
          rw [← heq, ev_mmul _ _ hok]
          apply Submonoid.mul_mem
          · apply Submonoid.subset_closure
            exact ⟨_, by rw [hG]; exact List.getElem_mem hglt, rfl⟩
          · rw [hLp]; exact ih _ (by omega) hpl
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    exact key t ht

theorem ncard_image_list {d n : ℕ} (hd : Irrational (Real.sqrt d)) {L : List QM}
    (hwf : L.all (wf n) = true) (hnd : L.Nodup) :
    (ev d n '' {x | x ∈ L}).ncard = L.length := by
  rw [List.all_eq_true] at hwf
  have hinj : Set.InjOn (ev d n) {x | x ∈ L} := by
    intro A hA B hB h
    exact ev_injOn hd (hwf A hA) (hwf B hB) h
  rw [hinj.ncard_image, show {x | x ∈ L} = ((L.toFinset : Finset QM) : Set QM) by ext; simp,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

/-! ## Breadth-first search producing certificates -/

def bfsAux (d : ℤ) (n : ℕ) (gens : List QM) :
    ℕ → ℕ → List QM × List (ℕ × ℕ) → List QM × List (ℕ × ℕ)
  | 0, _, acc => acc
  | fuel + 1, i, (L, P) =>
    if h : i < L.length then
      let x := L[i]
      let step := (gens.zipIdx).foldl (fun (acc : List QM × List (ℕ × ℕ)) (gi : QM × ℕ) =>
        let y := mmul d n gi.1 x
        if acc.1.contains y then acc else (acc.1 ++ [y], acc.2 ++ [(gi.2, i)])) (L, P)
      bfsAux d n gens fuel (i + 1) step
    else (L, P)

def bfs (d : ℤ) (n : ℕ) (gens : List QM) (fuel : ℕ) : List QM × List (ℕ × ℕ) :=
  bfsAux d n gens fuel 0 ([mone n], [])

/-! ## Fast row-oriented multiplication checks -/

def vadd : List Entry → List Entry → List Entry
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vadd xs ys

/-- Row vector times matrix, as a combination of the rows of the matrix. -/
def rowMul (d : ℤ) : List Entry → QM → List Entry
  | a :: as, r :: rs => if a = (0, 0) then rowMul d as rs else vadd (r.map (emul d a)) (rowMul d as rs)
  | _, _ => []

theorem getD_vadd (xs ys : List Entry) (j : ℕ) :
    (vadd xs ys).getD j (0, 0) = xs.getD j (0, 0) + ys.getD j (0, 0) := by
  induction xs generalizing ys j with
  | nil => cases ys <;> simp [vadd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [vadd]
    | cons y ys =>
      cases j with
      | zero => simp [vadd]
      | succ j => simpa [vadd] using ih ys j

theorem emul_zero (d : ℤ) (x : Entry) : emul d x (0, 0) = (0, 0) := by simp [emul]
theorem zero_emul (d : ℤ) (x : Entry) : emul d (0, 0) x = (0, 0) := by simp [emul]

theorem getD_map_emul (d : ℤ) (a : Entry) (r : List Entry) (j : ℕ) :
    (r.map (emul d a)).getD j (0, 0) = emul d a (r.getD j (0, 0)) := by
  induction r generalizing j with
  | nil => simp [emul_zero]
  | cons x r ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem sum_map_eq_zero (l : List ℕ) (f : ℕ → Entry) (h : ∀ k, f k = (0, 0)) :
    (l.map f).sum = (0, 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h, ih]

theorem getD_rowMul (d : ℤ) (a : List Entry) (B : QM) (j N : ℕ) (hN : a.length ≤ N) :
    (rowMul d a B).getD j (0, 0) =
      ((List.range N).map fun k => emul d (a.getD k (0, 0)) ((B.getD k []).getD j (0, 0))).sum := by
  induction a generalizing B N with
  | nil =>
    rw [show rowMul d [] B = [] by cases B <;> rfl,
      sum_map_eq_zero _ _ (fun k => by simp [emul])]
    simp
  | cons x as ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    cases B with
    | nil =>
      rw [show rowMul d (x :: as) [] = [] from rfl,
        sum_map_eq_zero _ _ (fun k => by simp [emul])]
      simp
    | cons r rs =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      by_cases hx : x = (0, 0)
      · simp only [rowMul, hx, if_true]
        rw [ih rs M (by simp at hN; omega)]
        simp [Function.comp_def, zero_emul]
      · simp only [rowMul, hx, if_false, getD_vadd, getD_map_emul]
        rw [ih rs M (by simp at hN; omega)]
        simp [Function.comp_def]

/-- Fast certificate that C = A * B after normalization. -/
def mulEq (d : ℤ) (n : ℕ) (A B C : QM) : Bool :=
  wf n C && A.length == n && (A.zip C).all fun ac =>
    let v := rowMul d ac.1 B
    v.all divOk && ac.2 == v.map div4

theorem rows_le_of_wf {n : ℕ} {A : QM} (h : wf n A = true) : ∀ r ∈ A, r.length = n := by
  simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h; exact h.2

theorem get_of_lt (A : QM) {i : ℕ} (hi : i < A.length) (j : ℕ) :
    get A i j = (A[i]).getD j (0, 0) := by
  rw [get, List.getD_eq_getElem?_getD (l := A), List.getElem?_eq_getElem hi]; rfl

theorem ev_mulEq {d n : ℕ} {A B C : QM} (hA : wf n A = true) (h : mulEq d n A B C = true) :
    ev d n C = ev d n A * ev d n B := by
  simp only [mulEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hC, hAl⟩, hrows⟩ := h
  have hCl : C.length = n := by
    simp only [wf, Bool.and_eq_true, beq_iff_eq] at hC; exact hC.1
  ext i j
  have hiA : (i : ℕ) < A.length := by omega
  have hiC : (i : ℕ) < C.length := by omega
  have hmem : (A[(i : ℕ)], C[(i : ℕ)]) ∈ A.zip C := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  obtain ⟨hdiv, heq⟩ := hrows _ hmem
  simp only at hdiv heq
  have hcl : (C[(i : ℕ)]).length = n := rows_le_of_wf hC _ (List.getElem_mem hiC)
  have hal : (A[(i : ℕ)]).length = n := rows_le_of_wf hA _ (List.getElem_mem hiA)
  set v := rowMul d A[(i : ℕ)] B
  have hvl : v.length = n := by
    have := congrArg List.length heq; simp at this; omega
  have hj : (j : ℕ) < v.length := by omega
  have hgetC : get C i j = div4 (v.getD j (0, 0)) := by
    rw [get_of_lt C hiC, heq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  have hdj : divOk (v.getD j (0, 0)) = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hdiv _ (List.getElem_mem hj)
  rw [Matrix.mul_apply]
  simp only [ev]
  rw [hgetC, val_div4 _ _ hdj, getD_rowMul _ _ _ _ n (by omega), val16_sum, List.map_map,
    list_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp, val16_emul]
  rw [get_of_lt A hiA]
  rfl

/-! ## Compact encodings and table certificates -/

/-- Decode a single base-16641 digit into an entry (offset 64, base 129). -/
def decEntry (k : ℕ) : Entry := ((k % 129 : ℕ) - 64, (k / 129 : ℕ) - 64)

def decRow : ℕ → ℕ → List Entry
  | 0, _ => []
  | m + 1, c => decEntry (c % 16641) :: decRow m (c / 16641)

def decRows (n : ℕ) : ℕ → ℕ → QM
  | 0, _ => []
  | m + 1, c => decRow n (c % 16641 ^ n) :: decRows n m (c / 16641 ^ n)

/-- Decode an n × n matrix from its code. -/
def decode (n c : ℕ) : QM := decRows n n c

/-- Closure certificate with an explicit multiplication table. -/
def tableCert (d : ℤ) (n : ℕ) (gens L : List QM) (parents : List (ℕ × ℕ))
    (tbl : List (List ℕ)) : Bool :=
  L.head? == some (mone n) && parents.length + 1 == L.length && tbl.length == gens.length &&
    (List.range parents.length).all (fun t => parentOk d n gens L t (parents.getD t (0, 0))) &&
    (List.range gens.length).all (fun gi =>
      (tbl.getD gi []).length == L.length &&
      (List.range L.length).all fun xi =>
        decide ((tbl.getD gi []).getD xi 0 < L.length) &&
        mulOk d n (gens.getD gi []) (L.getD xi []) &&
        mmul d n (gens.getD gi []) (L.getD xi []) == L.getD ((tbl.getD gi []).getD xi 0) [])

theorem tableCert_closure {d n : ℕ} {gens L : List QM} {parents : List (ℕ × ℕ)}
    {tbl : List (List ℕ)} (h : tableCert d n gens L parents tbl = true) :
    closureCert d n gens L parents = true := by
  simp only [tableCert, closureCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, List.contains_iff_mem] at h ⊢
  obtain ⟨⟨⟨⟨hh, hl⟩, _⟩, hp⟩, ht⟩ := h
  refine ⟨⟨⟨hh, hl⟩, hp⟩, ?_⟩
  intro g hg x hx
  obtain ⟨gi, hgi, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨xi, hxi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨_, h2⟩ := ht gi hgi
  obtain ⟨⟨hlt, hok⟩, heq⟩ := h2 xi hxi
  have eg : gens.getD gi [] = gens[gi] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgi]; rfl
  have ex : L.getD xi [] = L[xi] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxi]; rfl
  rw [eg, ex] at hok heq
  refine ⟨hok, ?_⟩
  rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

/-- A strict-sortedness test after insertion sort proves pairwise distinctness. -/
def keysDistinct (keys : List ℕ) : Bool :=
  decide ((keys.insertionSort (· ≤ ·)).IsChain (· < ·))

theorem nodup_of_keysDistinct {α : Type*} {L : List α} (key : α → ℕ)
    (h : keysDistinct (L.map key) = true) : L.Nodup := by
  simp only [keysDistinct, decide_eq_true_eq] at h
  have hs : (List.insertionSort (· ≤ ·) (L.map key)).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp h
  have : (L.map key).Nodup :=
    ((List.perm_insertionSort _ _).nodup_iff).mp (hs.imp (fun h => ne_of_lt h))
  exact List.Nodup.of_map key this

/-! ## Fast products, negation, scaling and linear combinations -/

/-- Fast normalized product, row by row. -/
def fmul (d : ℤ) (A B : QM) : QM := A.map fun r => (rowMul d r B).map div4

def mapE (f : Entry → Entry) (A : QM) : QM := A.map (List.map f)

theorem get_mapE (f : Entry → Entry) (hf : f (0, 0) = (0, 0)) (A : QM) (i j : ℕ) :
    get (mapE f A) i j = f (get A i j) := by
  simp only [get, mapE, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : A[i]? with
  | none => simp [hf]
  | some r =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases r[j]? <;> simp [hf]

def negL (A : QM) : QM := mapE (fun x => -x) A
def smulL (c : ℤ) (A : QM) : QM := mapE (fun x => (c * x.1, c * x.2)) A

theorem ev_negL {d n : ℕ} (A : QM) : ev d n (negL A) = -ev d n A := by
  ext i j
  simp only [ev, negL, Matrix.neg_apply]
  rw [get_mapE _ (by rfl), val_neg]

theorem ev_smulL {d n : ℕ} (c : ℤ) (A : QM) : ev d n (smulL c A) = (c : ℝ) • ev d n A := by
  ext i j
  simp only [ev, smulL, Matrix.smul_apply, smul_eq_mul]
  rw [get_mapE _ (by simp)]
  simp [val]; ring

theorem wf_negL {n : ℕ} {A : QM} (h : wf n A = true) : wf n (negL A) = true := by
  simp only [wf, negL, mapE, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map,
    List.mem_map] at h ⊢
  refine ⟨h.1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  simpa using h.2 r hr

/-- Integer linear combination of list matrices. -/
def lcL (n : ℕ) : List (ℤ × QM) → QM
  | [] => tab n fun _ _ => (0, 0)
  | p :: ps => madd n (smulL p.1 p.2) (lcL n ps)

theorem ev_lcL {d n : ℕ} (l : List (ℤ × QM)) :
    ev d n (lcL n l) = (l.map fun p => (p.1 : ℝ) • ev d n p.2).sum := by
  induction l with
  | nil => ext i j; rw [lcL, ev_tab]; simp [val_zero]
  | cons p ps ih => rw [lcL, ev_madd, ev_smulL, ih]; simp

/-! ## Encoding round trips and the fast closure theorem -/

def encEntry (x : Entry) : ℕ := (x.1 + 64).toNat + 129 * (x.2 + 64).toNat

def encRow : List Entry → ℕ
  | [] => 0
  | x :: xs => encEntry x + 16641 * encRow xs

def encRows (n : ℕ) : QM → ℕ
  | [] => 0
  | r :: rs => encRow r + 16641 ^ n * encRows n rs

/-- Decoding a list of codes is injective once each code round-trips. -/
theorem nodup_decode {n : ℕ} {codes : List ℕ} (hnd : codes.Nodup)
    (hrt : codes.all (fun c => encRows n (decode n c) == c) = true) :
    (codes.map (decode n)).Nodup := by
  rw [List.all_eq_true] at hrt
  apply List.Nodup.map_on _ hnd
  intro a ha b hb h
  have ha' := hrt a ha; have hb' := hrt b hb
  simp only [beq_iff_eq] at ha' hb'
  rw [← ha', ← hb', h]

/-- Abstract closure criterion for an explicitly listed finite monoid. -/
theorem closure_eq_of_list {M : Type*} [Monoid M] (G L : Set M) (l : List M)
    (hL : L = {x | x ∈ l}) (h0 : ∀ h : 0 < l.length, l[0] = 1)
    (hlen : 0 < l.length)
    (hpar : ∀ t, ∀ ht : t + 1 < l.length, ∃ g ∈ G, ∃ p, ∃ hp : p ≤ t, l[t+1] = g * l[p])
    (hclos : ∀ g ∈ G, ∀ x ∈ L, g * x ∈ L) :
    (Submonoid.closure G : Set M) = L := by
  subst hL
  apply Set.Subset.antisymm
  · let S : Submonoid M :=
      { carrier := {m | ∀ x ∈ l, m * x ∈ l}
        mul_mem' := by
          intro a b ha hb x hx
          rw [Set.mem_ofPred_eq] at ha hb
          rw [mul_assoc]; exact ha _ (hb _ hx)
        one_mem' := by intro x hx; simpa using hx }
    have hG : G ⊆ S := fun g hg x hx => hclos g hg x hx
    intro m hm
    have := (Submonoid.closure_le.mpr hG) hm
    have h1 : (1 : M) ∈ l := by rw [← h0 hlen]; exact List.getElem_mem hlen
    simpa using this 1 h1
  · have key : ∀ t, ∀ ht : t < l.length, l[t] ∈ Submonoid.closure G := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        cases t with
        | zero => rw [h0 ht]; exact Submonoid.one_mem _
        | succ t =>
          obtain ⟨g, hg, p, hp, he⟩ := hpar t ht
          rw [he]
          exact Submonoid.mul_mem _ (Submonoid.subset_closure hg) (ih p (by omega) (by omega))
    rintro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    exact key t ht

/-- Boolean parent certificate using the fast product check. -/
def parentOkF (d : ℤ) (n : ℕ) (gens L : List QM) (t : ℕ) (gp : ℕ × ℕ) : Bool :=
  decide (gp.2 ≤ t) && decide (gp.1 < gens.length) &&
    mulEq d n (gens.getD gp.1 []) (L.getD gp.2 []) (L.getD (t + 1) [])

/-- Boolean closure-table entry using the fast product check. -/
def entryOk (d : ℤ) (n : ℕ) (gens L : List QM) (tbl : List (List ℕ)) (gi xi : ℕ) : Bool :=
  decide ((tbl.getD gi []).getD xi 0 < L.length) &&
    mulEq d n (gens.getD gi []) (L.getD xi []) (L.getD ((tbl.getD gi []).getD xi 0) [])

theorem getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem fast_closure {d n : ℕ} {gens L : List QM} {parents : List (ℕ × ℕ)}
    {tbl : List (List ℕ)}
    (hgw : gens.all (wf n) = true) (hlen : 0 < L.length) (hhead : L[0]'hlen = mone n)
    (hpl : parents.length + 1 = L.length)
    (hpar : ∀ t < parents.length, parentOkF d n gens L t (parents.getD t (0, 0)) = true)
    (hent : ∀ gi < gens.length, ∀ xi < L.length, entryOk d n gens L tbl gi xi = true) :
    (Submonoid.closure (ev d n '' {g | g ∈ gens}) : Set (Matrix (Fin n) (Fin n) ℝ)) =
      ev d n '' {x | x ∈ L} := by
  rw [List.all_eq_true] at hgw
  apply closure_eq_of_list _ _ (L.map (ev d n))
  · ext; simp
  · intro h; simp [hhead, ev_mone]
  · simpa using hlen
  · intro t ht
    simp only [List.length_map] at ht
    have htp : t < parents.length := by omega
    have hp := hpar t htp
    simp only [parentOkF, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hle, hg⟩, hm⟩ := hp
    have hpl' : (parents.getD t (0, 0)).2 < L.length := by omega
    rw [getD_mem_of_lt _ hg, getD_mem_of_lt _ hpl', getD_mem_of_lt _ ht] at hm
    refine ⟨_, ⟨_, List.getElem_mem hg, rfl⟩, _, hle, ?_⟩
    simp only [List.getElem_map]
    exact ev_mulEq (hgw _ (List.getElem_mem hg)) hm
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨gi, hgi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨xi, hxi, rfl⟩ := List.getElem_of_mem hx
    have he := hent gi hgi xi hxi
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨hlt, hm⟩ := he
    rw [getD_mem_of_lt _ hgi, getD_mem_of_lt _ hxi, getD_mem_of_lt _ hlt] at hm
    exact ⟨_, List.getElem_mem hlt, (ev_mulEq (hgw _ (List.getElem_mem hgi)) hm)⟩

/-- Splits a bounded universal statement into consecutive Boolean chunks. -/
def rangeAll (lo hi : ℕ) (f : ℕ → Bool) : Bool := (List.range (hi - lo)).all fun k => f (lo + k)

theorem rangeAll_spec {lo hi : ℕ} {f : ℕ → Bool} (h : rangeAll lo hi f = true) :
    ∀ k, lo ≤ k → k < hi → f k = true := by
  intro k h1 h2
  simp only [rangeAll, List.all_eq_true, List.mem_range] at h
  have := h (k - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

end DyadicSpinAcceptability

