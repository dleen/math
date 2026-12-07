import Langlands.SyracuseMeasureBook.Words

/-! # The probability law on finite gap words

Grouping the independent geometric weights by total clock gives the counting
series. Removing the first or last coordinate then gives the two cylinder
identities without an interchange of conditionally convergent sums.
-/

namespace Langlands.SyracuseMeasureBook

open Finset Filter

def gapWeight (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-r)*r^n

lemma gapWeight_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    0 ≤ gapWeight r n := by cases n <;> simp [gapWeight]; positivity

lemma gapWeight_sum {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasSum (gapWeight r) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [gapWeight, sub_ne_zero.mpr hr'.ne'] using
    (hasSum_geometric_of_lt_one hr.le hr').mul_left (1-r)

def tupleWeight (r : ℝ) {m : ℕ} (a : Fin m → ℕ) : ℝ := ∏ i, gapWeight r (a i)

lemma tupleWeight_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) {m : ℕ} (a : Fin m → ℕ) :
    0 ≤ tupleWeight r a := prod_nonneg fun _ _ => gapWeight_nonneg hr hr' _

lemma tupleWeight_sum {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    HasSum (fun a : Fin m → ℕ => tupleWeight r a) 1 := by
  induction m with
  | zero => simp [tupleWeight, hasSum_unique]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).hasSum_iff]
    have hs := gapWeight_sum hr hr'
    have h := hs.mul ih (hs.summable.mul_of_nonneg ih.summable (gapWeight_nonneg hr hr') (tupleWeight_nonneg hr hr'))
    rw [one_mul] at h
    have he (z : ℕ × (Fin m → ℕ)) :
        tupleWeight r (Fin.cons z.1 z.2) = gapWeight r z.1 * tupleWeight r z.2 := by
      simp [Fin.prod_univ_succ, tupleWeight]
    change HasSum (fun z : ℕ × (Fin m → ℕ) => tupleWeight r (Fin.cons z.1 z.2)) 1
    simpa only [he] using h

lemma tupleWeight_formula (r : ℝ) {m : ℕ} (a : Fin m → ℕ) :
    tupleWeight r a = if ∀ i, 0 < a i then (1-r)^m * r^((∑ i, a i)-m) else 0 := by
  classical
  split_ifs with h
  · have hp (i : Fin m) : gapWeight r (a i) = (1-r)*r^(a i-1) := by
      cases he : a i with
      | zero => exact False.elim ((h i).ne' he)
      | succ n => rfl
    have hsum : (∑ i, (a i-1)) + m = ∑ i, a i := by
      simpa [sum_add_distrib] using (sum_congr (s₁ := univ) rfl fun i _ => Nat.sub_add_cancel (h i))
    simp [tupleWeight, hp, prod_mul_distrib, prod_pow_eq_pow_sum, show (∑ i, a i)-m =
      ∑ i, (a i-1) by omega]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [Nat.eq_zero_of_le_zero hi, gapWeight])

/-- Probability of a predicate on the independent, ordered gaps. -/
noncomputable def wordProb (r : ℝ) (m : ℕ) (P : (Fin m → ℕ) → Prop) : ℝ := by
  classical
  exact ∑' a, if P a then tupleWeight r a else 0

lemma wordProb_summable {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {m : ℕ} (P : (Fin m → ℕ) → Prop) [DecidablePred P] :
    Summable (fun a => if P a then tupleWeight r a else 0) := by
  apply Summable.of_nonneg_of_le _ _ (tupleWeight_sum hr hr' m).summable
  · intro a; split_ifs <;> first | exact tupleWeight_nonneg hr hr' _ | rfl
  · intro a; split_ifs <;> first | rfl | exact tupleWeight_nonneg hr hr' _

open Classical in
/-- Regroup any event by its exact total clock. -/
theorem wordProb_by_clock {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ)
    (P : (Fin m → ℕ) → Prop) :
    wordProb r m P = ∑' t, (((Finset.Nat.antidiagonalTuple m t).filter
      (fun a => (∀ i, 0 < a i) ∧ P a)).card : ℝ) * (1-r)^m * r^(t-m) := by
  classical
  let E := Finset.Nat.sigmaAntidiagonalTupleEquivTuple m
  let F := fun a : Fin m → ℕ => if P a then tupleWeight r a else 0
  have hs : Summable F := wordProb_summable hr hr' P
  symm
  change _ = ∑' a, F a
  rw [← E.tsum_eq F]
  change _ = ∑' c, (F ∘ E) c
  rw [((E.summable_iff).mpr hs).tsum_sigma]
  apply tsum_congr
  intro t
  rw [tsum_fintype]
  change _ = ∑ a : Finset.Nat.antidiagonalTuple m t, F a.val
  rw [Finset.sum_coe_sort, mul_assoc, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro a ha
  simp [F, tupleWeight_formula, Finset.Nat.mem_antidiagonalTuple.mp ha]
  split_ifs <;> simp_all

theorem cylMass_eq_wordProb {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    cylMass r m x = wordProb r m (fun a => wordCompat m (List.ofFn a) x) := by
  classical
  exact (wordProb_by_clock hr hr' m _).symm

private def appendEquiv (m n : ℕ) : (Fin m → ℕ) × (Fin n → ℕ) ≃ (Fin (m+n) → ℕ) where
  toFun z := Fin.append z.1 z.2
  invFun a := (a ∘ Fin.castAdd n, a ∘ Fin.natAdd m)
  left_inv := by intro z; ext i <;> simp
  right_inv := by intro a; ext i; induction i using Fin.addCases <;> simp

/-- Condition on the entire ordered prefix, retaining its actual terminal carry. -/
theorem wordProb_append {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m n : ℕ)
    (P : (Fin (m+n) → ℕ) → Prop) :
    wordProb r (m+n) P = ∑' a : Fin m → ℕ, tupleWeight r a *
      wordProb r n (fun b => P (Fin.append a b)) := by
  classical
  let F := fun a => if P a then tupleWeight r a else 0
  let E := appendEquiv m n
  have hs : Summable (F ∘ E) := E.summable_iff.mpr (wordProb_summable hr hr' P)
  change (∑' a, F a) = _
  rw [← E.tsum_eq F]
  change (∑' a, (F ∘ E) a) = _
  rw [hs.tsum_prod]
  apply tsum_congr
  intro a
  rw [wordProb, ← tsum_mul_left]
  apply tsum_congr
  intro b
  change (if P (Fin.append a b) then tupleWeight r (Fin.append a b) else 0) = _
  simp [tupleWeight, Fin.prod_univ_add, mul_ite]

private lemma wordProb_head {r : ℝ} (hr : 0 < r) (hr' : r < 1) {m : ℕ}
    (P : (Fin (m+1) → ℕ) → Prop) :
    wordProb r (m+1) P = ∑' e, gapWeight r e * wordProb r m (fun a => P (Fin.cons e a)) := by
  classical
  let F := fun a => if P a then tupleWeight r a else 0
  let E := Fin.consEquiv (fun _ : Fin (m+1) => ℕ)
  have hs : Summable (F ∘ E) := E.summable_iff.mpr (wordProb_summable hr hr' P)
  change (∑' a, F a) = _
  rw [← E.tsum_eq F]
  change (∑' a, (F ∘ E) a) = _
  rw [hs.tsum_prod]
  apply tsum_congr
  intro e
  rw [wordProb, ← tsum_mul_left]
  apply tsum_congr
  intro a
  simp [F, E, Fin.consEquiv, tupleWeight, Fin.prod_univ_succ, mul_ite]

private theorem phi_succ (e : ℕ) (y : ℤ_[3]) : 2 * phi (e+1) y = phi e y := by
  apply mul_left_cancel₀ (a := (2 : ℤ_[3])^e) (pow_ne_zero _ (by norm_num))
  rw [← mul_assoc, ← pow_succ, phi_spec, phi_spec]

private theorem compat_bump (u : List ℕ) (e : ℕ) (x : ℤ_[3]) :
    wordCompat (u.length+1) ((e+1)::u) x ↔ wordCompat (u.length+1) (e::u) (2*x) := by
  rw [show u.length+1 = ((e+1)::u).length by rfl, wordCompat_iff_exists,
    show ((e+1)::u).length = (e::u).length by rfl, wordCompat_iff_exists]
  change (∃ y, x = phi (e+1) (applySyracuseSim u y)) ↔ ∃ y, 2*x = phi e (applySyracuseSim u y)
  simp only [← phi_succ e, mul_right_inj' (by norm_num : (2 : ℤ_[3]) ≠ 0)]

private theorem compat_one (u : List ℕ) {x z : ℤ_[3]} (hz : 2*x = 1+3*z) :
    wordCompat (u.length+1) (1::u) x ↔ wordCompat u.length u z := by
  rw [show u.length+1 = (1::u).length by rfl, wordCompat_iff_exists, wordCompat_iff_exists]
  apply exists_congr
  intro y
  change (x = phi 1 (applySyracuseSim u y)) ↔ _
  rw [← mul_right_inj' (a := (2 : ℤ_[3])) (by norm_num), hz, show 2 * phi 1 (applySyracuseSim u y) = _ by simpa using phi_spec 1 (applySyracuseSim u y), add_right_inj, mul_right_inj' (by norm_num : (3 : ℤ_[3]) ≠ 0)]

/-- The first split, extended by zero when the integral carry does not exist. -/
noncomputable def splitAt (f : ℤ_[3] → ℝ) (x : ℤ_[3]) : ℝ := by
  classical
  exact if h : ∃ z : ℤ_[3], 2*x = 1+3*z then f h.choose else 0

private lemma wordProb_congr {r : ℝ} {m : ℕ} {P Q : (Fin m → ℕ) → Prop}
    (h : ∀ a, P a ↔ Q a) : wordProb r m P = wordProb r m Q := by
  rw [show P = Q by funext a; exact propext (h a)]

private lemma headOne {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    wordProb r m (fun a => wordCompat (m+1) (1::List.ofFn a) x) = splitAt (cylMass r m) x := by
  classical
  unfold splitAt
  split_ifs with hz
  · rw [cylMass_eq_wordProb hr hr']
    apply wordProb_congr
    intro a
    simpa using compat_one (List.ofFn a) hz.choose_spec
  · have no (a : Fin m → ℕ) : ¬ wordCompat (m+1) (1::List.ofFn a) x := by
      intro h
      obtain ⟨y,hy⟩ := (wordCompat_iff_exists (1::List.ofFn a) x).mp (by simpa using h)
      exact hz ⟨applySyracuseSim (List.ofFn a) y, by
        rw [hy]
        simpa [applySyracuseSim] using phi_spec 1 (applySyracuseSim (List.ofFn a) y)⟩
    simp [wordProb, no]

private lemma split_positive_gap {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    cylMass r (m+1) x = ∑' e : ℕ, (1-r)*r^e *
      wordProb r m (fun a => wordCompat (m+1) ((e+1)::List.ofFn a) x) := by
  classical
  let A := fun e : ℕ => wordProb r m (fun a => wordCompat (m+1) (e::List.ofFn a) x)
  have hA (e : ℕ) : 0 ≤ A e ∧ A e ≤ 1 := by
    refine ⟨tsum_nonneg fun a => ?_, ?_⟩
    · split_ifs <;> first | exact tupleWeight_nonneg hr hr' _ | rfl
    · rw [← (tupleWeight_sum hr hr' m).tsum_eq]
      exact (wordProb_summable hr hr' _).tsum_le_tsum (fun a => by split_ifs <;>
        first | rfl | exact tupleWeight_nonneg hr hr' _) (tupleWeight_sum hr hr' m).summable
  have hs : Summable (fun e => gapWeight r e * A e) :=
    Summable.of_nonneg_of_le (fun e => mul_nonneg (gapWeight_nonneg hr hr' _) (hA e).1)
      (fun e => mul_le_of_le_one_right (gapWeight_nonneg hr hr' _) (hA e).2) (gapWeight_sum hr hr').summable
  rw [cylMass_eq_wordProb hr hr', wordProb_head hr hr']
  simp only [List.ofFn_cons]
  change (∑' e, gapWeight r e * A e) = _
  rw [hs.tsum_eq_zero_add]
  simp [gapWeight, A]

/-- Cylinder stationarity at every depth, before Haar normalization. -/
theorem cylMass_stationarity {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    cylMass r (m+1) x = r * cylMass r (m+1) (2*x) + (1-r) * splitAt (cylMass r m) x := by
  let A := fun e : ℕ => wordProb r m (fun a => wordCompat (m+1) ((e+1)::List.ofFn a) x)
  have hs : Summable (fun e : ℕ => (1-r)*r^e*A e) := by
    classical
    refine Summable.of_nonneg_of_le (fun e => mul_nonneg (by positivity) (tsum_nonneg fun a => ?_))
      (fun e => mul_le_of_le_one_right (by positivity) ?_) ((summable_geometric_of_lt_one hr.le hr').mul_left (1-r))
    · split_ifs <;> first | exact tupleWeight_nonneg hr hr' _ | rfl
    · rw [← (tupleWeight_sum hr hr' m).tsum_eq]
      exact (wordProb_summable hr hr' _).tsum_le_tsum (fun a => by split_ifs <;>
        first | rfl | exact tupleWeight_nonneg hr hr' _) (tupleWeight_sum hr hr' m).summable
  rw [split_positive_gap hr hr' m x]
  change (∑' e, (1-r)*r^e*A e) = _
  rw [hs.tsum_eq_zero_add, add_comm, split_positive_gap hr hr', ← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro e
    have he : A (e+1) = wordProb r m (fun a => wordCompat (m+1) ((e+1)::List.ofFn a) (2*x)) :=
      wordProb_congr fun a => by simpa using compat_bump (List.ofFn a) (e+1) x
    rw [he, pow_succ]; ring
  · simp [A, headOne hr hr']


private theorem wordProb_init {r : ℝ} (hr : 0 < r) (hr' : r < 1) {m : ℕ}
    (P : (Fin m → ℕ) → Prop) :
    wordProb r (m+1) (fun a => P (Fin.init a)) = wordProb r m P := by
  classical
  let F := fun a => if P (Fin.init a) then tupleWeight r a else 0
  let E := Fin.snocEquiv (fun _ : Fin (m+1) => ℕ)
  have hs : Summable (F ∘ E) := E.summable_iff.mpr (wordProb_summable hr hr' _)
  change (∑' a, F a) = _
  rw [← E.tsum_eq F]
  change (∑' a, (F ∘ E) a) = _
  rw [hs.tsum_prod]
  have H (e : ℕ) (a : Fin m → ℕ) : (F ∘ E) (e,a) =
      gapWeight r e * (if P a then tupleWeight r a else 0) := by
    change (if P (Fin.init (Fin.snoc (α := fun _ : Fin (m+1) => ℕ) a e)) then tupleWeight r (Fin.snoc a e) else 0) = _
    simp [tupleWeight, Fin.prod_univ_castSucc, mul_ite, mul_comm]
  simp_rw [H, tsum_mul_left, tsum_mul_right, (gapWeight_sum hr hr').tsum_eq, one_mul]
  rfl

private noncomputable def residueLift {m : ℕ} (b : ZMod (3^m)) : ℤ_[3] := b.val

private lemma residueLift_spec {m : ℕ} (b : ZMod (3^m)) : PadicInt.toZModPow m (residueLift b) = b := by
  simp [residueLift]

private lemma residueLift_down (m : ℕ) (y : ℤ_[3]) :
    PadicInt.toZModPow m (residueLift (PadicInt.toZModPow (m+1) y)) = PadicInt.toZModPow m y := by
  rw [← PadicInt.cast_toZModPow m (m+1) (by omega), residueLift_spec, PadicInt.cast_toZModPow _ _ (by omega)]

/-- The children are all the residues at level `m+1` reducing to the prescribed parent. -/
noncomputable def children (m : ℕ) (x : ℤ_[3]) : Finset (ZMod (3^(m+1))) :=
  univ.filter fun b => PadicInt.toZModPow m (residueLift b) = PadicInt.toZModPow m x

private lemma tuple_compat_residue {m : ℕ} (a : Fin m → ℕ) (x y : ℤ_[3]) :
    wordCompat m (List.ofFn a) x ↔ PadicInt.toZModPow m x =
      PadicInt.toZModPow m (applySyracuseSim (List.ofFn a) y) := by
  generalize hw : List.ofFn a = w
  have hl : w.length = m := by rw [← hw, List.length_ofFn]
  exact hl ▸ wordCompat_iff_residue w x y

theorem cylMass_consistency {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    (∑ b ∈ children m x, cylMass r (m+1) (b.val : ℤ_[3])) = cylMass r m x := by
  classical
  let P := fun a : Fin m → ℕ => wordCompat m (List.ofFn a) x
  let Q := fun (b : ZMod (3^(m+1))) (a : Fin (m+1) → ℕ) =>
    wordCompat (m+1) (List.ofFn a) (residueLift b)
  simp_rw [cylMass_eq_wordProb hr hr']
  change (∑ b ∈ children m x, wordProb r (m+1) (Q b)) = wordProb r m P
  rw [← wordProb_init hr hr' P]
  unfold wordProb
  rw [← Summable.tsum_finsetSum (fun b _ => wordProb_summable hr hr' (Q b))]
  apply tsum_congr
  intro a
  let y := applySyracuseSim (List.ofFn a) 0
  let b := PadicInt.toZModPow (m+1) y
  have hQ (d : ZMod (3^(m+1))) : Q d a ↔ d = b := by
    simpa only [Q, b, y, residueLift_spec] using tuple_compat_residue a (residueLift d) 0
  have hy : y = applySyracuseSim (List.ofFn (Fin.init a)) (phi (a (Fin.last m)) 0) := by
    dsimp only [y]
    rw [List.ofFn_succ' a, List.concat_eq_append]
    simp [applySyracuseSim, List.foldr_append]
    rfl
  have hb : b ∈ children m x ↔ P (Fin.init a) := by
    simpa [children, b, residueLift_down, P, eq_comm, ← hy] using
      (tuple_compat_residue (Fin.init a) x (phi (a (Fin.last m)) 0)).symm
  simp [hQ, hb]

theorem cylMass_mem_Icc {r : ℝ} (hr : 0 < r) (hr' : r < 1) (m : ℕ) (x : ℤ_[3]) :
    cylMass r m x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [cylMass_eq_wordProb hr hr']
  constructor
  · apply tsum_nonneg
    intro a; split_ifs <;> first | exact tupleWeight_nonneg hr hr' _ | rfl
  · rw [← (tupleWeight_sum hr hr' m).tsum_eq]
    exact (wordProb_summable hr hr' _).tsum_le_tsum (fun a => by split_ifs <;>
      first | rfl | exact tupleWeight_nonneg hr hr' _) (tupleWeight_sum hr hr' m).summable

end Langlands.SyracuseMeasureBook
