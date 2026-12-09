import Langlands.WhittakerTwistedBZSV.Twisted

/-!
# Preprint 31, §5: explicit geometric and character calculations (Theorem C)

A verified certificate checker `IntModel.check` for the hypotheses of Theorem A on an
integral lattice `ℤⁿ` (roots `rt i`, coroots `x ↦ ⟨cr i, x⟩ / den i`), with soundness
`IntModel.toCutData`.  Each example of Tables `tab:geom` and `tab:spin` is checked by
kernel evaluation (`decide`), after which Theorem A applies to it.  Weights are stored
in scaled coordinates (centered `SL_n` weights multiplied by `n`; half-spin weights
doubled), which is an injective model of the weight lattice.

`IntModel.crossOK` checks, against an explicit weight list `W` (the character: standard
plus dual, `⋀³`, the `Sp₄` standard, sign vectors): negation symmetry, nonvanishing
separator, an integral descent certificate for the signed support (sound by
`CutData.inCone_of_descent`), and that the positive-to-negative simple lowerings in
direction `i` have source set exactly `C_i` and target set exactly `-C_i`.  Since all
weights involved are multiplicity-one lines and `b ↦ b - a_i` is injective, the
crossing matrix is a partial permutation matrix, so its rank is `|C_i|` (equivalently,
Theorem A's isomorphism `S_{C_i} ≅ S_{-C_i}` with one-dimensional lines).
-/

namespace Langlands.WhittakerTwistedBZSV
set_option autoImplicit false

/-- The integral pairing `⟨u, x⟩ = ∑ u_q x_q`. -/
def dotv {n : ℕ} (u x : Fin n → ℤ) : ℤ := ∑ q, u q * x q

theorem dotv_add {n : ℕ} (u x y : Fin n → ℤ) : dotv u (x + y) = dotv u x + dotv u y := by
  simp [dotv, mul_add, Finset.sum_add_distrib]

/-- `x ↦ ⟨u, x⟩ / d` as an additive map to `ℚ`. -/
def pairHom {n : ℕ} (u : Fin n → ℤ) (d : ℕ) : (Fin n → ℤ) →+ ℚ where
  toFun x := (dotv u x : ℚ) / d
  map_zero' := by simp [dotv]
  map_add' x y := by rw [dotv_add]; push_cast; ring

/-- An integral model of the hypotheses of Theorem A. -/
structure IntModel (m n : ℕ) where
  rt : Fin m → Fin n → ℤ
  cr : Fin m → Fin n → ℤ
  den : Fin m → ℕ
  pv : Fin n → ℤ
  C : List (Fin n → ℤ)
  mv : Fin m → List (Fin n → ℤ)

namespace IntModel
variable {m n : ℕ} (M : IntModel m n)

/-- Boolean check of hypotheses (1)–(3) of §2. -/
def check : Bool :=
  (List.finRange m).all (fun i =>
    dotv (M.cr i) (M.rt i) == 2 * (M.den i : ℤ) && decide (0 < M.den i) &&
    decide (0 < dotv M.pv (M.rt i)) &&
    (M.mv i).all (fun b => M.C.contains b && dotv (M.cr i) b == (M.den i : ℤ) &&
      (M.mv i).contains (M.rt i - b)) &&
    M.C.all (fun b => decide (0 < dotv (M.cr i) b) == (M.mv i).contains b)) &&
  M.C.all (fun b => decide (0 < dotv M.pv b) &&
    (List.finRange m).any (fun i => (M.mv i).contains b))

theorem check_root (h : M.check = true) (i : Fin m) :
    dotv (M.cr i) (M.rt i) = 2 * (M.den i : ℤ) ∧ 0 < M.den i ∧ 0 < dotv M.pv (M.rt i) := by
  unfold check at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hi := h.1 i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
  exact ⟨hi.1.1.1.1, hi.1.1.1.2, hi.1.1.2⟩

theorem check_mv (h : M.check = true) (i : Fin m) (b : Fin n → ℤ) (hb : b ∈ M.mv i) :
    b ∈ M.C ∧ dotv (M.cr i) b = (M.den i : ℤ) ∧ M.rt i - b ∈ M.mv i := by
  unfold check at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hi := h.1 i (List.mem_finRange i)
  simp only [Bool.and_eq_true, List.all_eq_true] at hi
  have := hi.1.2 b hb
  simp only [beq_iff_eq, List.contains_iff_mem] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem check_pos (h : M.check = true) (i : Fin m) (b : Fin n → ℤ) (hb : b ∈ M.C) :
    0 < dotv (M.cr i) b ↔ b ∈ M.mv i := by
  unfold check at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hi := h.1 i (List.mem_finRange i)
  simp only [Bool.and_eq_true, List.all_eq_true] at hi
  have := hi.2 b hb
  rw [beq_iff_eq] at this
  have e := congrArg (fun x : Bool => x = true) this
  simp only [decide_eq_true_eq, List.contains_iff_mem] at e
  exact e ▸ Iff.rfl

theorem check_C (h : M.check = true) (b : Fin n → ℤ) (hb : b ∈ M.C) :
    0 < dotv M.pv b ∧ ∃ i, b ∈ M.mv i := by
  unfold check at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have := h.2 b hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
    true_and, List.contains_iff_mem] at this
  exact this

/-- The based datum of a model whose check succeeds. -/
def datum (h : M.check = true) : BasedDatum (Fin m) (Fin n → ℤ) where
  root := M.rt
  coroot i := pairHom (M.cr i) (M.den i)
  pair_self i := by
    obtain ⟨h1, h2, _⟩ := M.check_root h i
    change (dotv _ _ : ℚ) / _ = 2
    rw [h1]; push_cast
    have : (M.den i : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    field_simp

theorem pairHom_one_pos {u x : Fin n → ℤ} : (0 : ℚ) < pairHom u 1 x ↔ 0 < dotv u x := by
  change (0 : ℚ) < (dotv u x : ℚ) / ((1 : ℕ) : ℚ) ↔ _
  rw [Nat.cast_one, div_one, Int.cast_pos]

/-- **Soundness of the checker**: a passing model satisfies the hypotheses of Theorem A. -/
def toCutData (h : M.check = true) : CutData (M.datum h) where
  C := M.C.toFinset
  mover := fun i => (M.mv i).toFinset
  p := pairHom M.pv 1
  mover_sub := fun i b hb => by
    rw [List.mem_toFinset] at hb ⊢
    exact (M.check_mv h i b hb).1
  cover := fun b hb => by
    rw [List.mem_toFinset] at hb
    obtain ⟨i, hi⟩ := (M.check_C h b hb).2
    exact ⟨i, List.mem_toFinset.2 hi⟩
  pos_iff := fun i b hb => by
    rw [List.mem_toFinset] at hb ⊢
    have hd : (0 : ℚ) < M.den i := by exact_mod_cast (M.check_root h i).2.1
    change 0 < (dotv _ _ : ℚ) / _ ↔ _
    rw [div_pos_iff_of_pos_right hd, Int.cast_pos]
    exact M.check_pos h i b hb
  pair_one := fun i b hb => by
    rw [List.mem_toFinset] at hb
    have hd : (M.den i : ℚ) ≠ 0 := by exact_mod_cast (M.check_root h i).2.1.ne'
    change (dotv _ _ : ℚ) / _ = 1
    rw [(M.check_mv h i b hb).2.1]; push_cast; field_simp
  partner := fun i b hb => by
    rw [List.mem_toFinset] at hb ⊢
    exact (M.check_mv h i b hb).2.2
  sep_C := fun b hb => by
    rw [List.mem_toFinset] at hb
    exact pairHom_one_pos.2 (M.check_C h b hb).1
  sep_root := fun i => pairHom_one_pos.2 (M.check_root h i).2.2

/-- Crossing sources in direction `i` within a weight list `W`. -/
def sources (W : List (Fin n → ℤ)) (i : Fin m) : List (Fin n → ℤ) :=
  W.filter (fun w => decide (0 < dotv M.pv w) && W.contains (w - M.rt i) &&
    decide (dotv M.pv (w - M.rt i) < 0))

/-- Integral descent certificate for the signed support: every positive weight outside the
seeds lowers to a positive weight of `W`. -/
def descentOK (W seeds : List (Fin n → ℤ)) : Bool :=
  W.all (fun w => !decide (0 < dotv M.pv w) || seeds.contains w ||
    (List.finRange m).any (fun i => W.contains (w - M.rt i) &&
      decide (0 < dotv M.pv (w - M.rt i))))

/-- The weight-level checks of the companion script for one example, with boundary seeds
`E` (lowest weights of boundary pairs). -/
def crossOK (W : List (Fin n → ℤ)) (E : List (Fin n → ℤ)) (ranks : List ℕ) : Bool :=
  W.all (fun w => W.contains (-w) && dotv M.pv w != 0) && M.descentOK W (M.C ++ E) &&
  E.all (fun z => decide (0 < dotv M.pv z)) &&
  M.C.all (fun b => W.contains b) &&
  (List.finRange m).all (fun i =>
    (M.sources W i).all (fun b => (M.mv i).contains b) &&
    (M.mv i).all (fun b => (M.sources W i).contains b) &&
    (M.mv i).all (fun b => W.contains (b - M.rt i) && (M.mv i).contains (-(b - M.rt i))) &&
    (M.mv i).Nodup && ranks[(i : ℕ)]? == some (M.mv i).length)

end IntModel

/-- Membership in `(C ∪ E) + Q_+` for the integral model. -/
def IntModel.InConeE {m n : ℕ} (M : IntModel m n) (E : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    Prop :=
  ∃ b ∈ M.C ++ E, ∃ l : List (Fin m), x = b + (l.map M.rt).sum

/-- **Soundness of the descent certificate**: every positive weight lies in
`(C ∪ E) + Q_+` (an integral simple-root path from a seed). -/
theorem IntModel.support_of_descentOK {m n : ℕ} (M : IntModel m n)
    (W seeds : List (Fin n → ℤ)) (hroot : ∀ i, 0 < dotv M.pv (M.rt i))
    (hd : M.descentOK W seeds = true) :
    ∀ w ∈ W, 0 < dotv M.pv w → ∃ b ∈ seeds, ∃ l : List (Fin m), w = b + (l.map M.rt).sum := by
  intro w hw hp
  unfold IntModel.descentOK at hd
  rw [List.all_eq_true] at hd
  classical
  obtain ⟨k, hk⟩ : ∃ k, (W.toFinset.filter (fun u => dotv M.pv u < dotv M.pv w)).card = k :=
    ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    have := hd w hw
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.mem_finRange, true_and] at this
    rcases this with (hn | hs) | ⟨i, hi, hpi⟩
    · exact absurd hp hn
    · exact ⟨w, hs, [], by simp⟩
    · have hlt : dotv M.pv (w - M.rt i) < dotv M.pv w := by
        have := dotv_add M.pv (w - M.rt i) (M.rt i)
        rw [sub_add_cancel] at this; linarith [hroot i]
      have hsub : W.toFinset.filter (fun u => dotv M.pv u < dotv M.pv (w - M.rt i)) ⊂
          W.toFinset.filter (fun u => dotv M.pv u < dotv M.pv w) := by
        rw [Finset.ssubset_iff_of_subset (fun u hu => by
          simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hlt⟩)]
        exact ⟨w - M.rt i, by simp [hi, hlt], by simp⟩
      obtain ⟨b, hb, l, hl⟩ := ih _ (hk ▸ Finset.card_lt_card hsub) _ hi hpi rfl
      exact ⟨b, hb, i :: l, by
        rw [List.map_cons, List.sum_cons, add_comm (M.rt i), ← add_assoc, ← hl, sub_add_cancel]⟩

/-- **Soundness of \`crossOK\`.**  A passing certificate gives: the weight list is
negation-symmetric with nonvanishing separator; every positive weight is a seed plus a
nonnegative integral sum of simple roots (signed integral support in \`(C ∪ E) + Q_+\`, and
by symmetry negative weights in its negative); and in every direction \`i\` the
positive-to-negative lowerings \`w ↦ w - a_i\` inside \`W\` have source set exactly \`C_i\`
(duplicate-free, of the listed rank) with targets in \`-C_i\`. -/
theorem IntModel.crossOK_sound {m n : ℕ} (M : IntModel m n) (W E : List (Fin n → ℤ))
    (ranks : List ℕ) (hroot : ∀ i, 0 < dotv M.pv (M.rt i)) (h : M.crossOK W E ranks = true) :
    (∀ w ∈ W, -w ∈ W ∧ dotv M.pv w ≠ 0) ∧
    (∀ w ∈ W, 0 < dotv M.pv w → ∃ b ∈ M.C ++ E, ∃ l : List (Fin m), w = b + (l.map M.rt).sum) ∧
    (∀ w ∈ W, dotv M.pv w < 0 →
      ∃ b ∈ M.C ++ E, ∃ l : List (Fin m), -w = b + (l.map M.rt).sum) ∧
    (∀ i, ∀ w ∈ W, 0 < dotv M.pv w → w - M.rt i ∈ W → dotv M.pv (w - M.rt i) < 0 →
      w ∈ M.mv i) ∧
    (∀ i, ∀ b ∈ M.mv i, b ∈ W ∧ b - M.rt i ∈ W ∧ -(b - M.rt i) ∈ M.mv i) ∧
    (∀ i : Fin m, (M.mv i).Nodup ∧ ranks[(i : ℕ)]? = some (M.mv i).length) := by
  unfold IntModel.crossOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hW, hd⟩, _⟩, _⟩, hI⟩ := h
  have hW' : ∀ w ∈ W, -w ∈ W ∧ dotv M.pv w ≠ 0 := by
    intro w hw
    have := (List.all_eq_true.1 hW) w hw
    simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at this
    exact this
  have hsupp := M.support_of_descentOK W (M.C ++ E) hroot hd
  refine ⟨hW', hsupp, fun w hw hp => hsupp (-w) (hW' w hw).1 ?_, ?_, ?_, ?_⟩
  · have := dotv_add M.pv w (-w)
    rw [add_neg_cancel] at this
    have h0 : dotv M.pv 0 = 0 := by simp [dotv]
    linarith
  · intro i w hw hp hlow hn
    have := (List.all_eq_true.1 hI) i (List.mem_finRange i)
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    have hs : w ∈ M.sources W i := by
      unfold IntModel.sources
      simp [hw, hp, hlow, hn]
    simpa using this.1.1.1.1 w hs
  · intro i b hb
    have := (List.all_eq_true.1 hI) i (List.mem_finRange i)
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    have h1 := this.1.1.1.2 b hb
    have h2 := this.1.1.2 b hb
    simp only [List.contains_iff_mem] at h1 h2
    unfold IntModel.sources at h1
    exact ⟨(List.mem_filter.1 h1).1, h2.1, h2.2⟩
  · intro i
    have := (List.all_eq_true.1 hI) i (List.mem_finRange i)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2⟩

/-! ### The half-spin restrictions (§5.4, Table `tab:spin`) -/

/-- Sign vectors `(s_1,…,s_6)` with `s_q = ±1`. -/
def signs : (k : ℕ) → List (Fin k → ℤ)
  | 0 => [![]]
  | k + 1 => (signs k).flatMap (fun v => [Fin.cons 1 v, Fin.cons (-1) v])

def negCount {k : ℕ} (v : Fin k → ℤ) : ℕ := ((List.finRange k).filter (fun q => v q == -1)).length

/-- Doubled half-spin weights of parity `par`, truncated to the first `k` coordinates. -/
def spinWeights (k par : ℕ) (hk : k ≤ 6) : List (Fin k → ℤ) :=
  ((signs 6).filter (fun s => negCount s % 2 == par)).map (fun s q => s (Fin.castLE hk q))

def ev {k : ℕ} (i : Fin k) : Fin k → ℤ := fun q => if q = i then 1 else 0

/-- Spin model: doubled roots `2a`, coroots in orthonormal coordinates with denominator 2,
separator coefficients `c`, colors the sign weights of value `1/2`, movers those with
`⟨b,h_i⟩ = 1`. -/
def spinModel {k m : ℕ} (hk : k ≤ 6) (par : ℕ) (h : Fin m → Fin k → ℤ) (rts : Fin m → Fin k → ℤ)
    (c : Fin k → ℤ) : IntModel m k :=
  let W := spinWeights k par hk
  let C := W.filter (fun s => dotv c s == 1)
  { rt := fun i => 2 • rts i
    cr := h
    den := fun _ => 2
    pv := c
    C := C
    mv := fun i => C.filter (fun s => dotv (h i) s == 2) }

-- j = 0: D₆
def h0 : Fin 6 → Fin 6 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, ev 3 - ev 4, ev 4 - ev 5,
  ev 4 + ev 5]
def c0 : Fin 6 → ℤ := ![5, 4, 3, 2, 1, 0]
-- j = 1: B₅ (terminal root e₅, coroot 2e₅)
def r1 : Fin 5 → Fin 5 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, ev 3 - ev 4, ev 4]
def h1 : Fin 5 → Fin 5 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, ev 3 - ev 4, 2 • ev 4]
def c1 : Fin 5 → ℤ := ![5, 4, 3, 2, 1]
-- j = 2: D₅ × Spin(2), central shift on the sixth coordinate
def h2 : Fin 5 → Fin 6 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, ev 3 - ev 4, ev 3 + ev 4]
def c2 : Fin 6 → ℤ := ![4, 3, 2, 1, 0, 1]
-- j = 3: B₄ × B₁
def r3 : Fin 5 → Fin 5 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, ev 3, ev 4]
def h3 : Fin 5 → Fin 5 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, 2 • ev 3, 2 • ev 4]
def c3 : Fin 5 → ℤ := ![4, 3, 2, 1, 1]
-- j = 4: D₄ × D₂
def h4 : Fin 6 → Fin 6 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2 - ev 3, ev 2 + ev 3, ev 4 - ev 5,
  ev 4 + ev 5]
def c4 : Fin 6 → ℤ := ![3, 2, 1, 0, 1, 0]
-- j = 5: B₃ × B₂
def r5 : Fin 5 → Fin 5 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, ev 2, ev 3 - ev 4, ev 4]
def h5 : Fin 5 → Fin 5 → ℤ := ![ev 0 - ev 1, ev 1 - ev 2, 2 • ev 2, ev 3 - ev 4, 2 • ev 4]
def c5 : Fin 5 → ℤ := ![3, 2, 1, 2, 1]

def spin0 (par : ℕ) := spinModel (k := 6) le_rfl par h0 h0 c0
def spin1 (par : ℕ) := spinModel (k := 5) (by norm_num) par h1 r1 c1
def spin2 (par : ℕ) := spinModel (k := 6) le_rfl par h2 h2 c2
def spin3 (par : ℕ) := spinModel (k := 5) (by norm_num) par h3 r3 c3
def spin4 (par : ℕ) := spinModel (k := 6) le_rfl par h4 h4 c4
def spin5 (par : ℕ) := spinModel (k := 5) (by norm_num) par h5 r5 c5

/-- Sum of the separator coefficients: `15, 15, 11, 11, 7, 9` for `j = 0, …, 5`; all odd,
so every (doubled) sign weight has odd value, i.e. value in `1/2 + ℤ`. -/
theorem spin_coefficient_sums :
    ∑ q, c0 q = 15 ∧ ∑ q, c1 q = 15 ∧ ∑ q, c2 q = 11 ∧ ∑ q, c3 q = 11 ∧ ∑ q, c4 q = 7 ∧
    ∑ q, c5 q = 9 := by decide

/-- Every block simple root evaluates to one on the functional (`2ρ^∨`-normalized:
doubled roots against `c` give `2`). -/
theorem spin_roots_value_one :
    (∀ i, dotv c0 (h0 i) = 1) ∧ (∀ i, dotv c1 (r1 i) = 1) ∧ (∀ i, dotv c2 (h2 i) = 1) ∧
    (∀ i, dotv c3 (r3 i) = 1) ∧ (∀ i, dotv c4 (h4 i) = 1) ∧ (∀ i, dotv c5 (r5 i) = 1) := by
  decide

/-- The half-spin weight multiset has `32` elements in every block restriction. -/
theorem spin_dim :
    (spinWeights 6 0 le_rfl).length = 32 ∧ (spinWeights 6 1 le_rfl).length = 32 ∧
    (spinWeights 5 0 (by norm_num)).length = 32 ∧ (spinWeights 5 1 (by norm_num)).length = 32 :=
  by decide

/-- **Theorem C, Table `tab:spin`: the hypotheses of Theorem A** hold for all twelve
half-spin cuts (six block restrictions, both chiralities). -/
theorem spin_check :
    (spin0 0).check ∧ (spin0 1).check ∧ (spin1 0).check ∧ (spin1 1).check ∧
    (spin2 0).check ∧ (spin2 1).check ∧ (spin3 0).check ∧ (spin3 1).check ∧
    (spin4 0).check ∧ (spin4 1).check ∧ (spin5 0).check ∧ (spin5 1).check := by decide

/-- **Theorem C, Table `tab:spin`: cut sizes** `3, 3, 4, 4, 6, 5`. -/
theorem spin_cut_sizes :
    (spin0 0).C.length = 3 ∧ (spin0 1).C.length = 3 ∧ (spin1 0).C.length = 3 ∧
    (spin1 1).C.length = 3 ∧ (spin2 0).C.length = 4 ∧ (spin2 1).C.length = 4 ∧
    (spin3 0).C.length = 4 ∧ (spin3 1).C.length = 4 ∧ (spin4 0).C.length = 6 ∧
    (spin4 1).C.length = 6 ∧ (spin5 0).C.length = 5 ∧ (spin5 1).C.length = 5 := by decide

/-- **Theorem C, Table `tab:spin`**, `j = 0`, parity 0: crossing ranks [2, 0, 2, 0, 0, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_0_0 : (spin0 0).crossOK (spinWeights 6 0 le_rfl) [] [2, 0, 2, 0, 0, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 0`, parity 1: crossing ranks [2, 0, 2, 0, 2, 0], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_0_1 : (spin0 1).crossOK (spinWeights 6 1 le_rfl) [] [2, 0, 2, 0, 2, 0] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 1`, parity 0: crossing ranks [2, 0, 2, 0, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_1_0 : (spin1 0).crossOK (spinWeights 5 0 (by norm_num)) [] [2, 0, 2, 0, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 1`, parity 1: crossing ranks [2, 0, 2, 0, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_1_1 : (spin1 1).crossOK (spinWeights 5 1 (by norm_num)) [] [2, 0, 2, 0, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 2`, parity 0: crossing ranks [2, 0, 2, 0, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_2_0 : (spin2 0).crossOK (spinWeights 6 0 le_rfl) [] [2, 0, 2, 0, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 2`, parity 1: crossing ranks [2, 0, 2, 2, 0], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_2_1 : (spin2 1).crossOK (spinWeights 6 1 le_rfl) [] [2, 0, 2, 2, 0] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 3`, parity 0: crossing ranks [2, 0, 2, 2, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_3_0 : (spin3 0).crossOK (spinWeights 5 0 (by norm_num)) [] [2, 0, 2, 2, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 3`, parity 1: crossing ranks [2, 0, 2, 2, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_3_1 : (spin3 1).crossOK (spinWeights 5 1 (by norm_num)) [] [2, 0, 2, 2, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 4`, parity 0: crossing ranks [4, 0, 2, 2, 2, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_4_0 : (spin4 0).crossOK (spinWeights 6 0 le_rfl) [] [4, 0, 2, 2, 2, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 4`, parity 1: crossing ranks [4, 0, 2, 2, 2, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_4_1 : (spin4 1).crossOK (spinWeights 6 1 le_rfl) [] [4, 0, 2, 2, 2, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 5`, parity 0: crossing ranks [2, 2, 2, 2, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_5_0 : (spin5 0).crossOK (spinWeights 5 0 (by norm_num)) [] [2, 2, 2, 2, 2] := by
  decide

/-- **Theorem C, Table `tab:spin`**, `j = 5`, parity 1: crossing ranks [2, 2, 2, 2, 2], with
negation symmetry, nonvanishing separator, integral support certificate and exact
source/target sets `C_i`, `-C_i`. -/
theorem spin_crossings_5_1 : (spin5 1).crossOK (spinWeights 5 1 (by norm_num)) [] [2, 2, 2, 2, 2] := by
  decide

theorem spin_crossings :
    (spin0 0).crossOK (spinWeights 6 0 le_rfl) [] [2, 0, 2, 0, 0, 2] ∧
    (spin0 1).crossOK (spinWeights 6 1 le_rfl) [] [2, 0, 2, 0, 2, 0] ∧
    (spin1 0).crossOK (spinWeights 5 0 (by norm_num)) [] [2, 0, 2, 0, 2] ∧
    (spin1 1).crossOK (spinWeights 5 1 (by norm_num)) [] [2, 0, 2, 0, 2] ∧
    (spin2 0).crossOK (spinWeights 6 0 le_rfl) [] [2, 0, 2, 0, 2] ∧
    (spin2 1).crossOK (spinWeights 6 1 le_rfl) [] [2, 0, 2, 2, 0] ∧
    (spin3 0).crossOK (spinWeights 5 0 (by norm_num)) [] [2, 0, 2, 2, 2] ∧
    (spin3 1).crossOK (spinWeights 5 1 (by norm_num)) [] [2, 0, 2, 2, 2] ∧
    (spin4 0).crossOK (spinWeights 6 0 le_rfl) [] [4, 0, 2, 2, 2, 2] ∧
    (spin4 1).crossOK (spinWeights 6 1 le_rfl) [] [4, 0, 2, 2, 2, 2] ∧
    (spin5 0).crossOK (spinWeights 5 0 (by norm_num)) [] [2, 2, 2, 2, 2] ∧
    (spin5 1).crossOK (spinWeights 5 1 (by norm_num)) [] [2, 2, 2, 2, 2] :=
  ⟨spin_crossings_0_0, spin_crossings_0_1, spin_crossings_1_0, spin_crossings_1_1,
    spin_crossings_2_0, spin_crossings_2_1, spin_crossings_3_0, spin_crossings_3_1,
    spin_crossings_4_0, spin_crossings_4_1, spin_crossings_5_0, spin_crossings_5_1⟩

/-- The `D₆` half-spin highest weight `½(1,…,1)` pairs with `2ρ^∨ = (10,8,6,4,2,0)` to the
odd integer `15`, so the restricted form is alternating. -/
theorem spin_form_odd : dotv ![10, 8, 6, 4, 2, 0] ![1, 1, 1, 1, 1, 1] = 2 * 15 := by decide

/-! ### The geometric examples (Table `tab:geom`) -/

/-- `GL₄, (3,1)`: roots `e_i - e_{i+1}` of `SL₄` on `4·`(centered weights); colors
`e_2`, `-e_3` (centered and scaled by 4). -/
def ev4 (i : Fin 4) : Fin 4 → ℤ := fun q => if q = i then 4 else 0
def cen4 (i : Fin 4) : Fin 4 → ℤ := ev4 i - fun _ => 1
def gl4 : IntModel 3 4 where
  rt := ![ev4 0 - ev4 1, ev4 1 - ev4 2, ev4 2 - ev4 3]
  cr := ![ev4 0 - ev4 1, ev4 1 - ev4 2, ev4 2 - ev4 3]
  den := fun _ => 16
  pv := ![3, 1, -1, -3]
  C := [cen4 1, -cen4 2]
  mv := ![[], [cen4 1, -cen4 2], []]
def gl4W : List (Fin 4 → ℤ) := (List.finRange 4).map cen4 ++ (List.finRange 4).map (- cen4 ·)

/-- `GL₄,(3,1)`: colors pair to `(-1,1,0)` and `(0,1,-1)`; coefficient `std ⊕ std*`
(8 weights), separator `(3,1,-1,-3)`, crossing ranks `0,2,0`. -/
theorem gl4_example :
    gl4.check ∧ gl4.crossOK gl4W [] [0, 2, 0] ∧ gl4W.length = 8 ∧ gl4W.Nodup ∧
    ((List.finRange 3).map (fun i => dotv (gl4.cr i) (cen4 1))) = [-16, 16, 0] ∧
    ((List.finRange 3).map (fun i => dotv (gl4.cr i) (-cen4 2))) = [0, 16, -16] := by decide

/-- `GL₄,(3,1)` times the affine line with a dilation torus: a fifth coordinate, boundary
seed `z = e_5` with cotangent pair `±z`; `z` is outside the color-and-root monoid since
every color and root has zero fifth coordinate. -/
def lift5 (x : Fin 4 → ℤ) : Fin 5 → ℤ := Fin.snoc x 0
def z5 : Fin 5 → ℤ := ![0, 0, 0, 0, 1]
def gl4A : IntModel 3 5 where
  rt i := lift5 (gl4.rt i)
  cr i := lift5 (gl4.cr i)
  den := fun _ => 16
  pv := ![3, 1, -1, -3, 1]
  C := gl4.C.map lift5
  mv i := (gl4.mv i).map lift5
def gl4AW : List (Fin 5 → ℤ) := gl4W.map lift5 ++ [z5, -z5]

theorem gl4_line_example :
    gl4A.check ∧ gl4A.crossOK gl4AW [z5] [0, 2, 0] ∧ gl4AW.length = 10 ∧
    (∀ b ∈ gl4A.C, b 4 = 0) ∧ (∀ i, gl4A.rt i 4 = 0) ∧ z5 4 = 1 := by decide

/-- `GL₆,(3,3)`: centered `SL₆` weights scaled by `6`; `⋀³ std` is the 20 centered
indicators of 3-subsets; colors `b_{ij} = (r_i + r_j - r_k)/2`; separator
`(5,3,1,-1,-3,-5)`; ranks `2,0,2,0,2`. -/
def ev6 (i : Fin 6) : Fin 6 → ℤ := fun q => if q = i then 6 else 0
def sub3 (s : List (Fin 6)) : Fin 6 → ℤ := fun q => (if q ∈ s then 6 else 0) - 3
def gl6roots : Fin 5 → Fin 6 → ℤ := fun i => ev6 (Fin.castSucc i) - ev6 i.succ
def colorIJ (i j k : Fin 5) : Fin 6 → ℤ := fun q => (gl6roots i q + gl6roots j q - gl6roots k q) / 2
def gl6 : IntModel 5 6 where
  rt := gl6roots
  cr := gl6roots
  den := fun _ => 36
  pv := ![5, 3, 1, -1, -3, -5]
  C := [colorIJ 0 2 4, colorIJ 0 4 2, colorIJ 2 4 0]
  mv := ![[colorIJ 0 2 4, colorIJ 0 4 2], [], [colorIJ 0 2 4, colorIJ 2 4 0], [],
    [colorIJ 0 4 2, colorIJ 2 4 0]]
def gl6W : List (Fin 6 → ℤ) :=
  ((List.finRange 6).sublistsLen 3).map sub3

/-- The pair-sum equations `2 b_ij = r_i + r_j - r_k` hold exactly (no rounding). -/
theorem gl6_pair_sum :
    2 • colorIJ 0 2 4 = gl6roots 0 + gl6roots 2 - gl6roots 4 ∧
    2 • colorIJ 0 4 2 = gl6roots 0 + gl6roots 4 - gl6roots 2 ∧
    2 • colorIJ 2 4 0 = gl6roots 2 + gl6roots 4 - gl6roots 0 := by decide

theorem gl6_example :
    gl6.check ∧ gl6.crossOK gl6W [] [2, 0, 2, 0, 2] ∧ gl6W.length = 20 ∧ gl6W.Nodup ∧
    (∀ b ∈ gl6.C, b ∈ gl6W) := by decide

/-- `SO₇,(3,1⁴)`: dual `Sp₄` with roots `e_1 - e_2` (added) and `2e_2` (old); the higher
orthogonal sphere weight `e_2` pairs `(-1,1)`, separator `(5,3)`; coefficient the
standard `±e_1, ±e_2`; only the old root crosses, `e_2 ↦ -e_2`.  This is the
higher even-sphere crossing in a proper dual subgroup. -/
def so7 : IntModel 2 2 where
  rt := ![![1, -1], ![0, 2]]
  cr := ![![1, -1], ![0, 1]]
  den := ![1, 1]
  pv := ![5, 3]
  C := [![0, 1]]
  mv := ![[], [![0, 1]]]
def so7W : List (Fin 2 → ℤ) := [![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

theorem so7_example :
    so7.check ∧ so7.crossOK so7W [] [0, 1] ∧
    ((List.finRange 2).map (fun i => dotv (so7.cr i) ![0, 1])) = [-1, 1] ∧
    (2 : ℤ) • (![0, 1] : Fin 2 → ℤ) = so7.rt 1 ∧ (![0, 1] : Fin 2 → ℤ) - so7.rt 1 = -![0, 1] :=
  by decide

/-- Principal `G₂` times `SL₃\\G₂`: only the sphere node crosses, the weight `a/2` with
separator value five; coefficient the standard of the sphere's `SL₂`.  (Ambient `G₂`
roots in doubled coordinates on the first three entries.) -/
def g2sl3 : IntModel 3 4 where
  rt := ![![1, -1, 0, 0], ![-2, 1, 1, 0], ![0, 0, 0, 2]]
  cr := ![![1, -1, 0, 0], ![-2, 1, 1, 0], ![0, 0, 0, 1]]
  den := ![1, 3, 1]
  pv := ![1, 0, 4, 5]
  C := [![0, 0, 0, 1]]
  mv := ![[], [], [![0, 0, 0, 1]]]

theorem g2sl3_example :
    g2sl3.check ∧ g2sl3.crossOK [![0, 0, 0, 1], -![0, 0, 0, 1]] [] [0, 0, 1] ∧
    dotv g2sl3.pv ![0, 0, 0, 1] = 5 := by decide

/-- The folded and principal controls have empty cut and zero coefficient. -/
def emptyModel {m n : ℕ} (rt cr : Fin m → Fin n → ℤ) (den : Fin m → ℕ) (pv : Fin n → ℤ) :
    IntModel m n := ⟨rt, cr, den, pv, [], fun _ => []⟩

/-- `Sp₆,(3,3)` (dual `G₂`), `SO₈,(4,4)` (dual `B₃`), principal `G₂`. -/
def g2Model : IntModel 2 3 := emptyModel ![![1, -1, 0], ![-2, 1, 1]]
  ![![1, -1, 0], ![-2, 1, 1]] ![1, 3] ![1, 0, 4]
def b3Model : IntModel 3 3 := emptyModel ![![0, 0, 1], ![0, 1, -1], ![1, -1, 0]]
  ![![0, 0, 2], ![0, 1, -1], ![1, -1, 0]] ![1, 1, 1] ![3, 2, 1]

theorem folded_controls :
    g2Model.check ∧ g2Model.crossOK [] [] [0, 0] ∧ b3Model.check ∧
    b3Model.crossOK [] [] [0, 0, 0] := by decide

/-- **The Cartan matrices of the folded data** (root rows, coroot columns): the
`Sp₆,(3,3)` datum with old coroot lift `α_1^∨` and root `α_1 + α_3` gives `G₂`; the
`SO₈,(4,4)` datum gives `B₃`.  Ambient pairings are computed in orthonormal coordinates
(`Sp₆`: short roots `e_i - e_j`, long root `2e_3`; `SO₈`: `D₄`). -/
theorem folded_cartan :
    -- Sp₆: old root e₁ - e₃ (= α₁ + α₃ restricted), old coroot lift α₁^∨ + α₃^∨,
    -- added root α₂ = e₂ - e₃ with coroot e₂ - e₃
    (let hOld : Fin 3 → ℤ := ![1, -1, 0] + ![0, 0, 2]
     let old : Fin 3 → ℤ := ![1, -1, 0]
     let new : Fin 3 → ℤ := ![0, 1, -1]
     [[dotv old hOld, dotv old new], [dotv new hOld, dotv new new]] = [[2, -1], [-3, 2]]) ∧
    (let e : Fin 4 → Fin 4 → ℤ := fun i q => if q = i then 1 else 0
     let ordinary := (e 0 - e 1) + (e 2 - e 3)
     let added := [e 1 - e 2, e 2 + e 3]
     let lifts := [e 0 - e 1] ++ added
     lifts.map (fun a => (ordinary :: added).map (fun h => dotv a h)) =
       [[2, -1, 0], [-2, 2, -1], [0, -1, 2]]) ∧
    ((List.finRange 2).map fun i =>
      (List.finRange 2).map fun j => dotv (g2Model.cr j) (g2Model.rt i) / g2Model.den j) =
      [[2, -1], [-3, 2]] := by decide

/-- `GL₅,(3,2)` is excluded: the grades `-2,0,2,-1,1` give four degree-one units. -/
theorem gl5_excluded :
    let grades : List ℤ := [-2, 0, 2, -1, 1]
    (grades.flatMap fun x => grades.map fun y => if y - x = 1 then 1 else 0).sum = 4 := by
  decide

/-! ### Controls of the multiplicity and descent statements -/

/-- `A₂` adjoint: the zero weight space is two-dimensional and `[E_{21}, -]` on the
traceless diagonal basis is the row `(2, -1)`, of rank one `= min(2, 1)`. -/
theorem a2_adjoint_control :
    Matrix.rank !![(2 : ℚ), -1] = 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have : Submodule.span ℚ (Set.range (!![(2 : ℚ), -1]).col) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    refine Submodule.mem_span.2 (fun p hp => ?_)
    have h0 : (fun _ : Fin 1 => (2 : ℚ)) ∈ p := hp ⟨0, by ext i; fin_cases i; rfl⟩
    have : x = (x 0 / 2) • (fun _ : Fin 1 => (2 : ℚ)) := by
      ext i; fin_cases i; simp
    rw [this]; exact p.smul_mem _ h0
  rw [this, finrank_top, Module.finrank_fin_fun]

/-- Central restriction (`Gm\\GL₂ → T\\PGL₂`): the dual lowering `diag(1,-1)` on the two
coincident lines over the common weight has rank two. -/
theorem central_restriction_control : Matrix.rank !![(1 : ℚ), 0; 0, -1] = 2 := by
  have : !![(1 : ℚ), 0; 0, -1] = Matrix.diagonal ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [this, Matrix.rank_diagonal]
  decide

/-! ### The polynomial identities of §5.1–§5.3 -/

section Poly
variable {k : Type*} [CommRing k]

/-- `F = (A⁻¹B)_{21}`: `adj(A)·B` has `(2,1)` entry the flag minor `[AB]`. -/
theorem adj_mul_entry (A B : Matrix (Fin 2) (Fin 2) k) :
    (A.adjugate * B) 1 0 = A 0 0 * B 1 0 - A 1 0 * B 0 0 := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The flag minor `[ij]` is an `H`-semi-invariant of weight `det`. -/
theorem bracket_left (H A B : Matrix (Fin 2) (Fin 2) k) :
    (H * A) 0 0 * (H * B) 1 0 - (H * A) 1 0 * (H * B) 0 0 =
      H.det * (A 0 0 * B 1 0 - A 1 0 * B 0 0) := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- ... and a right `B_L`-eigenfunction with character `T₀₀ U₀₀`. -/
theorem bracket_right (A B T U : Matrix (Fin 2) (Fin 2) k) (hT : T 1 0 = 0) (hU : U 1 0 = 0) :
    (A * T) 0 0 * (B * U) 1 0 - (A * T) 1 0 * (B * U) 0 0 =
      T 0 0 * U 0 0 * (A 0 0 * B 1 0 - A 1 0 * B 0 0) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hT, hU]; ring

theorem det_upper (A T : Matrix (Fin 2) (Fin 2) k) (hT : T 1 0 = 0) :
    (A * T).det = A.det * T 0 0 * T 1 1 := by
  simp [Matrix.det_fin_two, hT]; ring

/-- `GL₄,(3,1)`: the coefficient `-dM_{21}/det M` transforms by the right upper Borel:
`adj(MB)_{21} = -B₀₀ M₂₁`. -/
theorem gl4_coefficient (A T : Matrix (Fin 2) (Fin 2) k) (hT : T 1 0 = 0) :
    (A * T).adjugate 1 0 = -(T 0 0 * A 1 0) := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hT, mul_comm]

/-- `SO₈`: the exterior-square link has `det(adj B) = det B` in rank two. -/
theorem det_adjugate_two (B : Matrix (Fin 2) (Fin 2) k) : B.adjugate.det = B.det := by
  simp [Matrix.adjugate_fin_two, Matrix.det_fin_two]; ring

/-- `SO₇`: the short root subgroup of `SO₅` preserves the quadric `xv + yu + z²`. -/
theorem so7_root_group (x y z u v c : k) :
    (x - c * z - c * z - c * c * v) * v + y * u + (z + c * v) * (z + c * v) =
      x * v + y * u + z * z := by ring

/-- `SO₇`: the torus action scales the quadric by `(l₂ l₃)²`. -/
theorem so7_torus (x y z u v l2 l3 : k) :
    (x * l3) * (v * l2 * l2 * l3) + (y * l2) * (u * l2 * l3 * l3) + (z * l2 * l3) * (z * l2 * l3) =
      (l2 * l3) * (l2 * l3) * (x * v + y * u + z * z) := by ring

end Poly

/-- **Theorem C (`th:examples`)**, assembled: every model of Tables `tab:geom` and
`tab:spin` passes the Theorem A hypothesis checker and the crossing/support certificate
with the displayed ranks.  By `IntModel.toCutData` and `IntModel.crossOK_sound`, Theorem A
and its signed-support/crossing conclusions apply to each. -/
theorem theorem_C :
    (gl4.check ∧ gl4.crossOK gl4W [] [0, 2, 0]) ∧
    (gl4A.check ∧ gl4A.crossOK gl4AW [z5] [0, 2, 0]) ∧
    (gl6.check ∧ gl6.crossOK gl6W [] [2, 0, 2, 0, 2]) ∧
    (so7.check ∧ so7.crossOK so7W [] [0, 1]) ∧
    (g2Model.check ∧ g2Model.crossOK [] [] [0, 0]) ∧
    (b3Model.check ∧ b3Model.crossOK [] [] [0, 0, 0]) ∧
    (g2sl3.check ∧ g2sl3.crossOK [![0, 0, 0, 1], -![0, 0, 0, 1]] [] [0, 0, 1]) ∧
    ((spin0 0).check ∧ (spin0 1).check ∧ (spin1 0).check ∧ (spin1 1).check ∧
      (spin2 0).check ∧ (spin2 1).check ∧ (spin3 0).check ∧ (spin3 1).check ∧
      (spin4 0).check ∧ (spin4 1).check ∧ (spin5 0).check ∧ (spin5 1).check) :=
  ⟨⟨gl4_example.1, gl4_example.2.1⟩, ⟨gl4_line_example.1, gl4_line_example.2.1⟩,
    ⟨gl6_example.1, gl6_example.2.1⟩, ⟨so7_example.1, so7_example.2.1⟩,
    ⟨folded_controls.1, folded_controls.2.1⟩, ⟨folded_controls.2.2.1, folded_controls.2.2.2⟩,
    ⟨g2sl3_example.1, g2sl3_example.2.1⟩, spin_check⟩

/-- Theorem A applied to the `SO₇` higher-sphere example: the crossing `e₂ ↦ -e₂` along
the old root and its opposite separator signs. -/
theorem so7_theoremA :
    let D := so7.toCutData so7_example.1
    (![0, 1] : Fin 2 → ℤ) ∈ D.mover 1 ∧ 0 < D.p ![0, 1] ∧ D.p (![0, 1] - so7.rt 1) < 0 :=
  ⟨by decide, (so7.toCutData so7_example.1).crossing_signs 1 (by decide)⟩

end Langlands.WhittakerTwistedBZSV





