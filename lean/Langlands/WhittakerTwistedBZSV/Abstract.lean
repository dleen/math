import Mathlib

/-!
# Preprint 31, §2: the abstract two-level weight cut (Theorem A)

Formalization of Theorem A (`th:abstract`), Lemma `lem:strings`, the closure
argument resting on Lemma `lem:levels`, Remark `rem:right` and the remark on the
necessity of movers.

* `BasedDatum`: simple roots `a_i ∈ L` and simple coroots `h_i : L →+ ℚ` with
  `⟨a_i,h_i⟩ = 2` (rational values allow half-integral weight models).
* `CutData`: hypotheses (1)–(3) of §2: mover sets covering `C`; `⟨b,h_i⟩ > 0 ↔ b ∈ C_i`,
  in which case `⟨b,h_i⟩ = 1` and `a_i - b ∈ C_i`; a rational strict separator `p`
  (the paper notes a real separator may be replaced by a rational one).
* `Constituent`: one irreducible `V(b⁺)` (`b ∈ C`) with the height `H = ⟨·,ρ^∨⟩`.
  Its fields are exactly the standard highest-weight facts the paper's proof uses:
  the extremal lowering/raising criterion and Weyl invariance of extremal weights
  (first paragraph of the proof), injectivity of lowering at positive pairing
  (Lemma `lem:strings`), the lowest/highest-line step facts and integrality of
  heights, and two-level connectivity (Lemma `lem:levels`).  These are hypotheses,
  never axioms; the string lemma itself is also proved below in the string model.

Proved unconditionally from these: every level-`t` weight is an extremal color and
every level-`t-1` weight the negative of one; the signed integral support
`±(C+Q_+)`; the sign of every weight; colors occur only on the cut, in their own
constituent, with multiplicity one; the antichain property; the crossing bijection
`C_i ≃ -C_i` and positivity of every other lowering; contragredience permutes the
constituents; `t = 1/2` and the odd `2ρ^∨`-pairing (hence alternation) for
self-dual constituents; the alternating evaluation form on dual pairs; both action
conventions; and the necessity of movers.
-/

namespace Langlands.WhittakerTwistedBZSV
set_option autoImplicit false
open Relation

/-- A based root datum on a weight lattice `L`. -/
structure BasedDatum (ι L : Type*) [AddCommGroup L] where
  root : ι → L
  coroot : ι → L →+ ℚ
  pair_self : ∀ i, coroot i (root i) = 2

/-- `Q_+`: nonnegative integral sums of simple roots. -/
def BasedDatum.InQplus {ι L : Type*} [AddCommGroup L] (R : BasedDatum ι L) (x : L) : Prop :=
  ∃ l : List ι, x = (l.map R.root).sum

variable {ι L : Type*} [AddCommGroup L] {R : BasedDatum ι L}

/-- The hypotheses (1)–(3) of §2 of Preprint 31. -/
structure CutData (R : BasedDatum ι L) where
  C : Finset L
  mover : ι → Finset L
  p : L →+ ℚ
  mover_sub : ∀ i, mover i ⊆ C
  cover : ∀ b ∈ C, ∃ i, b ∈ mover i
  pos_iff : ∀ i, ∀ b ∈ C, 0 < R.coroot i b ↔ b ∈ mover i
  pair_one : ∀ i, ∀ b ∈ mover i, R.coroot i b = 1
  partner : ∀ i, ∀ b ∈ mover i, R.root i - b ∈ mover i
  sep_C : ∀ b ∈ C, 0 < p b
  sep_root : ∀ i, 0 < p (R.root i)

namespace CutData
variable (D : CutData R)

theorem mem_C_of_mover {i : ι} {b : L} (h : b ∈ D.mover i) : b ∈ D.C := D.mover_sub i h

/-- The partner of a mover again pairs to one. -/
theorem partner_pair (i : ι) {b : L} (h : b ∈ D.mover i) :
    R.coroot i (R.root i - b) = 1 := by
  rw [map_sub, R.pair_self, D.pair_one i b h]; norm_num

/-- The partner involution `b ↦ a_i - b` of `C_i`. -/
def partnerEquiv (i : ι) : D.mover i ≃ D.mover i where
  toFun b := ⟨R.root i - b, D.partner i b b.2⟩
  invFun b := ⟨R.root i - b, D.partner i b b.2⟩
  left_inv _ := Subtype.ext (sub_sub_cancel _ _)
  right_inv _ := Subtype.ext (sub_sub_cancel _ _)

/-- The crossing target `b - a_i` is the negative of the mover `a_i - b`. -/
theorem crossing_target (i : ι) {b : L} (h : b ∈ D.mover i) :
    -(b - R.root i) ∈ D.mover i := by
  rw [neg_sub]; exact D.partner i b h

/-- Source and target of a crossing have opposite separator signs. -/
theorem crossing_signs (i : ι) {b : L} (h : b ∈ D.mover i) :
    0 < D.p b ∧ D.p (b - R.root i) < 0 := by
  refine ⟨D.sep_C b (D.mem_C_of_mover h), ?_⟩
  have := D.sep_C _ (D.mem_C_of_mover (D.partner i b h))
  rw [← neg_sub, map_neg]; linarith

/-- The crossing map on labels, `b ↦ b - a_i`, is a bijection `C_i ≃ -C_i`. -/
def crossingEquiv (i : ι) : D.mover i ≃ {x : L // -x ∈ D.mover i} where
  toFun b := ⟨b - R.root i, D.crossing_target i b.2⟩
  invFun x := ⟨x + R.root i, by
    have h := D.partner i _ x.2
    rwa [sub_neg_eq_add, add_comm] at h⟩
  left_inv b := Subtype.ext (sub_add_cancel _ _)
  right_inv x := Subtype.ext (add_sub_cancel_right _ _)

theorem neg_not_mem_C {b : L} (h : b ∈ D.C) : -b ∉ D.C := fun h' => by
  have h1 := D.sep_C b h; have h2 := D.sep_C _ h'; rw [map_neg] at h2; linarith

/-- Membership in `C + Q_+`. -/
def InCone (x : L) : Prop := ∃ b ∈ D.C, ∃ l : List ι, x = b + (l.map R.root).sum

theorem p_rootSum_nonneg (l : List ι) : 0 ≤ D.p (l.map R.root).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, map_add]; linarith [D.sep_root i]

theorem p_pos_of_inCone {x : L} (h : D.InCone x) : 0 < D.p x := by
  obtain ⟨b, hb, l, rfl⟩ := h
  rw [map_add]; linarith [D.sep_C b hb, D.p_rootSum_nonneg l]

theorem inCone_of_mem {b : L} (h : b ∈ D.C) : D.InCone b := ⟨b, h, [], by simp⟩

theorem inCone_add_root {x : L} (h : D.InCone x) (i : ι) : D.InCone (x + R.root i) := by
  obtain ⟨b, hb, l, rfl⟩ := h
  exact ⟨b, hb, i :: l, by simp only [List.map_cons, List.sum_cons]; abel⟩

/-- `C + Q_+` and `-(C + Q_+)` are disjoint. -/
theorem not_inCone_neg {x : L} (h : D.InCone x) : ¬ D.InCone (-x) := fun h' => by
  have h1 := D.p_pos_of_inCone h; have h2 := D.p_pos_of_inCone h'
  rw [map_neg] at h2; linarith

/-- Integral support from simple-root descent (the certificate shape of the companion
script): if every positive weight of a finite set `W` outside `C` lowers to a positive
weight of `W`, then every positive weight of `W` lies in `C + Q_+`. -/
theorem inCone_of_descent (W : Finset L)
    (hdesc : ∀ w ∈ W, 0 < D.p w → w ∉ D.C →
      ∃ i, w - R.root i ∈ W ∧ 0 < D.p (w - R.root i)) :
    ∀ w ∈ W, 0 < D.p w → D.InCone w := by
  intro w hw hp
  obtain ⟨n, hn⟩ : ∃ n, (W.filter (fun u => D.p u < D.p w)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hC : w ∈ D.C
    · exact D.inCone_of_mem hC
    · obtain ⟨i, hw', hp'⟩ := hdesc w hw hp hC
      have hlt : D.p (w - R.root i) < D.p w := by
        rw [map_sub]; linarith [D.sep_root i]
      have hsub : W.filter (fun u => D.p u < D.p (w - R.root i)) ⊂
          W.filter (fun u => D.p u < D.p w) := by
        rw [Finset.ssubset_iff_of_subset (fun u hu => by
          simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hlt⟩)]
        exact ⟨w - R.root i, by simp [hw', D.sep_root i], by simp⟩
      have := ih _ (hn ▸ Finset.card_lt_card hsub) _ hw' hp' rfl
      simpa using D.inCone_add_root this i

/-! ### Lemma `lem:strings` in the `sl₂`-string model -/

/-- Does the irreducible `sl₂`-string of highest weight `n` contain weight `k`? -/
def strHas (n : ℕ) (k : ℤ) : Bool :=
  decide (-(n : ℤ) ≤ k) && decide (k ≤ n) && decide (((n : ℤ) - k) % 2 = 0)

/-- Dimension of the `m`-weight space of a sum of strings of highest weights `N`. -/
def dimAt (N : List ℕ) (m : ℤ) : ℕ := N.countP (fun n => strHas n m)

/-- Rank of the lowering `V_m → V_{m-2}`: on each string the root operator between two
of its lines is nonzero; it vanishes on strings missing either line. -/
def lowerRank (N : List ℕ) (m : ℤ) : ℕ :=
  N.countP (fun n => strHas n m && strHas n (m - 2))

theorem strHas_lower (n : ℕ) (m : ℤ) (hm : 1 ≤ m) (h : strHas n m = true) :
    strHas n (m - 2) = true := by
  simp only [strHas, Bool.and_eq_true, decide_eq_true_eq] at *; omega

theorem strHas_upper (n : ℕ) (m : ℤ) (hm : m ≤ 1) (h : strHas n (m - 2) = true) :
    strHas n m = true := by
  simp only [strHas, Bool.and_eq_true, decide_eq_true_eq] at *; omega

/-- **Lemma `lem:strings`.** Lowering and raising between `V_u` and `V_{u-a_i}` have rank
`min (dim V_u) (dim V_{u-a_i})`; lowering is injective if `⟨u,h_i⟩ ≥ 1`, surjective if
`⟨u,h_i⟩ ≤ 1`, an isomorphism at equality. -/
theorem lemma_strings (N : List ℕ) (m : ℤ) :
    lowerRank N m = min (dimAt N m) (dimAt N (m - 2)) ∧
    (1 ≤ m → lowerRank N m = dimAt N m) ∧
    (m ≤ 1 → lowerRank N m = dimAt N (m - 2)) ∧
    (m = 1 → lowerRank N m = dimAt N m ∧ dimAt N m = dimAt N (m - 2)) := by
  have inj : 1 ≤ m → lowerRank N m = dimAt N m ∧ dimAt N m ≤ dimAt N (m - 2) := by
    intro hm
    refine ⟨List.countP_congr (fun n _ => ?_), List.countP_mono_left (fun n _ h => ?_)⟩
    · simp only [Bool.and_eq_true]
      exact ⟨fun h => h.1, fun h => ⟨h, strHas_lower n m hm h⟩⟩
    · exact strHas_lower n m hm h
  have surj : m ≤ 1 → lowerRank N m = dimAt N (m - 2) ∧ dimAt N (m - 2) ≤ dimAt N m := by
    intro hm
    refine ⟨List.countP_congr (fun n _ => ?_), List.countP_mono_left (fun n _ h => ?_)⟩
    · simp only [Bool.and_eq_true]
      exact ⟨fun h => h.2, fun h => ⟨strHas_upper n m hm h, h⟩⟩
    · exact strHas_upper n m hm h
  refine ⟨?_, fun h => (inj h).1, fun h => (surj h).1, fun h => ⟨(inj h.ge).1, ?_⟩⟩
  · rcases le_or_gt 1 m with h | h
    · rw [(inj h).1, min_eq_left (inj h).2]
    · rw [(surj (by omega)).1, min_eq_right (surj (by omega)).2]
  · rw [← (inj h.ge).1, (surj h.le).1]

/-- At positive pairing, a nonzero weight space lowers to a nonzero weight space. -/
theorem lower_nonzero (N : List ℕ) (m : ℤ) (hm : 1 ≤ m) (h : 0 < dimAt N m) :
    0 < dimAt N (m - 2) := by
  have := (lemma_strings N m).1
  rw [(lemma_strings N m).2.1 hm] at this
  omega

/-! ### One constituent and its two-level cut -/

/-- Simple-root edges between the two levels `t`, `t - 1` of a weight set. -/
def levelEdge (R : BasedDatum ι L) (W : Finset L) (H : L →+ ℚ) (t : ℚ) (x y : L) : Prop :=
  x ∈ W ∧ y ∈ W ∧ (H x = t ∨ H x = t - 1) ∧ (H y = t ∨ H y = t - 1) ∧
    ∃ i, y = x - R.root i ∨ y = x + R.root i

/-- An irreducible `V(b⁺)`, `b ∈ C`, with the highest-weight facts used in the paper. -/
structure Constituent (D : CutData R) where
  /-- weight support -/
  W : Finset L
  /-- weight multiplicities -/
  mult : L → ℕ
  mult_pos : ∀ w, 0 < mult w ↔ w ∈ W
  /-- the height `⟨·,ρ^∨⟩` -/
  H : L →+ ℚ
  H_root : ∀ i, H (R.root i) = 1
  /-- extremal weights (the Weyl orbit of the highest weight) -/
  extremal : L → Prop
  /-- the generating color `b` -/
  seed : L
  seed_mem : seed ∈ W
  seed_C : seed ∈ D.C
  seed_extremal : extremal seed
  /-- heights in a constituent differ by integers -/
  height_int : ∀ w ∈ W, ∃ n : ℤ, H w = H seed + n
  /-- extremal lowering criterion -/
  lower_crit : ∀ u ∈ W, extremal u → ∀ i, u - R.root i ∈ W → 0 < R.coroot i u
  /-- extremal raising criterion -/
  raise_crit : ∀ u ∈ W, extremal u → ∀ i, u + R.root i ∈ W → R.coroot i u < 0
  /-- Weyl invariance of the extremal weights, at reflections `s_i u = u ∓ a_i` -/
  extremal_lower : ∀ u i, extremal u → R.coroot i u = 1 → extremal (u - R.root i)
  extremal_raise : ∀ u i, extremal u → R.coroot i u = -1 → extremal (u + R.root i)
  /-- extremal lines have multiplicity one -/
  mult_extremal : ∀ u ∈ W, extremal u → mult u = 1
  /-- Lemma `lem:strings`: lowering is injective at positive pairing -/
  lower_of_pos : ∀ u ∈ W, ∀ i, 0 < R.coroot i u → u - R.root i ∈ W
  /-- the common lowering kernel is the lowest line -/
  step_down : ∀ w ∈ W, (∃ v ∈ W, H v < H w) → ∃ i, w - R.root i ∈ W
  /-- the common raising kernel is the highest line -/
  step_up : ∀ w ∈ W, (∃ v ∈ W, H w < H v) → ∃ i, w + R.root i ∈ W
  /-- **Lemma `lem:levels`**: two nonempty adjacent levels are connected. -/
  connected : ∀ t : ℚ, (∃ x ∈ W, H x = t) → (∃ x ∈ W, H x = t - 1) →
    ∀ x ∈ W, ∀ y ∈ W, (H x = t ∨ H x = t - 1) → (H y = t ∨ H y = t - 1) →
      ReflTransGen (levelEdge R W H t) x y

namespace Constituent
variable {D} (V : Constituent D)

/-- The cut level `t = H(b)`. -/
def t : ℚ := V.H V.seed

theorem H_sub_root (x : L) (i : ι) : V.H (x - R.root i) = V.H x - 1 := by
  rw [map_sub, V.H_root]

theorem H_add_root (x : L) (i : ι) : V.H (x + R.root i) = V.H x + 1 := by
  rw [map_add, V.H_root]

/-- Extremal colors on level `t`, negatives of extremal colors on level `t - 1`. -/
def Good (x : L) : Prop :=
  (V.H x = V.t ∧ x ∈ D.C ∧ V.extremal x) ∨ (V.H x = V.t - 1 ∧ -x ∈ D.C ∧ V.extremal x)

theorem good_closed (x y : L) (he : levelEdge R V.W V.H V.t x y) (hx : V.Good x) :
    V.Good y := by
  obtain ⟨hxW, hyW, _, hy, i, hxy⟩ := he
  rcases hx with ⟨hxt, hxC, hxe⟩ | ⟨hxt, hxC, hxe⟩
  · rcases hxy with rfl | rfl
    · have hm : x ∈ D.mover i := (D.pos_iff i x hxC).1 (V.lower_crit x hxW hxe i hyW)
      refine Or.inr ⟨by rw [H_sub_root, hxt], D.mem_C_of_mover (D.crossing_target i hm), ?_⟩
      exact V.extremal_lower x i hxe (D.pair_one i x hm)
    · exfalso; rw [H_add_root, hxt] at hy; rcases hy with h | h <;> linarith
  · rcases hxy with rfl | rfl
    · exfalso; rw [H_sub_root, hxt] at hy; rcases hy with h | h <;> linarith
    · have hneg := V.raise_crit x hxW hxe i hyW
      have hm : -x ∈ D.mover i := (D.pos_iff i _ hxC).1 (by rw [map_neg]; linarith)
      have h1 := D.pair_one i _ hm
      rw [map_neg] at h1
      have hC : x + R.root i ∈ D.C := by
        have := D.partner i _ hm; rw [sub_neg_eq_add, add_comm] at this
        exact D.mem_C_of_mover this
      refine Or.inl ⟨by rw [H_add_root, hxt]; ring, hC, ?_⟩
      exact V.extremal_raise x i hxe (by linarith)

/-- A mover of the seed occupies level `t - 1`. -/
theorem lower_level_nonempty : ∃ x ∈ V.W, V.H x = V.t - 1 := by
  obtain ⟨i, hi⟩ := D.cover _ V.seed_C
  refine ⟨V.seed - R.root i, V.lower_of_pos _ V.seed_mem i ?_, V.H_sub_root _ _⟩
  rw [D.pair_one i _ hi]; norm_num

/-- **Cut levels.** Level `t` consists of extremal color lines and level `t - 1` of
negatives of extremal color lines. -/
theorem levels_good (y : L) (hy : y ∈ V.W) (hlev : V.H y = V.t ∨ V.H y = V.t - 1) :
    V.Good y := by
  have hc := V.connected V.t ⟨_, V.seed_mem, rfl⟩ V.lower_level_nonempty
    V.seed V.seed_mem y hy (Or.inl rfl) hlev
  clear hy hlev
  induction hc with
  | refl => exact Or.inl ⟨rfl, V.seed_C, V.seed_extremal⟩
  | tail _ hbc ih => exact V.good_closed _ _ hbc ih

theorem height_cases (w : L) (hw : w ∈ V.W) :
    (∃ n : ℕ, V.H w = V.t + n) ∨ (∃ n : ℕ, V.H w = V.t - 1 - n) := by
  obtain ⟨k, hk⟩ := V.height_int w hw
  rcases le_or_gt 0 k with h | h
  · refine Or.inl ⟨k.toNat, ?_⟩
    have e : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h
    unfold t; rw [hk, e]
  · refine Or.inr ⟨(-k - 1).toNat, ?_⟩
    have e : (((-k - 1).toNat : ℕ) : ℚ) = ((-k - 1 : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -k - 1)
    unfold t; rw [hk, e]; push_cast; ring

/-- Weights at or above level `t` lie in `C + Q_+`. -/
theorem above_inCone : ∀ n : ℕ, ∀ w ∈ V.W, V.H w = V.t + n → D.InCone w := by
  intro n
  induction n with
  | zero =>
    intro w hw h
    rcases V.levels_good w hw (Or.inl (by simpa using h)) with ⟨_, hC, _⟩ | ⟨h', _, _⟩
    · exact D.inCone_of_mem hC
    · exfalso; simp at h; linarith
  | succ n ih =>
    intro w hw h
    obtain ⟨i, hi⟩ := V.step_down w hw ⟨V.seed, V.seed_mem, by
      change V.t < _; rw [h]; push_cast; linarith⟩
    have := ih _ hi (by rw [V.H_sub_root, h]; push_cast; ring)
    simpa using D.inCone_add_root this i

/-- Weights at or below level `t - 1` lie in `-(C + Q_+)`. -/
theorem below_inCone : ∀ n : ℕ, ∀ w ∈ V.W, V.H w = V.t - 1 - n → D.InCone (-w) := by
  intro n
  induction n with
  | zero =>
    intro w hw h
    rcases V.levels_good w hw (Or.inr (by simpa using h)) with ⟨h', _, _⟩ | ⟨_, hC, _⟩
    · exfalso; simp at h; linarith
    · exact D.inCone_of_mem hC
  | succ n ih =>
    intro w hw h
    obtain ⟨_, hx, hxt⟩ := V.lower_level_nonempty
    obtain ⟨i, hi⟩ := V.step_up w hw ⟨_, hx, by rw [hxt, h]; push_cast; linarith⟩
    have := ih _ hi (by rw [V.H_add_root, h]; push_cast; ring)
    have e : -w = -(w + R.root i) + R.root i := by abel
    rw [e]; exact D.inCone_add_root this i

/-- **Signed integral support.** Every weight lies in `C + Q_+` or `-(C + Q_+)`; the
first case is exactly height `≥ t` and positive separator, the second height `≤ t - 1`
and negative separator.  In particular no weight has `p = 0`. -/
theorem sign_of_weight (w : L) (hw : w ∈ V.W) :
    (0 < D.p w ↔ V.t ≤ V.H w) ∧ (D.p w < 0 ↔ V.H w ≤ V.t - 1) ∧ D.p w ≠ 0 ∧
    (0 < D.p w → D.InCone w) ∧ (D.p w < 0 → D.InCone (-w)) := by
  rcases V.height_cases w hw with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hc := D.p_pos_of_inCone (V.above_inCone n w hw hn)
    have : V.t ≤ V.H w := by rw [hn]; linarith [(n.cast_nonneg : (0:ℚ) ≤ n)]
    refine ⟨⟨fun _ => this, fun _ => hc⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
      by linarith, fun _ => V.above_inCone n w hw hn, fun h => by linarith⟩
  · have hc := D.p_pos_of_inCone (V.below_inCone n w hw hn)
    rw [map_neg] at hc
    have : V.H w ≤ V.t - 1 := by rw [hn]; linarith [(n.cast_nonneg : (0:ℚ) ≤ n)]
    refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => this, fun _ => by linarith⟩,
      by linarith, fun h => by linarith, fun _ => V.below_inCone n w hw hn⟩

/-- **Colors occur only on the cut.** A color occurring anywhere in the constituent is
on level `t`, extremal, and of multiplicity one. -/
theorem color_on_cut (d : L) (hd : d ∈ D.C) (hW : d ∈ V.W) :
    V.H d = V.t ∧ V.extremal d ∧ V.mult d = 1 := by
  obtain ⟨i, hi⟩ := D.cover d hd
  have hlow := V.lower_of_pos d hW i (by rw [D.pair_one i d hi]; norm_num)
  obtain ⟨hs1, -⟩ := D.crossing_signs i hi
  have hs2 := (D.crossing_signs i hi).2
  have h1 := (V.sign_of_weight d hW).1.1 hs1
  have h2 := (V.sign_of_weight _ hlow).2.1.1 hs2
  rw [V.H_sub_root] at h2
  have ht : V.H d = V.t := by linarith
  rcases V.levels_good d hW (Or.inl ht) with ⟨_, _, he⟩ | ⟨_, hC, _⟩
  · exact ⟨ht, he, V.mult_extremal d hW he⟩
  · exact absurd hC (D.neg_not_mem_C hd)

/-- **Crossing.** For `b ∈ C_i` occurring in the constituent, `f_i` maps the positive
line `S_b` to the negative line `S_{b-a_i}`, the target being the negative of the
partner color; both lines have multiplicity one, so by Lemma `lem:strings` at pairing
one the map is an isomorphism. -/
theorem crossing (i : ι) (b : L) (hb : b ∈ D.mover i) (hW : b ∈ V.W) :
    b - R.root i ∈ V.W ∧ 0 < D.p b ∧ D.p (b - R.root i) < 0 ∧
    -(b - R.root i) ∈ D.mover i ∧ V.mult b = 1 ∧ V.mult (b - R.root i) = 1 := by
  have hlow := V.lower_of_pos b hW i (by rw [D.pair_one i b hb]; norm_num)
  obtain ⟨_, he, _⟩ := V.color_on_cut b (D.mem_C_of_mover hb) hW
  have he' : V.extremal (b - R.root i) := V.extremal_lower b i he (D.pair_one i b hb)
  exact ⟨hlow, (D.crossing_signs i hb).1, (D.crossing_signs i hb).2, D.crossing_target i hb,
    V.mult_extremal b hW he, V.mult_extremal _ hlow he'⟩

/-- **All other lowerings preserve the positive part.** -/
theorem lower_preserves_pos (i : ι) (w : L) (hw : w ∈ V.W) (hp : 0 < D.p w)
    (hni : w ∉ D.mover i) (hlow : w - R.root i ∈ V.W) : 0 < D.p (w - R.root i) := by
  by_contra hneg
  have hneg' : D.p (w - R.root i) < 0 := by
    have := (V.sign_of_weight _ hlow).2.2.1
    rcases lt_or_gt_of_ne this with h | h
    · exact h
    · exact absurd h hneg
  have h1 := (V.sign_of_weight w hw).1.1 hp
  have h2 := (V.sign_of_weight _ hlow).2.1.1 hneg'
  rw [V.H_sub_root] at h2
  rcases V.levels_good w hw (Or.inl (by linarith)) with ⟨_, hC, he⟩ | ⟨h', _, _⟩
  · exact hni ((D.pos_iff i w hC).1 (V.lower_crit w hw he i hlow))
  · linarith

/-- **Self-dual constituents sit at half height.** -/
theorem selfDual_half (hsd : ∀ w ∈ V.W, -w ∈ V.W) : V.t = 1 / 2 := by
  have hb := V.seed_mem
  have hpb := D.sep_C _ V.seed_C
  have h1 := (V.sign_of_weight _ (hsd _ hb)).2.1.1 (by rw [map_neg]; linarith)
  rw [map_neg] at h1
  obtain ⟨x, hx, hxt⟩ := V.lower_level_nonempty
  have hpx := (V.sign_of_weight x hx).2.1.2 (by rw [hxt])
  have h2 := (V.sign_of_weight _ (hsd _ hx)).1.1 (by rw [map_neg]; linarith)
  rw [map_neg, hxt] at h2
  change V.H V.seed = 1 / 2
  change -V.H V.seed ≤ V.H V.seed - 1 at h1
  change V.H V.seed ≤ -(V.H V.seed - 1) at h2
  linarith

/-- **Alternation.** In a self-dual constituent every weight, in particular the highest
weight `λ`, has odd pairing `⟨λ, 2ρ^∨⟩ = 2H(λ)`.  Hence the symmetry sign
`(-1)^{2H(λ)}` of the invariant form (the eigenvalue of the central `n² = (2ρ^∨)(-1)`)
is `-1`, i.e. the form is alternating. -/
theorem selfDual_odd (hsd : ∀ w ∈ V.W, -w ∈ V.W) (lam : L) (hl : lam ∈ V.W) :
    ∃ k : ℤ, Odd k ∧ 2 * V.H lam = k ∧ (-1 : ℤ) ^ k.natAbs = -1 := by
  obtain ⟨n, hn⟩ := V.height_int lam hl
  have ht := V.selfDual_half hsd
  change V.H V.seed = 1 / 2 at ht
  refine ⟨2 * n + 1, ⟨n, rfl⟩, by rw [hn, ht]; push_cast; ring, ?_⟩
  exact Odd.neg_one_pow (Int.natAbs_odd.2 ⟨n, rfl⟩)

/-- **Contragredience permutes the constituents.** The dual constituent (weights `-W`)
contains the color `a_i - b` for any mover `i` of `b`. -/
theorem dual_contains_color : ∃ c ∈ D.C, -c ∈ V.W := by
  obtain ⟨i, hi⟩ := D.cover _ V.seed_C
  refine ⟨R.root i - V.seed, D.mem_C_of_mover (D.partner i _ hi), ?_⟩
  rw [neg_sub]; exact V.lower_of_pos _ V.seed_mem i (by rw [D.pair_one i _ hi]; norm_num)

end Constituent

/-! ### The module `S = ⊕_{λ∈𝒟} V(λ)` -/

/-- The family of constituents `V(λ)`, `λ ∈ 𝒟 = {b⁺ : b ∈ C}`, with the dominant
translate `dom`.  `extremal_dom` says the extremal weights of `V(λ)` have dominant
translate `λ`; `dominated_mem` and `mem_dom` are the standard facts (proved in the
paper by the inner-product lowering argument and Weyl invariance) that dominant
`ν ≤ λ` occur in `V(λ)` and that the weight set is Weyl stable. -/
structure CutModule (D : CutData R) where
  dom : L → L
  V : L → Constituent D
  dom_dom : ∀ u, dom (dom u) = dom u
  seed_dom : ∀ b ∈ D.C, dom (V (dom b)).seed = dom b
  extremal_dom : ∀ lam u, (V lam).extremal u → dom u = lam
  dominated_mem : ∀ lam, (∃ b ∈ D.C, dom b = lam) → ∀ nu, dom nu = nu →
    R.InQplus (lam - nu) → nu ∈ (V lam).W
  mem_dom : ∀ lam u, u ∈ (V lam).W ↔ dom u ∈ (V lam).W

namespace CutModule
variable {D} (M : CutModule D) [DecidableEq L]

/-- The set `𝒟` of dominant translates of colors. -/
def Dset : Finset L := D.C.image M.dom

omit [DecidableEq L] in
/-- Every color occurs in the constituent of its dominant translate. -/
theorem color_mem (b : L) (hb : b ∈ D.C) : b ∈ (M.V (M.dom b)).W := by
  have h1 := (M.mem_dom (M.dom b) _).1 (M.V (M.dom b)).seed_mem
  rw [M.seed_dom b hb] at h1
  exact (M.mem_dom _ b).2 h1

omit [DecidableEq L] in
/-- A color occurs only in its own constituent. -/
theorem color_constituent (lam : L) (d : L) (hd : d ∈ D.C) (hW : d ∈ (M.V lam).W) :
    M.dom d = lam :=
  M.extremal_dom lam d ((M.V lam).color_on_cut d hd hW).2.1

/-- **Multiplicity one in `S`.** The total multiplicity of a color `d` in
`S = ⊕_{λ ∈ 𝒟} V(λ)` is one, and it lies in `V(d⁺)`. -/
theorem color_mult_one (d : L) (hd : d ∈ D.C) (hdW : d ∈ (M.V (M.dom d)).W) :
    ∑ lam ∈ M.Dset, (M.V lam).mult d = 1 := by
  rw [Finset.sum_eq_single (M.dom d)]
  · exact ((M.V _).color_on_cut d hd hdW).2.2
  · intro lam _ hne
    by_contra h
    have hW : d ∈ (M.V lam).W := ((M.V lam).mult_pos d).1 (Nat.pos_of_ne_zero h)
    exact hne (M.color_constituent lam d hd hW).symm
  · intro h; exact absurd (Finset.mem_image_of_mem _ hd) h

/-- **Antichain.** Distinct elements of `𝒟` are incomparable for the integral
dominance order `λ ≥ ν ⟺ λ - ν ∈ Q_+`. -/
theorem antichain (lam nu : L) (hl : lam ∈ M.Dset) (hn : nu ∈ M.Dset)
    (hle : R.InQplus (lam - nu)) : lam = nu := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hn
  have h1 := M.dominated_mem lam (Finset.mem_image.1 hl) (M.dom d) (M.dom_dom d) hle
  have h2 : d ∈ (M.V lam).W := (M.mem_dom lam d).2 h1
  exact (M.color_constituent lam d hd h2).symm

/-- The dual of a constituent is again a constituent of `S`: if a constituent `V'`
has weights `-W(V(λ))` and extremal translate `μ`, then `μ ∈ 𝒟`. -/
theorem dual_mem (lam : L) (V' : Constituent D) (hW : ∀ w, w ∈ V'.W ↔ -w ∈ (M.V lam).W)
    (mu : L) (hdom : ∀ u, V'.extremal u → M.dom u = mu) : mu ∈ M.Dset := by
  obtain ⟨c, hc, hcW⟩ := (M.V lam).dual_contains_color
  have : c ∈ V'.W := (hW c).2 hcW
  rw [← hdom c (V'.color_on_cut c hc this).2.1]
  exact Finset.mem_image_of_mem _ hc

end CutModule
end CutData

/-! ### Splitting of the weight multiset -/

/-- **`𝔅⁻ = -𝔅⁺`.** For a negation-symmetric weight multiset with nonvanishing separator,
the negative part is the negative of the positive part, with equal multiplicities. -/
theorem sign_split [DecidableEq L] (p : L →+ ℚ) (W : Finset L) (m : L → ℕ)
    (hsym : ∀ w, w ∈ W ↔ -w ∈ W) (hm : ∀ w, m (-w) = m w)
    (hnz : ∀ w ∈ W, p w ≠ 0) :
    W.filter (fun w => p w < 0) = (W.filter (fun w => 0 < p w)).image Neg.neg ∧
    W = W.filter (fun w => 0 < p w) ∪ W.filter (fun w => p w < 0) ∧
    ∑ w ∈ W.filter (fun w => p w < 0), m w = ∑ w ∈ W.filter (fun w => 0 < p w), m w := by
  have himg : W.filter (fun w => p w < 0) = (W.filter (fun w => 0 < p w)).image Neg.neg := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨-x, ⟨(hsym x).1 hx, by rw [map_neg]; linarith⟩, neg_neg x⟩
    · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
      exact ⟨(hsym y).1 hy, by rw [map_neg]; linarith⟩
  refine ⟨himg, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (hnz x hx) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · rw [himg, Finset.sum_image (fun x _ y _ h => neg_injective h)]
    exact Finset.sum_congr rfl (fun w _ => hm w)

/-! ### Invariant alternating forms -/

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- A nondegenerate alternating bilinear form. -/
structure SymplecticForm (K M : Type*) [Field K] [AddCommGroup M] [Module K M] where
  B : M →ₗ[K] M →ₗ[K] K
  alt : ∀ x, B x x = 0
  nondeg : ∀ x, (∀ y, B x y = 0) → x = 0

theorem SymplecticForm.skew {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ω : SymplecticForm K M) (x y : M) : ω.B x y = - ω.B y x := by
  have := ω.alt (x + y)
  simp only [map_add, LinearMap.add_apply, ω.alt x, ω.alt y, zero_add, add_zero] at this
  linear_combination this

/-- The alternating evaluation form `ω((v,f),(w,g)) = f w - g v` on `V ⊕ V*`. -/
def evalForm (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    (M × Module.Dual K M) →ₗ[K] (M × Module.Dual K M) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => x.2 y.1 - y.2 x.1)
    (fun x x' y => by simp <;> ring) (fun c x y => by simp <;> ring)
    (fun x y y' => by simp <;> ring) (fun c x y => by simp <;> ring)

/-- The evaluation form on a dual pair is nondegenerate and alternating. -/
def evalSymplectic (K M : Type*) [Field K] [AddCommGroup M] [Module K M] :
    SymplecticForm K (M × Module.Dual K M) where
  B := evalForm K M
  alt x := by simp [evalForm]
  nondeg x hx := by
    have h2 : x.2 = 0 := by
      ext v; have := hx (v, 0); simpa [evalForm] using this
    have h1 : x.1 = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff K x.1).1 (fun f => ?_)
      have := hx (0, f); simpa [evalForm] using this
    exact Prod.ext h1 h2

/-- The evaluation form is invariant under every `g` acting by `g ⊕ (g⁻¹)ᵀ`. -/
theorem evalForm_invariant {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (g : M ≃ₗ[K] M) (x y : M × Module.Dual K M) :
    evalForm K M (g x.1, x.2.comp g.symm.toLinearMap) (g y.1, y.2.comp g.symm.toLinearMap) =
      evalForm K M x y := by
  simp [evalForm]

/-- ... and under every Lie algebra element `X` acting by `X ⊕ (-Xᵀ)`. -/
theorem evalForm_lie_invariant {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (X : M →ₗ[K] M) (x y : M × Module.Dual K M) :
    evalForm K M (X x.1, -(x.2.comp X)) y + evalForm K M x (X y.1, -(y.2.comp X)) = 0 := by
  simp [evalForm]

/-- Orthogonal direct sums of symplectic forms are symplectic (used for
`S = ⊕ V(λ)` and for the boundary pairs of §4). -/
def SymplecticForm.prod {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (ω₁ : SymplecticForm K M) (ω₂ : SymplecticForm K N) :
    SymplecticForm K (M × N) where
  B := LinearMap.mk₂ K (fun x y => ω₁.B x.1 y.1 + ω₂.B x.2 y.2)
    (fun x x' y => by simp <;> ring) (fun c x y => by simp <;> ring)
    (fun x y y' => by simp <;> ring) (fun c x y => by simp <;> ring)
  alt x := by simp [ω₁.alt, ω₂.alt]
  nondeg x hx := by
    have h1 := ω₁.nondeg x.1 (fun y => by simpa using hx (y, 0))
    have h2 := ω₂.nondeg x.2 (fun y => by simpa using hx (0, y))
    exact Prod.ext h1 h2

/-- **Necessity of movers.** On a one-dimensional space every alternating form is zero,
so no nondegenerate alternating form exists. -/
theorem no_symplectic_line (K : Type*) [Field K] : IsEmpty (SymplecticForm K K) := by
  refine ⟨fun ω => ?_⟩
  have h : ∀ y : K, ω.B 1 y = 0 := fun y => by
    have : ω.B 1 y = y * ω.B 1 1 := by
      have e : ω.B 1 y = ω.B 1 (y • 1) := by rw [smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul]
    rw [this, ω.alt, mul_zero]
  exact one_ne_zero (ω.nondeg 1 h)

/-- The `GL₂` data of the necessity remark: on `X^*(T) = ℤ²` with simple root
`(1,-1)` and coroot `x ↦ x₁ - x₂`, the determinant weight `(1,1)` (empty mover set)
has nonpositive pairing and positive separator `2x₁ + x₂`, so hypotheses (2), (3) hold,
while the covering hypothesis (1) fails; the resulting module is the one-dimensional
`det`, which carries no nondegenerate alternating form (`no_symplectic_line`). -/
theorem gl2_determinant_example :
    let h : (Fin 2 → ℤ) → ℤ := fun x => x 0 - x 1
    let p : (Fin 2 → ℤ) → ℤ := fun x => 2 * x 0 + x 1
    let det : Fin 2 → ℤ := ![1, 1]
    let a : Fin 2 → ℤ := ![1, -1]
    h a = 2 ∧ ¬ (0 < h det) ∧ 0 < p det ∧ 0 < p a := by
  decide

/-! ### Remark `rem:right`: the two action conventions -/

/-- Left convention.  `act` is an associative action of an algebra of operators
(containing torus elements `τ t` and a root vector `x` with
`τ t * x = α t • (x * τ t)`) on `V`.  If `v` has weight `β`, then `x v` has weight
`α β` (additively `b + a`); for `f_i ∈ 𝔨_{-a_i}` this is lowering to `b - a_i`. -/
theorem action_left {U V T k : Type*} [Field k] [Mul U] [SMul k U] [AddCommGroup V]
    [Module k V] (act : U → V → V)
    (assoc : ∀ a b v, act a (act b v) = act (a * b) v)
    (smul_op : ∀ (c : k) a v, act (c • a) v = c • act a v)
    (smul_vec : ∀ (c : k) a v, act a (c • v) = c • act a v)
    (τ : T → U) (α β : T → k) (x : U) (hx : ∀ t, τ t * x = α t • (x * τ t))
    (v : V) (hv : ∀ t, act (τ t) v = β t • v) :
    ∀ t, act (τ t) (act x v) = (α t * β t) • act x v := by
  intro t
  rw [assoc, hx, smul_op, ← assoc, hv, smul_vec, smul_smul]

/-- Right convention, `(v·x)·t = (v·t)·Ad(t⁻¹)x`: with `x * τ t = α' t • (τ t * x)`
(`α' = α⁻¹`), `v · x` has weight `β α⁻¹` (additively `b - a`): the right action of
`e_{+a_i}` lowers `b` to `b - a_i`, the same crossing map as the left action of
`f_i`. -/
theorem action_right {U V T k : Type*} [Field k] [Mul U] [SMul k U] [AddCommGroup V]
    [Module k V] (act : V → U → V)
    (assoc : ∀ v a b, act (act v a) b = act v (a * b))
    (smul_op : ∀ (c : k) v a, act v (c • a) = c • act v a)
    (smul_vec : ∀ (c : k) v a, act (c • v) a = c • act v a)
    (τ : T → U) (α' β : T → k) (x : U) (hx : ∀ t, x * τ t = α' t • (τ t * x))
    (v : V) (hv : ∀ t, act v (τ t) = β t • v) :
    ∀ t, act (act v x) (τ t) = (α' t * β t) • act v x := by
  intro t
  rw [assoc, hx, smul_op, ← assoc, hv, smul_vec, smul_smul]

end Langlands.WhittakerTwistedBZSV







