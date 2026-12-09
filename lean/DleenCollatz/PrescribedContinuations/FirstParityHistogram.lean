import DleenCollatz.PrescribedContinuations.Basic
import Mathlib

/-! # First-parity head histograms

The head is a chronological binary word ending just before the next odd bit.
The histogram uses its cleared affine offset, reduced modulo the power of
three for its own weight.
-/

namespace Collatz.PrescribedContinuations

open Finset SeamAffineWord

private def snocBit (b : Bool) : List Bool ↪ List Bool where
  toFun v := v ++ [b]
  inj' := fun _ _ h => List.append_cancel_right h

/-- The finite exact-weight ensemble, indexed by its chronological words. -/
def paritySlice : ℕ → ℕ → Finset (List Bool)
  | 0, k => if k = 0 then {[]} else ∅
  | L+1, 0 => (paritySlice L 0).map (snocBit false)
  | L+1, j+1 => (paritySlice L (j+1)).map (snocBit false) ∪
      (paritySlice L j).map (snocBit true)

@[simp] private theorem snocBit_apply (b : Bool) (v : List Bool) :
    snocBit b v = v ++ [b] := rfl

@[simp] private theorem snoc_eq_snoc {u v : List Bool} {b c : Bool} :
    u ++ [b] = v ++ [c] ↔ u = v ∧ b = c := by
  constructor
  · intro h
    simpa using List.append_inj' h (by simp)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem disjoint_snoc (S T : Finset (List Bool)) :
    Disjoint (S.map (snocBit false)) (T.map (snocBit true)) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨w, _, he⟩ := Finset.mem_map.mp hw
  have h := congrArg List.getLast? he
  simp at h

@[simp] theorem mem_paritySlice {L j : ℕ} {v : List Bool} :
    v ∈ paritySlice L j ↔ v.length = L ∧ oddCount v = j := by
  induction L generalizing j v with
  | zero =>
    cases v <;> cases j <;> simp [paritySlice, oddCount, FirstReturn.ones]
  | succ L ih =>
    induction v using List.reverseRecOn with
    | nil => cases j <;> simp [paritySlice]
    | append_singleton v b _ =>
      cases b <;> cases j <;>
        simp [paritySlice, ih, oddCount_append, show oddCount [false] = 0 from rfl,
          show oddCount [true] = 1 from rfl]

@[simp] theorem card_paritySlice (L j : ℕ) :
    (paritySlice L j).card = L.choose j := by
  induction L generalizing j with
  | zero => cases j <;> simp [paritySlice]
  | succ L ih =>
    cases j with
    | zero => simpa [paritySlice] using ih 0
    | succ j =>
      simp [paritySlice, card_union_of_disjoint (disjoint_snoc _ _),
        ih, Nat.choose_succ_succ, add_comm]

/-- The natural affine offset of a head. -/
def headOffset : List Bool → ℕ
  | [] => 0
  | b :: v => (if b then 3 ^ oddCount v else 0) + 2 * headOffset v

@[simp] theorem cast_headOffset (u : List Bool) : (headOffset u : ℤ) = wordC u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp [headOffset, wordC_cons, letterOffset, wordQ, ih, add_comm]

@[simp] theorem headOffset_snoc_false (u : List Bool) :
    headOffset (u ++ [false]) = headOffset u := by
  exact_mod_cast (show (headOffset (u ++ [false]) : ℤ) = headOffset u by
    simp [wordC_append, wordC, wordQ, oddCount, FirstReturn.ones])

@[simp] theorem headOffset_snoc_true (u : List Bool) :
    headOffset (u ++ [true]) = 3 * headOffset u + 2 ^ u.length := by
  exact_mod_cast (show (headOffset (u ++ [true]) : ℤ) = 3 * headOffset u + 2 ^ u.length by
    simp [wordC_append, wordC, wordQ, wordP, oddCount, FirstReturn.ones, add_comm])

private def precedingResidue (L j x : ℕ) : ℕ :=
  (x + 3^(j+1) - 2^L % 3^(j+1)) % 3^(j+1)

/-- The reduced histogram `B_j`, shared by all ambient values of `J`. -/
def headHistogram : ℕ → ℕ → ℕ → ℕ
  | 0, j, x => if j = 0 ∧ x = 0 then 1 else 0
  | L+1, 0, x => headHistogram L 0 x
  | L+1, j+1, x =>
    headHistogram L (j+1) x +
      let y := precedingResidue L j x
      if y % 3 = 0 then headHistogram L j (y / 3) else 0

private theorem precedingResidue_lt (L j x : ℕ) :
    precedingResidue L j x < 3^(j+1) := Nat.mod_lt _ (by positivity)

private theorem insertion_residue_iff {L j x c : ℕ} (hx : x < 3^(j+1)) :
    (3*c + 2^L) % 3^(j+1) = x ↔
      precedingResidue L j x % 3 = 0 ∧ c % 3^j = precedingResidue L j x / 3 := by
  let q := 3^(j+1)
  let t := 2^L % q
  have ht : t < q := Nat.mod_lt _ (by dsimp [q]; positivity)
  have h0 : x + q - t + t = x + q := by omega
  have hy : (x + q - t) % q = precedingResidue L j x := rfl
  have hcancel : (3*c + 2^L) % q = x ↔ 3*c % q = precedingResidue L j x := by
    have hshift : (precedingResidue L j x + t) % q = x := by
      rw [← hy, Nat.mod_add_mod, h0, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    change (3*c + 2^L) % q = x ↔ _
    rw [← Nat.add_mod_mod (3*c) (2^L)]
    change (3*c + t) % q = x ↔ _
    conv_lhs => rw [← hshift]
    have hm : precedingResidue L j x % q = precedingResidue L j x :=
      Nat.mod_eq_of_lt (precedingResidue_lt L j x)
    change ((3*c + t) ≡ (precedingResidue L j x + t) [MOD q]) ↔ _
    constructor
    · intro h
      have hh := Nat.ModEq.add_right_cancel' t h
      exact (show 3*c % q = precedingResidue L j x % q from hh).trans hm
    · intro h
      exact Nat.ModEq.add_right t (show 3*c ≡ precedingResidue L j x [MOD q] from h.trans hm.symm)
  rw [hcancel]
  have hm : 3*c % q = 3*(c % 3^j) := by
    simp [q, pow_succ', Nat.mul_mod_mul_left]
  rw [hm]
  constructor
  · intro h
    omega
  · rintro ⟨h, h'⟩
    omega

/-- Inserting position `L` adds bin `x` of the preceding row to bin
`(3*x+2^L) mod 3^(j+1)` of the next row. All reads are at the old horizon. -/
theorem headHistogram_insert (L j x : ℕ) (hx : x < 3^j) :
    headHistogram (L+1) (j+1) ((3*x+2^L) % 3^(j+1)) =
      headHistogram L (j+1) ((3*x+2^L) % 3^(j+1)) + headHistogram L j x := by
  let y := (3*x+2^L) % 3^(j+1)
  have hy : y < 3^(j+1) := Nat.mod_lt _ (by positivity)
  have h := (insertion_residue_iff (L := L) (c := x) hy).mp rfl
  rw [Nat.mod_eq_of_lt hx] at h
  change headHistogram (L+1) (j+1) y = headHistogram L (j+1) y + _
  simp only [headHistogram, h.1, ite_true, ← h.2]

private theorem card_filter_snoc (S : Finset (List Bool)) (b : Bool)
    (p : List Bool → Prop) [DecidablePred p] :
    ((S.map (snocBit b)).filter p).card =
      (S.filter (fun u => p (u ++ [b]))).card := by
  have h : (S.map (snocBit b)).filter p = (S.filter (fun u => p (u ++ [b]))).map (snocBit b) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv, hp⟩ := mem_filter.mp hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨u, mem_filter.mpr ⟨hu, hp⟩, rfl⟩
    · intro hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨mem_map.mpr ⟨u, (mem_filter.mp hu).1, rfl⟩, (mem_filter.mp hu).2⟩
  rw [h, card_map]

/-- Exact inductive histogram invariant, with the common factor `3^(J-j)`
removed. Each head contributes its affine offset modulo `3^j`. -/
theorem headHistogram_eq_card {L j x : ℕ} (hx : x < 3^j) :
    headHistogram L j x =
      ((paritySlice L j).filter (fun v => headOffset v % 3^j = x)).card := by
  induction L generalizing j x with
  | zero =>
    cases j with
    | zero =>
      have : x = 0 := by simpa using hx
      simp [headHistogram, paritySlice, this, Nat.mod_one]
    | succ j => simp [headHistogram, paritySlice]
  | succ L ih =>
    cases j with
    | zero =>
      rw [headHistogram, paritySlice, card_filter_snoc, ih hx]
      simp
    | succ j =>
      simp only [headHistogram, paritySlice, filter_union]
      rw [card_union_of_disjoint
        ((disjoint_snoc _ _).mono (filter_subset _ _) (filter_subset _ _)),
        card_filter_snoc, card_filter_snoc, ih hx]
      simp only [headOffset_snoc_false, headOffset_snoc_true, insertion_residue_iff hx]
      congr 1
      have hf : (paritySlice L j).filter (fun v =>
          precedingResidue v.length j x % 3 = 0 ∧
            headOffset v % 3^j = precedingResidue v.length j x / 3) =
          (paritySlice L j).filter (fun v =>
            precedingResidue L j x % 3 = 0 ∧
              headOffset v % 3^j = precedingResidue L j x / 3) :=
        filter_congr fun v hv => by rw [(mem_paritySlice.mp hv).1]
      rw [hf]
      split_ifs with h
      · rw [ih]
        · simp [h]
        · have hy := precedingResidue_lt L j x
          rw [pow_succ'] at hy
          omega
      · simp [h]

/-- The invariant in the ambient modulus, as written in Paper 25. -/
theorem scaled_headHistogram_eq_card {J L j x : ℕ} (hj : j ≤ J) (hx : x < 3^j) :
    headHistogram L j x =
      ((paritySlice L j).filter
        (fun v => (3^(J-j) * headOffset v) % 3^J = 3^(J-j)*x)).card := by
  rw [headHistogram_eq_card hx]
  congr 1
  ext v
  have hq : (3 : ℕ)^J = 3^(J-j) * 3^j := by rw [← pow_add]; congr 1; omega
  have hp : (3 : ℕ)^(J-j) ≠ 0 := by positivity
  simp only [mem_filter, hq, Nat.mul_mod_mul_left, Nat.mul_right_inj hp]

/-- Every occupied bin of the ambient histogram is a multiple of the
scale removed in the universal reduced histogram. -/
theorem scaled_headHistogram_support {J j : ℕ} (hj : j ≤ J) (p : List Bool) :
    3^(J-j) ∣ (3^(J-j) * headOffset p) % 3^J := by
  have hq : (3 : ℕ)^J = 3^(J-j) * 3^j := by rw [← pow_add]; congr 1; omega
  rw [hq, Nat.mul_mod_mul_left]
  exact dvd_mul_right _ _

/-- Size of the smaller parity arc on the head grid. -/
def headArcWidth (J : ℕ) : ℕ := (3^J - 1) / 2

/-- The exponent period at head depth `J`. -/
def headPeriod (J : ℕ) : ℕ := 2 * 3^(J-1)

/-- The histogram window starting at residue `a`, following multiplication
of the head by `2^(-e)`. Evaluating the old histogram at `2^e x` implements
this change of coordinates. -/
def headArcCount (J L e a : ℕ) : ℕ :=
  ∑ i ∈ range (headArcWidth J), headHistogram L J (2^e * (a+i) % 3^J)

/-- The exact minimum over all cyclic windows. -/
def headArcMinimum (J L e : ℕ) : ℕ :=
  (range (3^J)).inf' (by simp) (headArcCount J L e)

theorem headArcCount_slide (J L e a : ℕ) :
    headArcCount J L e (a+1) + headHistogram L J (2^e*a % 3^J) =
      headArcCount J L e a +
        headHistogram L J (2^e*(a + headArcWidth J) % 3^J) := by
  unfold headArcCount
  rw [← sum_range_succ (f := fun i => headHistogram L J (2^e*(a+i) % 3^J)),
    sum_range_succ']
  simp [add_left_comm, add_comm]

private theorem two_pow_three_add_one_dvd (r : ℕ) :
    (3 : ℤ)^(r+1) ∣ (2 : ℤ)^((3 : ℕ)^r) + 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    obtain ⟨u, hu⟩ := ih
    let x := (2 : ℤ)^((3 : ℕ)^r)
    have h3 : (3 : ℤ) ∣ x+1 := by
      rw [show x+1 = 3^(r+1)*u from hu, pow_succ]
      exact ⟨3^r*u, by ring⟩
    obtain ⟨v, hv⟩ := h3
    have hf : x^2-x+1 = 3 * (3*v^2-3*v+1) := by
      have hx : x = 3*v-1 := by omega
      rw [hx]
      ring
    refine ⟨u*(3*v^2-3*v+1), ?_⟩
    rw [pow_succ (3 : ℕ), pow_mul]
    change x^3+1 = _
    calc
      x^3+1 = (x+1)*(x^2-x+1) := by ring
      _ = _ := by rw [show x+1 = 3^(r+1)*u from hu, hf, pow_succ]; ring

theorem head_halfPeriod_pow (r : ℕ) :
    (2 : ZMod (3^(r+1)))^((3 : ℕ)^r) = -1 := by
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub
    (-1) ((2 : ℤ)^((3 : ℕ)^r)) (3^(r+1))).mpr (by
      push_cast
      simpa [sub_neg_eq_add] using two_pow_three_add_one_dvd r)
  push_cast at h
  exact h.symm

theorem headArcCount_cast (J L e a : ℕ) :
    headArcCount J L e a =
      ∑ i ∈ range (headArcWidth J),
        headHistogram L J (((2 : ZMod (3^J))^e * ((a : ZMod (3^J)) + i)).val) := by
  unfold headArcCount
  apply sum_congr rfl
  intro i _
  rw [← Nat.cast_add, ← Nat.cast_ofNat (R := ZMod (3^J)) (n := 2),
    ← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]

theorem headArcMinimum_le_count (J L e a : ℕ) :
    headArcMinimum J L e ≤ headArcCount J L e a := by
  have h := inf'_le (f := headArcCount J L e) (mem_range.mpr
    (Nat.mod_lt a (by positivity : 0 < 3^J)))
  have he : headArcCount J L e (a % 3^J) = headArcCount J L e a := by
    rw [headArcCount_cast, headArcCount_cast, ZMod.natCast_mod]
  rw [he] at h
  exact h

theorem le_headArcMinimum_iff {J L e b : ℕ} :
    b ≤ headArcMinimum J L e ↔ ∀ a < 3^J, b ≤ headArcCount J L e a := by
  simp [headArcMinimum, le_inf'_iff]

/-- Reflection of the arc reverses the window and translates its start. -/
theorem headArcMinimum_halfPeriod (J L e : ℕ) :
    headArcMinimum J L (e + 3^(J-1)) = headArcMinimum J L e := by
  cases J with
  | zero => rfl
  | succ r =>
    change headArcMinimum (r+1) L (e+3^r) = _
    let q := 3^(r+1)
    have : NeZero q := ⟨by dsimp [q]; positivity⟩
    let s := headArcWidth (r+1)
    let refl : ℕ → ℕ := fun a => ((-(a : ZMod q) - ((s-1 : ℕ) : ZMod q))).val
    have href (a : ℕ) :
        headArcCount (r+1) L (e + 3^r) a = headArcCount (r+1) L e (refl a) := by
      rw [headArcCount_cast, headArcCount_cast]
      change (∑ i ∈ range s, headHistogram L (r+1)
        (((2 : ZMod q)^(e + 3^r)) * ((a : ZMod q)+i)).val) =
        ∑ i ∈ range s, headHistogram L (r+1)
        (((2 : ZMod q)^e) * ((refl a : ZMod q)+i)).val
      rw [← sum_range_reflect (fun i => headHistogram L (r+1)
        (((2 : ZMod q)^e) * ((refl a : ZMod q)+i)).val) s]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ s-1 := by have := mem_range.mp hi; omega
      congr 2
      have hp : (2 : ZMod q)^((3 : ℕ)^r) = -1 := head_halfPeriod_pow r
      simp only [pow_add, hp, refl, ZMod.natCast_zmod_val, Nat.cast_sub hi']
      ring
    have hinv (a : ℕ) : headArcCount (r+1) L e (refl (refl a)) = headArcCount (r+1) L e a := by
      simp only [headArcCount_cast]
      change (∑ i ∈ range s, headHistogram L (r+1)
        (((2 : ZMod q)^e) * ((refl (refl a) : ZMod q)+i)).val) =
        ∑ i ∈ range s, headHistogram L (r+1) (((2 : ZMod q)^e) * ((a : ZMod q)+i)).val
      have h : (refl (refl a) : ZMod q) = a := by
        simp only [refl, ZMod.natCast_zmod_val]
        ring
      rw [h]
    apply le_antisymm
    · apply le_headArcMinimum_iff.mpr
      intro a _
      rw [← hinv a, ← href]
      exact headArcMinimum_le_count _ _ _ _
    · apply le_headArcMinimum_iff.mpr
      intro a _
      rw [href]
      exact headArcMinimum_le_count _ _ _ _

theorem headArcMinimum_period (J L e : ℕ) :
    headArcMinimum J L (e + headPeriod J) = headArcMinimum J L e := by
  rw [headPeriod, two_mul, ← add_assoc, headArcMinimum_halfPeriod, headArcMinimum_halfPeriod]

theorem headArcMinimum_mod_halfPeriod (J L e : ℕ) :
    headArcMinimum J L (e % 3^(J-1)) = headArcMinimum J L e := by
  conv_rhs => rw [← Nat.mod_add_div e (3^(J-1))]
  induction e / 3^(J-1) with
  | zero => simp
  | succ n ih => simpa only [Nat.mul_succ, ← add_assoc, headArcMinimum_halfPeriod] using ih

/-- Two as a unit of the ternary head grid. -/
def headTwo (J : ℕ) : (ZMod (3^J))ˣ :=
  ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right J)

@[simp] theorem headTwo_val (J : ℕ) : (headTwo J : ZMod (3^J)) = 2 := by
  simp [headTwo]

theorem headArcCount_filter (J L e a : ℕ) :
    headArcCount J L e a =
      ((paritySlice L J).filter (fun v =>
        ((((headTwo J)⁻¹ : (ZMod (3^J))ˣ) : ZMod (3^J))^e *
          (headOffset v : ZMod (3^J)) - a).val < headArcWidth J)).card := by
  let q := 3^J
  let d : (ZMod q)ˣ := headTwo J
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  let f : List Bool → ℕ := fun v => (((↑(d⁻¹ ^ e) : ZMod q) * headOffset v) - a).val
  rw [headArcCount_cast]
  change _ = ((paritySlice L J).filter (fun v => f v < headArcWidth J)).card
  simp_rw [← mem_range (n := headArcWidth J) (m := f _)]
  rw [← sum_card_fiberwise_eq_card_filter _ _ f]
  apply sum_congr rfl
  intro i hi
  rw [headHistogram_eq_card (ZMod.val_lt _)]
  congr 1
  apply filter_congr
  intro v _
  have hi' : i < q := by
    have hs := mem_range.mp hi
    unfold headArcWidth at hs
    change i < 3^J
    omega
  rw [← ZMod.val_natCast q (headOffset v)]
  change ((headOffset v : ZMod q).val = ((2 : ZMod q)^e * ((a : ZMod q)+i)).val) ↔ _
  rw [(ZMod.val_injective q).eq_iff]
  change _ ↔ (((↑(d⁻¹ ^ e) : ZMod q) * headOffset v) - a).val = i
  conv_rhs => rw [← ZMod.val_natCast_of_lt hi', (ZMod.val_injective q).eq_iff, sub_eq_iff_eq_add]
  have hd : ((d^e : (ZMod q)ˣ) : ZMod q) = (2 : ZMod q)^e := by simp [d, q]
  rw [← hd, inv_pow]
  constructor
  · rintro h
    rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, add_comm]
  · intro h
    rw [add_comm (a : ZMod q), ← h, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem headArcMinimum_le_choose (J L e : ℕ) :
    headArcMinimum J L e ≤ L.choose J := by
  refine (headArcMinimum_le_count J L e 0).trans ?_
  rw [headArcCount_filter, ← card_paritySlice L J]
  exact card_filter_le _ _

/-- The probability of a particular head with its next one at position `J+n`
in an independent Bernoulli sequence. -/
noncomputable def headAtom (J n : ℕ) (θ : ℝ) : ℝ :=
  θ^(J+1) * (1-θ)^n

/-- Exact limiting arc lower endpoint, indexed by the number of head zeros. -/
noncomputable def headArcLimit (J e : ℕ) (θ : ℝ) : ℝ :=
  ∑' n : ℕ, headAtom J n θ * headArcMinimum J (J+n) e

theorem headArcLimit_halfPeriod (J e : ℕ) (θ : ℝ) :
    headArcLimit J (e+3^(J-1)) θ = headArcLimit J e θ := by
  simp [headArcLimit, headArcMinimum_halfPeriod]

theorem headArcLimit_period (J e : ℕ) (θ : ℝ) :
    headArcLimit J (e+headPeriod J) θ = headArcLimit J e θ := by
  simp [headArcLimit, headArcMinimum_period]

theorem headAtom_hasSum (J : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    HasSum (fun n : ℕ => headAtom J n θ * ((J+n).choose J : ℝ)) 1 := by
  have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) J
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1-θ)]; linarith :
      ‖(1-θ : ℝ)‖ < 1)
  have h := hgeom.mul_left (θ^(J+1))
  convert h using 1
  · ext n
    unfold headAtom
    rw [add_comm J n]
    ring
  · rw [show 1-(1-θ) = θ by ring, mul_one_div_cancel (by positivity : θ^(J+1) ≠ 0)]

theorem headArcLimit_summable (J e : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    Summable (fun n : ℕ => headAtom J n θ * headArcMinimum J (J+n) e) := by
  have h0 (n : ℕ) : 0 ≤ headAtom J n θ := by unfold headAtom; positivity
  refine Summable.of_nonneg_of_le ?_ ?_ (headAtom_hasSum J hθ hθ').summable
  · intro n
    exact mul_nonneg (h0 n) (Nat.cast_nonneg _)
  · intro n
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast headArcMinimum_le_choose J (J+n) e) (h0 n)

/-- The generalized cutoff numerator. The manuscript uses cutoff `B=48`. -/
def headTruncatedNumerator (J e B : ℕ) : ℕ :=
  2^(J+1) * ∑ n ∈ range (B+1-J), 3^(B-(J+n)) * headArcMinimum J (J+n) e

/-- The denominator `D` for a cutoff at `B`. -/
def headTruncatedDenominator (B : ℕ) : ℕ := 3^(B+1)

/-- Omitted probability numerator `R_J` at a cutoff `B`. -/
def headTailNumerator (J B : ℕ) : ℕ :=
  headTruncatedDenominator B -
    2^(J+1) * ∑ n ∈ range (B+1-J), 3^(B-(J+n)) * (J+n).choose J

private theorem headAtom_truncated_sum (J B : ℕ) (f : ℕ → ℕ) :
    (∑ n ∈ range (B+1-J), headAtom J n (2/3) * (f n : ℝ)) =
      ((2^(J+1) * ∑ n ∈ range (B+1-J), 3^(B-(J+n)) * f n : ℕ) : ℝ) /
        headTruncatedDenominator B := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum,
    headTruncatedDenominator, mul_sum, sum_div]
  apply sum_congr rfl
  intro n hn
  have he : B+1 = (B-(J+n)) + (J+1) + n := by
    have := mem_range.mp hn
    omega
  rw [headAtom, show (1-(2/3) : ℝ) = 1/3 by norm_num, div_pow, div_pow, one_pow,
    he, pow_add, pow_add]
  field_simp
  ring

/-- The full limiting arc sum lies in the exact numerator interval. -/
theorem headArcLimit_truncated (J e B : ℕ) :
    (headTruncatedNumerator J e B : ℝ) / headTruncatedDenominator B ≤
      headArcLimit J e (2/3) ∧
    headArcLimit J e (2/3) ≤
      ((headTruncatedNumerator J e B + headTailNumerator J B : ℕ) : ℝ) /
        headTruncatedDenominator B := by
  let D₀ := headTruncatedDenominator B
  let S := range (B+1-J)
  let F : ℕ → ℝ := fun n => headAtom J n (2/3) * headArcMinimum J (J+n) e
  let G : ℕ → ℝ := fun n => headAtom J n (2/3) * ((J+n).choose J : ℝ)
  let T : ℕ := 2^(J+1) * ∑ n ∈ S, 3^(B-(J+n)) * (J+n).choose J
  have hD : (0 : ℝ) < D₀ := by dsimp [D₀, headTruncatedDenominator]; positivity
  have hF : Summable F := headArcLimit_summable J e (by norm_num) (by norm_num)
  have hG : HasSum G 1 := headAtom_hasSum J (by norm_num) (by norm_num)
  have h0 n : 0 ≤ F n := by dsimp [F, headAtom]; positivity
  have hle n : F n ≤ G n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast headArcMinimum_le_choose J (J+n) e)
      (by unfold headAtom; positivity)
  have hFs : (∑ n ∈ S, F n) = (headTruncatedNumerator J e B : ℝ) / D₀ :=
    headAtom_truncated_sum J B (fun n => headArcMinimum J (J+n) e)
  have hGs : (∑ n ∈ S, G n) = (T : ℝ) / D₀ :=
    headAtom_truncated_sum J B (fun n => (J+n).choose J)
  have hT : T ≤ D₀ := by
    have h := hG.summable.sum_le_tsum S (fun n _ => (h0 n).trans (hle n))
    rw [hG.tsum_eq, hGs, div_le_iff₀ hD, one_mul] at h
    exact_mod_cast h
  constructor
  · change _ ≤ ∑' n, F n
    rw [← hFs]
    exact hF.sum_le_tsum S (fun n _ => h0 n)
  · change (∑' n, F n) ≤ ((headTruncatedNumerator J e B + (D₀-T) : ℕ) : ℝ) / D₀
    rw [Nat.cast_add, Nat.cast_sub hT, add_div, sub_div, div_self hD.ne', ← hFs, ← hGs]
    have h := (hG.summable.sub hF).sum_le_tsum S (fun n _ => sub_nonneg.mpr (hle n))
    rw [sum_sub_distrib, hG.summable.tsum_sub hF, hG.tsum_eq] at h
    linarith

/-- The canonical source in the original half-open binary interval. -/
noncomputable def parityCanonical (σ : ℤ) (hσ : Odd σ) (v : List Bool) : ℤ :=
  Classical.choose (canonical_exists_unique hσ v).exists

theorem parityCanonical_spec (σ : ℤ) (hσ : Odd σ) (v : List Bool) :
    0 ≤ parityCanonical σ hσ v ∧ parityCanonical σ hσ v < wordP v ∧
      Follows σ v (parityCanonical σ hσ v) :=
  Classical.choose_spec (canonical_exists_unique hσ v).exists

/-- The signed endpoint after the input word has used its whole horizon. -/
noncomputable def parityEndpoint (σ : ℤ) (hσ : Odd σ) (v : List Bool) : ℤ :=
  (shortcut σ)^[v.length] (parityCanonical σ hσ v)

private theorem endpoint_affine (σ : ℤ) (hσ : Odd σ) (v : List Bool) :
    (2 : ℤ)^v.length * parityEndpoint σ hσ v =
      (3 : ℤ)^oddCount v * parityCanonical σ hσ v + σ * wordC v :=
  signed_affine hσ v _ (parityCanonical_spec σ hσ v).2.2

private theorem endpoint_bounds {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {v : List Bool} (hv : 0 < oddCount v) :
    0 < parityEndpoint σ hσ v ∧ parityEndpoint σ hσ v < (3 : ℤ)^oddCount v := by
  obtain ⟨h₀,h₁,hf⟩ := parityCanonical_spec σ hσ v
  exact canonical_endpoint_bounds hs h₀ h₁ hv hf

private theorem headGridWidth (J : ℕ) : 3^J = 2*headArcWidth J+1 := by
  have h := (show Odd (3 : ℕ) by decide).pow (n := J)
  obtain ⟨n, hn⟩ := h
  unfold headArcWidth
  omega

/-- On fixing a suffix, translation of the multiplied head supplies a grid
coordinate. The bottom and top `s` grid points force opposite parities. -/
theorem headParityGrid {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {J L : ℕ} (v : List Bool) (hk : 0 < J + oddCount v) :
    ∃ c : ZMod (3^J), ∀ p ∈ paritySlice L J,
      let r := (σ * (↑((headTwo J)⁻¹ ^ (L+v.length+1)) : ZMod (3^J)) *
        headOffset p + c).val
      (r < headArcWidth J → ¬ Odd (parityEndpoint σ hσ (p++v))) ∧
      (headArcWidth J < r → Odd (parityEndpoint σ hσ (p++v))) := by
  let q : ℕ := 3^J
  let d : ℤ := 3^oddCount v
  let Q : ℤ := d*q
  let e : ℕ := L+v.length+1
  let α : ZMod q := ↑((headTwo J)⁻¹ ^ e)
  have hq : 0 < q := by dsimp [q]; positivity
  have : NeZero q := ⟨hq.ne'⟩
  have hd : 0 < d := by dsimp [d]; positivity
  have hQ : Odd Q := by
    dsimp [Q,d,q]
    exact ((by decide : Odd (3 : ℤ)).pow).mul ((by decide : Odd (3 : ℤ)).pow)
  let y := fun p => parityEndpoint σ hσ (p++v)
  let z := fun p => (y p + if Odd (y p) then Q else 0) / 2
  have hcanon (p : List Bool) (hp : p ∈ paritySlice L J) :
      0 < y p ∧ y p < Q ∧
      (2 : ℤ)^(e-1) * y p =
        Q * parityCanonical σ hσ (p++v) + σ * (d * wordC p + 2^L * wordC v) := by
    obtain ⟨hpL,hpJ⟩ := mem_paritySlice.mp hp
    have hk' : oddCount (p++v) = J+oddCount v := by rw [oddCount_append, hpJ]
    have hq' : (3 : ℤ)^oddCount (p++v) = Q := by
      rw [hk', pow_add, mul_comm]; simp [Q,d,q]
    have h := endpoint_bounds hs hσ (v := p++v) (hk' ▸ hk)
    rw [hq'] at h
    refine ⟨h.1,h.2,?_⟩
    have ha := endpoint_affine σ hσ (p++v)
    rw [hq', wordC_append, List.length_append, hpL, wordQ, wordP, hpL] at ha
    simpa [e, y, d, add_comm] using ha
  have hz (p : List Bool) :
      2*z p = y p + if Odd (y p) then Q else 0 := by
    have he : Even (y p + if Odd (y p) then Q else 0) := by
      split
      next h => exact h.add_odd hQ
      next h => simpa using (Int.not_odd_iff_even.mp h)
    obtain ⟨t,ht⟩ := he
    dsimp [z]
    rw [ht, ← two_mul]
    simp
  by_cases hS : (paritySlice L J).Nonempty
  · obtain ⟨p₀,hp₀⟩ := hS
    let r (p : List Bool) := z p / d
    let w := z p₀ % d
    have hw₀ : 0 ≤ w := Int.emod_nonneg _ hd.ne'
    have hw₁ : w < d := Int.emod_lt_of_pos _ hd
    refine ⟨(r p₀ : ZMod q) - σ*α*headOffset p₀, ?_⟩
    intro p hp
    have hpB := hcanon p hp
    have hpB₀ := hcanon p₀ hp₀
    have hz' (p : List Bool) :
        (2 : ℤ)^e * z p = (2 : ℤ)^(e-1) * (y p + if Odd (y p) then Q else 0) := by
      have he : (2 : ℤ)^e = 2^(e-1)*2 := by
        conv_lhs => rw [show e = (e-1)+1 by rfl, pow_succ]
      rw [he, mul_assoc, hz]
    have heq : Int.ModEq Q ((2 : ℤ)^e * (z p - z p₀))
        (σ*d*(wordC p-wordC p₀)) := by
      have hz'' (u : List Bool) (hu : u ∈ paritySlice L J) :
          (2 : ℤ)^e * z u = Q *
            (parityCanonical σ hσ (u++v) + (2 : ℤ)^(e-1) * (if Odd (y u) then 1 else 0)) +
              σ * (d * wordC u + 2^L * wordC v) := by
        rw [hz', mul_add, (hcanon u hu).2.2]
        split_ifs <;> ring
      rw [Int.modEq_iff_dvd]
      refine ⟨parityCanonical σ hσ (p₀++v) + (2 : ℤ)^(e-1) * (if Odd (y p₀) then 1 else 0) -
        (parityCanonical σ hσ (p++v) + (2 : ℤ)^(e-1) * (if Odd (y p) then 1 else 0)), ?_⟩
      rw [mul_sub ((2 : ℤ)^e), hz'' p hp, hz'' p₀ hp₀]
      ring
    have hrem : z p % d = w := by
      apply Int.modEq_iff_dvd.mpr
      have hdvd := (show d ∣ Q from ⟨q,rfl⟩).trans (Int.modEq_iff_dvd.mp heq)
      have hprod : d ∣ (2 : ℤ)^e * (z p₀ - z p) := by
        convert hdvd.sub (dvd_mul_left d (σ*(wordC p-wordC p₀))) using 1
        ring
      have hc : IsCoprime ((2 : ℤ)^e) d :=
        (show IsCoprime (2 : ℤ) 3 from ⟨-1,1,by decide⟩).pow
      exact hc.symm.dvd_of_dvd_mul_left hprod
    have hrep : z p = d * r p + w := by
      have h := Int.emod_add_mul_ediv (z p) d
      rw [hrem] at h
      linarith
    have hrep₀ : z p₀ = d * r p₀ + w := by
      have h := Int.emod_add_mul_ediv (z p₀) d
      linarith
    have hqeq : Int.ModEq (q : ℤ) ((2 : ℤ)^e * (r p - r p₀))
        (σ*(wordC p - wordC p₀)) := by
      obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp heq
      rw [hrep,hrep₀] at ht
      apply Int.modEq_iff_dvd.mpr
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ hd.ne'
      dsimp [Q] at ht
      linear_combination ht
    have hg : (r p : ZMod q) = σ*α*headOffset p +
        ((r p₀ : ZMod q) - σ*α*headOffset p₀) := by
      have h := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hqeq
      push_cast at h
      rw [← cast_headOffset, ← cast_headOffset] at h
      push_cast at h
      have hinv : α * (2 : ZMod q)^e = 1 := by
        change (↑((headTwo J)⁻¹ ^ e) : ZMod (3^J)) * (2 : ZMod (3^J))^e = 1
        rw [← headTwo_val J, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          inv_pow, inv_mul_cancel, Units.val_one]
      have h' := congrArg (α * ·) h
      linear_combination h' - (↑(r p) - ↑(r p₀))*hinv
    have hzB : 0 ≤ z p ∧ z p < Q := by
      have h := hz p
      split_ifs at h <;> omega
    have hr₀ : 0 ≤ r p := Int.ediv_nonneg hzB.1 hd.le
    have hr₁ : r p < q := Int.ediv_lt_of_lt_mul hd (by simpa [Q,mul_comm] using hzB.2)
    have hval : ((r p : ZMod q).val : ℤ) = r p := by
      rw [← Int.toNat_of_nonneg hr₀, Int.cast_natCast, ZMod.val_natCast_of_lt]
      exact (Int.toNat_lt hr₀).mpr hr₁
    have hsize : (q : ℤ) = 2*(headArcWidth J : ℤ)+1 := by exact_mod_cast headGridWidth J
    change (((σ*α*headOffset p + _ : ZMod q).val < headArcWidth J) → ¬ Odd (y p)) ∧
      (headArcWidth J < (σ*α*headOffset p + _ : ZMod q).val → Odd (y p))
    rw [← hg]
    have hzParity := hz p
    constructor
    · intro hr ho
      simp only [ho, ite_true] at hzParity
      have hr' : r p + 1 ≤ headArcWidth J := by
        rw [← hval]
        exact_mod_cast hr
      have hh := mul_le_mul_of_nonneg_left hr' hd.le
      nlinarith [hpB.1]
    · intro hr
      by_contra ho
      simp only [ho, ite_false, add_zero] at hzParity
      have hr' : (headArcWidth J : ℤ) + 1 ≤ r p := by
        rw [← hval]
        exact_mod_cast hr
      have hh := mul_le_mul_of_nonneg_left hr' hd.le
      nlinarith [hpB.2.1]
  · exact ⟨0, fun _ hp => (hS ⟨_,hp⟩).elim⟩

/-- Number of heads in `S` whose concatenation with the given suffix ends
with the requested endpoint parity. -/
noncomputable def parityHeadCount (σ : ℤ) (hσ : Odd σ) (b : Bool)
    (S : Finset (List Bool)) (v : List Bool) : ℕ := by
  classical
  exact (S.filter (fun p => decide (Odd (parityEndpoint σ hσ (p++v))) = b)).card

/-- With the suffix fixed, both endpoint parities have at least the minimum
mass of a cyclic window. The two signs use oppositely oriented windows. -/
theorem headArcMinimum_le_parityHeadCount {σ : ℤ} (hs : σ = 1 ∨ σ = -1)
    (hσ : Odd σ) (b : Bool) {J L : ℕ} (v : List Bool) (hk : 0 < J+oddCount v) :
    headArcMinimum J L (L+v.length+1) ≤ parityHeadCount σ hσ b (paritySlice L J) v := by
  classical
  let q : ℕ := 3^J
  let s := headArcWidth J
  let e := L+v.length+1
  let α : ZMod q := ↑((headTwo J)⁻¹ ^ e)
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  have hq : q = 2*s+1 := headGridWidth J
  obtain ⟨c,hc⟩ := headParityGrid hs hσ v hk (L := L)
  let t := if b then s+1 else 0
  have hval (i : ℕ) (hi : i < s) : ((t+i : ℕ) : ZMod q).val = t+i := by
    apply ZMod.val_natCast_of_lt
    cases b <;> simp [t] <;> omega
  suffices hex : ∃ a : ZMod q, ∀ p,
      let x := (α * headOffset p - a).val
      x < s → ∃ i < s, (σ*α*headOffset p + c : ZMod q) = (t+i : ℕ) by
    obtain ⟨a,ha⟩ := hex
    refine (headArcMinimum_le_count J L e a.val).trans ?_
    rw [headArcCount_filter]
    apply card_le_card
    intro p hp
    obtain ⟨hpS,hpx⟩ := mem_filter.mp hp
    change (α * headOffset p - (a.val : ZMod q)).val < s at hpx
    rw [ZMod.natCast_zmod_val] at hpx
    obtain ⟨i,hi,he⟩ := ha p hpx
    have hp' := hc p hpS
    change (((σ*α*headOffset p + c : ZMod q).val < s) → _) ∧
      (s < (σ*α*headOffset p + c : ZMod q).val → _) at hp'
    rw [he,hval i hi] at hp'
    refine mem_filter.mpr ⟨hpS,?_⟩
    cases b
    · exact decide_eq_false (hp'.1 (by simpa [t] using hi))
    · exact decide_eq_true (hp'.2 (by simp [t]; omega))
  rcases hs with rfl | rfl
  · refine ⟨t-c, fun p hx => ⟨_,hx,?_⟩⟩
    simp only [Int.cast_one, one_mul, Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  · refine ⟨c-t-((s-1 : ℕ) : ZMod q), ?_⟩
    intro p
    dsimp only
    intro hx
    let x := (α * headOffset p - (c-t-((s-1 : ℕ) : ZMod q))).val
    change x < s at hx
    have hx' : x ≤ s-1 := by omega
    refine ⟨s-1-x, by omega,?_⟩
    rw [Nat.cast_add, Nat.cast_sub hx']
    simp only [x, ZMod.natCast_zmod_val, Int.cast_neg, Int.cast_one]
    ring

/-- The probability of a specified prefix with `a` ones and `b` zeros under
uniform sampling from the exact-weight slice. -/
noncomputable def exactPrefixMass (m k a b : ℕ) : ℝ :=
  if a ≤ k ∧ b ≤ m-k then ((m-a-b).choose (k-a) : ℝ) / m.choose k else 0

private theorem prefixMass_factorial {m k a b : ℕ} (hk : k ≤ m)
    (ha : a ≤ k) (hb : b ≤ m-k) :
    exactPrefixMass m k a b =
      ((k.descFactorial a : ℝ) * ((m-k).descFactorial b : ℝ)) /
        m.descFactorial (a+b) := by
  unfold exactPrefixMass
  simp only [ha,hb,true_and,ite_true]
  have H : (m-a-b) - (k-a) = m-k-b := by omega
  have hk' : k-a ≤ m-a-b := by omega
  have hab : a+b ≤ m := by omega
  have h₁ : (m.choose k : ℝ) * k.factorial * (m-k).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h₂ : ((m-a-b).choose (k-a) : ℝ) * (k-a).factorial * (m-k-b).factorial =
      (m-a-b).factorial := by
    rw [← H]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have h₃ : ((m-a-b).factorial : ℝ) * m.descFactorial (a+b) = m.factorial := by
    rw [Nat.sub_sub]
    exact_mod_cast Nat.factorial_mul_descFactorial hab
  have h₄ : ((k-a).factorial : ℝ) * k.descFactorial a = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial ha
  have h₅ : ((m-k-b).factorial : ℝ) * (m-k).descFactorial b = (m-k).factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hb
  apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hk).ne')
    (by exact_mod_cast (Nat.descFactorial_pos.mpr hab).ne')).mpr
  apply mul_left_cancel₀ (show ((k-a).factorial : ℝ) * (m-k-b).factorial ≠ 0 by positivity)
  calc
    _ = (((m-a-b).choose (k-a) : ℝ) * (k-a).factorial * (m-k-b).factorial) *
        m.descFactorial (a+b) := by ring
    _ = m.factorial := by rw [h₂,h₃]
    _ = _ := by
      rw [← h₁, ← h₄, ← h₅]
      ring

open Filter Topology

private theorem normalized_descFactorial_limit {k : ℕ → ℕ} {θ : ℝ}
    (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 θ)) (a : ℕ)
    (ha : ∀ᶠ m in atTop, a ≤ k m) :
    Tendsto (fun m : ℕ => ((k m).descFactorial a : ℝ) / (m : ℝ)^a)
      atTop (𝓝 (θ^a)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ht := (hk.sub (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ))).mul
      (ih (ha.mono fun m hm => by omega))
    rw [sub_zero, ← pow_succ'] at ht
    refine ht.congr' ?_
    filter_upwards [ha] with m hm
    change ((k m : ℝ)/m - (a : ℝ)/m) * (((k m).descFactorial a : ℝ) / (m : ℝ)^a) = _
    rw [← sub_div, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : a ≤ k m), pow_succ', div_mul_div_comm]

private theorem eventually_le_weight {k : ℕ → ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 θ)) (a : ℕ) :
    ∀ᶠ m in atTop, a ≤ k m := by
  have hi := (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).eventually_lt_const
    (show (0 : ℝ) < θ/2 by positivity)
  have hk' := hk.eventually_const_lt (show θ/2 < θ by linarith)
  filter_upwards [hi,hk',eventually_ge_atTop (1 : ℕ)] with m hi hk' hm
  have h := (div_lt_div_iff_of_pos_right (by exact_mod_cast (show 0 < m by omega) :
    (0 : ℝ) < m)).mp (hi.trans hk')
  exact_mod_cast h.le

/-- A limiting density below one gives valid slice weights eventually. -/
theorem exactWeight_eventually_le {k : ℕ → ℕ} {θ : ℝ} (hθ : θ < 1)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 θ)) :
    ∀ᶠ m in atTop, k m ≤ m := by
  filter_upwards [hk.eventually_lt_const hθ,eventually_ge_atTop (1 : ℕ)] with m hm hm'
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh := (div_lt_iff₀ hm₀).mp hm
  rw [one_mul] at hh
  exact_mod_cast hh.le

/-- Each fixed specified prefix in an asymptotic exact slice tends to its
Bernoulli probability. -/
theorem exactPrefixMass_tendsto {k : ℕ → ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hk₀ : ∀ᶠ m in atTop, k m ≤ m)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 θ)) (a b : ℕ) :
    Tendsto (fun m => exactPrefixMass m (k m) a b) atTop (𝓝 (θ^a * (1-θ)^b)) := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ)/m) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (div_self (by exact_mod_cast (show m ≠ 0 by omega) : (m : ℝ) ≠ 0)).symm
  have hz : Tendsto (fun m : ℕ => ((m-k m : ℕ) : ℝ)/m) atTop (𝓝 (1-θ)) := by
    apply (h1.sub hk).congr'
    filter_upwards [hk₀] with m hm
    rw [Nat.cast_sub hm, sub_div]
  have ha := eventually_le_weight hθ hk a
  have hb := eventually_le_weight (sub_pos.mpr hθ') hz b
  have hab := eventually_le_weight (by norm_num : (0 : ℝ) < 1) h1 (a+b)
  have hP := ((normalized_descFactorial_limit hk a ha).mul
    (normalized_descFactorial_limit hz b hb)).div
    (normalized_descFactorial_limit h1 (a+b) hab) (by simp)
  simp only [one_pow, div_one] at hP
  refine hP.congr' ?_
  filter_upwards [hk₀,ha,hb,eventually_ge_atTop (1 : ℕ)] with m hm ha hb hm'
  dsimp only [Pi.div_apply]
  rw [prefixMass_factorial hm ha hb, pow_add, div_mul_div_comm, div_div_div_cancel_right₀ (by positivity)]

/-- The twelve hand-bound prefixes, with one odd position in the first pair. -/
def handPrefixes : Finset (List Bool) :=
  (paritySlice 8 2).filter (fun v => v[0]! ≠ v[1]!)

theorem handPrefixes_card : handPrefixes.card = 12 := by decide +kernel

/-- The unmultiplied two-position heads hit each ternary unit twice. -/
theorem handPrefixes_unit_histogram :
    ∀ x : Fin 9, (handPrefixes.filter (fun p => headOffset p % 9 = x.val)).card =
      if x.val % 3 = 0 then 0 else 2 := by
  decide +kernel

private theorem handPrefixes_grid :
    ∀ u c : Fin 9, u.val % 3 ≠ 0 → ∀ b : Bool,
      4 ≤ (handPrefixes.filter fun p =>
        if b then 4 < (u.val * headOffset p + c.val) % 9
        else (u.val * headOffset p + c.val) % 9 < 4).card := by
  decide +kernel

/-- For any fixed suffix, at least four of the twelve eight-bit prefixes
give each parity. -/
theorem handPrefixes_parity {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    (b : Bool) (v : List Bool) :
    4 ≤ parityHeadCount σ hσ b handPrefixes v := by
  classical
  obtain ⟨c,hc⟩ := headParityGrid hs hσ v (J := 2) (L := 8) (by omega)
  let U : ZMod 9 := σ * ↑((headTwo 2)⁻¹ ^ (8+v.length+1))
  have hU : IsUnit U := by
    have h : IsUnit (σ : ZMod 9) := by
      rcases hs with rfl | rfl <;> simp
    exact h.mul (Units.isUnit _)
  have hmod : U.val % 3 ≠ 0 := by
    intro h0
    have hu : IsUnit (U.val : ZMod (3^2)) := by
      rw [show (3 : ℕ)^2 = 9 by decide, ZMod.natCast_zmod_val]
      exact hU
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow (p := 3) (d := 2) (a := U.val)
      (by decide) (by decide)).mp hu) (Nat.dvd_of_mod_eq_zero h0)
  refine (handPrefixes_grid ⟨U.val,ZMod.val_lt U⟩ ⟨c.val,ZMod.val_lt c⟩ hmod b).trans ?_
  apply card_le_card
  intro p hp
  obtain ⟨hp,hpR⟩ := mem_filter.mp hp
  have hpg := hc p (mem_filter.mp hp).1
  have he : (U * headOffset p + c).val = (U.val * headOffset p + c.val) % 9 := by
    rw [← ZMod.val_natCast 9, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  change (if b then 4 < _ else _ < 4) at hpR
  rw [← he] at hpR
  refine mem_filter.mpr ⟨hp,?_⟩
  cases b
  · exact decide_eq_false (hpg.1 (by exact hpR))
  · exact decide_eq_true (hpg.2 (by exact hpR))

/-- The proportion of all exact-weight words with a specified endpoint parity. -/
noncomputable def exactParityMass (σ : ℤ) (hσ : Odd σ) (b : Bool) (m k : ℕ) : ℝ := by
  classical
  exact (((paritySlice m k).filter
      (fun v => decide (Odd (parityEndpoint σ hσ v)) = b)).card : ℝ) / m.choose k

theorem exactParityMass_nonneg (σ : ℤ) (hσ : Odd σ) (b : Bool) (m k : ℕ) :
    0 ≤ exactParityMass σ hσ b m k := by unfold exactParityMass; positivity

theorem exactParityMass_le_one (σ : ℤ) (hσ : Odd σ) (b : Bool) (m k : ℕ) :
    exactParityMass σ hσ b m k ≤ 1 := by
  by_cases hk : k ≤ m
  · unfold exactParityMass
    apply (div_le_one (by exact_mod_cast Nat.choose_pos hk)).mpr
    have h := (card_filter_le (paritySlice m k)
      (fun v => decide (Odd (parityEndpoint σ hσ v)) = b)).trans_eq (card_paritySlice m k)
    exact_mod_cast h
  · simp [exactParityMass, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

theorem exactParityMass_complement (σ : ℤ) (hσ : Odd σ) {m k : ℕ} (hk : k ≤ m) :
    exactParityMass σ hσ true m k + exactParityMass σ hσ false m k = 1 := by
  classical
  have E (v : List Bool) :
      decide (Odd (parityEndpoint σ hσ v)) = false ↔
        ¬ decide (Odd (parityEndpoint σ hσ v)) = true := by cases decide (Odd (parityEndpoint σ hσ v)) <;> simp
  have h := card_filter_add_card_filter_not (s := paritySlice m k)
      (p := fun v => decide (Odd (parityEndpoint σ hσ v)) = true)
  have hE : (paritySlice m k).filter (fun v => decide (Odd (parityEndpoint σ hσ v)) = false) =
      (paritySlice m k).filter (fun v => ¬ decide (Odd (parityEndpoint σ hσ v)) = true) :=
    filter_congr fun v _ => E v
  unfold exactParityMass
  rw [hE, ← add_div, ← Nat.cast_add, h, card_paritySlice, div_self]
  exact_mod_cast (Nat.choose_pos hk).ne'

private theorem prefixFamily_count_le {σ : ℤ} (hσ : Odd σ) (b : Bool)
    {L J C : ℕ} {S V A : Finset (List Bool)} (hS : S ⊆ paritySlice L J)
    (hC : ∀ v ∈ V, C ≤ parityHeadCount σ hσ b S v)
    (hA : ∀ v ∈ V, ∀ p ∈ S, decide (Odd (parityEndpoint σ hσ (p++v))) = b → p++v ∈ A) :
    C * V.card ≤ A.card := by
  classical
  let appendSuffix (v : List Bool) : List Bool ↪ List Bool :=
    ⟨fun p => p++v, fun _ _ h => List.append_cancel_right h⟩
  let block : List Bool → Finset (List Bool) := fun v =>
    (S.filter (fun p => decide (Odd (parityEndpoint σ hσ (p++v))) = b)).map (appendSuffix v)
  have hd : (V : Set (List Bool)).PairwiseDisjoint block := by
    intro v hv w hw hvw
    change Disjoint (block v) (block w)
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hu
    obtain ⟨p',hp',he⟩ := mem_map.mp hu'
    have hL := (mem_paritySlice.mp (hS (mem_filter.mp hp).1)).1
    have hL' := (mem_paritySlice.mp (hS (mem_filter.mp hp').1)).1
    exact hvw (List.append_inj_right he (hL'.trans hL.symm)).symm
  have hsub : V.biUnion block ⊆ A := by
    intro u hu
    obtain ⟨v,hv,hu⟩ := mem_biUnion.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hu
    exact hA v hv p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  refine le_trans ?_ (card_le_card hsub)
  rw [card_biUnion hd]
  calc
    _ = ∑ v ∈ V, C := by simp [sum_const, mul_comm]
    _ ≤ _ := sum_le_sum fun v hv => (hC v hv).trans_eq (card_map _).symm

private theorem suffix_head_block_bound {σ : ℤ} (hσ : Odd σ) (b : Bool)
    {m k L J C : ℕ} {S : Finset (List Bool)}
    (hm : L ≤ m) (hk : J ≤ k) (hS : S ⊆ paritySlice L J)
    (hC : ∀ v ∈ paritySlice (m-L) (k-J), C ≤ parityHeadCount σ hσ b S v) :
    C * (m-L).choose (k-J) ≤
      ((paritySlice m k).filter
        (fun u => decide (Odd (parityEndpoint σ hσ u)) = b)).card := by
  rw [← card_paritySlice (m-L) (k-J)]
  apply prefixFamily_count_le hσ b hS hC
  intro v hv p hp hb
  obtain ⟨hL,hJ⟩ := mem_paritySlice.mp (hS hp)
  obtain ⟨hvL,hvJ⟩ := mem_paritySlice.mp hv
  exact mem_filter.mpr ⟨mem_paritySlice.mpr
    ⟨by rw [List.length_append, hL,hvL]; omega,
      by rw [oddCount_append,hJ,hvJ]; omega⟩, hb⟩

theorem hand_bound_exact_mass {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    (b : Bool) {m k : ℕ} (hk : k ≤ m) :
    4 * exactPrefixMass m k 2 6 ≤ exactParityMass σ hσ b m k := by
  by_cases h : 2 ≤ k ∧ 6 ≤ m-k
  · have hm : 8 ≤ m := by omega
    have hC := suffix_head_block_bound hσ b hm h.1
      (filter_subset _ _) (fun v _ => handPrefixes_parity hs hσ b v)
    unfold exactPrefixMass exactParityMass
    rw [show (if 2 ≤ k ∧ 6 ≤ m-k then ((m-2-6).choose (k-2) : ℝ) / m.choose k else 0) =
        ((m-8).choose (k-2) : ℝ) / m.choose k by
      simp [h.1,h.2,show m-2-6 = m-8 by omega]]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hC
  · simpa [exactPrefixMass,h] using exactParityMass_nonneg σ hσ b m k

private theorem bounded_liminf_limsup {f : ℕ → ℝ} (h0 : ∀ m, 0 ≤ f m) (h1 : ∀ m, f m ≤ 1) :
    liminf f atTop ≤ limsup f atTop :=
  liminf_le_limsup ⟨1, eventually_map.mpr (Eventually.of_forall h1)⟩ ⟨0, eventually_map.mpr (Eventually.of_forall h0)⟩

/-- The elementary limiting enclosure for every exact-weight sequence
approaching an interior density, at either sign. -/
theorem hand_bound_exact {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {k : ℕ → ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hk₀ : ∀ᶠ m in atTop, k m ≤ m)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 θ)) :
    4*θ^2*(1-θ)^6 ≤ liminf (fun m => exactParityMass σ hσ true m (k m)) atTop ∧
    liminf (fun m => exactParityMass σ hσ true m (k m)) atTop ≤
      limsup (fun m => exactParityMass σ hσ true m (k m)) atTop ∧
    limsup (fun m => exactParityMass σ hσ true m (k m)) atTop ≤ 1-4*θ^2*(1-θ)^6 := by
  have h := (exactPrefixMass_tendsto hθ hθ' hk₀ hk 2 6).const_mul 4
  rw [← mul_assoc] at h
  have h₀ m := exactParityMass_nonneg σ hσ true m (k m)
  have h₁ m := exactParityMass_le_one σ hσ true m (k m)
  refine ⟨?_, bounded_liminf_limsup h₀ h₁, ?_⟩
  · rw [← h.liminf_eq]
    apply liminf_le_liminf
    · exact hk₀.mono fun m hm => hand_bound_exact_mass hs hσ true hm
    · exact h.isBoundedUnder_ge
    · exact IsBoundedUnder.isCoboundedUnder_flip ⟨1, eventually_map.mpr (Eventually.of_forall h₁)⟩
  · have h' : Tendsto (fun m => 1-4*exactPrefixMass m (k m) 2 6) atTop
        (𝓝 (1-4*θ^2*(1-θ)^6)) := tendsto_const_nhds.sub h
    rw [← h'.limsup_eq]
    apply limsup_le_limsup
    · filter_upwards [hk₀] with m hm
      have hh := hand_bound_exact_mass hs hσ false hm
      have he := exactParityMass_complement σ hσ hm
      change _ ≤ 1-4*exactPrefixMass m (k m) 2 6
      linarith
    · exact IsBoundedUnder.isCoboundedUnder_flip ⟨0, eventually_map.mpr (Eventually.of_forall h₀)⟩
    · exact h'.isBoundedUnder_le

private theorem oddCount_take_mono (v : List Bool) {a b : ℕ} (hab : a ≤ b) :
    oddCount (v.take a) ≤ oddCount (v.take b) := by
  have h := List.take_append_drop a (v.take b)
  rw [List.take_take, min_eq_left hab] at h
  calc
    _ ≤ oddCount (v.take a ++ (v.take b).drop a) := by rw [oddCount_append]; omega
    _ = _ := congrArg oddCount h

private theorem headStop_diff (u : List Bool) {J a b : ℕ} (hab : a < b)
    (ha : oddCount (u.take a) = J) (hb : oddCount (u.take b) = J)
    (ht : u[a]? = some true) : False := by
  have hm := oddCount_take_mono u (show a+1 ≤ b by omega)
  rw [List.take_add_one, ht, oddCount_append, ha, hb] at hm
  change J+1 ≤ J at hm
  omega

/-- Truncate the distribution at a fixed number of zeros before the
`(J+1)`st one. The arc comparison is valid before any limiting argument. -/
theorem finite_headArc_enclosure {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    (b : Bool) {m k : ℕ} (J B : ℕ) (hm : J+B ≤ m) (hk : J+1 ≤ k) (hk₀ : k ≤ m) :
    (∑ n ∈ range B, exactPrefixMass m k (J+1) n *
      (headArcMinimum J (J+n) (m+1) : ℝ)) ≤ exactParityMass σ hσ b m k := by
  classical
  let A := (paritySlice m k).filter (fun p => decide (Odd (parityEndpoint σ hσ p)) = b)
  let block : ℕ → Finset (List Bool) := fun n =>
    A.filter (fun p => oddCount (p.take (J+n)) = J ∧ p[J+n]? = some true)
  let W := range B
  have hd : (W : Set ℕ).PairwiseDisjoint block := by
    intro a ha c hc hne
    change Disjoint (block a) (block c)
    rw [Finset.disjoint_left]
    intro u hu hv
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    rcases lt_or_gt_of_ne hne with h | h
    · exact headStop_diff u (by omega) hu'.1 hv'.1 hu'.2
    · exact headStop_diff u (by omega) hv'.1 hu'.1 hv'.2
  have hb (n : ℕ) (hn : n ∈ W) :
      headArcMinimum J (J+n) (m+1) * (m-(J+n+1)).choose (k-(J+1)) ≤ (block n).card := by
    have hn' : n < B := mem_range.mp hn
    let consTrue : List Bool ↪ List Bool := ⟨(true :: ·), by intro u v h; exact (List.cons.inj h).2⟩
    let V := (paritySlice (m-(J+n+1)) (k-(J+1))).map consTrue
    have hV : V.card = (m-(J+n+1)).choose (k-(J+1)) := by simp [V]
    rw [← hV]
    apply prefixFamily_count_le (L := J+n) (J := J) hσ b (S := paritySlice (J+n) J) Subset.rfl
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      have h := headArcMinimum_le_parityHeadCount hs hσ b (J := J) (L := J+n)
        (true::w) (by simp [oddCount, FirstReturn.ones])
      have hlen : J+n+(true::w).length+1 = m+1 := by
        rw [List.length_cons, (mem_paritySlice.mp hw).1]
        omega
      change _ ≤ parityHeadCount σ hσ b (paritySlice (J+n) J) (true::w)
      simpa only [hlen] using h
    · intro v hv p hp hpar
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      obtain ⟨hwL,hwJ⟩ := mem_paritySlice.mp hw
      obtain ⟨hpL,hpJ⟩ := mem_paritySlice.mp hp
      have htake : (p++true::w).take (J+n) = p := by
        rw [← hpL]
        simp
      have hget : (p++true::w)[J+n]? = some true := by
        rw [← hpL, List.getElem?_append_right (by omega)]
        simp
      have hlen : (p++true::w).length = m := by simp [hpL,hwL]; omega
      have hweight : oddCount (p++true::w) = k := by
        rw [oddCount_append,hpJ]
        change J + (1 + oddCount w) = k
        omega
      change p++true::w ∈ block n
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_paritySlice.mpr ⟨hlen,hweight⟩,hpar⟩,?_⟩
      exact ⟨by rw [htake,hpJ], hget⟩
  have hcounts : (∑ n ∈ W, headArcMinimum J (J+n) (m+1) *
      (m-(J+n+1)).choose (k-(J+1))) ≤ A.card := by
    refine (sum_le_sum hb).trans ?_
    rw [← card_biUnion hd]
    exact card_le_card (biUnion_subset.mpr fun n _ => filter_subset _ _)
  unfold exactParityMass
  change _ ≤ (A.card : ℝ) / m.choose k
  have hsums : (∑ n ∈ range B, exactPrefixMass m k (J+1) n *
      (headArcMinimum J (J+n) (m+1) : ℝ)) =
    (∑ n ∈ range B, (headArcMinimum J (J+n) (m+1) : ℝ) *
      (m-(J+n+1)).choose (k-(J+1))) / m.choose k := by
    rw [sum_div]
    apply sum_congr rfl
    intro n hn
    have hn' : n < B := mem_range.mp hn
    unfold exactPrefixMass
    rw [show m-(J+1)-n = m-(J+n+1) by omega]
    by_cases h : n ≤ m-k
    · simp only [hk,h,true_and,ite_true]
      ring
    · have hz : (m-(J+n+1)).choose (k-(J+1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hk,h,hz]
  rw [hsums]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcounts

private theorem headArcMinimum_eq_of_modEq {J L e e' : ℕ}
    (h : e % headPeriod J = e' % headPeriod J) :
    headArcMinimum J L e = headArcMinimum J L e' := by
  have hd : 3^(J-1) ∣ headPeriod J := dvd_mul_left _ _
  have h' := congrArg (fun n => n % 3^(J-1)) h
  simp only [Nat.mod_mod_of_dvd _ hd] at h'
  rw [← headArcMinimum_mod_halfPeriod J L e, ← headArcMinimum_mod_halfPeriod J L e', h']

private theorem parity_enclosure_of_truncations {f : Filter ℕ} [NeBot f]
    {X Y : ℕ → ℝ} {terms : ℕ → ℝ} {F : ℕ → ℕ → ℝ}
    (hX₀ : ∀ m, 0 ≤ X m) (hX₁ : ∀ m, X m ≤ 1)
    (hXY : ∀ᶠ m in f, X m + Y m = 1) (hS : Summable terms)
    (hF : ∀ B, Tendsto (F B) f (𝓝 (∑ n ∈ range B, terms n)))
    (hb : ∀ B, ∀ᶠ m in f, F B m ≤ X m ∧ F B m ≤ Y m) :
    (∑' n, terms n) ≤ liminf X f ∧ liminf X f ≤ limsup X f ∧
      limsup X f ≤ 1 - ∑' n, terms n := by
  have hb₀ : f.IsBoundedUnder (· ≥ ·) X := ⟨0,eventually_map.mpr (Eventually.of_forall hX₀)⟩
  have hb₁ : f.IsBoundedUnder (· ≤ ·) X := ⟨1,eventually_map.mpr (Eventually.of_forall hX₁)⟩
  have hl (B : ℕ) : ∑ n ∈ range B, terms n ≤ liminf X f := by
    rw [← (hF B).liminf_eq]
    exact liminf_le_liminf ((hb B).mono fun _ h => h.1) (hF B).isBoundedUnder_ge hb₁.isCoboundedUnder_flip
  have hu (B : ℕ) : limsup X f ≤ 1 - ∑ n ∈ range B, terms n := by
    have h := (tendsto_const_nhds.sub (hF B) :
      Tendsto (fun m => 1-F B m) f (𝓝 (1-∑ n ∈ range B, terms n)))
    rw [← h.limsup_eq]
    apply limsup_le_limsup _ hb₀.isCoboundedUnder_flip h.isBoundedUnder_le
    filter_upwards [hb B,hXY] with m hm hm'
    linarith [hm.2]
  refine ⟨le_of_tendsto hS.hasSum.tendsto_sum_nat (Eventually.of_forall hl),
    liminf_le_limsup hb₁ hb₀, ?_⟩
  exact ge_of_tendsto (tendsto_const_nhds.sub hS.hasSum.tendsto_sum_nat) (Eventually.of_forall hu)

/-- Exact negative-binomial limiting arc enclosure on any unbounded filter
of horizons in the specified residue class, for either sign. -/
theorem exact_headArc_limiting_enclosure {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {k : ℕ → ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hk₀ : ∀ᶠ m in atTop, k m ≤ m)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 θ))
    (J e : ℕ) {f : Filter ℕ} [NeBot f] (hf : f ≤ atTop)
    (he : ∀ᶠ m in f, (m+1) % headPeriod J = e % headPeriod J) :
    headArcLimit J e θ ≤ liminf (fun m => exactParityMass σ hσ true m (k m)) f ∧
    liminf (fun m => exactParityMass σ hσ true m (k m)) f ≤
      limsup (fun m => exactParityMass σ hσ true m (k m)) f ∧
    limsup (fun m => exactParityMass σ hσ true m (k m)) f ≤ 1-headArcLimit J e θ := by
  unfold headArcLimit
  apply parity_enclosure_of_truncations
    (Y := fun m => exactParityMass σ hσ false m (k m))
    (F := fun B m => ∑ n ∈ range B, exactPrefixMass m (k m) (J+1) n *
      (headArcMinimum J (J+n) e : ℝ))
  · exact fun m => exactParityMass_nonneg σ hσ true m (k m)
  · exact fun m => exactParityMass_le_one σ hσ true m (k m)
  · exact hf (hk₀.mono fun _ hm => exactParityMass_complement σ hσ hm)
  · exact headArcLimit_summable J e hθ hθ'
  · intro B
    apply tendsto_finsetSum
    intro n _
    exact ((exactPrefixMass_tendsto hθ hθ' hk₀ hk (J+1) n).mul_const _).mono_left hf
  · intro B
    filter_upwards [hf (eventually_ge_atTop (J+B)),
      hf (eventually_le_weight hθ hk (J+1)), hf hk₀, he] with m hm hk' hk'' hme
    simp only [← headArcMinimum_eq_of_modEq (L := J+_) hme]
    exact ⟨finite_headArc_enclosure hs hσ true J B hm hk' hk'',
      finite_headArc_enclosure hs hσ false J B hm hk' hk''⟩

/-- Lower cutoff in the ensemble with at least density `θ` of odd bits. -/
noncomputable def upperWeightCutoff (θ : ℝ) (m : ℕ) : ℕ := ⌈θ*m⌉₊

private theorem upperWeightCutoff_le {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) :
    upperWeightCutoff θ m ≤ m := by
  rw [upperWeightCutoff, Nat.ceil_le]
  simpa using mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg m)

private theorem cutoff_add_ratio_tendsto {θ : ℝ} (hθ : 0 ≤ θ) (r : ℕ) :
    Tendsto (fun m : ℕ => ((upperWeightCutoff θ m+r : ℕ) : ℝ)/m) atTop (𝓝 θ) := by
  have hceil (m : ℕ) : (upperWeightCutoff θ m : ℝ) < θ*m + 1 := by
    rw [upperWeightCutoff]
    exact Nat.ceil_lt_add_one (by positivity)
  have hhi := (tendsto_const_div_atTop_nhds_zero_nat ((r : ℝ)+1)).const_add θ
  convert tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_ using 1
  · simp
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [le_div_iff₀ hm', Nat.cast_add]
    have h := Nat.le_ceil (θ*(m : ℝ))
    unfold upperWeightCutoff
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne', Nat.cast_add]
    linarith [hceil m]

private theorem cutoff_add_le_eventually {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (r : ℕ) :
    ∀ᶠ m in atTop, upperWeightCutoff θ m + r ≤ m :=
  exactWeight_eventually_le hθ' (cutoff_add_ratio_tendsto hθ r)

private noncomputable def upperRange (θ : ℝ) (m : ℕ) :=
  range (m+1-upperWeightCutoff θ m)

private noncomputable def upperWeight (θ : ℝ) (m r : ℕ) : ℝ :=
  (m.choose (upperWeightCutoff θ m + r) : ℝ) /
    ∑ i ∈ upperRange θ m, (m.choose (upperWeightCutoff θ m + i) : ℝ)

private theorem upperWeight_nonneg (θ : ℝ) (m r : ℕ) : 0 ≤ upperWeight θ m r := by
  unfold upperWeight
  positivity

private theorem upperWeight_den_ge {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) :
    (m.choose (upperWeightCutoff θ m) : ℝ) ≤
      ∑ i ∈ upperRange θ m, (m.choose (upperWeightCutoff θ m + i) : ℝ) := by
  simpa only [add_zero] using single_le_sum
    (f := fun i => (m.choose (upperWeightCutoff θ m + i) : ℝ))
    (fun i _ => Nat.cast_nonneg _)
    (show 0 ∈ upperRange θ m by
      unfold upperRange
      apply mem_range.mpr
      have := upperWeightCutoff_le hθ m
      omega)

private theorem upperWeight_sum {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) :
    ∑ i ∈ upperRange θ m, upperWeight θ m i = 1 := by
  have h : (0 : ℝ) < m.choose (upperWeightCutoff θ m) := by
    exact_mod_cast Nat.choose_pos (upperWeightCutoff_le hθ m)
  unfold upperWeight
  rw [← sum_div, div_self (ne_of_gt (h.trans_le (upperWeight_den_ge hθ m)))]

private theorem upper_choose_geometric {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1)
    (m r : ℕ) :
    (m.choose (upperWeightCutoff θ m+r) : ℝ) ≤
      m.choose (upperWeightCutoff θ m) * ((1-θ)/θ)^r := by
  let u := upperWeightCutoff θ m
  have hθ₀ : 0 < θ := by linarith
  have hρ : 0 ≤ (1-θ)/θ := by positivity
  change (m.choose (u+r) : ℝ) ≤ _
  induction r with
  | zero => simp [u]
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hρ)
    by_cases hk : u+r ≤ m
    · have hk' : θ*(m : ℝ) ≤ (u+r : ℕ) := by
        dsimp [u,upperWeightCutoff]
        push_cast
        exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hh : ((m-(u+r) : ℕ) : ℝ) ≤ ((1-θ)/θ)*((u+r : ℕ)+1 : ℝ) := by
        rw [Nat.cast_sub hk, div_mul_eq_mul_div, le_div_iff₀ hθ₀]
        push_cast at hk' ⊢
        nlinarith
      have he : (m.choose ((u+r)+1) : ℝ) * ((u+r : ℕ)+1 : ℝ) =
          m.choose (u+r) * (m-(u+r) : ℕ) := by
        exact_mod_cast Nat.choose_succ_right_eq m (u+r)
      have h := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ m.choose (u+r) by positivity)
      rw [← he, ← mul_assoc] at h
      exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < ((u+r : ℕ)+1 : ℝ))).mp h
    · rw [show m.choose (u+(r+1)) = 0 from Nat.choose_eq_zero_of_lt (by omega)]
      positivity

private theorem upperWeight_le_geometric {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1) (m r : ℕ) :
    upperWeight θ m r ≤ ((1-θ)/θ)^r := by
  have hh : (0 : ℝ) < m.choose (upperWeightCutoff θ m) := by
    exact_mod_cast Nat.choose_pos (upperWeightCutoff_le hθ'.le m)
  unfold upperWeight
  apply (div_le_iff₀ (hh.trans_le (upperWeight_den_ge hθ'.le m))).mpr
  rw [mul_comm]
  have hθ₀ : 0 < θ := by linarith
  exact (upper_choose_geometric hθ hθ' m r).trans
    (mul_le_mul_of_nonneg_right (upperWeight_den_ge hθ'.le m) (by positivity))

private noncomputable def upperAverage (θ : ℝ) (m : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ r ∈ upperRange θ m, upperWeight θ m r * F (upperWeightCutoff θ m + r)

private theorem upperAverage_nonneg (θ : ℝ) (m : ℕ) (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) :
    0 ≤ upperAverage θ m F :=
  sum_nonneg fun r _ => mul_nonneg (upperWeight_nonneg θ m r) (hF _)

private theorem upperAverage_mono (θ : ℝ) (m : ℕ) (F G : ℕ → ℝ)
    (h : ∀ k, upperWeightCutoff θ m ≤ k → k ≤ m → F k ≤ G k) :
    upperAverage θ m F ≤ upperAverage θ m G := by
  apply sum_le_sum
  intro r hr
  have hr' := mem_range.mp hr
  apply mul_le_mul_of_nonneg_left _ (upperWeight_nonneg θ m r)
  exact h _ (by omega) (by omega)

private theorem upperAverage_tendsto {θ c : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1)
    (F : ℕ → ℕ → ℝ) (h₀ : ∀ m k, 0 ≤ F m k) (h₁ : ∀ m k, F m k ≤ 1)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hF : ∀ r : ℕ, Tendsto (fun m => F m (upperWeightCutoff θ m+r)) atTop (𝓝 c)) :
    Tendsto (fun m => upperAverage θ m (F m)) atTop (𝓝 c) := by
  let ρ := (1-θ)/θ
  have hθ₀ : 0 < θ := by linarith
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := by apply (div_lt_one hθ₀).mpr; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : Tendsto (fun R : ℕ => ρ^R*(1-ρ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const ((1-ρ)⁻¹)
  obtain ⟨R,hR⟩ := (hp.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  have heach : ∀ᶠ m in atTop, ∀ r ∈ range R,
      |F m (upperWeightCutoff θ m+r)-c| < ε/2 := by
    rw [eventually_all_finset]
    intro r _
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hF r) (ε/2) (by positivity))
  filter_upwards [heach] with m hm
  rw [Real.dist_eq, upperAverage]
  let T := upperRange θ m
  let W := upperWeight θ m
  let G : ℕ → ℝ := fun r => if R ≤ r then ρ^r else 0
  have hG : HasSum G (ρ^R*(1-ρ)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one hρ₀ hρ₁).mul_left (ρ^R)
    have h' : HasSum (fun n => G (n+R)) (ρ^R*(1-ρ)⁻¹) := by
      convert h using 1
      ext n
      simp [G, pow_add, mul_comm]
    convert HasSum.sum_range_add h' using 1
    simp [G, show ∑ n ∈ range R, G n = 0 from sum_eq_zero fun n hn => by
      simp [G, Nat.not_le.mpr (mem_range.mp hn)]]
  have hnorm : (∑ r ∈ T, W r * F m (upperWeightCutoff θ m+r)) - c =
      ∑ r ∈ T, W r * (F m (upperWeightCutoff θ m+r)-c) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, upperWeight_sum hθ'.le, one_mul]
  rw [hnorm]
  calc
    _ ≤ ∑ r ∈ T, |W r * (F m (upperWeightCutoff θ m+r)-c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ T, (W r*(ε/2)+G r) := by
      apply sum_le_sum
      intro r _
      have hw := upperWeight_nonneg θ m r
      have he₀ : 0 ≤ W r*(ε/2) := by positivity
      rw [abs_mul, abs_of_nonneg hw]
      by_cases hr : r < R
      · simp only [G, Nat.not_le.mpr hr, ite_false, add_zero]
        exact mul_le_mul_of_nonneg_left (hm r (mem_range.mpr hr)).le hw
      · have he₁ : |F m (upperWeightCutoff θ m+r)-c| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [h₀ m (upperWeightCutoff θ m+r),h₁ m (upperWeightCutoff θ m+r)]
        simp only [G, Nat.le_of_not_gt hr, ite_true]
        calc
          _ ≤ W r*1 := mul_le_mul_of_nonneg_left he₁ hw
          _ ≤ _ := by rw [mul_one]; linarith [upperWeight_le_geometric hθ hθ' m r]
    _ = ε/2 + ∑ r ∈ T, G r := by rw [sum_add_distrib, ← sum_mul, upperWeight_sum hθ'.le, one_mul]
    _ ≤ ε/2 + ρ^R*(1-ρ)⁻¹ := by
      rw [← hG.tsum_eq]
      exact add_le_add_right (hG.summable.sum_le_tsum T (fun r _ => by
        dsimp [G]; split <;> positivity)) _
    _ < ε := by linarith

private theorem choose_add_le_choose_add {m k a : ℕ} (hk : k ≤ m) :
    m.choose k ≤ (m+a).choose (k+a) := by
  rw [← Nat.choose_symm hk, ← Nat.choose_symm (show k+a ≤ m+a by omega),
    show m+a-(k+a) = m-k by omega]
  exact Nat.choose_le_choose _ (by omega)

private theorem exactPrefixMass_nonneg (m k a b : ℕ) : 0 ≤ exactPrefixMass m k a b := by
  unfold exactPrefixMass
  split <;> positivity

private theorem exactPrefixMass_le_one (m k a b : ℕ) : exactPrefixMass m k a b ≤ 1 := by
  by_cases hk : k ≤ m
  · unfold exactPrefixMass
    split
    next h =>
      apply (div_le_one (by exact_mod_cast Nat.choose_pos hk)).mpr
      have hh := choose_add_le_choose_add (a := a) (show k-a ≤ m-a by omega)
      rw [show m-a+a = m by omega, show k-a+a = k by omega] at hh
      exact_mod_cast (Nat.choose_le_choose (k-a) (show m-a-b ≤ m-a by omega)).trans hh
    next _ => norm_num
  · simp [exactPrefixMass, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- A specified prefix under the uniform upper-weight ensemble. -/
noncomputable def upperPrefixMass (θ : ℝ) (m a b : ℕ) : ℝ :=
  upperAverage θ m (fun k => exactPrefixMass m k a b)

theorem upperPrefixMass_tendsto {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1) (a b : ℕ) :
    Tendsto (fun m => upperPrefixMass θ m a b) atTop (𝓝 (θ^a*(1-θ)^b)) := by
  have hθ₀ : 0 < θ := by linarith
  apply upperAverage_tendsto hθ hθ' _ (fun m k => exactPrefixMass_nonneg m k a b)
    (fun m k => exactPrefixMass_le_one m k a b) (by positivity)
  · calc
      _ ≤ 1*(1-θ)^b := mul_le_mul_of_nonneg_right (pow_le_one₀ hθ₀.le hθ'.le) (by positivity)
      _ ≤ 1 := by rw [one_mul]; exact pow_le_one₀ (by positivity) (by linarith)
  · intro r
    exact exactPrefixMass_tendsto hθ₀ hθ' (cutoff_add_le_eventually hθ₀.le hθ' r)
      (cutoff_add_ratio_tendsto hθ₀.le r) a b

/-- Endpoint parity proportion under the uniform upper-weight ensemble. -/
noncomputable def upperParityMass (σ : ℤ) (hσ : Odd σ) (b : Bool) (θ : ℝ) (m : ℕ) : ℝ :=
  upperAverage θ m (exactParityMass σ hσ b m)

theorem upperParityMass_nonneg (σ : ℤ) (hσ : Odd σ) (b : Bool) (θ : ℝ) (m : ℕ) :
    0 ≤ upperParityMass σ hσ b θ m :=
  upperAverage_nonneg _ _ _ fun k => exactParityMass_nonneg σ hσ b m k

theorem upperParityMass_le_one (σ : ℤ) (hσ : Odd σ) (b : Bool) {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) :
    upperParityMass σ hσ b θ m ≤ 1 := by
  change upperAverage _ _ _ ≤ _
  rw [← upperWeight_sum hθ m]
  exact sum_le_sum fun r _ => (mul_le_mul_of_nonneg_left
    (exactParityMass_le_one σ hσ b m (upperWeightCutoff θ m+r))
    (upperWeight_nonneg θ m r)).trans_eq (mul_one _)

theorem upperParityMass_complement (σ : ℤ) (hσ : Odd σ) {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) :
    upperParityMass σ hσ true θ m + upperParityMass σ hσ false θ m = 1 := by
  unfold upperParityMass upperAverage
  rw [← sum_add_distrib, ← upperWeight_sum hθ m]
  apply sum_congr rfl
  intro r hr
  rw [← mul_add, exactParityMass_complement σ hσ (by have := mem_range.mp hr; omega), mul_one]

theorem hand_bound_upper_mass {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    (b : Bool) (θ : ℝ) (m : ℕ) :
    4 * upperPrefixMass θ m 2 6 ≤ upperParityMass σ hσ b θ m := by
  change _ ≤ upperAverage _ _ _
  rw [show 4*upperPrefixMass θ m 2 6 =
      upperAverage θ m (fun k => 4*exactPrefixMass m k 2 6) by
    simp only [upperPrefixMass, upperAverage, mul_sum]; apply sum_congr rfl; intros; ring]
  exact upperAverage_mono _ _ _ _ fun _ _ hk => hand_bound_exact_mass hs hσ b hk

/-- The elementary limiting enclosure in the upper-weight ensemble. -/
theorem hand_bound_upper {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1) :
    4*θ^2*(1-θ)^6 ≤ liminf (upperParityMass σ hσ true θ) atTop ∧
    liminf (upperParityMass σ hσ true θ) atTop ≤ limsup (upperParityMass σ hσ true θ) atTop ∧
    limsup (upperParityMass σ hσ true θ) atTop ≤ 1-4*θ^2*(1-θ)^6 := by
  have h := (upperPrefixMass_tendsto hθ hθ' 2 6).const_mul 4
  rw [← mul_assoc] at h
  have h₀ := upperParityMass_nonneg σ hσ true θ
  have h₁ := upperParityMass_le_one σ hσ true hθ'.le
  refine ⟨?_, bounded_liminf_limsup h₀ h₁, ?_⟩
  · rw [← h.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (hand_bound_upper_mass hs hσ true θ))
      h.isBoundedUnder_ge
      (IsBoundedUnder.isCoboundedUnder_flip ⟨1, eventually_map.mpr (Eventually.of_forall h₁)⟩)
  · have h' : Tendsto (fun m => 1-4*upperPrefixMass θ m 2 6) atTop
        (𝓝 (1-4*θ^2*(1-θ)^6)) := tendsto_const_nhds.sub h
    rw [← h'.limsup_eq]
    apply limsup_le_limsup
    · exact Eventually.of_forall fun m => by
        change _ ≤ 1-4*upperPrefixMass θ m 2 6
        linarith [hand_bound_upper_mass hs hσ false θ m, upperParityMass_complement σ hσ hθ'.le m]
    · exact IsBoundedUnder.isCoboundedUnder_flip ⟨0, eventually_map.mpr (Eventually.of_forall h₀)⟩
    · exact h'.isBoundedUnder_le

private theorem finite_upper_headArc_enclosure {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    (b : Bool) (θ : ℝ) (m J B : ℕ) (hm : J+B ≤ m) (hk : J+1 ≤ upperWeightCutoff θ m) :
    (∑ n ∈ range B, upperPrefixMass θ m (J+1) n *
      (headArcMinimum J (J+n) (m+1) : ℝ)) ≤ upperParityMass σ hσ b θ m := by
  unfold upperPrefixMass upperParityMass
  rw [show (∑ n ∈ range B, upperAverage θ m (fun k => exactPrefixMass m k (J+1) n) *
      (headArcMinimum J (J+n) (m+1) : ℝ)) =
    upperAverage θ m (fun k => ∑ n ∈ range B, exactPrefixMass m k (J+1) n *
      (headArcMinimum J (J+n) (m+1) : ℝ)) by
    simp only [upperAverage, sum_mul, mul_sum, mul_assoc]
    exact sum_comm]
  exact upperAverage_mono _ _ _ _ fun _ he hk₀ =>
    finite_headArc_enclosure hs hσ b J B hm (hk.trans he) hk₀

/-- Exact negative-binomial limiting arc enclosure in the upper-weight
ensemble on any unbounded filter in the specified residue class. -/
theorem upper_headArc_limiting_enclosure {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {θ : ℝ} (hθ : 1/2 < θ) (hθ' : θ < 1)
    (J e : ℕ) {f : Filter ℕ} [NeBot f] (hf : f ≤ atTop)
    (he : ∀ᶠ m in f, (m+1) % headPeriod J = e % headPeriod J) :
    headArcLimit J e θ ≤ liminf (upperParityMass σ hσ true θ) f ∧
    liminf (upperParityMass σ hσ true θ) f ≤ limsup (upperParityMass σ hσ true θ) f ∧
    limsup (upperParityMass σ hσ true θ) f ≤ 1-headArcLimit J e θ := by
  have hθ₀ : 0 < θ := by linarith
  have hw : ∀ᶠ m in atTop, J+1 ≤ upperWeightCutoff θ m := by
    simpa using eventually_le_weight hθ₀ (cutoff_add_ratio_tendsto hθ₀.le 0) (J+1)
  unfold headArcLimit
  apply parity_enclosure_of_truncations
    (Y := upperParityMass σ hσ false θ)
    (F := fun B m => ∑ n ∈ range B, upperPrefixMass θ m (J+1) n *
      (headArcMinimum J (J+n) e : ℝ))
  · exact upperParityMass_nonneg σ hσ true θ
  · exact upperParityMass_le_one σ hσ true hθ'.le
  · exact Eventually.of_forall (upperParityMass_complement σ hσ hθ'.le)
  · exact headArcLimit_summable J e hθ₀ hθ'
  · intro B
    apply tendsto_finsetSum
    intro n _
    exact ((upperPrefixMass_tendsto hθ hθ' (J+1) n).mul_const _).mono_left hf
  · intro B
    filter_upwards [hf (eventually_ge_atTop (J+B)), hf hw, he] with m hm hk hme
    simp only [← headArcMinimum_eq_of_modEq (L := J+_) hme]
    exact ⟨finite_upper_headArc_enclosure hs hσ true θ m J B hm hk,
      finite_upper_headArc_enclosure hs hσ false θ m J B hm hk⟩

/-- Partition a positive-weight slice according to its final bit. -/
theorem sum_paritySlice_succ {R : Type*} [AddCommMonoid R] (L j : ℕ)
    (f : List Bool → R) :
    (∑ p ∈ paritySlice (L+1) (j+1), f p) =
      (∑ p ∈ paritySlice L (j+1), f (p++[false])) +
      (∑ p ∈ paritySlice L j, f (p++[true])) := by
  simp only [paritySlice, sum_union (disjoint_snoc _ _), sum_map, snocBit_apply]

/-- Appending a final zero preserves the zero-weight slice. -/
theorem sum_paritySlice_succ_zero {R : Type*} [AddCommMonoid R] (L : ℕ)
    (f : List Bool → R) :
    (∑ p ∈ paritySlice (L+1) 0, f p) =
      ∑ p ∈ paritySlice L 0, f (p++[false]) := by
  simp only [paritySlice, sum_map, snocBit_apply]

end Collatz.PrescribedContinuations
