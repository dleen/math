import Mathlib

/-!
# sl2-strings of weight spaces (Paper 29, Lemma 2.1)

Paper 29 (`preprints/29-two-level-weight-structure-bzsv/paper.tex`), Lemma 2.1:
in a finite-dimensional module, for a simple root `a`, the lowering map
`f : V_μ → V_{μ-a}` and the reverse raising map `e : V_{μ-a} → V_μ` both have
rank `min (dim V_μ) (dim V_{μ-a})`.

We work with an abstract *string*: a family of subspaces `W j` (`j : ℤ`), with
`E : W j → W (j+1)`, `F : W j → W (j-1)` and `[E, F] = m + 2j` on `W j`, only
finitely many `W j` nonzero, over a field of characteristic zero.  This is
exactly the restriction of a finite-dimensional module to the coset
`μ + ℤ a` and to the simple-root sl2.  No semisimplicity (Weyl's theorem)
is assumed or used: the proofs are by the explicit commutator identity
`F E^(n+1) = E^(n+1) F - (n+1)(λ+n) E^n` and induction along the string.
-/

namespace Langlands.TwoLevelWeightBZSV

open Module Submodule

/-- An sl2-string of subspaces with finitely many nonzero members. -/
structure SlTwoString (k M : Type*) [Field k] [AddCommGroup M] [Module k M] where
  E : Module.End k M
  F : Module.End k M
  W : ℤ → Submodule k M
  m : ℤ
  E_mem : ∀ {j : ℤ} {x : M}, x ∈ W j → E x ∈ W (j + 1)
  F_mem : ∀ {j : ℤ} {x : M}, x ∈ W j → F x ∈ W (j - 1)
  comm : ∀ {j : ℤ} {x : M}, x ∈ W j → E (F x) - F (E x) = ((m + 2 * j : ℤ) : k) • x
  finite : {j : ℤ | W j ≠ ⊥}.Finite

namespace SlTwoString

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
variable (S : SlTwoString k M)

theorem end_pow_succ_apply (g : Module.End k M) (n : ℕ) (x : M) :
    (g ^ (n + 1)) x = g ((g ^ n) x) := by
  rw [pow_succ']; rfl

theorem pow_mem {j : ℤ} {x : M} (hx : x ∈ S.W j) (n : ℕ) :
    (S.E ^ n) x ∈ S.W (j + n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [end_pow_succ_apply]
    have := S.E_mem ih
    rwa [show j + (n : ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The basic commutator identity `F E^(n+1) = E^(n+1) F - (n+1)(λ+n) E^n`
on a vector of weight `λ = m + 2j`. -/
theorem F_E_pow {j : ℤ} {x : M} (hx : x ∈ S.W j) (n : ℕ) :
    S.F ((S.E ^ (n + 1)) x) =
      (S.E ^ (n + 1)) (S.F x) - ((((n + 1 : ℕ) : ℤ) * (S.m + 2 * j + n) : ℤ) : k) •
        (S.E ^ n) x := by
  induction n with
  | zero =>
    have h := S.comm hx
    simp only [pow_one, pow_zero, one_apply_eq_self, zero_add, Nat.cast_one,
      one_mul, Nat.cast_zero, add_zero]
    rw [← h]; abel
  | succ n ih =>
    have hy := S.pow_mem hx (n + 1)
    have key := S.comm hy
    have h2 : S.F (S.E ((S.E ^ (n + 1)) x)) =
        S.E (S.F ((S.E ^ (n + 1)) x)) -
          ((S.m + 2 * (j + ((n + 1 : ℕ) : ℤ)) : ℤ) : k) • (S.E ^ (n + 1)) x := by
      rw [← key]; abel
    rw [end_pow_succ_apply S.E (n + 1), h2, ih, map_sub, map_smul,
      ← end_pow_succ_apply, ← end_pow_succ_apply, sub_sub, ← add_smul]
    congr 2
    push_cast; ring

theorem exists_bot_above : ∃ B : ℤ, ∀ j, B < j → S.W j = ⊥ := by
  obtain ⟨B, hB⟩ := S.finite.bddAbove
  refine ⟨B, fun j hj => ?_⟩
  by_contra h
  exact absurd (hB h) (not_le.mpr hj)

theorem exists_bot_below : ∃ B : ℤ, ∀ j, j < B → S.W j = ⊥ := by
  obtain ⟨B, hB⟩ := S.finite.bddBelow
  refine ⟨B, fun j hj => ?_⟩
  by_contra h
  exact absurd (hB h) (not_le.mpr hj)

/-- The string obtained by exchanging the roles of `E` and `F`
(the Chevalley involution of sl2), reindexing `j ↦ -j`. -/
def swap : SlTwoString k M where
  E := S.F
  F := S.E
  W := fun j => S.W (-j)
  m := -S.m
  E_mem := by
    intro j x hx
    have := S.F_mem hx
    rwa [show -j - 1 = -(j + 1) by ring] at this
  F_mem := by
    intro j x hx
    have := S.E_mem hx
    rwa [show -j + 1 = -(j - 1) by ring] at this
  comm := by
    intro j x hx
    have h := S.comm hx
    have : S.F (S.E x) - S.E (S.F x) = -(((S.m + 2 * -j : ℤ) : k) • x) := by
      rw [← h]; abel
    rw [this, ← neg_smul]
    congr 1
    push_cast; ring
  finite := by
    have := S.finite.preimage (f := fun j : ℤ => -j) (fun a _ b _ h => neg_injective h)
    simpa using this

@[simp] theorem swap_E : S.swap.E = S.F := rfl
@[simp] theorem swap_F : S.swap.F = S.E := rfl
@[simp] theorem swap_W (j : ℤ) : S.swap.W j = S.W (-j) := rfl
@[simp] theorem swap_m : S.swap.m = -S.m := rfl

/-- Finrank of the image of a subspace under a map injective on it. -/
theorem finrank_map_of_injOn {g : Module.End k M} {P : Submodule k M}
    (h : ∀ x ∈ P, g x = 0 → x = 0) : finrank k (P.map g) = finrank k P := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact Subtype.ext (h x.1 x.2 (by simpa using hx))

theorem map_le_of_mem {g : Module.End k M} {P Q : Submodule k M} (h : ∀ x ∈ P, g x ∈ Q) :
    P.map g ≤ Q := by
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

variable [CharZero k]

/-- **Injectivity of lowering at positive weight.**  If `x` has weight
`λ = m + 2j ≥ 1` and `F x = 0`, then `x = 0`. -/
theorem eq_zero_of_F_eq_zero {j : ℤ} {x : M} (hx : x ∈ S.W j) (hpos : 1 ≤ S.m + 2 * j)
    (hF : S.F x = 0) : x = 0 := by
  obtain ⟨B, hB⟩ := S.exists_bot_above
  have hex : ∃ n : ℕ, (S.E ^ n) x = 0 := by
    refine ⟨(B - j + 1).toNat, ?_⟩
    have hmem := S.pow_mem hx (B - j + 1).toNat
    rw [hB _ (by omega)] at hmem
    exact (Submodule.mem_bot k).mp hmem
  classical
  have hspec : (S.E ^ Nat.find hex) x = 0 := Nat.find_spec hex
  by_cases h0 : Nat.find hex = 0
  · rw [h0] at hspec; simpa using hspec
  · exfalso
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hEn : (S.E ^ (n + 1)) x = 0 := by rw [hn] at hspec; exact hspec
    have hid := S.F_E_pow hx n
    rw [hEn, map_zero, hF, map_zero, zero_sub, eq_comm, neg_eq_zero] at hid
    have hc : ((((n + 1 : ℕ) : ℤ) * (S.m + 2 * j + n) : ℤ) : k) ≠ 0 := by
      have : (((n + 1 : ℕ) : ℤ) * (S.m + 2 * j + n) : ℤ) ≠ 0 := by
        apply mul_ne_zero
        · omega
        · omega
      exact_mod_cast this
    have hEn0 : (S.E ^ n) x = 0 := (smul_eq_zero.mp hid).resolve_left hc
    have : Nat.find hex ≤ n := Nat.find_min' hex hEn0
    omega

/-- **Raising into the lowering kernel.**  If `x` has weight `λ = m + 2j`,
`λ + n + 1 ≤ 0` and `F (E^(n+1) x) = 0`, then already `E^n x = 0`. -/
theorem E_pow_eq_zero_of_F {j : ℤ} {x : M} (hx : x ∈ S.W j) (n : ℕ)
    (hneg : S.m + 2 * j + n + 1 ≤ 0) (hF : S.F ((S.E ^ (n + 1)) x) = 0) :
    (S.E ^ n) x = 0 := by
  obtain ⟨B, hB⟩ := S.exists_bot_below
  suffices H : ∀ d : ℕ, ∀ j : ℤ, j < B + d → ∀ (n : ℕ) (x : M), x ∈ S.W j →
      S.m + 2 * j + n + 1 ≤ 0 → S.F ((S.E ^ (n + 1)) x) = 0 → (S.E ^ n) x = 0 by
    exact H (j - B + 1).toNat j (by omega) n x hx hneg hF
  intro d
  induction d with
  | zero =>
    intro j hj n x hx _ _
    rw [hB j (by omega)] at hx
    rw [(Submodule.mem_bot k).mp hx, map_zero]
  | succ d ih =>
    intro j hj n x hx hneg hF
    have hid := S.F_E_pow hx n
    rw [hF, eq_comm, sub_eq_zero] at hid
    have hFx := S.F_mem hx
    have hstep : S.F ((S.E ^ (n + 1 + 1)) (S.F x)) = 0 := by
      rw [end_pow_succ_apply S.E (n + 1), hid, map_smul, ← end_pow_succ_apply, map_smul, hF,
        smul_zero]
    have hrec := ih (j - 1) (by push_cast at hj ⊢; omega) (n + 1) (S.F x) hFx
      (by push_cast; omega) hstep
    rw [hrec, eq_comm] at hid
    have hc : ((((n + 1 : ℕ) : ℤ) * (S.m + 2 * j + n) : ℤ) : k) ≠ 0 := by
      have : (((n + 1 : ℕ) : ℤ) * (S.m + 2 * j + n) : ℤ) ≠ 0 := by
        apply mul_ne_zero
        · omega
        · omega
      exact_mod_cast this
    exact (smul_eq_zero.mp hid).resolve_left hc

/-- **Injectivity of raising at negative weight.** -/
theorem eq_zero_of_E_eq_zero {j : ℤ} {x : M} (hx : x ∈ S.W j) (hneg : S.m + 2 * j ≤ -1)
    (hE : S.E x = 0) : x = 0 :=
  S.swap.eq_zero_of_F_eq_zero (j := -j) (by simpa using hx) (by simp; omega) hE

/-- `F ∘ E` is injective on a weight space of weight `λ ≤ -1`. -/
theorem eq_zero_of_F_E {j : ℤ} {x : M} (hx : x ∈ S.W j) (hneg : S.m + 2 * j + 1 ≤ 0)
    (h : S.F (S.E x) = 0) : x = 0 := by
  have := S.E_pow_eq_zero_of_F hx 0 (by simpa using hneg) (by simpa using h)
  simpa using this

/-- `E ∘ F` is injective on a weight space of weight `λ ≥ 1`. -/
theorem eq_zero_of_E_F {j : ℤ} {x : M} (hx : x ∈ S.W j) (hpos : 1 ≤ S.m + 2 * j)
    (h : S.E (S.F x) = 0) : x = 0 :=
  S.swap.eq_zero_of_F_E (j := -j) (by simpa using hx) (by simp; omega) h

/-- **Edge symmetry (raising ⇒ lowering).**  If `E` is nonzero on `W j`, then
`F` is nonzero on `W (j+1)`. -/
theorem exists_F_ne_zero {j : ℤ} {x : M} (hx : x ∈ S.W j) (hE : S.E x ≠ 0) :
    ∃ y ∈ S.W (j + 1), S.F y ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hy := S.E_mem hx
  have hFy := hcon _ hy
  rcases le_or_gt 1 (S.m + 2 * (j + 1)) with hpos | hneg
  · exact hE (S.eq_zero_of_F_eq_zero hy hpos hFy)
  · exact hE (by rw [S.eq_zero_of_F_E hx (by omega) hFy, map_zero])

/-- **Edge symmetry (lowering ⇒ raising).** -/
theorem exists_E_ne_zero {j : ℤ} {y : M} (hy : y ∈ S.W (j + 1)) (hF : S.F y ≠ 0) :
    ∃ x ∈ S.W j, S.E x ≠ 0 := by
  obtain ⟨z, hz, hz0⟩ := S.swap.exists_F_ne_zero (j := -(j + 1)) (x := y)
    (by simpa using hy) hF
  refine ⟨z, ?_, hz0⟩
  simpa [show -(-(j + 1) + 1) = j by ring] using hz

variable [FiniteDimensional k M]

/-- **Lemma 2.1 of Paper 29 (lowering rank).**
`rank (F : W (j+1) → W j) = min (dim W (j+1)) (dim W j)`. -/
theorem finrank_map_F (j : ℤ) :
    finrank k ((S.W (j + 1)).map S.F) = min (finrank k (S.W (j + 1))) (finrank k (S.W j)) := by
  have hFle : (S.W (j + 1)).map S.F ≤ S.W j :=
    map_le_of_mem fun x hx => by simpa using S.F_mem hx
  rcases le_or_gt 1 (S.m + 2 * (j + 1)) with hpos | hneg
  · have hinj : finrank k ((S.W (j + 1)).map S.F) = finrank k (S.W (j + 1)) :=
      finrank_map_of_injOn fun x hx h => S.eq_zero_of_F_eq_zero hx hpos h
    have hle : finrank k (S.W (j + 1)) ≤ finrank k (S.W j) :=
      hinj ▸ Submodule.finrank_mono hFle
    rw [hinj, min_eq_left hle]
  · have hFE : finrank k ((S.W j).map (S.F ∘ₗ S.E)) = finrank k (S.W j) :=
      finrank_map_of_injOn fun x hx h => S.eq_zero_of_F_E hx (by omega) h
    have hEle : (S.W j).map S.E ≤ S.W (j + 1) := map_le_of_mem fun x hx => S.E_mem hx
    have h1 : finrank k (S.W j) ≤ finrank k ((S.W (j + 1)).map S.F) := by
      rw [← hFE, Submodule.map_comp]
      exact Submodule.finrank_mono (Submodule.map_mono hEle)
    have hEinj : finrank k ((S.W j).map S.E) = finrank k (S.W j) :=
      finrank_map_of_injOn fun x hx h => S.eq_zero_of_E_eq_zero hx (by omega) h
    have hle : finrank k (S.W j) ≤ finrank k (S.W (j + 1)) :=
      hEinj ▸ Submodule.finrank_mono hEle
    rw [min_eq_right hle]
    exact le_antisymm (Submodule.finrank_mono hFle) h1

/-- **Lemma 2.1 of Paper 29 (reverse raising rank).**
`rank (E : W j → W (j+1)) = min (dim W (j+1)) (dim W j)`. -/
theorem finrank_map_E (j : ℤ) :
    finrank k ((S.W j).map S.E) = min (finrank k (S.W (j + 1))) (finrank k (S.W j)) := by
  have hEle : (S.W j).map S.E ≤ S.W (j + 1) := map_le_of_mem fun x hx => S.E_mem hx
  have hFle : (S.W (j + 1)).map S.F ≤ S.W j :=
    map_le_of_mem fun x hx => by simpa using S.F_mem hx
  rcases le_or_gt 1 (S.m + 2 * (j + 1)) with hpos | hneg
  · have hEF : finrank k ((S.W (j + 1)).map (S.E ∘ₗ S.F)) = finrank k (S.W (j + 1)) :=
      finrank_map_of_injOn fun x hx h => S.eq_zero_of_E_F hx hpos h
    have h1 : finrank k (S.W (j + 1)) ≤ finrank k ((S.W j).map S.E) := by
      rw [← hEF, Submodule.map_comp]
      exact Submodule.finrank_mono (Submodule.map_mono hFle)
    have hFinj : finrank k ((S.W (j + 1)).map S.F) = finrank k (S.W (j + 1)) :=
      finrank_map_of_injOn fun x hx h => S.eq_zero_of_F_eq_zero hx hpos h
    have hle : finrank k (S.W (j + 1)) ≤ finrank k (S.W j) :=
      hFinj ▸ Submodule.finrank_mono hFle
    rw [min_eq_left hle]
    exact le_antisymm (Submodule.finrank_mono hEle) h1
  · have hEinj : finrank k ((S.W j).map S.E) = finrank k (S.W j) :=
      finrank_map_of_injOn fun x hx h => S.eq_zero_of_E_eq_zero hx (by omega) h
    have hle : finrank k (S.W j) ≤ finrank k (S.W (j + 1)) :=
      hEinj ▸ Submodule.finrank_mono hEle
    rw [hEinj, min_eq_right hle]

end SlTwoString

end Langlands.TwoLevelWeightBZSV
