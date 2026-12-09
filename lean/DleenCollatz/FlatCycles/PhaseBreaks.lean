import DleenCollatz.FlatCycles.PhaseEncoding

/-! # Paper 20: the `2J` bound on joint floor/support keys -/

namespace Collatz.FlatCycles.PhaseEncoding

open Finset PrefixCount

/-- The two possible changes contributed by column `j`. -/
def lowerBreak (K R j : ℕ) : ℕ := (R-j*K%R)%R

def upperBreak (K R S j : ℕ) : ℕ := (R+S-j*K%R)%R

def breaks (K R M S : ℕ) : Finset ℕ :=
  (range M).image (lowerBreak K R) ∪ (range M).image (upperBreak K R S)

theorem breaks_card_le (K R M S : ℕ) : (breaks K R M S).card ≤ 2*M := by
  have h1 : ((range M).image (lowerBreak K R)).card ≤ M := (card_image_le).trans_eq (card_range _)
  have h2 : ((range M).image (upperBreak K R S)).card ≤ M := (card_image_le).trans_eq (card_range _)
  have hh := card_union_le ((range M).image (lowerBreak K R)) ((range M).image (upperBreak K R S))
  unfold breaks
  omega

theorem zero_mem_breaks {K R M S : ℕ} (hM : 0 < M) : 0 ∈ breaks K R M S := by
  apply mem_union_left
  apply mem_image.mpr
  exact ⟨0, mem_range.mpr hM, by simp [lowerBreak]⟩

private theorem mod_between {R z : ℕ} (hz : R ≤ z) (hz2 : z < 2*R) : z%R = z-R := by
  have he : z = z-R+R := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (show z-R < R by omega)]
  omega

private theorem allowed_step {R S q r : ℕ} (hr0 : 0 < r) (hrR : r < R)
    (hq : q < R) (_hS : S ≤ R) (hl : r ≠ (R-q)%R) (hu : r ≠ (R+S-q)%R) :
    ((r+q)%R < S ↔ (r-1+q)%R < S) := by
  by_cases hwrap : r+q < R
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mod_eq_of_lt (show r-1+q < R by omega)]
    have hneq : r+q ≠ S := by
      intro he
      apply hu
      have hh : R+S-q = R+r := by omega
      rw [hh, Nat.add_mod_left, Nat.mod_eq_of_lt hrR]
    omega
  · have hneq : r+q ≠ R := by
      intro he
      apply hl
      rw [show R-q = r by omega, Nat.mod_eq_of_lt hrR]
    rw [mod_between (show R ≤ r+q by omega) (show r+q < 2*R by omega),
      mod_between (show R ≤ r-1+q by omega) (show r-1+q < 2*R by omega)]
    have hneq2 : r+q ≠ R+S := by
      intro he
      apply hu
      rw [show R+S-q = r by omega, Nat.mod_eq_of_lt hrR]
    omega

private theorem carry_threshold {K R M r j : ℕ} (hR : 0 < R) (hj : j < M) :
    j ∈ carrySet K R M r ↔ R ≤ r+j*K%R := by
  simp only [carrySet, mem_filter, mem_range, hj, true_and]
  have hd := Nat.div_add_mod (j*K) R
  constructor
  · intro h
    have hh : (j*K/R+1)*R ≤ r+j*K := (Nat.le_div_iff_mul_le hR).mp (by omega)
    nlinarith
  · intro h
    have hh : (j*K/R+1)*R ≤ r+j*K := by nlinarith
    have hdiv := (Nat.le_div_iff_mul_le hR).mpr hh
    omega

/-- A joint key can change only at one of its explicitly listed half-open endpoints. -/
theorem key_step {K R M S r : ℕ} (hR : 0 < R) (hS : S ≤ R)
    (hr0 : 0 < r) (hrR : r < R) (hn : r ∉ breaks K R M S) :
    key K R M S r = key K R M S (r-1) := by
  have hl (j : ℕ) (hj : j < M) : r ≠ lowerBreak K R j := by
    intro he
    apply hn
    exact mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, he.symm⟩)
  have hu (j : ℕ) (hj : j < M) : r ≠ upperBreak K R S j := by
    intro he
    apply hn
    exact mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr hj, he.symm⟩)
  have hcarry : carrySet K R M r = carrySet K R M (r-1) := by
    ext j
    by_cases hj : j < M
    · rw [carry_threshold hR hj, carry_threshold hR hj]
      have hne : r+j*K%R ≠ R := by
        intro he
        apply hl j hj
        unfold lowerBreak
        rw [show R-j*K%R = r by omega, Nat.mod_eq_of_lt hrR]
      omega
    · simp [carrySet, hj]
  have hallowed : allowed K R M S r = allowed K R M S (r-1) := by
    ext j
    by_cases hj : j < M
    · simp only [allowed, mem_filter, mem_range, hj, true_and]
      have he (x : ℕ) : (x+j*K)%R = (x+j*K%R)%R := by simp only [Nat.add_mod, Nat.mod_mod]
      rw [he r, he (r-1)]
      exact allowed_step hr0 hrR (Nat.mod_lt _ hR) hS (hl j hj) (hu j hj)
    · simp [allowed, hj]
  simp only [key, hcarry, hallowed]

/-- A finite sequence has no more distinct values than its possible change sites,
including its initial site. This counts coincident endpoints only once. -/
theorem card_image_le_of_step {α : Type*} [DecidableEq α] (f : ℕ → α)
    (R : ℕ) (B : Finset ℕ) (h0 : 0 ∈ B)
    (hstep : ∀ r, 0 < r → r < R → r ∉ B → f r = f (r-1)) :
    ((range R).image f).card ≤ B.card := by
  classical
  let A := (range R).image f
  have hex (a : ↥A) : ∃ r : ℕ, r < R ∧ f r = a.1 := by
    obtain ⟨r, hr, he⟩ := mem_image.mp a.2
    exact ⟨r, mem_range.mp hr, he⟩
  let first (a : ↥A) : ℕ := Nat.find (hex a)
  have hf (a : ↥A) : first a < R ∧ f (first a) = a.1 := Nat.find_spec (hex a)
  have hmem (a : ↥A) : first a ∈ B := by
    by_cases hz : first a = 0
    · simpa only [hz] using h0
    · by_contra hn
      have he := hstep (first a) (by omega) (hf a).1 hn
      have hprev : first a-1 < R ∧ f (first a-1) = a.1 :=
        ⟨by have := (hf a).1; omega, he.symm.trans (hf a).2⟩
      have hh := Nat.find_min' (hex a) hprev
      change first a ≤ first a-1 at hh
      omega
  let g : ↥A → ↥B := fun a => ⟨first a, hmem a⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he : first a = first b := congrArg Subtype.val hab
    apply Subtype.ext
    exact (hf a).2.symm.trans (he ▸ (hf b).2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

/-- Lemma `lem:phase`: no more than `2J` joint keys, without coprimality. -/
theorem keys_card_le {K R M S : ℕ} (hR : 0 < R) (hM : 0 < M) (hS : S ≤ R) :
    (keys K R M S).card ≤ 2*M := by
  exact (card_image_le_of_step (key K R M S) R (breaks K R M S) (zero_mem_breaks hM)
    (fun r hr0 hrR hn => key_step hR hS hr0 hrR hn)).trans (breaks_card_le K R M S)

/-- The final `2J·2^N` inequality in `eq:prefix`. -/
theorem budget_le {K R M S N : ℕ} (hR : 0 < R) (hM : 0 < M) (hS : S ≤ R)
    (hN : ∀ r < R, (allowed K R M S r).card ≤ N) :
    budget K R M S ≤ 2*M*2^N :=
  (budget_le_keys_mul hN).trans (Nat.mul_le_mul_right _ (keys_card_le hR hM hS))

end Collatz.FlatCycles.PhaseEncoding
