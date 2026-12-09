import Langlands.BrauerReturn
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Prescribing a finite panel of cubic residues

The construction has three steps.

1. The middle-coordinate charge has determinant `58`.  Away from
   characteristics `2`, `3`, and `29`, its explicit inverse gives every
   target except `2 / 3`, with nonzero original denominator.
2. Cyclicity of the units gives a noncube when `p ≡ 1 mod 3`.  A noncube
   and its square are distinct noncubes, so one avoids the exceptional
   target.  The off-diagonal middle `19` has charge exactly `1`.
3. The ordinary CRT combines any finite prime-field row.  Choice then
   assembles any family of rows; no bound on the number of rows is used.

These are residue prescriptions.  Actual chronological realization is a
separate input, supplied by the parity-word steering construction.
-/

namespace Langlands.BrauerResidueDesign

noncomputable section

open Langlands.BrauerReturn

/-- The assertion used by the cubic local norm obstruction. -/
def Noncube {F : Type*} [Monoid F] (t : F) : Prop := ∀ a : F, a ^ 3 ≠ t

section Field

variable {F : Type*} [Field F]

def middlePreimage (t : F) : F := (20 - t) / (3 * t - 2)

theorem middlePreimage_denominator (h58 : (58 : F) ≠ 0) (t : F)
    (ht : 3 * t ≠ 2) : 3 * middlePreimage t + 1 ≠ 0 := by
  have hd : 3 * t - 2 ≠ 0 := sub_ne_zero.mpr ht
  have he : 3 * middlePreimage t + 1 = 58 / (3 * t - 2) := by
    unfold middlePreimage
    field_simp [hd]
    ring
  rw [he]
  exact div_ne_zero h58 hd

/-- The inverse is explicit, including nonvanishing of the original pole. -/
theorem middleB_middlePreimage (h58 : (58 : F) ≠ 0) (t : F)
    (ht : 3 * t ≠ 2) : middleB (middlePreimage t) = t := by
  have hx : (3 * t - 2) * middlePreimage t = 20 - t := by
    unfold middlePreimage
    field_simp [sub_ne_zero.mpr ht]
  unfold middleB
  apply (div_eq_iff (middlePreimage_denominator h58 t ht)).mpr
  linear_combination -hx

theorem middleB_preimage (h3 : (3 : F) ≠ 0) (h58 : (58 : F) ≠ 0)
    (t : F) (ht : t ≠ 2 / 3) :
    ∃ x : F, 3 * x + 1 ≠ 0 ∧ middleB x = t := by
  have ht' : 3 * t ≠ 2 := by
    intro he
    apply ht
    apply (eq_div_iff h3).mpr
    simpa only [mul_comm] using he
  exact ⟨middlePreimage t, middlePreimage_denominator h58 t ht',
    middleB_middlePreimage h58 t ht'⟩

/-- The off-diagonal middle has a cube value and no pole. -/
theorem middleB_nineteen (h58 : (58 : F) ≠ 0) :
    3 * (19 : F) + 1 ≠ 0 ∧ middleB (19 : F) = 1 := by
  have hd : 3 * (19 : F) + 1 = 58 := by ring
  have hn : 2 * ((19 : F) + 10) = 58 := by ring
  exact ⟨by rwa [hd], by rw [middleB, hd, hn, div_self h58]⟩

theorem Noncube.ne_zero {t : F} (ht : Noncube t) : t ≠ 0 := by
  intro h
  exact ht 0 (by simp [h])

theorem Noncube.ne_one {t : F} (ht : Noncube t) : t ≠ 1 := by
  intro h
  exact ht 1 (by simp [h])

/-- Squaring preserves noncubeness; on cubic classes it is inversion. -/
theorem Noncube.square {t : F} (ht : Noncube t) : Noncube (t ^ 2) := by
  intro a ha
  apply ht (a ^ 2 / t)
  calc
    (a ^ 2 / t) ^ 3 = (a ^ 3) ^ 2 / t ^ 3 := by ring
    _ = t := by rw [ha]; field_simp [ht.ne_zero]

theorem Noncube.square_ne {t : F} (ht : Noncube t) : t ^ 2 ≠ t := by
  intro h
  apply ht.ne_one
  apply mul_left_cancel₀ ht.ne_zero
  simpa only [pow_two, mul_one] using h

end Field

section PrimeField

variable (p : ℕ) [Fact (Nat.Prime p)]

theorem three_ne_zero (hp : 29 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

theorem fiftyEight_ne_zero (hp : 29 < p) : (58 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 58 p).mp h
  have hd' : p ∣ 2 * 29 := hd
  rcases (Fact.out : Nat.Prime p).dvd_mul.mp hd' with h2 | h29
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 29) h29
    omega

/-- Cyclicity of the finite-field units supplies a noncube, without a
primality search or a numerical residue test. -/
theorem exists_noncube (hp : 3 < p) (hmod : p % 3 = 1) :
    ∃ t : ZMod p, Noncube t := by
  let k := (p - 1) / 3
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hklt : k < Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    dsimp [k]
    omega
  obtain ⟨u, hu⟩ := exists_pow_ne_one_of_isCyclic (G := (ZMod p)ˣ) hk hklt
  refine ⟨(u : ZMod p), ?_⟩
  intro a ha
  have ha0 : a ≠ 0 := by
    intro h0
    exact u.ne_zero (by simpa [h0] using ha.symm)
  apply hu
  apply Units.ext
  change (u : ZMod p) ^ k = 1
  rw [← ha, ← pow_mul, show 3 * k = p - 1 by dsimp [k]; omega]
  exact ZMod.pow_card_sub_one_eq_one ha0

/-- Two distinct noncubes suffice to avoid any one forbidden target. -/
theorem exists_noncube_avoiding (hp : 3 < p) (hmod : p % 3 = 1)
    (c : ZMod p) : ∃ t : ZMod p, Noncube t ∧ t ≠ c := by
  obtain ⟨t, ht⟩ := exists_noncube p hp hmod
  by_cases htc : t = c
  · exact ⟨t ^ 2, ht.square, by simpa [← htc] using ht.square_ne⟩
  · exact ⟨t, ht, htc⟩

/-- Every sufficiently large prime in the split congruence class admits a
middle-coordinate charge that is a noncube and has nonzero denominator. -/
theorem exists_noncube_middle (hp : 29 < p) (hmod : p % 3 = 1) :
    ∃ x : ZMod p, 3 * x + 1 ≠ 0 ∧ Noncube (middleB x) := by
  obtain ⟨t, ht, htc⟩ := exists_noncube_avoiding p (by omega) hmod (2 / 3)
  obtain ⟨x, hx, hxt⟩ := middleB_preimage (three_ne_zero p hp)
    (fiftyEight_ne_zero p hp) t htc
  exact ⟨x, hx, hxt ▸ ht⟩

end PrimeField

/-- CRT in the form needed by modular steering: an arbitrary tuple of
prime-field states has a single natural-number representative. -/
theorem finite_prime_crt {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (r : (i : ι) → ZMod (p i)) :
    ∃ n : ℕ, ∀ i, (n : ZMod (p i)) = r i := by
  classical
  have (i : ι) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  let a : ι → ℕ := fun i => (r i).val
  have hpair : Set.Pairwise (Finset.univ : Finset ι)
      (fun i j => Nat.Coprime (p i) (p j)) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
  let n := Nat.chineseRemainderOfFinset a p Finset.univ
    (fun i _ => (hp i).ne_zero) hpair
  refine ⟨n, ?_⟩
  intro i
  calc
    (n : ZMod (p i)) = ((r i).val : ZMod (p i)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (n.prop i (Finset.mem_univ i))
    _ = r i := ZMod.natCast_zmod_val _

/-- A row can select any subset of the primes to receive a noncube; all
remaining entries have exactly the cube value `1`. -/
theorem finite_noncube_row {ι : Type*} [Fintype ι] (p : ι → ℕ)
    [∀ i, Fact (Nat.Prime (p i))] (hinj : Function.Injective p)
    (hlarge : ∀ i, 29 < p i) (hmod : ∀ i, p i % 3 = 1) (S : Set ι) :
    ∃ n : ℕ, (∀ i, 3 * (n : ZMod (p i)) + 1 ≠ 0) ∧
      (∀ i ∈ S, Noncube (middleB (n : ZMod (p i)))) ∧
      ∀ i ∉ S, middleB (n : ZMod (p i)) = 1 := by
  classical
  choose x hx hn using fun i => exists_noncube_middle (p i) (hlarge i) (hmod i)
  let r : (i : ι) → ZMod (p i) := fun i => if i ∈ S then x i else 19
  obtain ⟨n, hnr⟩ := finite_prime_crt p (fun i => Fact.out) hinj r
  refine ⟨n, ?_, ?_, ?_⟩
  · intro i
    rw [hnr]
    by_cases hi : i ∈ S
    · simpa [r, hi] using hx i
    · simpa [r, hi] using (middleB_nineteen (fiftyEight_ne_zero (p i) (hlarge i))).1
  · intro i hi
    simpa [hnr, r, hi] using hn i
  · intro i hi
    simpa [hnr, r, hi] using
      (middleB_nineteen (fiftyEight_ne_zero (p i) (hlarge i))).2

/-- An arbitrary family of rows over a finite prime panel can be prescribed.
The selected entries are noncubes and the others have value exactly `1`. -/
theorem finite_noncube_panel {ι κ : Type*} [Fintype ι] (p : ι → ℕ)
    [∀ i, Fact (Nat.Prime (p i))] (hinj : Function.Injective p)
    (hlarge : ∀ i, 29 < p i) (hmod : ∀ i, p i % 3 = 1) (S : κ → Set ι) :
    ∃ n : κ → ℕ,
      (∀ i j, 3 * (n i : ZMod (p j)) + 1 ≠ 0) ∧
      (∀ i j, j ∈ S i → Noncube (middleB (n i : ZMod (p j)))) ∧
      ∀ i j, j ∉ S i → middleB (n i : ZMod (p j)) = 1 := by
  classical
  choose n hd hn hc using fun i => finite_noncube_row p hinj hlarge hmod (S i)
  exact ⟨n, hd, hn, hc⟩

/-- In particular, a finite identity matrix of noncube/cube tests can be
prescribed at a family of middle states.  The states are later realized at
successive chosen times by the actual parity-word construction. -/
theorem finite_diagonal_panel {ι : Type*} [Fintype ι] (p : ι → ℕ)
    [∀ i, Fact (Nat.Prime (p i))] (hinj : Function.Injective p)
    (hlarge : ∀ i, 29 < p i) (hmod : ∀ i, p i % 3 = 1) :
    ∃ n : ι → ℕ,
      (∀ i j, 3 * (n i : ZMod (p j)) + 1 ≠ 0) ∧
      (∀ i, Noncube (middleB (n i : ZMod (p i)))) ∧
      ∀ i j, i ≠ j → middleB (n i : ZMod (p j)) = 1 := by
  classical
  obtain ⟨n, hd, hn, hc⟩ :=
    finite_noncube_panel p hinj hlarge hmod (fun i => ({i} : Set ι))
  refine ⟨n, hd, ?_, ?_⟩
  · intro i
    exact hn i i (Set.mem_singleton i)
  · intro i j hij
    exact hc i j (by simpa only [Set.mem_singleton_iff] using Ne.symm hij)

end

end Langlands.BrauerResidueDesign
