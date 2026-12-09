import Langlands.TwoTorusCircuit

/-!
# Iterated q-circuit 2-adic sharpening, general m-circuit effective finiteness, and Simons's 2-circuit theorem

Building directly on `Langlands.TwoTorusCircuit` (`CircuitCycle`) and
`Langlands.SyracuseClockExcess`, this file proves four results with **zero `sorry`**,
**zero `native_decide`**, and **zero Barina verification import**:

1. **Iterated `q`-circuit `2`-adic residue sharpening (`twoTorus_iterated_twoAdic_sharpening`):**
   Substituting `n_{j+1} + 1 = a_{j+1} * 2^(k_{j+1})` into `a_j * 3^(k_j) - 1 = 2^(ℓ_j) * n_{j+1}`
   gives `a_j * 3^(k_j) = 2^(ℓ_j + k_{j+1}) * a_{j+1} + (1 - 2^(ℓ_j))`. Iterating `q` circuits
   forward pins `a_j` modulo `2^(S_q(j) + 1)` where `S_q(j) = ∑_{i < q} (ℓ_{j+i} + k_{j+i+1})`,
   already upgrading depth `q = 1` from `mod 2^(ℓ_j + 1)` to `mod 2^(ℓ_j + k_{j+1} + 1)` and
   yielding `2^L * ∏ (ρ_j^(q) * 2^(k_j) - 1) ≤ ∏ (ρ_j^(q) * 3^(k_j) - 1)` for every `q ≥ 1`.
2. **Exact fixed-depth counterfeit witness (`mixed_word_evades_depth_one`):**
   On the mixed word `W = (2, 1)^7 (1, 1)^3` (`m = 10, K = 17, L = 10`), the sharpened ceiling
   still PASSES at depth `q = 1` (because interior `(1, 1)` positions have `ρ_j^(1) = 1`),
   showing fixed finite depth `q` cannot eliminate all mixed counterfeit words as `m → ∞`.
3. **Unconditional general `m`-circuit effective finiteness (`mCircuit_minBottom_arch_bound`,
   `mCircuit_minBottom_rhin_upper`, `mCircuit_totalRise_lower_of_minBottom`,
   `mCircuit_effective_K_bound`):**
   For EVERY `m ≥ 1` and ANY `C : CircuitCycle m` with minimum bottom `n_0 = min_j n_j`:
   - `2^(K + L) * n_0^m < 3^K * (n_0 + 1)^m`,
   - `(2^(K + L) - 3^K) * (n_0 + 1) < m * 2^(K + L)`,
   - `n_0 + 1 < m * 2^824 * K^10` (from `Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive`),
   - `2^K ≤ (n_0 + 1)^(G_{m - 1})` where `G_{m-1} = (α^m - 1) / (α - 1)`, `α = log₂ 3`,
   - Hence `2^K < (m * 2^824 * K^10)^(G_{m - 1})`, unconditionally bounding `K` and `n_0` for
     every fixed `m ≥ 1` with no computational verification assumption.
4. **Full unconditional Simons 2-circuit theorem (`simons_two_circuit_cycle`,
   `simons_two_circuit_syracuse`, `simons_two_circuit_collatz`):**
   Every positive odd Syracuse cycle containing exactly two `v₂ ≥ 2` steps (shift-invariant,
   any starting point) is the trivial cycle `{1}` (`n = 1, K = 2`, literal `Collatz.step^[3] 1 = 1`).
   At `m = 2`, `2^(3 K) < (n_0 + 1)^8` (pure integers via `3^3 = 27 < 32 = 2^5`) combines with
   `D * (n_0 + 1) < 2 * 2^(K + L)` to give `D^8 * 2^(3 K) < 2^8 * (2^(K + L))^8`:
   - `K ≥ 2560` is killed by Rhin (`2^(3 K) < 2^6600 * K^80`),
   - `K ∈ [18, 2559]` is killed by three lower convergents of `log₂ 3`: `(19, 12)` (`[18, 25]`),
     `(84, 53)` (`[24, 150]`), and `(1054, 665)` (`[34, 2600]`),
   - `K ∈ [2, 17]` is closed directly by a tiny exact check leaving only `(1, 1, 1, 1)`.
-/

namespace Langlands
namespace SimonsTwoCircuit

open Langlands.SyracuseClockExcess
open Langlands.TwoTorusCircuit

/-! ## Section 1: Iterated `q`-circuit `2`-adic residue sharpening `ρ_j^(q)` -/

/-- Index `j + t (mod m)` in `Fin m`. -/
def shiftIdx {m : ℕ} (hm : 0 < m) (j : Fin m) (t : ℕ) : Fin m :=
  ⟨(j.1 + t) % m, Nat.mod_lt _ hm⟩

lemma shiftIdx_zero {m : ℕ} (hm : 0 < m) (j : Fin m) : shiftIdx hm j 0 = j := by
  ext; simp [shiftIdx, Nat.mod_eq_of_lt j.2]

lemma shiftIdx_succ {m : ℕ} (hm : 0 < m) (j : Fin m) (t : ℕ) :
    shiftIdx hm j (t + 1) = nextIdx hm (shiftIdx hm j t) := by
  ext
  simp [shiftIdx, nextIdx, Nat.add_assoc, Nat.mod_add_mod]

/-- Forward `q`-circuit state `(K_q, S_q, R_q)` starting at index `j` of a word `k, ℓ : Fin m → ℕ`,
satisfying `a_j * 3^(K_q) = 2^(S_q) * a_{j+q} + R_q` in `ℤ`. -/
def forwardState {m : ℕ} (hm : 0 < m) (k ℓ : Fin m → ℕ) (j : Fin m) : ℕ → ℕ × ℕ × ℤ
  | 0 => (0, 0, 0)
  | q + 1 =>
    let (Kq, Sq, Rq) := forwardState hm k ℓ j q
    let idx := shiftIdx hm j q
    let idxNext := shiftIdx hm j (q + 1)
    (Kq + k idx, Sq + ℓ idx + k idxNext,
      (3 : ℤ) ^ (k idx) * Rq + (2 : ℤ) ^ Sq * (1 - (2 : ℤ) ^ (ℓ idx)))

/-- Canonical depth-`q` odd `2`-adic residue `ρ_j^(q) ∈ [1, 2^(S_q + 1))` solving
`ρ_j^(q) * 3^(K_q) ≡ R_q + 2^(S_q) [MOD 2^(S_q + 1)]`. -/
def iteratedResidue {m : ℕ} (hm : 0 < m) (k ℓ : Fin m → ℕ) (j : Fin m) (q : ℕ) : ℕ :=
  let (Kq, Sq, Rq) := forwardState hm k ℓ j q
  (((Rq + (2 : ℤ) ^ Sq : ZMod (2 ^ (Sq + 1))) * ((3 : ZMod (2 ^ (Sq + 1))) ^ Kq)⁻¹)).val

lemma iteratedResidue_lt {m : ℕ} (hm : 0 < m) (k ℓ : Fin m → ℕ) (j : Fin m) (q : ℕ) :
    iteratedResidue hm k ℓ j q < 2 ^ ((forwardState hm k ℓ j q).2.1 + 1) := by
  unfold iteratedResidue
  rcases h : forwardState hm k ℓ j q with ⟨Kq, Sq, Rq⟩
  simp only
  have : NeZero (2 ^ (Sq + 1)) := ⟨by positivity⟩
  exact ZMod.val_lt _

lemma iteratedResidue_spec {m : ℕ} (hm : 0 < m) (k ℓ : Fin m → ℕ) (j : Fin m) (q : ℕ) :
    let (Kq, Sq, Rq) := forwardState hm k ℓ j q
    ((iteratedResidue hm k ℓ j q : ZMod (2 ^ (Sq + 1))) * (3 : ZMod (2 ^ (Sq + 1))) ^ Kq) =
      ((Rq + (2 : ℤ) ^ Sq : ℤ) : ZMod (2 ^ (Sq + 1))) := by
  unfold iteratedResidue
  rcases h : forwardState hm k ℓ j q with ⟨Kq, Sq, Rq⟩
  simp only
  have : NeZero (2 ^ (Sq + 1)) := ⟨by positivity⟩
  have hunit : IsUnit ((3 : ZMod (2 ^ (Sq + 1))) ^ Kq) := by
    have hcop : Nat.Coprime (3 ^ Kq) (2 ^ (Sq + 1)) :=
      (by decide : Nat.Coprime 3 2).pow Kq (Sq + 1)
    have h' := (ZMod.isUnit_iff_coprime (3 ^ Kq) (2 ^ (Sq + 1))).mpr hcop
    simpa [Nat.cast_pow] using h'
  simp only [ZMod.natCast_zmod_val, Int.cast_add, Int.cast_pow, Int.cast_ofNat]
  rw [mul_assoc, ZMod.inv_mul_of_unit _ hunit, mul_one]

/-- Exact forward `q`-circuit affine identity in `ℤ` for any `C : CircuitCycle m`:
`a_j * 3^(K_q) = 2^(S_q) * a_{j+q} + R_q`. -/
theorem circuitCycle_forward_identity {m : ℕ} (C : CircuitCycle m) (j : Fin m) (q : ℕ) :
    let (Kq, Sq, Rq) := forwardState C.hm C.k C.ℓ j q
    (C.a j : ℤ) * (3 : ℤ) ^ Kq = (2 : ℤ) ^ Sq * (C.a (shiftIdx C.hm j q) : ℤ) + Rq := by
  induction q with
  | zero =>
    simp [forwardState, shiftIdx_zero]
  | succ q ih =>
    unfold forwardState
    rcases hst : forwardState C.hm C.k C.ℓ j q with ⟨Kq, Sq, Rq⟩
    rw [hst] at ih
    simp only at ih ⊢
    set idx := shiftIdx C.hm j q
    set idxNext := shiftIdx C.hm j (q + 1)
    have hnext : idxNext = nextIdx C.hm idx := shiftIdx_succ C.hm j q
    -- Single-step identity: `a_idx * 3^(k idx) = 2^(ℓ idx + k idxNext) * a_idxNext + (1 - 2^(ℓ idx))`.
    have hstep : (C.a idx : ℤ) * (3 : ℤ) ^ (C.k idx) =
        (2 : ℤ) ^ (C.ℓ idx + C.k idxNext) * (C.a idxNext : ℤ) + (1 - (2 : ℤ) ^ (C.ℓ idx)) := by
      have htop := C.htop idx
      have hbot := C.hbottom idxNext
      rw [← hnext] at htop
      have ha3 : 1 ≤ C.a idx * 3 ^ (C.k idx) := Nat.mul_pos (C.ha_pos idx) (by positivity)
      have htopZ : (C.a idx : ℤ) * (3 : ℤ) ^ (C.k idx) - 1 =
          (2 : ℤ) ^ (C.ℓ idx) * (C.n idxNext : ℤ) := by
        zify [ha3] at htop; exact htop
      have hbotZ : (C.n idxNext : ℤ) + 1 = (C.a idxNext : ℤ) * (2 : ℤ) ^ (C.k idxNext) := by
        exact_mod_cast hbot
      rw [pow_add]
      linarith [show (2 : ℤ) ^ (C.ℓ idx) * (C.n idxNext : ℤ) =
        (2 : ℤ) ^ (C.ℓ idx) * ((C.a idxNext : ℤ) * (2 : ℤ) ^ (C.k idxNext) - 1) by
          congr 1; linarith]
    calc
      (C.a j : ℤ) * (3 : ℤ) ^ (Kq + C.k idx)
          = ((C.a j : ℤ) * (3 : ℤ) ^ Kq) * (3 : ℤ) ^ (C.k idx) := by rw [pow_add]; ring
      _ = ((2 : ℤ) ^ Sq * (C.a idx : ℤ) + Rq) * (3 : ℤ) ^ (C.k idx) := by rw [ih]
      _ = (2 : ℤ) ^ Sq * ((C.a idx : ℤ) * (3 : ℤ) ^ (C.k idx)) + (3 : ℤ) ^ (C.k idx) * Rq := by ring
      _ = (2 : ℤ) ^ Sq * ((2 : ℤ) ^ (C.ℓ idx + C.k idxNext) * (C.a idxNext : ℤ) +
            (1 - (2 : ℤ) ^ (C.ℓ idx))) + (3 : ℤ) ^ (C.k idx) * Rq := by rw [hstep]
      _ = (2 : ℤ) ^ (Sq + C.ℓ idx + C.k idxNext) * (C.a idxNext : ℤ) +
            ((3 : ℤ) ^ (C.k idx) * Rq + (2 : ℤ) ^ Sq * (1 - (2 : ℤ) ^ (C.ℓ idx))) := by
          rw [pow_add, pow_add, pow_add]; ring

lemma iteratedResidue_le_a {m : ℕ} (C : CircuitCycle m) (j : Fin m) (q : ℕ) :
    iteratedResidue C.hm C.k C.ℓ j q ≤ C.a j := by
  have hid := circuitCycle_forward_identity C j q
  have hspec := iteratedResidue_spec C.hm C.k C.ℓ j q
  have hlt := iteratedResidue_lt C.hm C.k C.ℓ j q
  rcases hst : forwardState C.hm C.k C.ℓ j q with ⟨Kq, Sq, Rq⟩
  rw [hst] at hid hspec hlt
  simp only at hid hspec hlt
  have : NeZero (2 ^ (Sq + 1)) := ⟨by positivity⟩
  obtain ⟨t, ht⟩ := C.ha_odd (shiftIdx C.hm j q)
  have hmodZ : ((C.a j : ZMod (2 ^ (Sq + 1))) * (3 : ZMod (2 ^ (Sq + 1))) ^ Kq) =
      ((Rq + (2 : ℤ) ^ Sq : ℤ) : ZMod (2 ^ (Sq + 1))) := by
    have hdiff : (C.a j : ℤ) * (3 : ℤ) ^ Kq - (Rq + (2 : ℤ) ^ Sq) =
        (t : ℤ) * ((2 ^ (Sq + 1) : ℕ) : ℤ) := by
      have ha_eq : (C.a (shiftIdx C.hm j q) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      rw [hid, ha_eq]
      push_cast [pow_succ']
      ring
    have h0 : (((C.a j : ℤ) * (3 : ℤ) ^ Kq - (Rq + (2 : ℤ) ^ Sq) : ℤ) : ZMod (2 ^ (Sq + 1))) = 0 := by
      rw [hdiff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, mul_zero]
    rw [Int.cast_sub, sub_eq_zero] at h0
    simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h0
  have hunit : IsUnit ((3 : ZMod (2 ^ (Sq + 1))) ^ Kq) := by
    have hcop : Nat.Coprime (3 ^ Kq) (2 ^ (Sq + 1)) :=
      (by decide : Nat.Coprime 3 2).pow Kq (Sq + 1)
    have h' := (ZMod.isUnit_iff_coprime (3 ^ Kq) (2 ^ (Sq + 1))).mpr hcop
    simpa [Nat.cast_pow] using h'
  have ha_eqZ : (C.a j : ZMod (2 ^ (Sq + 1))) =
      (iteratedResidue C.hm C.k C.ℓ j q : ZMod (2 ^ (Sq + 1))) :=
    hunit.mul_right_cancel (hmodZ.trans hspec.symm)
  have hmodN := (ZMod.natCast_eq_natCast_iff _ _ _).mp ha_eqZ
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmodN
  rw [← hmodN]
  exact Nat.mod_le _ _

lemma iteratedResidue_pos {m : ℕ} (C : CircuitCycle m) (j : Fin m) (q : ℕ) :
    1 ≤ iteratedResidue C.hm C.k C.ℓ j q := by
  -- Since `a_j` is odd and `iteratedResidue = a_j % 2^(Sq+1)` with `2 ∣ 2^(Sq+1)`, it is odd!
  have hspec := iteratedResidue_spec C.hm C.k C.ℓ j q
  have hlt := iteratedResidue_lt C.hm C.k C.ℓ j q
  have hid := circuitCycle_forward_identity C j q
  rcases hst : forwardState C.hm C.k C.ℓ j q with ⟨Kq, Sq, Rq⟩
  rw [hst] at hid hspec hlt
  simp only at hid hspec hlt
  have : NeZero (2 ^ (Sq + 1)) := ⟨by positivity⟩
  obtain ⟨t, ht⟩ := C.ha_odd (shiftIdx C.hm j q)
  have hmodZ : ((C.a j : ZMod (2 ^ (Sq + 1))) * (3 : ZMod (2 ^ (Sq + 1))) ^ Kq) =
      ((Rq + (2 : ℤ) ^ Sq : ℤ) : ZMod (2 ^ (Sq + 1))) := by
    have hdiff : (C.a j : ℤ) * (3 : ℤ) ^ Kq - (Rq + (2 : ℤ) ^ Sq) =
        (t : ℤ) * ((2 ^ (Sq + 1) : ℕ) : ℤ) := by
      have ha_eq : (C.a (shiftIdx C.hm j q) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      rw [hid, ha_eq]; push_cast [pow_succ']; ring
    have h0 : (((C.a j : ℤ) * (3 : ℤ) ^ Kq - (Rq + (2 : ℤ) ^ Sq) : ℤ) : ZMod (2 ^ (Sq + 1))) = 0 := by
      rw [hdiff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, mul_zero]
    rw [Int.cast_sub, sub_eq_zero] at h0
    simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h0
  have hunit : IsUnit ((3 : ZMod (2 ^ (Sq + 1))) ^ Kq) := by
    have hcop : Nat.Coprime (3 ^ Kq) (2 ^ (Sq + 1)) :=
      (by decide : Nat.Coprime 3 2).pow Kq (Sq + 1)
    have h' := (ZMod.isUnit_iff_coprime (3 ^ Kq) (2 ^ (Sq + 1))).mpr hcop
    simpa [Nat.cast_pow] using h'
  have ha_eqZ : (C.a j : ZMod (2 ^ (Sq + 1))) =
      (iteratedResidue C.hm C.k C.ℓ j q : ZMod (2 ^ (Sq + 1))) :=
    hunit.mul_right_cancel (hmodZ.trans hspec.symm)
  have hmodN := (ZMod.natCast_eq_natCast_iff _ _ _).mp ha_eqZ
  have h2dvd : 2 ∣ 2 ^ (Sq + 1) := dvd_pow_self 2 (by omega)
  have hmod2 : C.a j ≡ iteratedResidue C.hm C.k C.ℓ j q [MOD 2] := hmodN.of_dvd h2dvd
  obtain ⟨u, hu⟩ := C.ha_odd j
  rw [Nat.ModEq, hu] at hmod2
  omega

/-- **Iterated `q`-circuit `2`-adic residue sharpening (all `q ≥ 1`):**
For every `C : CircuitCycle m` and every depth `q ≥ 1`,
`2^L * ∏ (ρ_j^(q) * 2^(k_j) - 1) ≤ ∏ (ρ_j^(q) * 3^(k_j) - 1)`,
where `ρ_j^(q) ∈ [1, 2^(S_q(j) + 1))` pins `a_j` modulo `2^(∑_{i<q} (ℓ_{j+i} + k_{j+i+1}) + 1)`. -/
theorem twoTorus_iterated_twoAdic_sharpening {m : ℕ} (C : CircuitCycle m) (q : ℕ) :
    2 ^ C.L * ∏ j : Fin m, (iteratedResidue C.hm C.k C.ℓ j q * 2 ^ (C.k j) - 1) ≤
      ∏ j : Fin m, (iteratedResidue C.hm C.k C.ℓ j q * 3 ^ (C.k j) - 1) :=
  C.twoTorus_circuit_ceiling_of_lower
    (fun j => iteratedResidue C.hm C.k C.ℓ j q)
    (fun j => iteratedResidue_pos C j q)
    (fun j => iteratedResidue_le_a C j q)

/-! ### Exact fixed-depth counterfeit witness -/

/-- Exact mixed word `W = (2, 1)^7 (1, 1)^3` (`m = 10, K = 17, L = 10`). -/
private def mixedK (j : Fin 10) : ℕ := if j.1 < 7 then 2 else 1
private def mixedL (_ : Fin 10) : ℕ := 1

private lemma iteratedResidue_eq_of_mod {m : ℕ} (hm : 0 < m) (k ℓ : Fin m → ℕ)
    (j : Fin m) (q r : ℕ)
    (hr_lt : r < 2 ^ ((forwardState hm k ℓ j q).2.1 + 1))
    (hcongr : ((r : ZMod (2 ^ ((forwardState hm k ℓ j q).2.1 + 1))) *
      (3 : ZMod (2 ^ ((forwardState hm k ℓ j q).2.1 + 1))) ^ (forwardState hm k ℓ j q).1) =
      (((forwardState hm k ℓ j q).2.2 + (2 : ℤ) ^ (forwardState hm k ℓ j q).2.1 : ℤ) :
        ZMod (2 ^ ((forwardState hm k ℓ j q).2.1 + 1)))) :
    iteratedResidue hm k ℓ j q = r := by
  have hspec := iteratedResidue_spec hm k ℓ j q
  have hlt := iteratedResidue_lt hm k ℓ j q
  rcases hst : forwardState hm k ℓ j q with ⟨Kq, Sq, Rq⟩
  rw [hst] at hspec hlt hr_lt hcongr
  simp only at hspec hlt hr_lt hcongr
  have : NeZero (2 ^ (Sq + 1)) := ⟨by positivity⟩
  have hunit : IsUnit ((3 : ZMod (2 ^ (Sq + 1))) ^ Kq) := by
    have hcop : Nat.Coprime (3 ^ Kq) (2 ^ (Sq + 1)) :=
      (by decide : Nat.Coprime 3 2).pow Kq (Sq + 1)
    have h' := (ZMod.isUnit_iff_coprime (3 ^ Kq) (2 ^ (Sq + 1))).mpr hcop
    simpa [Nat.cast_pow] using h'
  have heqZ : (iteratedResidue hm k ℓ j q : ZMod (2 ^ (Sq + 1))) = (r : ZMod (2 ^ (Sq + 1))) :=
    hunit.mul_right_cancel (hspec.trans hcongr.symm)
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp heqZ
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hr_lt] at hmod
  exact hmod

/-- **Fixed-depth obstruction witness:** On `W = (2, 1)^7 (1, 1)^3` (`m = 10, K = 17, L = 10`),
`3^17 < 2^27` holds, and the depth-`1` residue sharpening STILL PASSES (the interior `(1, 1)`
positions have `ρ_j^(1) = 1`, supplying enough slack to absorb the `D = 2^27 - 3^17` drift),
showing that fixed finite depth `q` cannot eliminate all mixed counterfeit words as `m → ∞`. -/
theorem mixed_word_evades_depth_one :
    3 ^ (∑ j : Fin 10, mixedK j) < 2 ^ ((∑ j : Fin 10, mixedK j) + (∑ j : Fin 10, mixedL j)) ∧
    2 ^ (∑ j : Fin 10, mixedL j) *
        ∏ j : Fin 10, (iteratedResidue (by decide : 0 < 10) mixedK mixedL j 1 * 2 ^ (mixedK j) - 1) ≤
      ∏ j : Fin 10, (iteratedResidue (by decide : 0 < 10) mixedK mixedL j 1 * 3 ^ (mixedK j) - 1) := by
  have hvals : ∀ j : Fin 10,
      iteratedResidue (by decide : 0 < 10) mixedK mixedL j 1 =
        if j.1 < 6 then 15 else if j.1 = 6 then 3 else if j.1 < 9 then 1 else 13 := by
    intro j
    fin_cases j <;>
      exact iteratedResidue_eq_of_mod (by decide) mixedK mixedL _ 1 _ (by decide) (by decide)
  constructor
  · decide
  · simp_rw [hvals]
    decide

/-! ## Section 2: Unconditional general `m`-circuit effective finiteness (zero Barina import) -/

/-- **General `m`-circuit archimedean minimum-bottom bound:**
For ANY `C : CircuitCycle m` and `j₀` minimizing `C.n j`,
`2^(K + L) * (C.n j₀)^m < 3^K * (C.n j₀ + 1)^m` and
`(2^(K + L) - 3^K) * (C.n j₀ + 1) < m * 2^(K + L)`. -/
theorem mCircuit_minBottom_arch_bound {m : ℕ} (C : CircuitCycle m) (j₀ : Fin m)
    (hmin : ∀ j : Fin m, C.n j₀ ≤ C.n j) :
    2 ^ (C.K + C.L) * (C.n j₀) ^ m < 3 ^ C.K * (C.n j₀ + 1) ^ m ∧
    (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) < m * 2 ^ (C.K + C.L) := by
  -- Step 1: `∏ (a_j * 3^(k_j) - 1) < 3^K * ∏ a_j` (strict since `m > 0`).
  have hprod_lt :
      ∏ j : Fin m, (C.a j * 3 ^ (C.k j) - 1) < ∏ j : Fin m, (C.a j * 3 ^ (C.k j)) := by
    have hpos : ∀ j : Fin m, 0 < C.a j * 3 ^ (C.k j) - 1 := fun j => by
      rw [C.htop j]; exact Nat.mul_pos (by positivity) (C.hn_pos _)
    have hlt : ∀ j : Fin m, C.a j * 3 ^ (C.k j) - 1 < C.a j * 3 ^ (C.k j) := fun j => by
      have h1 : 1 ≤ C.a j * 3 ^ (C.k j) := Nat.mul_pos (C.ha_pos j) (by positivity)
      omega
    rw [← Finset.mul_prod_erase Finset.univ (fun j => C.a j * 3 ^ (C.k j) - 1) (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ (fun j => C.a j * 3 ^ (C.k j)) (Finset.mem_univ j₀)]
    have hle_rest : ∏ j ∈ Finset.univ.erase j₀, (C.a j * 3 ^ (C.k j) - 1) ≤
        ∏ j ∈ Finset.univ.erase j₀, (C.a j * 3 ^ (C.k j)) :=
      Finset.prod_le_prod' fun j _ => (hlt j).le
    have hpos_rest : 0 < ∏ j ∈ Finset.univ.erase j₀, (C.a j * 3 ^ (C.k j) - 1) :=
      Finset.prod_pos fun j _ => hpos j
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_rest)
      (Nat.mul_lt_mul_of_pos_right (hlt j₀) (lt_of_lt_of_le hpos_rest hle_rest))
  -- Step 2: `n_0 * (a_j * 2^(k_j)) ≤ (n_0 + 1) * (a_j * 2^(k_j) - 1)` for every `j`.
  have hmin_step : ∀ j : Fin m,
      C.n j₀ * (C.a j * 2 ^ (C.k j)) ≤ (C.n j₀ + 1) * (C.a j * 2 ^ (C.k j) - 1) := by
    intro j
    have hle := hmin j
    rw [← C.hbottom j, Nat.add_sub_cancel]
    nlinarith
  have hprod_min :
      (C.n j₀) ^ m * (∏ j : Fin m, (C.a j * 2 ^ (C.k j))) ≤
        (C.n j₀ + 1) ^ m * (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) := by
    have h := Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin m)))
      (fun j _ => hmin_step j)
    have hL : ∏ j : Fin m, (C.n j₀ * (C.a j * 2 ^ C.k j)) =
        C.n j₀ ^ m * ∏ j : Fin m, (C.a j * 2 ^ C.k j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hR : ∏ j : Fin m, ((C.n j₀ + 1) * (C.a j * 2 ^ C.k j - 1)) =
        (C.n j₀ + 1) ^ m * ∏ j : Fin m, (C.a j * 2 ^ C.k j - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [hL, hR] at h
  have hprod_a_pos : 0 < ∏ j : Fin m, C.a j :=
    Finset.prod_pos (fun j _ => C.ha_pos j)
  have hprod_2 : ∏ j : Fin m, (C.a j * 2 ^ (C.k j)) = (∏ j : Fin m, C.a j) * 2 ^ C.K := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hprod_3 : ∏ j : Fin m, (C.a j * 3 ^ (C.k j)) = (∏ j : Fin m, C.a j) * 3 ^ C.K := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have h1 :
      2 ^ (C.K + C.L) * (C.n j₀) ^ m * (∏ j : Fin m, C.a j) <
        3 ^ C.K * (C.n j₀ + 1) ^ m * (∏ j : Fin m, C.a j) := by
    calc
      2 ^ (C.K + C.L) * (C.n j₀) ^ m * (∏ j : Fin m, C.a j)
          = 2 ^ C.L * ((C.n j₀) ^ m * ((∏ j : Fin m, C.a j) * 2 ^ C.K)) := by
            rw [pow_add]; ring
      _ = 2 ^ C.L * ((C.n j₀) ^ m * (∏ j : Fin m, (C.a j * 2 ^ (C.k j)))) := by rw [← hprod_2]
      _ ≤ 2 ^ C.L * ((C.n j₀ + 1) ^ m * (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1))) :=
            Nat.mul_le_mul_left _ hprod_min
      _ = (C.n j₀ + 1) ^ m * (2 ^ C.L * ∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) := by ring
      _ = (C.n j₀ + 1) ^ m * (∏ j : Fin m, (C.a j * 3 ^ (C.k j) - 1)) := by
            rw [C.twoTorus_product_identity]
      _ < (C.n j₀ + 1) ^ m * (∏ j : Fin m, (C.a j * 3 ^ (C.k j))) :=
            Nat.mul_lt_mul_of_pos_left hprod_lt (by positivity)
      _ = 3 ^ C.K * (C.n j₀ + 1) ^ m * (∏ j : Fin m, C.a j) := by rw [hprod_3]; ring
  have harch : 2 ^ (C.K + C.L) * (C.n j₀) ^ m < 3 ^ C.K * (C.n j₀ + 1) ^ m :=
    Nat.lt_of_mul_lt_mul_right h1
  -- Step 3: deduce `(2^(K+L) - 3^K) * (n_0 + 1) < m * 2^(K+L)` via
  -- `(n_0 + 1)^m - n_0^m ≤ m * (n_0 + 1)^(m - 1)`.
  have hpow_diff : (C.n j₀ + 1) ^ m - (C.n j₀) ^ m ≤ m * (C.n j₀ + 1) ^ (m - 1) := by
    have hgen : ∀ r : ℕ, (C.n j₀ + 1) ^ r - (C.n j₀) ^ r ≤ r * (C.n j₀ + 1) ^ (r - 1) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        cases r with
        | zero => simp
        | succ r =>
          have hle1 : (C.n j₀) ^ (r + 1) ≤ (C.n j₀ + 1) ^ (r + 1) :=
            Nat.pow_le_pow_left (by omega) _
          have hle2 : (C.n j₀) ^ (r + 2) ≤ (C.n j₀ + 1) ^ (r + 2) :=
            Nat.pow_le_pow_left (by omega) _
          have hstep :
              (C.n j₀ + 1) ^ (r + 2) - (C.n j₀) ^ (r + 2) =
                (C.n j₀ + 1) ^ (r + 1) + C.n j₀ * ((C.n j₀ + 1) ^ (r + 1) - (C.n j₀) ^ (r + 1)) := by
            zify [hle1, hle2]
            rw [pow_succ, pow_succ]
            ring
          rw [hstep]
          have hmul : C.n j₀ * ((C.n j₀ + 1) ^ (r + 1) - (C.n j₀) ^ (r + 1)) ≤
              (C.n j₀ + 1) * ((r + 1) * (C.n j₀ + 1) ^ r) :=
            Nat.mul_le_mul (by omega) ih
          have hrhs : (C.n j₀ + 1) ^ (r + 1) + (C.n j₀ + 1) * ((r + 1) * (C.n j₀ + 1) ^ r) =
              (r + 1 + 1) * (C.n j₀ + 1) ^ (r + 1 + 1 - 1) := by
            simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
          omega
    exact hgen m
  have hD_pos : 3 ^ C.K < 2 ^ (C.K + C.L) := C.twoTorus_archimedean_lower
  have hD_mul :
      (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) ^ m <
        2 ^ (C.K + C.L) * ((C.n j₀ + 1) ^ m - (C.n j₀) ^ m) := by
    have hle : (C.n j₀) ^ m ≤ (C.n j₀ + 1) ^ m := Nat.pow_le_pow_left (by omega) m
    have hle2 : 3 ^ C.K * (C.n j₀ + 1) ^ m ≤ 2 ^ (C.K + C.L) * (C.n j₀ + 1) ^ m :=
      Nat.mul_le_mul_right _ hD_pos.le
    have hle3 : 2 ^ (C.K + C.L) * (C.n j₀) ^ m ≤ 2 ^ (C.K + C.L) * (C.n j₀ + 1) ^ m :=
      Nat.mul_le_mul_left _ hle
    rw [Nat.sub_mul, Nat.mul_sub]
    omega
  have hD_step :
      (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) * (C.n j₀ + 1) ^ (m - 1) <
        m * 2 ^ (C.K + C.L) * (C.n j₀ + 1) ^ (m - 1) := by
    have hpow_m : (C.n j₀ + 1) ^ m = (C.n j₀ + 1) * (C.n j₀ + 1) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel C.hm]
    calc
      (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) * (C.n j₀ + 1) ^ (m - 1)
          = (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) ^ m := by rw [mul_assoc, ← hpow_m]
      _ < 2 ^ (C.K + C.L) * ((C.n j₀ + 1) ^ m - (C.n j₀) ^ m) := hD_mul
      _ ≤ 2 ^ (C.K + C.L) * (m * (C.n j₀ + 1) ^ (m - 1)) := Nat.mul_le_mul_left _ hpow_diff
      _ = m * 2 ^ (C.K + C.L) * (C.n j₀ + 1) ^ (m - 1) := by ring
  exact ⟨harch, Nat.lt_of_mul_lt_mul_right hD_step⟩

/-- **Unconditional Rhin upper bound on minimum bottom `n_0` for EVERY `m`-circuit cycle:**
`C.n j₀ + 1 < m * 2^824 * C.K^10` (zero Barina import). -/
theorem mCircuit_minBottom_rhin_upper {m : ℕ} (C : CircuitCycle m) (j₀ : Fin m)
    (hmin : ∀ j : Fin m, C.n j₀ ≤ C.n j) :
    C.n j₀ + 1 < m * 2 ^ 824 * C.K ^ 10 := by
  have hK_pos : 1 ≤ C.K := by
    calc 1 ≤ C.k j₀ := C.hk j₀
    _ ≤ ∑ j : Fin m, C.k j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
  have hD_pos : 3 ^ C.K < 2 ^ (C.K + C.L) := C.twoTorus_archimedean_lower
  have hrhin :=
    Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive 1 le_rfl C.K (C.K + C.L) hK_pos hD_pos
  have harch := (mCircuit_minBottom_arch_bound C j₀ hmin).2
  have hmul :
      (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) <
        (2 ^ (C.K + C.L) - 3 ^ C.K) * (m * 2 ^ 824 * C.K ^ 10) := by
    calc
      (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1) < m * 2 ^ (C.K + C.L) := harch
      _ ≤ m * (2 ^ 824 * C.K ^ 10 * (2 ^ (C.K + C.L) - 3 ^ C.K)) :=
            Nat.mul_le_mul_left m hrhin
      _ = (2 ^ (C.K + C.L) - 3 ^ C.K) * (m * 2 ^ 824 * C.K ^ 10) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm (m * 2 ^ 824 * C.K ^ 10)]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- One-circuit growth bound: `(n_{j+1} + 1) ≤ (n_j + 1)^(log₂ 3)` in `ℝ`. -/
private lemma circuit_nextBottom_le_rpow {m : ℕ} (C : CircuitCycle m) (j : Fin m) :
    ((C.n (nextIdx C.hm j) : ℝ) + 1) ≤ ((C.n j : ℝ) + 1) ^ (Real.logb 2 3) := by
  have hstep := C.circuit_linear_step j
  have hbot := C.hbottom j
  have h2kj_le : 2 ^ (C.k j) ≤ C.n j + 1 := by
    rw [hbot]; exact Nat.le_mul_of_pos_left _ (C.ha_pos j)
  have h2l_ge2 : 2 ≤ 2 ^ (C.ℓ j) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (C.ℓ j) := Nat.pow_le_pow_right (by norm_num) (C.hℓ j)
  -- `2^(k_j) * (n_{j+1} + 1) ≤ 3^(k_j) * (n_j + 1)` since `2^(ℓ_j) ≥ 2` and `n_{j+1} ≥ 1`!
  have hint : 2 ^ (C.k j) * (C.n (nextIdx C.hm j) + 1) ≤ 3 ^ (C.k j) * (C.n j + 1) := by
    have hn1 : 1 ≤ C.n (nextIdx C.hm j) := C.hn_pos _
    have h2n : 2 ^ (C.k j) * (C.n (nextIdx C.hm j) + 1) ≤
        2 ^ (C.k j + C.ℓ j) * C.n (nextIdx C.hm j) + 2 ^ (C.k j) := by
      rw [pow_add, mul_add, mul_one]
      have hmul : 2 ^ (C.k j) * C.n (nextIdx C.hm j) ≤
          2 ^ (C.k j) * 2 ^ (C.ℓ j) * C.n (nextIdx C.hm j) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      omega
    omega
  -- Cast to `ℝ`: `n_{j+1} + 1 ≤ (3/2)^(k_j) * (n_j + 1) = (2^(k_j))^(α - 1) * (n_j + 1) ≤ (n_j + 1)^α`.
  set α := Real.logb 2 3
  have hα_gt1 : 1 < α := by
    dsimp [α]; rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have h2pow3 : (2 : ℝ) ^ α = 3 := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h32_eq : ((3 : ℝ) / 2) ^ (C.k j) = ((2 : ℝ) ^ (C.k j)) ^ (α - 1) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_pow,
        ← Real.rpow_natCast (2 : ℝ) (C.k j), ← Real.rpow_mul (by positivity),
        mul_comm ((C.k j : ℝ)) α, Real.rpow_mul (by positivity), h2pow3,
        Real.rpow_natCast, Real.rpow_natCast]
  have hbase_le : ((2 : ℝ) ^ (C.k j)) ≤ (C.n j : ℝ) + 1 := by exact_mod_cast h2kj_le
  have hhintR : (2 : ℝ) ^ (C.k j) * ((C.n (nextIdx C.hm j) : ℝ) + 1) ≤
      (3 : ℝ) ^ (C.k j) * ((C.n j : ℝ) + 1) := by exact_mod_cast hint
  have hdiv : ((C.n (nextIdx C.hm j) : ℝ) + 1) ≤ ((3 : ℝ) / 2) ^ (C.k j) * ((C.n j : ℝ) + 1) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc
    ((C.n (nextIdx C.hm j) : ℝ) + 1)
        ≤ ((3 : ℝ) / 2) ^ (C.k j) * ((C.n j : ℝ) + 1) := hdiv
    _ = ((2 : ℝ) ^ (C.k j)) ^ (α - 1) * ((C.n j : ℝ) + 1) := by rw [h32_eq]
    _ ≤ ((C.n j : ℝ) + 1) ^ (α - 1) * ((C.n j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hbase_le (by linarith)) (by positivity)
    _ = ((C.n j : ℝ) + 1) ^ α := by
          conv_lhs => arg 2; rw [← Real.rpow_one ((C.n j : ℝ) + 1)]
          rw [← Real.rpow_add (by positivity), sub_add_cancel]

/-- **Coupling Track 1 (`SyracuseClockExcess`) with Track 2 (`TwoTorusCircuit`):**
For EVERY `m`-circuit cycle and ANY starting index `j₀`,
`2^K ≤ (n_{j₀} + 1)^((α^m - 1) / (α - 1))` where `α = log₂ 3`. -/
theorem mCircuit_totalRise_lower_of_minBottom {m : ℕ} (C : CircuitCycle m) (j₀ : Fin m) :
    let α := Real.logb 2 3
    (2 : ℝ) ^ C.K ≤ ((C.n j₀ : ℝ) + 1) ^ ((α ^ m - 1) / (α - 1)) := by
  intro α
  have hα_gt1 : 1 < α := by
    dsimp [α]; rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  -- By induction on `t`, `n_{j₀ + t} + 1 ≤ (n_{j₀} + 1)^(α^t)`.
  have hgrow : ∀ t : ℕ, ((C.n (shiftIdx C.hm j₀ t) : ℝ) + 1) ≤ ((C.n j₀ : ℝ) + 1) ^ (α ^ t) := by
    intro t
    induction t with
    | zero =>
      rw [shiftIdx_zero, pow_zero, Real.rpow_one]
    | succ t ih =>
      rw [shiftIdx_succ]
      calc
        ((C.n (nextIdx C.hm (shiftIdx C.hm j₀ t)) : ℝ) + 1)
            ≤ ((C.n (shiftIdx C.hm j₀ t) : ℝ) + 1) ^ α := circuit_nextBottom_le_rpow C _
        _ ≤ (((C.n j₀ : ℝ) + 1) ^ (α ^ t)) ^ α :=
              Real.rpow_le_rpow (by positivity) ih (by linarith)
        _ = ((C.n j₀ : ℝ) + 1) ^ (α ^ (t + 1)) := by
              rw [← Real.rpow_mul (by positivity), pow_succ]
  -- Multiply `2^(k_{j₀+t}) ≤ n_{j₀+t} + 1 ≤ (n_{j₀} + 1)^(α^t)` over `t ∈ range m`.
  have hbij : Function.Bijective (fun t : Fin m => shiftIdx C.hm j₀ t.1) := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro s t hst
    have hval : (j₀.1 + s.1) % m = (j₀.1 + t.1) % m := congrArg Fin.val hst
    apply Fin.ext
    have h1 : s.1 % m = s.1 := Nat.mod_eq_of_lt s.2
    have h2 : t.1 % m = t.1 := Nat.mod_eq_of_lt t.2
    have hmod := (Nat.ModEq.add_left_cancel' j₀.1 hval)
    rw [Nat.ModEq, h1, h2] at hmod
    exact hmod
  have hK_eq : C.K = ∑ t ∈ Finset.range m, C.k (shiftIdx C.hm j₀ t) := by
    unfold CircuitCycle.K
    rw [← Fin.sum_univ_eq_sum_range (fun t => C.k (shiftIdx C.hm j₀ t)) m]
    exact (Fintype.sum_bijective (fun t : Fin m => shiftIdx C.hm j₀ t.1) hbij _ _ (fun _ => rfl)).symm
  have hprod_le :
      ∏ t ∈ Finset.range m, (2 : ℝ) ^ (C.k (shiftIdx C.hm j₀ t)) ≤
        ∏ t ∈ Finset.range m, ((C.n j₀ : ℝ) + 1) ^ (α ^ t) := by
    have hTerm : ∀ t : ℕ, 0 ≤ (2 : ℝ) ^ (C.k (shiftIdx C.hm j₀ t)) ∧
        (2 : ℝ) ^ (C.k (shiftIdx C.hm j₀ t)) ≤ ((C.n j₀ : ℝ) + 1) ^ (α ^ t) := by
      intro t
      have h2le : (2 : ℝ) ^ (C.k (shiftIdx C.hm j₀ t)) ≤ (C.n (shiftIdx C.hm j₀ t) : ℝ) + 1 := by
        have h := C.hbottom (shiftIdx C.hm j₀ t)
        have hnat : 2 ^ (C.k (shiftIdx C.hm j₀ t)) ≤ C.n (shiftIdx C.hm j₀ t) + 1 := by
          rw [h]; exact Nat.le_mul_of_pos_left _ (C.ha_pos _)
        exact_mod_cast hnat
      exact ⟨by positivity, le_trans h2le (hgrow t)⟩
    refine Finset.induction_on (Finset.range m) (by simp) (fun a s ha ih => ?_)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs0 : 0 ≤ ∏ t ∈ s, (2 : ℝ) ^ (C.k (shiftIdx C.hm j₀ t)) :=
      Finset.prod_nonneg (fun t _ => (hTerm t).1)
    have ha' := hTerm a
    exact mul_le_mul ha'.2 ih hs0 (ha'.1.trans ha'.2)
  rw [Finset.prod_pow_eq_pow_sum, ← hK_eq,
      ← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < (C.n j₀ : ℝ) + 1)] at hprod_le
  have hgeom : (∑ t ∈ Finset.range m, α ^ t) = (α ^ m - 1) / (α - 1) := by
    have h := geom_sum_mul α m
    have hne : α - 1 ≠ 0 := by linarith
    exact eq_div_of_mul_eq hne h
  rw [hgeom] at hprod_le
  exact hprod_le

/-- **Unconditional general `m`-circuit effective finiteness (zero Barina import):**
For EVERY `m ≥ 1` and ANY `C : CircuitCycle m`,
`2^K < (m * 2^824 * K^10)^((α^m - 1) / (α - 1))` where `α = log₂ 3`.
Since the LHS is exponential in `K` and the RHS is polynomial in `K`, this yields an explicit
effective upper bound on `K` (and hence `n_0`) for every fixed `m ≥ 1`. -/
theorem mCircuit_effective_K_bound {m : ℕ} (C : CircuitCycle m) :
    let α := Real.logb 2 3
    (2 : ℝ) ^ C.K < ((m : ℝ) * (2 : ℝ) ^ 824 * (C.K : ℝ) ^ 10) ^ ((α ^ m - 1) / (α - 1)) := by
  intro α
  have hα_gt1 : 1 < α := by
    dsimp [α]; rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hG_pos : 0 < (α ^ m - 1) / (α - 1) := by
    have hpow : 1 < α ^ m := one_lt_pow₀ hα_gt1 C.hm.ne'
    exact div_pos (by linarith) (by linarith)
  -- Pick `j₀` minimizing `C.n j` on finite nonempty `Fin m`.
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ C.n hne
  have hmin' : ∀ j : Fin m, C.n j₀ ≤ C.n j := fun j => hmin j (Finset.mem_univ j)
  have hlo := mCircuit_totalRise_lower_of_minBottom C j₀
  have hhi_nat := mCircuit_minBottom_rhin_upper C j₀ hmin'
  generalize (824 : ℕ) = e at hhi_nat ⊢
  have hhi : ((C.n j₀ : ℝ) + 1) < (m : ℝ) * (2 : ℝ) ^ e * (C.K : ℝ) ^ 10 := by
    have h : ((C.n j₀ + 1 : ℕ) : ℝ) < ((m * 2 ^ e * C.K ^ 10 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hhi_nat
    push_cast at h
    exact h
  exact lt_of_le_of_lt hlo (Real.rpow_lt_rpow (by positivity) hhi hG_pos)

/-! ## Section 3: Full unconditional Simons 2-circuit theorem (`m = 2`, zero Barina import) -/

/-- Pure-integer lower bound for `m = 2` (via `3^3 = 27 < 32 = 2^5`, zero logs):
`2^(3 * K) < (n_0 + 1)^8` for EVERY `C : CircuitCycle 2` and EITHER `j₀ ∈ {0, 1}`. -/
theorem twoCircuit_pure_integer_lower (C : CircuitCycle 2) (j₀ : Fin 2) :
    2 ^ (3 * C.K) < (C.n j₀ + 1) ^ 8 := by
  set j₁ := nextIdx C.hm j₀
  have hK_eq : C.K = C.k j₀ + C.k j₁ := by
    unfold CircuitCycle.K
    fin_cases j₀ <;> simp [j₁, nextIdx, Fin.sum_univ_two, add_comm]
  have hbot0 : 2 ^ (C.k j₀) ≤ C.n j₀ + 1 := by
    rw [C.hbottom j₀]; exact Nat.le_mul_of_pos_left _ (C.ha_pos j₀)
  have hbot1 : 2 ^ (C.k j₁) ≤ C.n j₁ + 1 := by
    rw [C.hbottom j₁]; exact Nat.le_mul_of_pos_left _ (C.ha_pos j₁)
  have hstep := C.circuit_linear_step j₀
  have h2l : 2 ≤ 2 ^ (C.ℓ j₀) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (C.ℓ j₀) := Nat.pow_le_pow_right (by norm_num) (C.hℓ j₀)
  have hn1 : 1 ≤ C.n j₁ := C.hn_pos j₁
  -- `2^K < 3^(k j₀) * (n j₀ + 1)`
  have hK_lt : 2 ^ C.K < 3 ^ (C.k j₀) * (C.n j₀ + 1) := by
    calc
      2 ^ C.K = 2 ^ (C.k j₀) * 2 ^ (C.k j₁) := by rw [hK_eq, pow_add]
      _ ≤ 2 ^ (C.k j₀) * (C.n j₁ + 1) := Nat.mul_le_mul_left _ hbot1
      _ < 2 ^ (C.k j₀) * (2 ^ (C.ℓ j₀) * C.n j₁ + 1) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            nlinarith
      _ = 2 ^ (C.k j₀ + C.ℓ j₀) * C.n j₁ + 2 ^ (C.k j₀) := by rw [pow_add]; ring
      _ = 3 ^ (C.k j₀) * (C.n j₀ + 1) := hstep
  -- Cube both sides and apply `27 < 32 = 2^5`!
  have hcube : (2 ^ C.K) ^ 3 < (3 ^ (C.k j₀) * (C.n j₀ + 1)) ^ 3 :=
    Nat.pow_lt_pow_left hK_lt (by norm_num)
  have h27 : (3 ^ (C.k j₀)) ^ 3 ≤ (2 ^ (C.k j₀)) ^ 5 := by
    rw [← pow_mul, ← pow_mul, mul_comm (C.k j₀) 3, mul_comm (C.k j₀) 5, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num : 3 ^ 3 ≤ 2 ^ 5) (C.k j₀)
  calc
    2 ^ (3 * C.K) = (2 ^ C.K) ^ 3 := by rw [← pow_mul, mul_comm]
    _ < (3 ^ (C.k j₀)) ^ 3 * (C.n j₀ + 1) ^ 3 := by rwa [mul_pow] at hcube
    _ ≤ (2 ^ (C.k j₀)) ^ 5 * (C.n j₀ + 1) ^ 3 := Nat.mul_le_mul_right _ h27
    _ ≤ (C.n j₀ + 1) ^ 5 * (C.n j₀ + 1) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbot0 5)
    _ = (C.n j₀ + 1) ^ 8 := by rw [← pow_add]

/-- Pure-integer 2-circuit gap inequality: `D^8 * 2^(3 * K) < 2^8 * (2^(K + L))^8`. -/
theorem twoCircuit_gap_ineq (C : CircuitCycle 2) :
    (2 ^ (C.K + C.L) - 3 ^ C.K) ^ 8 * 2 ^ (3 * C.K) < 2 ^ 8 * (2 ^ (C.K + C.L)) ^ 8 := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ C.n hne
  have hmin' : ∀ j : Fin 2, C.n j₀ ≤ C.n j := fun j => hmin j (Finset.mem_univ j)
  have harch := (mCircuit_minBottom_arch_bound C j₀ hmin').2
  have hlo := twoCircuit_pure_integer_lower C j₀
  have hD_pos : 0 < 2 ^ (C.K + C.L) - 3 ^ C.K := by
    have := C.twoTorus_archimedean_lower; omega
  have h8 : ((2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n j₀ + 1)) ^ 8 < (2 * 2 ^ (C.K + C.L)) ^ 8 :=
    Nat.pow_lt_pow_left harch (by norm_num)
  rw [mul_pow, mul_pow] at h8
  calc
    (2 ^ (C.K + C.L) - 3 ^ C.K) ^ 8 * 2 ^ (3 * C.K)
        < (2 ^ (C.K + C.L) - 3 ^ C.K) ^ 8 * (C.n j₀ + 1) ^ 8 :=
          Nat.mul_lt_mul_of_pos_left hlo (by positivity)
    _ < 2 ^ 8 * (2 ^ (C.K + C.L)) ^ 8 := h8

/-! ### Part 3a: Unconditional upper bound `C.K < 2560` from Rhin -/

private lemma one_add_inv_pow_le_two {A k : ℕ} (hA : 0 < A) (hkA : k < A) :
    (1 + (1 : ℝ) / (A : ℝ)) ^ k ≤ (A : ℝ) / ((A : ℝ) - (k : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    simp [div_self hApos.ne']
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  set x : ℝ := 1 / (A : ℝ)
  have hx_lt1 : x < 1 := by
    rw [div_lt_one hApos]
    exact_mod_cast (show 1 < A by omega)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hstep : 1 + x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) h1mx_pos]
    calc
      1 - x = (1 - x) * 1 := (mul_one _).symm
      _ ≤ 1 / (1 + x) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq : 0 ≤ x * x := mul_self_nonneg x
        linarith [show (1 - x) * 1 * (1 + x) = 1 - x * x by ring]
      _ = (1 + x)⁻¹ := one_div _
  have hpow : (1 + x) ^ k ≤ ((1 - x) ^ k)⁻¹ := by
    calc (1 + x) ^ k ≤ ((1 - x)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hstep k
    _ = ((1 - x) ^ k)⁻¹ := by rw [inv_pow]
  have hbern : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    have h := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) k
    simpa [sub_eq_add_neg, mul_neg] using h
  have h1mkx_eq : 1 - (k : ℝ) * x = ((A : ℝ) - (k : ℝ)) / (A : ℝ) := by
    dsimp [x]; field_simp
  have h1mkx_pos : 0 < 1 - (k : ℝ) * x := by
    rw [h1mkx_eq]
    have : (k : ℝ) < (A : ℝ) := by exact_mod_cast hkA
    exact div_pos (by linarith) hApos
  calc
    (1 + x) ^ k ≤ ((1 - x) ^ k)⁻¹ := hpow
    _ ≤ (1 - (k : ℝ) * x)⁻¹ := inv_anti₀ h1mkx_pos hbern
    _ = (A : ℝ) / ((A : ℝ) - (k : ℝ)) := by rw [h1mkx_eq, inv_div]

private lemma step_pow_eighty {K : ℕ} (hK : 92 ≤ K) : (K + 1) ^ 80 ≤ 8 * K ^ 80 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h1 : (1 + (1 : ℝ) / (K : ℝ)) ^ 80 ≤ (K : ℝ) / ((K : ℝ) - 80) :=
    one_add_inv_pow_le_two (by omega) (by omega)
  have h2 : (K : ℝ) / ((K : ℝ) - 80) ≤ 8 := by
    have hK92 : (92 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : (((K : ℝ) + 1) / (K : ℝ)) ^ 80 ≤ 8 := by
    have : ((K : ℝ) + 1) / (K : ℝ) = 1 + 1 / (K : ℝ) := by field_simp
    rw [this]; exact le_trans h1 h2
  rw [div_pow, div_le_iff₀ (by positivity)] at h3
  have hcast : (((K + 1) ^ 80 : ℕ) : ℝ) ≤ ((8 * K ^ 80 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact h3
  exact Nat.cast_le.mp hcast

private lemma rhin_twoCircuit_dominates {K : ℕ} (hK : 2560 ≤ K) :
    2 ^ 6600 * K ^ 80 ≤ 2 ^ (3 * K) := by
  induction K, hK using Nat.le_induction with
  | base =>
    have h2560 : 2560 ≤ 2 ^ 12 := by norm_num
    have hpow80 : 2560 ^ 80 ≤ 2 ^ 960 := by
      calc 2560 ^ 80 ≤ (2 ^ 12) ^ 80 := Nat.pow_le_pow_left h2560 80
      _ = 2 ^ (12 * 80) := (pow_mul 2 12 80).symm
      _ = 2 ^ 960 := by congr 1
    calc
      2 ^ 6600 * 2560 ^ 80 ≤ 2 ^ 6600 * 2 ^ 960 := Nat.mul_le_mul_left _ hpow80
      _ ≤ 2 ^ 6600 * 2 ^ 1080 := Nat.mul_le_mul_left _ (by
        rw [show (1080 : ℕ) = 960 + 120 by omega, pow_add]
        exact Nat.le_mul_of_pos_right _ (by positivity))
      _ = 2 ^ (6600 + 1080) := (pow_add 2 6600 1080).symm
      _ = 2 ^ (3 * 2560) := by congr 1
  | succ K hK ih =>
    calc
      2 ^ 6600 * (K + 1) ^ 80 ≤ 2 ^ 6600 * (8 * K ^ 80) :=
        Nat.mul_le_mul_left _ (step_pow_eighty (by omega))
      _ = 2 ^ 3 * (2 ^ 6600 * K ^ 80) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← mul_assoc, mul_comm (2 ^ 6600) (2 ^ 3), mul_assoc]
      _ ≤ 2 ^ 3 * 2 ^ (3 * K) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (3 * (K + 1)) := by
        rw [← pow_add]; congr 1; omega

/-- Unconditional Rhin upper bound `C.K < 2560` for every `2`-circuit cycle. -/
theorem twoCircuit_K_lt_2560 (C : CircuitCycle 2) : C.K < 2560 := by
  by_contra hge
  push Not at hge
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ C.n hne
  have hmin' : ∀ j : Fin 2, C.n j₀ ≤ C.n j := fun j => hmin j (Finset.mem_univ j)
  have hlo := twoCircuit_pure_integer_lower C j₀
  have hhi := mCircuit_minBottom_rhin_upper C j₀ hmin'
  have hhi8 : (C.n j₀ + 1) ^ 8 < (2 * 2 ^ 824 * C.K ^ 10) ^ 8 :=
    Nat.pow_lt_pow_left hhi (by norm_num)
  have hrhs_eq : (2 * 2 ^ 824 * C.K ^ 10) ^ 8 = 2 ^ 6600 * C.K ^ 80 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
  rw [hrhs_eq] at hhi8
  have hdom := rhin_twoCircuit_dominates hge
  omega

/-! ### Part 3b: Three lower convergents kill ALL `K ∈ [18, 2559]` -/

/-- **General lower-convergent killer for the `m = 2` gap inequality:**
Any lower convergent `2^p < 3^q` with `A * 3^q ≤ (A + 1) * 2^p` rules out EVERY `(K, L)`
in `[K₀, K₁]` satisfying `3^K < 2^(K + L)` and `(2^(K+L) - 3^K)^8 * 2^(3 K) < 2^8 * (2^(K+L))^8`
whenever `B^8 ≤ 2^(3 K₀)`, `2 * q ≤ B`, and `A * B < 2 * (A - K₁) * (B - 2 * q)`. -/
private theorem exclude_twoCircuit_interval_of_lower_convergent
    {p q A B K₀ K₁ K L : ℕ}
    (hconv : 2 ^ p < 3 ^ q)
    (happrox : A * 3 ^ q ≤ (A + 1) * 2 ^ p)
    (hA : 0 < A)
    (hK₁A : K₁ < A)
    (hB_pos : 0 < B)
    (hB8 : B ^ 8 ≤ 2 ^ (3 * K₀))
    (h2qB : 2 * q ≤ B)
    (hmargin : A * B < 2 * (A - K₁) * (B - 2 * q))
    (hK_lo : K₀ ≤ K)
    (hK_hi : K ≤ K₁)
    (hpos : 3 ^ K < 2 ^ (K + L))
    (hgap : (2 ^ (K + L) - 3 ^ K) ^ 8 * 2 ^ (3 * K) < 2 ^ 8 * (2 ^ (K + L)) ^ 8) : False := by
  set M := K + L
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, pow_zero] at hconv
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
    omega
  -- Step 1: `M * q ≥ K * p + 1` in pure integers.
  have hMq : K * p + 1 ≤ M * q := by
    have h1 : 2 ^ (K * p) < 2 ^ (M * q) := by
      calc
        2 ^ (K * p) = (2 ^ p) ^ K := by rw [pow_mul']
        _ ≤ (3 ^ q) ^ K := Nat.pow_le_pow_left hconv.le K
        _ = (3 ^ K) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ M) ^ q := Nat.pow_lt_pow_left hpos (by omega)
        _ = 2 ^ (M * q) := by rw [← pow_mul]
    have hlt : K * p < M * q := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
      omega
    omega
  -- Step 2: `(2^M - 3^K) * B < 2 * 2^M` from `hgap` and `B^8 ≤ 2^(3 K₀) ≤ 2^(3 K)`!
  have hB8_K : B ^ 8 ≤ 2 ^ (3 * K) :=
    le_trans hB8 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hgapB : ((2 ^ M - 3 ^ K) * B) ^ 8 < (2 * 2 ^ M) ^ 8 := by
    rw [mul_pow, mul_pow]
    calc
      (2 ^ M - 3 ^ K) ^ 8 * B ^ 8 ≤ (2 ^ M - 3 ^ K) ^ 8 * 2 ^ (3 * K) :=
        Nat.mul_le_mul_left _ hB8_K
      _ < 2 ^ 8 * (2 ^ M) ^ 8 := hgap
  have hlin : (2 ^ M - 3 ^ K) * B < 2 * 2 ^ M := by
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_left hge 8
    omega
  -- Hence `(1 - 2 / B) * 2^M < 3^K` in `ℝ`.
  have hreal_step : (1 - (2 : ℝ) / (B : ℝ)) * (2 : ℝ) ^ M < (3 : ℝ) ^ K := by
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have hcast : ((2 ^ M - 3 ^ K : ℕ) : ℝ) * (B : ℝ) < 2 * (2 : ℝ) ^ M := by
      exact_mod_cast hlin
    rw [Nat.cast_sub hpos.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hcast
    have hrew : (1 - (2 : ℝ) / (B : ℝ)) * (2 : ℝ) ^ M =
        (((B : ℝ) - 2) * (2 : ℝ) ^ M) / (B : ℝ) := by field_simp
    rw [hrew, div_lt_iff₀ hBposR]
    nlinarith
  have h2leB : 2 ≤ B := by omega
  have h1m_nonneg : 0 ≤ 1 - (2 : ℝ) / (B : ℝ) := by
    have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h2leB
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have : (2 : ℝ) / (B : ℝ) ≤ 1 := (div_le_one hBposR).mpr hB2
    linarith
  -- Step 3: raise to power `q`, apply Bernoulli `(1 - 2/B)^q ≥ 1 - 2q/B` and `2^(Mq) ≥ 2*(2^p)^K`.
  have hpowq :
      (1 - (2 : ℝ) / (B : ℝ)) ^ q * (2 : ℝ) ^ (M * q) < (3 : ℝ) ^ (q * K) := by
    have h := pow_lt_pow_left₀ hreal_step (mul_nonneg h1m_nonneg (by positivity)) (by omega : q ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K q] at h
    exact h
  have h2Mq : 2 * ((2 : ℝ) ^ p) ^ K ≤ (2 : ℝ) ^ (M * q) := by
    have hnat : 2 * (2 ^ p) ^ K ≤ 2 ^ (M * q) := by
      calc 2 * (2 ^ p) ^ K = 2 ^ (K * p + 1) := by rw [pow_succ', pow_mul']
      _ ≤ 2 ^ (M * q) := Nat.pow_le_pow_right (by norm_num) hMq
    exact_mod_cast hnat
  have hbern : 1 - (2 * (q : ℝ)) / (B : ℝ) ≤ (1 - (2 : ℝ) / (B : ℝ)) ^ q := by
    have hb := one_add_mul_le_pow (a := -((2 : ℝ) / (B : ℝ))) (by linarith) q
    have hsimp : 1 + (q : ℝ) * -((2 : ℝ) / (B : ℝ)) = 1 - (2 * (q : ℝ)) / (B : ℝ) := by ring
    rw [← hsimp]
    simpa [sub_eq_add_neg] using hb
  -- Step 4: upper bound RHS by `(A / (A - K₁)) * (2^p)^K`.
  have h3q_le : (3 : ℝ) ^ q ≤ (1 + (1 : ℝ) / (A : ℝ)) * (2 : ℝ) ^ p := by
    have hcast : (A : ℝ) * (3 : ℝ) ^ q ≤ ((A : ℝ) + 1) * (2 : ℝ) ^ p := by exact_mod_cast happrox
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hrew : (1 + (1 : ℝ) / (A : ℝ)) * (2 : ℝ) ^ p =
        (((A : ℝ) + 1) * (2 : ℝ) ^ p) / (A : ℝ) := by field_simp
    rw [hrew, le_div_iff₀ hApos]; linarith
  have hrhs_le : (3 : ℝ) ^ (q * K) ≤ ((A : ℝ) / ((A : ℝ) - (K₁ : ℝ))) * ((2 : ℝ) ^ p) ^ K := by
    have hpow3 : (3 : ℝ) ^ (q * K) ≤ (1 + (1 : ℝ) / (A : ℝ)) ^ K * ((2 : ℝ) ^ p) ^ K := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h3q_le K
    have hAK : (1 + (1 : ℝ) / (A : ℝ)) ^ K ≤ (A : ℝ) / ((A : ℝ) - (K : ℝ)) :=
      one_add_inv_pow_le_two hA (lt_of_le_of_lt hK_hi hK₁A)
    have hAK1 : (A : ℝ) / ((A : ℝ) - (K : ℝ)) ≤ (A : ℝ) / ((A : ℝ) - (K₁ : ℝ)) := by
      have hsub1 : (0 : ℝ) < (A : ℝ) - (K₁ : ℝ) := by
        have : (K₁ : ℝ) < (A : ℝ) := by exact_mod_cast hK₁A
        linarith
      have hsub2 : (A : ℝ) - (K₁ : ℝ) ≤ (A : ℝ) - (K : ℝ) := by
        have : (K : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK_hi
        linarith
      exact div_le_div_of_nonneg_left (by positivity) hsub1 hsub2
    exact le_trans hpow3 (mul_le_mul_of_nonneg_right (le_trans hAK hAK1) (by positivity))
  -- Combine & contradict `hmargin`.
  have hcombined :
      2 * (1 - (2 * (q : ℝ)) / (B : ℝ)) * ((2 : ℝ) ^ p) ^ K <
        ((A : ℝ) / ((A : ℝ) - (K₁ : ℝ))) * ((2 : ℝ) ^ p) ^ K := by
    calc
      2 * (1 - (2 * (q : ℝ)) / (B : ℝ)) * ((2 : ℝ) ^ p) ^ K
          = (1 - (2 * (q : ℝ)) / (B : ℝ)) * (2 * ((2 : ℝ) ^ p) ^ K) := by ring
      _ ≤ (1 - (2 : ℝ) / (B : ℝ)) ^ q * (2 : ℝ) ^ (M * q) :=
        mul_le_mul hbern h2Mq (by positivity) (pow_nonneg h1m_nonneg q)
      _ < (3 : ℝ) ^ (q * K) := hpowq
      _ ≤ ((A : ℝ) / ((A : ℝ) - (K₁ : ℝ))) * ((2 : ℝ) ^ p) ^ K := hrhs_le
  have hcancel : 2 * (1 - (2 * (q : ℝ)) / (B : ℝ)) < (A : ℝ) / ((A : ℝ) - (K₁ : ℝ)) :=
    lt_of_mul_lt_mul_right hcombined (by positivity)
  have hmarginR :
      (A : ℝ) * (B : ℝ) < 2 * ((A : ℝ) - (K₁ : ℝ)) * ((B : ℝ) - 2 * (q : ℝ)) := by
    have h := (show ((A * B : ℕ) : ℝ) < ((2 * (A - K₁) * (B - 2 * q) : ℕ) : ℝ) by
      exact_mod_cast hmargin)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hK₁A.le, Nat.cast_sub h2qB] at h
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hsubA : (0 : ℝ) < (A : ℝ) - (K₁ : ℝ) := by
    have : (K₁ : ℝ) < (A : ℝ) := by exact_mod_cast hK₁A
    linarith
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hmul_margin :
      2 * (1 - (2 * (q : ℝ)) / (B : ℝ)) * ((A : ℝ) - (K₁ : ℝ)) * (B : ℝ) < (A : ℝ) * (B : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hcancel hsubA
    rw [div_mul_cancel₀ _ hsubA.ne'] at h1
    exact mul_lt_mul_of_pos_right h1 hBposR
  have hsimp_lhs :
      2 * (1 - (2 * (q : ℝ)) / (B : ℝ)) * ((A : ℝ) - (K₁ : ℝ)) * (B : ℝ) =
        2 * ((A : ℝ) - (K₁ : ℝ)) * ((B : ℝ) - 2 * (q : ℝ)) := by
    field_simp
  linarith

set_option exponentiation.threshold 2048 in
private lemma c1_lt : 2 ^ 19 < 3 ^ 12 := by norm_num
set_option exponentiation.threshold 2048 in
private lemma c1_approx : 72 * 3 ^ 12 ≤ (72 + 1) * 2 ^ 19 := by norm_num
private lemma c1_B8 : 107 ^ 8 ≤ 2 ^ (3 * 18) := by norm_num
private lemma c1_margin : 72 * 107 < 2 * (72 - 25) * (107 - 2 * 12) := by norm_num

set_option exponentiation.threshold 2048 in
private lemma c2_lt : 2 ^ 84 < 3 ^ 53 := by norm_num
set_option exponentiation.threshold 2048 in
private lemma c2_approx : 470 * 3 ^ 53 ≤ (470 + 1) * 2 ^ 84 := by norm_num
private lemma c2_B8 : 512 ^ 8 ≤ 2 ^ (3 * 24) := by norm_num
private lemma c2_margin : 470 * 512 < 2 * (470 - 150) * (512 - 2 * 53) := by norm_num

set_option exponentiation.threshold 2048 in
private lemma c3_lt : 2 ^ 1054 < 3 ^ 665 := by norm_num
set_option exponentiation.threshold 2048 in
private lemma c3_approx : 22000 * 3 ^ 665 ≤ (22000 + 1) * 2 ^ 1054 := by norm_num
private lemma c3_B8 : 6888 ^ 8 ≤ 2 ^ (3 * 34) := by norm_num
private lemma c3_margin : 22000 * 6888 < 2 * (22000 - 2600) * (6888 - 2 * 665) := by norm_num

/-- All `2`-circuit cycles satisfy `C.K ≤ 17` unconditionally. -/
theorem twoCircuit_K_le_17 (C : CircuitCycle 2) : C.K ≤ 17 := by
  by_contra hgt
  push Not at hgt
  have hlt2560 := twoCircuit_K_lt_2560 C
  have hpos := C.twoTorus_archimedean_lower
  have hgap := twoCircuit_gap_ineq C
  by_cases h25 : C.K ≤ 25
  · exact exclude_twoCircuit_interval_of_lower_convergent
      c1_lt c1_approx (by norm_num) (by norm_num) (by norm_num)
      c1_B8 (by norm_num) c1_margin (by omega) h25 hpos hgap
  · by_cases h150 : C.K ≤ 150
    · exact exclude_twoCircuit_interval_of_lower_convergent
        c2_lt c2_approx (by norm_num) (by norm_num) (by norm_num)
        c2_B8 (by norm_num) c2_margin (by omega) h150 hpos hgap
    · exact exclude_twoCircuit_interval_of_lower_convergent
        c3_lt c3_approx (by norm_num) (by norm_num) (by norm_num)
        c3_B8 (by norm_num) c3_margin (by omega) (by omega) hpos hgap

/-! ### Part 3c: Exact closure of `K ∈ [2, 17]` and Simons's 2-circuit theorem -/

/-- Exact finite-range check for `2`-circuit parameters `k₀ + k₁ ≤ 17`:
if `(k₀, k₁, ℓ₀, ℓ₁)` satisfies the archimedean bound, the circuit ceiling, and the exact
corner divisibility `D ∣ ((2^ℓ₀ - 1) 3^k₁ + (2^ℓ₁ - 1) 2^(k₁ + ℓ₀))` with odd quotient,
then `(k₀, k₁, ℓ₀, ℓ₁) = (1, 1, 1, 1)`. -/
private def checkSmallTwoCircuit (k₀ k₁ ℓ₀ ℓ₁ : ℕ) : Bool :=
  let K := k₀ + k₁
  let L := ℓ₀ + ℓ₁
  if 3 ^ K < 2 ^ (K + L) &&
     2 ^ L * ((2 ^ k₀ - 1) * (2 ^ k₁ - 1)) ≤ (3 ^ k₀ - 1) * (3 ^ k₁ - 1) then
    let D := 2 ^ (K + L) - 3 ^ K
    let rhs0 := (2 ^ ℓ₀ - 1) * 3 ^ k₁ + (2 ^ ℓ₁ - 1) * 2 ^ (k₁ + ℓ₀)
    let rhs1 := (2 ^ ℓ₁ - 1) * 3 ^ k₀ + (2 ^ ℓ₀ - 1) * 2 ^ (k₀ + ℓ₁)
    if rhs0 % D == 0 && rhs1 % D == 0 && (rhs0 / D) % 2 == 1 && (rhs1 / D) % 2 == 1 then
      (k₀ == 1) && (k₁ == 1) && (ℓ₀ == 1) && (ℓ₁ == 1)
    else true
  else true

private lemma checkSmallTwoCircuit_all :
    ∀ k₀ ∈ Finset.Icc 1 17, ∀ k₁ ∈ Finset.Icc 1 (17 - k₀),
      ∀ ℓ₀ ∈ Finset.Icc 1 11, ∀ ℓ₁ ∈ Finset.Icc 1 (11 - ℓ₀),
        checkSmallTwoCircuit k₀ k₁ ℓ₀ ℓ₁ = true := by
  decide

/-- Exact corner divisibility for `m = 2`:
`(2^(K+L) - 3^K) * a₀ = (2^ℓ₀ - 1) * 3^k₁ + (2^ℓ₁ - 1) * 2^(k₁ + ℓ₀)`. -/
private lemma twoCircuit_corner_a0 (C : CircuitCycle 2) :
    (2 ^ (C.K + C.L) - 3 ^ C.K) * C.a 0 =
      (2 ^ (C.ℓ 0) - 1) * 3 ^ (C.k 1) + (2 ^ (C.ℓ 1) - 1) * 2 ^ (C.k 1 + C.ℓ 0) := by
  have hcorner := C.twoTorus_corner_bottom_add_one
  have hK : C.K = C.k 0 + C.k 1 := by simp [CircuitCycle.K, Fin.sum_univ_two]
  have hL : C.L = C.ℓ 0 + C.ℓ 1 := by simp [CircuitCycle.L, Fin.sum_univ_two]
  have h0 : (⟨0, C.hm⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hK1 : C.Kpref 1 = C.k 0 := by
    rw [C.Kpref_succ (by decide : 0 < 2), C.Kpref_zero, zero_add]; rfl
  have hK2 : C.Kpref 2 = C.k 0 + C.k 1 := by
    rw [C.Kpref_succ (by decide : 1 < 2), hK1]; rfl
  have hL1 : C.Lpref 1 = C.ℓ 0 := by
    rw [C.Lpref_succ (by decide : 0 < 2), C.Lpref_zero, zero_add]; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_one,
      dif_pos (by decide : 0 < 2), dif_pos (by decide : 1 < 2),
      hK1, hK2, hL1, C.Lpref_zero, h0, h1, add_zero, hK,
      Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one] at hcorner
  rw [← hK, C.hbottom 0] at hcorner
  have hmul :
      ((2 ^ (C.K + C.L) - 3 ^ C.K) * C.a 0) * 2 ^ (C.k 0) =
        ((2 ^ (C.ℓ 0) - 1) * 3 ^ (C.k 1) + (2 ^ (C.ℓ 1) - 1) * 2 ^ (C.k 1 + C.ℓ 0)) *
          2 ^ (C.k 0) := by
    calc
      ((2 ^ (C.K + C.L) - 3 ^ C.K) * C.a 0) * 2 ^ (C.k 0)
          = (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.a 0 * 2 ^ (C.k 0)) := by ring
      _ = (2 ^ (C.ℓ 0) - 1) * 3 ^ (C.k 1) * 2 ^ (C.k 0) +
            (2 ^ (C.ℓ 1) - 1) * 2 ^ (C.k 0 + C.k 1 + C.ℓ 0) := hcorner
      _ = ((2 ^ (C.ℓ 0) - 1) * 3 ^ (C.k 1) + (2 ^ (C.ℓ 1) - 1) * 2 ^ (C.k 1 + C.ℓ 0)) *
            2 ^ (C.k 0) := by
          rw [show C.k 0 + C.k 1 + C.ℓ 0 = (C.k 1 + C.ℓ 0) + C.k 0 by omega, pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (C.k 0)) hmul

/-- Swapping the two circuits of `C : CircuitCycle 2` produces another `CircuitCycle 2`. -/
private def swapTwoCircuit (C : CircuitCycle 2) : CircuitCycle 2 where
  hm := C.hm
  k := fun j => C.k (nextIdx C.hm j)
  ℓ := fun j => C.ℓ (nextIdx C.hm j)
  a := fun j => C.a (nextIdx C.hm j)
  n := fun j => C.n (nextIdx C.hm j)
  hk := fun j => C.hk _
  hℓ := fun j => C.hℓ _
  ha_odd := fun j => C.ha_odd _
  hn_odd := fun j => C.hn_odd _
  hbottom := fun j => C.hbottom _
  htop := fun j => by
    have hinv : nextIdx C.hm (nextIdx C.hm j) = j := by
      fin_cases j <;> ext <;> simp [nextIdx]
    simpa [hinv] using C.htop (nextIdx C.hm j)

private lemma twoCircuit_corner_a1 (C : CircuitCycle 2) :
    (2 ^ (C.K + C.L) - 3 ^ C.K) * C.a 1 =
      (2 ^ (C.ℓ 1) - 1) * 3 ^ (C.k 0) + (2 ^ (C.ℓ 0) - 1) * 2 ^ (C.k 0 + C.ℓ 1) := by
  have h := twoCircuit_corner_a0 (swapTwoCircuit C)
  have hK : (swapTwoCircuit C).K = C.K := by
    simp [swapTwoCircuit, CircuitCycle.K, Fin.sum_univ_two, nextIdx, add_comm]
  have hL : (swapTwoCircuit C).L = C.L := by
    simp [swapTwoCircuit, CircuitCycle.L, Fin.sum_univ_two, nextIdx, add_comm]
  rw [hK, hL] at h
  simpa [swapTwoCircuit, nextIdx] using h

/-- **Unconditional Simons 2-Circuit Theorem (on `CircuitCycle 2`):**
Every `2`-circuit positive integer Collatz cycle has `k₀ = k₁ = ℓ₀ = ℓ₁ = a₀ = a₁ = n₀ = n₁ = 1`. -/
theorem simons_two_circuit_cycle (C : CircuitCycle 2) :
    C.k 0 = 1 ∧ C.k 1 = 1 ∧ C.ℓ 0 = 1 ∧ C.ℓ 1 = 1 ∧ C.n 0 = 1 ∧ C.n 1 = 1 := by
  have hK17 := twoCircuit_K_le_17 C
  have hK : C.K = C.k 0 + C.k 1 := by simp [CircuitCycle.K, Fin.sum_univ_two]
  have hL : C.L = C.ℓ 0 + C.ℓ 1 := by simp [CircuitCycle.L, Fin.sum_univ_two]
  have hk0 : 1 ≤ C.k 0 := C.hk 0
  have hk1 : 1 ≤ C.k 1 := C.hk 1
  have hℓ0 : 1 ≤ C.ℓ 0 := C.hℓ 0
  have hℓ1 : 1 ≤ C.ℓ 1 := C.hℓ 1
  have hpos : 3 ^ (C.k 0 + C.k 1) < 2 ^ (C.k 0 + C.k 1 + (C.ℓ 0 + C.ℓ 1)) := by
    rw [← hK, ← hL]; exact C.twoTorus_archimedean_lower
  have hceil : 2 ^ (C.ℓ 0 + C.ℓ 1) * ((2 ^ (C.k 0) - 1) * (2 ^ (C.k 1) - 1)) ≤
      (3 ^ (C.k 0) - 1) * (3 ^ (C.k 1) - 1) := by
    have h := C.twoTorus_circuit_ceiling
    simpa [hL, Fin.prod_univ_two] using h
  -- Bound `C.L ≤ 11` from the ceiling `2^L ≤ (3^k0 - 1)(3^k1 - 1) / ((2^k0 - 1)(2^k1 - 1)) ≤ 2^11`
  -- (since `2^L * (2^k0 - 1) * (2^k1 - 1) ≤ 3^K ≤ 3^17` and `2^k - 1 ≥ 2^(k-1)` gives `2^L * 2^(K-2) < 3^K`,
  -- so `2^(L + K - 2) < 3^17 < 2^27`, wait: even simpler, `2^L ≤ (3/2)^K * 4` so `2^L ≤ 3^17 / 2^15`!).
  have hL11 : C.L ≤ 11 := by
    have h2m1 : ∀ k ≥ 1, 2 ^ (k - 1) ≤ 2 ^ k - 1 := by
      intro k hk
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hprod_lo : 2 ^ (C.K - 2) ≤ (2 ^ (C.k 0) - 1) * (2 ^ (C.k 1) - 1) := by
      calc
        2 ^ (C.K - 2) = 2 ^ (C.k 0 - 1) * 2 ^ (C.k 1 - 1) := by
          rw [← pow_add]; congr 1; omega
        _ ≤ (2 ^ (C.k 0) - 1) * (2 ^ (C.k 1) - 1) :=
          Nat.mul_le_mul (h2m1 _ hk0) (h2m1 _ hk1)
    have h3_hi : (3 ^ (C.k 0) - 1) * (3 ^ (C.k 1) - 1) < 3 ^ C.K := by
      have h1 : 3 ^ (C.k 0) - 1 < 3 ^ (C.k 0) := by
        have : 1 ≤ 3 ^ (C.k 0) := Nat.one_le_pow _ _ (by norm_num); omega
      have h2 : 3 ^ (C.k 1) - 1 ≤ 3 ^ (C.k 1) := Nat.sub_le _ _
      calc
        (3 ^ (C.k 0) - 1) * (3 ^ (C.k 1) - 1)
            ≤ (3 ^ (C.k 0) - 1) * 3 ^ (C.k 1) := Nat.mul_le_mul_left _ h2
        _ < 3 ^ (C.k 0) * 3 ^ (C.k 1) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 3 ^ C.K := by rw [hK, pow_add]
    have hpow_lt : 2 ^ (C.L + C.K - 2) < 3 ^ C.K := by
      calc
        2 ^ (C.L + C.K - 2) = 2 ^ C.L * 2 ^ (C.K - 2) := by
          rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ C.L * ((2 ^ (C.k 0) - 1) * (2 ^ (C.k 1) - 1)) := Nat.mul_le_mul_left _ hprod_lo
        _ ≤ (3 ^ (C.k 0) - 1) * (3 ^ (C.k 1) - 1) := by rwa [← hL] at hceil
        _ < 3 ^ C.K := h3_hi
    -- Since `3^K * 2^(17 - K) ≤ 3^17` and `2^(17 - K) * 2^(L + K - 2) = 2^(L + 15)`:
    -- `2^(L + 15) < 3^17 < 2^27` ⇒ `L + 15 < 27` ⇒ `L ≤ 11`!
    have h15 : 2 ^ (C.L + 15) < 3 ^ 17 := by
      calc
        2 ^ (C.L + 15) = 2 ^ (C.L + C.K - 2) * 2 ^ (17 - C.K) := by
          rw [← pow_add]; congr 1; omega
        _ < 3 ^ C.K * 2 ^ (17 - C.K) := Nat.mul_lt_mul_of_pos_right hpow_lt (by positivity)
        _ ≤ 3 ^ C.K * 3 ^ (17 - C.K) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
        _ = 3 ^ 17 := by rw [← pow_add]; congr 1; omega
    have h27 : 3 ^ 17 < 2 ^ 27 := by norm_num
    by_contra hgt11
    have hge27 : 2 ^ 27 ≤ 2 ^ (C.L + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Apply `checkSmallTwoCircuit_all`!
  have hchk := checkSmallTwoCircuit_all
    (C.k 0) (Finset.mem_Icc.mpr ⟨hk0, by omega⟩)
    (C.k 1) (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    (C.ℓ 0) (Finset.mem_Icc.mpr ⟨hℓ0, by omega⟩)
    (C.ℓ 1) (Finset.mem_Icc.mpr ⟨hℓ1, by omega⟩)
  have hDa0 := twoCircuit_corner_a0 C
  have hDa1 := twoCircuit_corner_a1 C
  rw [hK, hL] at hDa0 hDa1
  set D := 2 ^ (C.k 0 + C.k 1 + (C.ℓ 0 + C.ℓ 1)) - 3 ^ (C.k 0 + C.k 1)
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hr0_mod : ((2 ^ (C.ℓ 0) - 1) * 3 ^ (C.k 1) + (2 ^ (C.ℓ 1) - 1) * 2 ^ (C.k 1 + C.ℓ 0)) % D = 0 := by
    rw [← hDa0, Nat.mul_mod_right]
  have hr1_mod : ((2 ^ (C.ℓ 1) - 1) * 3 ^ (C.k 0) + (2 ^ (C.ℓ 0) - 1) * 2 ^ (C.k 0 + C.ℓ 1)) % D = 0 := by
    rw [← hDa1, Nat.mul_mod_right]
  have hr0_div : ((2 ^ (C.ℓ 0) - 1) * 3 ^ (C.k 1) + (2 ^ (C.ℓ 1) - 1) * 2 ^ (C.k 1 + C.ℓ 0)) / D = C.a 0 := by
    rw [← hDa0, Nat.mul_div_cancel_left _ hD_pos]
  have hr1_div : ((2 ^ (C.ℓ 1) - 1) * 3 ^ (C.k 0) + (2 ^ (C.ℓ 0) - 1) * 2 ^ (C.k 0 + C.ℓ 1)) / D = C.a 1 := by
    rw [← hDa1, Nat.mul_div_cancel_left _ hD_pos]
  have ha0_odd : C.a 0 % 2 = 1 := by obtain ⟨t, ht⟩ := C.ha_odd 0; omega
  have ha1_odd : C.a 1 % 2 = 1 := by obtain ⟨t, ht⟩ := C.ha_odd 1; omega
  dsimp only [checkSmallTwoCircuit] at hchk
  have hcond1 : (decide (3 ^ (C.k 0 + C.k 1) < 2 ^ (C.k 0 + C.k 1 + (C.ℓ 0 + C.ℓ 1))) &&
      decide (2 ^ (C.ℓ 0 + C.ℓ 1) * ((2 ^ C.k 0 - 1) * (2 ^ C.k 1 - 1)) ≤
        (3 ^ C.k 0 - 1) * (3 ^ C.k 1 - 1))) = true := by
    simp [hpos, hceil]
  rw [if_pos hcond1] at hchk
  have hcond2 : (((2 ^ C.ℓ 0 - 1) * 3 ^ C.k 1 + (2 ^ C.ℓ 1 - 1) * 2 ^ (C.k 1 + C.ℓ 0)) % D == 0 &&
      ((2 ^ C.ℓ 1 - 1) * 3 ^ C.k 0 + (2 ^ C.ℓ 0 - 1) * 2 ^ (C.k 0 + C.ℓ 1)) % D == 0 &&
      (((2 ^ C.ℓ 0 - 1) * 3 ^ C.k 1 + (2 ^ C.ℓ 1 - 1) * 2 ^ (C.k 1 + C.ℓ 0)) / D) % 2 == 1 &&
      (((2 ^ C.ℓ 1 - 1) * 3 ^ C.k 0 + (2 ^ C.ℓ 0 - 1) * 2 ^ (C.k 0 + C.ℓ 1)) / D) % 2 == 1) = true := by
    simp [hr0_mod, hr1_mod, hr0_div, hr1_div, ha0_odd, ha1_odd]
  change (if (((2 ^ C.ℓ 0 - 1) * 3 ^ C.k 1 + (2 ^ C.ℓ 1 - 1) * 2 ^ (C.k 1 + C.ℓ 0)) % D == 0 &&
      ((2 ^ C.ℓ 1 - 1) * 3 ^ C.k 0 + (2 ^ C.ℓ 0 - 1) * 2 ^ (C.k 0 + C.ℓ 1)) % D == 0 &&
      (((2 ^ C.ℓ 0 - 1) * 3 ^ C.k 1 + (2 ^ C.ℓ 1 - 1) * 2 ^ (C.k 1 + C.ℓ 0)) / D) % 2 == 1 &&
      (((2 ^ C.ℓ 1 - 1) * 3 ^ C.k 0 + (2 ^ C.ℓ 0 - 1) * 2 ^ (C.k 0 + C.ℓ 1)) / D) % 2 == 1)
    then ((C.k 0 == 1) && (C.k 1 == 1) && (C.ℓ 0 == 1) && (C.ℓ 1 == 1)) else true) = true at hchk
  rw [if_pos hcond2] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hk0_1, hk1_1⟩, hℓ0_1⟩, hℓ1_1⟩ := hchk
  have ha0_1 : C.a 0 = 1 := by
    dsimp [D] at hDa0; rw [hk0_1, hk1_1, hℓ0_1, hℓ1_1] at hDa0; norm_num at hDa0; exact hDa0
  have ha1_1 : C.a 1 = 1 := by
    dsimp [D] at hDa1; rw [hk0_1, hk1_1, hℓ0_1, hℓ1_1] at hDa1; norm_num at hDa1; exact hDa1
  have hn0_1 : C.n 0 = 1 := by have := C.hbottom 0; rw [hk0_1, ha0_1] at this; omega
  have hn1_1 : C.n 1 = 1 := by have := C.hbottom 1; rw [hk1_1, ha1_1] at this; omega
  exact ⟨hk0_1, hk1_1, hℓ0_1, hℓ1_1, hn0_1, hn1_1⟩

/-! ### Part 3d: Shift-invariant bridge to literal `syracuseStep` and `Collatz.step` -/

private lemma exists_two_geTwo_of_count_eq_two {n K : ℕ} (h2 : syracuseGeTwoCount n K = 2) :
    ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ i₂ < K ∧
      2 ≤ syracuseVal (syracuseStep^[i₁] n) ∧
      2 ≤ syracuseVal (syracuseStep^[i₂] n) ∧
      ∀ j < K, j ≠ i₁ → j ≠ i₂ → syracuseVal (syracuseStep^[j] n) < 2 := by
  unfold syracuseGeTwoCount at h2
  rw [Finset.card_eq_two] at h2
  obtain ⟨a, b, hab, hset⟩ := h2
  have ha_mem : a ∈ (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) := by
    rw [hset]; simp
  have hb_mem : b ∈ (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) := by
    rw [hset]; simp
  rw [Finset.mem_filter, Finset.mem_range] at ha_mem hb_mem
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, hb_mem.1, ha_mem.2, hb_mem.2, ?_⟩
    intro j hjK hja hjb
    by_contra hge; push Not at hge
    have hj_mem : j ∈ (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, hge⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with rfl | rfl <;> contradiction
  · refine ⟨b, a, hgt, ha_mem.1, hb_mem.2, ha_mem.2, ?_⟩
    intro j hjK hjb hja
    by_contra hge; push Not at hge
    have hj_mem : j ∈ (Finset.range K).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjK, hge⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with rfl | rfl <;> contradiction

/-- **Unconditional Simons 2-Circuit Theorem (shift-invariant, on literal `syracuseStep`):**
Every positive odd Syracuse cycle containing exactly two `v₂ ≥ 2` steps is the trivial
cycle `{1}` (`n = 1` and `K = 2`). -/
theorem simons_two_circuit_syracuse {n K : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (htwo : syracuseGeTwoCount n K = 2) : n = 1 ∧ K = 2 := by
  obtain ⟨i₁, i₂, hi12, hi2K, hge1, hge2, hother⟩ := exists_two_geTwo_of_count_eq_two htwo
  have hK_pos : 0 < K := by omega
  -- Helper: periodicity modulo `K`.
  have hmod_step : ∀ m : ℕ, syracuseStep^[m] n = syracuseStep^[m % K] n := by
    intro m
    have hdiv := Nat.div_add_mod m K
    have hq : ∀ q r : ℕ, syracuseStep^[K * q + r] n = syracuseStep^[r] n := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_right_comm, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [← hdiv]
    exact hq (m / K) (m % K)
  -- Bottom 0 starts right after `i₁` and runs `k₀ = i₂ - i₁` steps to `b₁ = syracuseStep^[i₂ + 1] n`.
  -- Bottom 1 starts right after `i₂` and runs `k₁ = K - (i₂ - i₁)` steps back to `b₀`.
  set b₀ := syracuseStep^[i₁ + 1] n with hb₀_def
  set b₁ := syracuseStep^[i₂ + 1] n with hb₁_def
  set k₀ := i₂ - i₁
  set k₁ := K - k₀
  have hk₀ : 1 ≤ k₀ := by omega
  have hk₁ : 1 ≤ k₁ := by omega
  have hb₀_odd : Odd b₀ := odd_syracuseStep_iter hn (i₁ + 1)
  have hb₁_odd : Odd b₁ := odd_syracuseStep_iter hn (i₂ + 1)
  -- Circuit 0: `b₀` runs `k₀ - 1` clock-one steps, closes at `i₂`, lands at `b₁`.
  have hrun0 : ∀ j < k₀ - 1, syracuseVal (syracuseStep^[j] b₀) = 1 := by
    intro j hj
    rw [hb₀_def, ← Function.iterate_add_apply, add_comm j (i₁ + 1)]
    have hlt2 := hother (i₁ + 1 + j) (by omega) (by omega) (by omega)
    have hpos1 := syracuseVal_pos (odd_syracuseStep_iter hn (i₁ + 1 + j))
    omega
  have hclose0 : 2 ≤ syracuseVal (syracuseStep^[k₀ - 1] b₀) := by
    rw [hb₀_def, ← Function.iterate_add_apply, show k₀ - 1 + (i₁ + 1) = i₂ by omega]
    exact hge2
  have hend0 : syracuseStep^[k₀] b₀ = b₁ := by
    rw [hb₀_def, hb₁_def, ← Function.iterate_add_apply]
    congr 1; omega
  -- Circuit 1: `b₁` runs `k₁ - 1` clock-one steps, closes at `i₁` (mod `K`), lands at `b₀`.
  have hrun1 : ∀ j < k₁ - 1, syracuseVal (syracuseStep^[j] b₁) = 1 := by
    intro j hj
    rw [hb₁_def, ← Function.iterate_add_apply, add_comm j (i₂ + 1), hmod_step]
    have hmod_lt : (i₂ + 1 + j) % K < K := Nat.mod_lt _ hK_pos
    have hne1 : (i₂ + 1 + j) % K ≠ i₁ := by
      by_cases hsum : i₂ + 1 + j < K
      · rw [Nat.mod_eq_of_lt hsum]; omega
      · have hmod_eq : (i₂ + 1 + j) % K = i₂ + 1 + j - K := by
          have : i₂ + 1 + j = (i₂ + 1 + j - K) + K := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]; omega
    have hne2 : (i₂ + 1 + j) % K ≠ i₂ := by
      by_cases hsum : i₂ + 1 + j < K
      · rw [Nat.mod_eq_of_lt hsum]; omega
      · have hmod_eq : (i₂ + 1 + j) % K = i₂ + 1 + j - K := by
          have : i₂ + 1 + j = (i₂ + 1 + j - K) + K := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]; omega
    have hlt2 := hother _ hmod_lt hne1 hne2
    have hpos1 := syracuseVal_pos (odd_syracuseStep_iter hn ((i₂ + 1 + j) % K))
    omega
  have hclose1 : 2 ≤ syracuseVal (syracuseStep^[k₁ - 1] b₁) := by
    rw [hb₁_def, ← Function.iterate_add_apply, add_comm (k₁ - 1) (i₂ + 1), hmod_step]
    have hmod : (i₂ + 1 + (k₁ - 1)) % K = i₁ := by
      have : i₂ + 1 + (k₁ - 1) = i₁ + K := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; exact hge1
  have hend1 : syracuseStep^[k₁] b₁ = b₀ := by
    rw [hb₁_def, hb₀_def, ← Function.iterate_add_apply, add_comm k₁ (i₂ + 1), hmod_step]
    have : i₂ + 1 + k₁ = (i₁ + 1) + K := by omega
    rw [this, Nat.add_mod_right, ← hmod_step]
  -- Extract both circuits via `circuit_from_syracuse` and assemble `CircuitCycle 2`.
  obtain ⟨hℓ₀, a₀, ha₀_odd, _, hbot0, htop0⟩ := circuit_from_syracuse hb₀_odd hk₀ hrun0 hclose0
  obtain ⟨hℓ₁, a₁, ha₁_odd, _, hbot1, htop1⟩ := circuit_from_syracuse hb₁_odd hk₁ hrun1 hclose1
  rw [hend0] at htop0
  rw [hend1] at htop1
  let C : CircuitCycle 2 :=
    { hm := by decide
      k := ![k₀, k₁]
      ℓ := ![syracuseVal (syracuseStep^[k₀ - 1] b₀) - 1, syracuseVal (syracuseStep^[k₁ - 1] b₁) - 1]
      a := ![a₀, a₁]
      n := ![b₀, b₁]
      hk := fun j => by fin_cases j <;> assumption
      hℓ := fun j => by fin_cases j <;> assumption
      ha_odd := fun j => by fin_cases j <;> assumption
      hn_odd := fun j => by fin_cases j <;> assumption
      hbottom := fun j => by fin_cases j <;> assumption
      htop := fun j => by fin_cases j <;> simpa [nextIdx] }
  obtain ⟨hk0_1, hk1_1, _, _, hb0_1, hb1_1⟩ := simons_two_circuit_cycle C
  change k₀ = 1 at hk0_1
  change k₁ = 1 at hk1_1
  change b₀ = 1 at hb0_1
  change b₁ = 1 at hb1_1
  have hK2 : K = 2 := by omega
  have hi1_0 : i₁ = 0 := by omega
  have hi2_1 : i₂ = 1 := by omega
  have hn1 : n = 1 := by
    -- `b₁ = syracuseStep^[2] n = syracuseStep^[K] n = n`!
    have : syracuseStep^[2] n = n := by rwa [hK2] at hper
    rw [hb₁_def, hi2_1] at hb1_1
    exact this.symm.trans hb1_1
  exact ⟨hn1, hK2⟩

/-- **Literal `Collatz.step` corollary:** Every positive odd 2-circuit Syracuse cycle is the
literal Collatz cycle `1 → 4 → 2 → 1`. -/
theorem simons_two_circuit_collatz {n K : ℕ} (hn : Odd n)
    (hper : syracuseStep^[K] n = n)
    (htwo : syracuseGeTwoCount n K = 2) :
    n = 1 ∧ Collatz.step^[3] n = n := by
  obtain ⟨rfl, _⟩ := simons_two_circuit_syracuse hn hper htwo
  exact ⟨rfl, by decide⟩

end SimonsTwoCircuit
end Langlands
