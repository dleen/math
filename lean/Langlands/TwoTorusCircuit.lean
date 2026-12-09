import Langlands.SyracuseClockExcess
import Collatz.RhinExplicit.ImprovedExplicit

/-!
# Two-torus circuit ceiling, 2-adic residue sharpening, and Steiner's 1-circuit theorem

In the `Aff(ℤ[1/6])` / two-torus reading of positive integer Collatz cycles, a periodic
odd orbit decomposes into `m ≥ 1` circuits `(k_j, ℓ_j)` (`k_j ≥ 1`, `ℓ_j ≥ 1`), where
circuit `j` starts at odd bottom `n_j` with `n_j + 1 = a_j * 2^(k_j)` (`a_j ≥ 1` odd),
runs `k_j - 1` clock-one Syracuse steps (`v₂ = 1`), and exits by a single step of
valuation `ℓ_j + 1 ≥ 2` to the next bottom `n_{j+1}` via
`a_j * 3^(k_j) - 1 = 2^(ℓ_j) * n_{j+1}`.

This file proves, with zero `sorry` and zero `native_decide`:

1. **Exact Syracuse-to-circuit bridge** (`circuit_from_syracuse`): any run of `k - 1`
   clock-one steps followed by a step of valuation `ℓ + 1 ≥ 2` produces the unique odd
   parameter `a ≥ 1` satisfying `n + 1 = a * 2^k` and `a * 3^k - 1 = 2^ℓ * n'`.
2. **General `m`-circuit Theorem C** (`twoTorus_product_identity`,
   `twoTorus_archimedean_lower`, `twoTorus_circuit_ceiling`,
   `twoTorus_twoAdic_residue_sharpening`, `twoTorus_circuit_ceiling_eq_iff`,
   `twoTorus_corner_bottom`, `twoTorus_corner_bottom_add_one`):
   - `2^L * ∏ (a_j * 2^(k_j) - 1) = ∏ (a_j * 3^(k_j) - 1)`,
   - `3^K < 2^(K + L)` and `2^L * ∏ (2^(k_j) - 1) ≤ ∏ (3^(k_j) - 1)`,
   - **`2`-adic residue sharpening:** for the canonical odd residue `ρ_j ∈ [1, 2^(ℓ_j + 1))`
     solving `ρ_j * 3^(k_j) ≡ 1 + 2^(ℓ_j) [MOD 2^(ℓ_j + 1)]`, we have `ρ_j ≤ a_j` and
     `2^L * ∏ (ρ_j * 2^(k_j) - 1) ≤ ∏ (ρ_j * 3^(k_j) - 1)`,
   - **Rigidity at `{1}`:** equality in the circuit ceiling holds iff `k_j = 1`, `ℓ_j = 1`,
     and `n_j = 1` for every `j`,
   - **Exact `2m`-corner identities** for `D * n_0` and `D * (n_0 + 1)` (`D = 2^(K+L) - 3^K`),
     specializing at `m = 1` to `D * a = 2^ℓ - 1`.
3. **Controls** (`rational_lap_7_23_fails_ceiling`, `rational_lap_7_23_fails_twoAdic`,
   `neg_collatz_5_7_reversed`): the `7/23` rational lap fails both the circuit ceiling
   (`8 > 4`) and its `2`-adic residue sharpening (`104 > 40`), while `3x - 1` reverses the
   ceiling at `{5, 7}` (and never exits the clock-one run at `{1}`, via `syracuseNeg_fixed_one`).
4. **Unconditional Steiner's 1-circuit theorem** (`steiner_one_circuit_syracuse`,
   `steiner_one_circuit_collatz`): every positive odd Syracuse cycle containing exactly
   one `v₂ ≥ 2` step (regardless of starting point) is the trivial cycle `{1}` (`n = 1, k = 1`),
   whose literal `Collatz.step` orbit is `1 → 4 → 2 → 1`. The Diophantine closure combines
   the repo's explicit Rhin bound `linFormHyp_rhin10_unitLcm_all_positive` (`k ≥ 923`) with
   two lower convergents of `log₂ 3`, `(19, 12)` (`k ∈ [6, 15]`) and `(1054, 665)`
   (`k ∈ [12, 1000]`), via elementary Bernoulli bounds — no `native_decide` and no case
   splitting on `k ∈ [6, 922]`.
-/

namespace Langlands
namespace TwoTorusCircuit

open Langlands.SyracuseClockExcess

/-! ## Section 1: Exact Syracuse-to-circuit bridge -/

private lemma odd_two_mul_add_one_mod_four {y : ℕ} (hy : Odd y) (h4 : 4 ∣ 3 * y + 1) :
    y % 4 = 1 := by
  obtain ⟨m, rfl⟩ := hy
  omega

/-- One Syracuse circuit starting at odd `n`: `k - 1` clock-one steps followed by
a closing step of valuation `ℓ + 1 ≥ 2`. Produces the unique odd parameter `a ≥ 1`
such that `n + 1 = a * 2^k` and `a * 3^k - 1 = 2^ℓ * syracuseStep^[k] n`. -/
theorem circuit_from_syracuse {n k : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    (hrun : ∀ j < k - 1, syracuseVal (syracuseStep^[j] n) = 1)
    (hclose : 2 ≤ syracuseVal (syracuseStep^[k - 1] n)) :
    let ℓ := syracuseVal (syracuseStep^[k - 1] n) - 1
    1 ≤ ℓ ∧
    ∃ a : ℕ, Odd a ∧ 1 ≤ a ∧
      n + 1 = a * 2 ^ k ∧
      a * 3 ^ k - 1 = 2 ^ ℓ * syracuseStep^[k] n := by
  intro ℓ
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; omega
  refine ⟨hℓ, ?_⟩
  set y := syracuseStep^[k - 1] n with hy_def
  have hy_odd : Odd y := odd_syracuseStep_iter hn (k - 1)
  have hid : 2 ^ (k - 1) * (y + 1) = 3 ^ (k - 1) * (n + 1) :=
    clockOne_run_identity hrun
  have hstep : 2 ^ (ℓ + 1) * syracuseStep y = 3 * y + 1 := by
    have hval : ℓ + 1 = syracuseVal y := by
      dsimp [ℓ]; rw [← hy_def]; omega
    rw [hval]
    exact two_pow_mul_syracuseStep y
  have h4dvd : 4 ∣ 3 * y + 1 := by
    rw [← hstep]
    have h2 : 2 ^ 2 ∣ 2 ^ (ℓ + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_left (by simpa using h2) _
  have hymod4 : y % 4 = 1 := odd_two_mul_add_one_mod_four hy_odd h4dvd
  have h2_dvd_y1 : 2 ∣ y + 1 := by omega
  have h4_ndvd_y1 : ¬ 4 ∣ y + 1 := by omega
  -- `2^k ∣ 2^(k-1) * (y + 1) = 3^(k-1) * (n + 1)`, and `Coprime (2^k) (3^(k-1))`.
  have h2k_dvd : 2 ^ k ∣ n + 1 := by
    have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hmul : 2 ^ k ∣ 3 ^ (k - 1) * (n + 1) := by
      rw [← hid, hpow]
      exact mul_dvd_mul_left (2 ^ (k - 1)) h2_dvd_y1
    have hcop : Nat.Coprime (2 ^ k) (3 ^ (k - 1)) :=
      (by decide : Nat.Coprime 2 3).pow k (k - 1)
    exact hcop.dvd_of_dvd_mul_left hmul
  obtain ⟨a, ha_eq⟩ := h2k_dvd
  have ha_eq' : n + 1 = a * 2 ^ k := by rw [ha_eq, mul_comm]
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul] at ha_eq'
    omega
  -- Cancel `2^(k-1)` in `hid` to get `y + 1 = 2 * a * 3^(k-1)`, hence `a` is odd.
  have hy1_eq : y + 1 = 2 * a * 3 ^ (k - 1) := by
    have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have h1 : 2 ^ (k - 1) * (y + 1) = 2 ^ (k - 1) * (2 * a * 3 ^ (k - 1)) := by
      rw [hid, ha_eq', hpow]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k - 1)) h1
  have ha_odd : Odd a := by
    by_contra hnot
    have ha_even : Even a := Nat.not_odd_iff_even.mp hnot
    obtain ⟨b, rfl⟩ := ha_even
    apply h4_ndvd_y1
    refine ⟨b * 3 ^ (k - 1), ?_⟩
    rw [hy1_eq]
    ring
  -- Now `3 * y + 1 = 2 * (a * 3^k - 1)` and `syracuseStep y = syracuseStep^[k] n`.
  have hnext : syracuseStep y = syracuseStep^[k] n := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk', Function.iterate_succ_apply']
  have h3k_pos : 1 ≤ a * 3 ^ k := Nat.mul_pos ha_pos (by positivity)
  have h3y1 : 3 * y + 1 = 2 * (a * 3 ^ k - 1) := by
    have hpow3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have h2eq : 3 * (y + 1) = 2 * (a * 3 ^ k) := by
      rw [hy1_eq, hpow3]; ring
    omega
  have hfinal : 2 * (a * 3 ^ k - 1) = 2 * (2 ^ ℓ * syracuseStep^[k] n) := by
    rw [← h3y1, ← hstep, ← hnext, pow_succ']
    ring
  refine ⟨a, ha_odd, ha_pos, ha_eq', ?_⟩
  omega

/-! ## Section 2: General `m`-circuit structure, product identity, ceiling, and `2`-adic sharpening -/

/-- Next index modulo `m` in `Fin m` (for `m ≥ 1`). -/
def nextIdx {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩

lemma nextIdx_bijective {m : ℕ} (hm : 0 < m) : Function.Bijective (nextIdx hm) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro i j hij
  have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
  apply Fin.ext
  by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
  · have hj' : j.1 + 1 = m := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
  · have hi' : i.1 + 1 = m := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
  · omega

/-- A positive integer `3x+1` cycle decomposed into `m ≥ 1` circuits `(k_j, ℓ_j)` with odd
bottoms `n_j` and odd parameters `a_j`. -/
structure CircuitCycle (m : ℕ) where
  hm : 0 < m
  k : Fin m → ℕ
  ℓ : Fin m → ℕ
  a : Fin m → ℕ
  n : Fin m → ℕ
  hk : ∀ j, 1 ≤ k j
  hℓ : ∀ j, 1 ≤ ℓ j
  ha_odd : ∀ j, Odd (a j)
  hn_odd : ∀ j, Odd (n j)
  hbottom : ∀ j, n j + 1 = a j * 2 ^ (k j)
  htop : ∀ j, a j * 3 ^ (k j) - 1 = 2 ^ (ℓ j) * n (nextIdx hm j)

namespace CircuitCycle

variable {m : ℕ} (C : CircuitCycle m)

lemma ha_pos (j : Fin m) : 1 ≤ C.a j := by
  obtain ⟨t, ht⟩ := C.ha_odd j
  omega

lemma hn_pos (j : Fin m) : 1 ≤ C.n j := by
  obtain ⟨t, ht⟩ := C.hn_odd j
  omega

lemma hn_eq (j : Fin m) : C.n j = C.a j * 2 ^ (C.k j) - 1 := by
  have := C.hbottom j
  omega

/-- Total rise steps `K = ∑ k_j`. -/
def K : ℕ := ∑ j : Fin m, C.k j

/-- Total drop excess `L = ∑ ℓ_j`. -/
def L : ℕ := ∑ j : Fin m, C.ℓ j

/-- **Theorem C(2) (Two-torus product identity):**
`2^L * ∏ (a_j * 2^(k_j) - 1) = ∏ (a_j * 3^(k_j) - 1)`. -/
theorem twoTorus_product_identity :
    2 ^ C.L * ∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1) =
      ∏ j : Fin m, (C.a j * 3 ^ (C.k j) - 1) := by
  have hperm : ∏ j : Fin m, C.n (nextIdx C.hm j) = ∏ j : Fin m, C.n j :=
    Fintype.prod_bijective (nextIdx C.hm) (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  calc
    2 ^ C.L * ∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)
        = (∏ j : Fin m, 2 ^ (C.ℓ j)) * (∏ j : Fin m, C.n j) := by
          rw [CircuitCycle.L, Finset.prod_pow_eq_pow_sum]
          congr 1
          exact Finset.prod_congr rfl (fun j _ => (C.hn_eq j).symm)
    _ = (∏ j : Fin m, 2 ^ (C.ℓ j)) * (∏ j : Fin m, C.n (nextIdx C.hm j)) := by
          rw [hperm]
    _ = ∏ j : Fin m, (2 ^ (C.ℓ j) * C.n (nextIdx C.hm j)) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ j : Fin m, (C.a j * 3 ^ (C.k j) - 1) := by
          exact Finset.prod_congr rfl (fun j _ => (C.htop j).symm)

private lemma factor_monotone {a r k : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (hk : 1 ≤ k) :
    (a * 3 ^ k - 1) * (r * 2 ^ k - 1) ≤ (r * 3 ^ k - 1) * (a * 2 ^ k - 1) := by
  have h2lt3 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h2lt3Z : (2 : ℤ) ^ k < (3 : ℤ) ^ k := by exact_mod_cast h2lt3
  have hraZ : (r : ℤ) ≤ (a : ℤ) := by exact_mod_cast hra
  have ha : 1 ≤ a := le_trans hr hra
  have h1 : 1 ≤ a * 3 ^ k := Nat.mul_pos ha (by positivity)
  have h2 : 1 ≤ r * 2 ^ k := Nat.mul_pos hr (by positivity)
  have h3 : 1 ≤ r * 3 ^ k := Nat.mul_pos hr (by positivity)
  have h4 : 1 ≤ a * 2 ^ k := Nat.mul_pos ha (by positivity)
  zify [h1, h2, h3, h4]
  have hdiff : ((r : ℤ) * 3 ^ k - 1) * ((a : ℤ) * 2 ^ k - 1) -
      ((a : ℤ) * 3 ^ k - 1) * ((r : ℤ) * 2 ^ k - 1) =
      ((a : ℤ) - (r : ℤ)) * ((3 : ℤ) ^ k - (2 : ℤ) ^ k) := by ring
  have hnonneg : 0 ≤ ((a : ℤ) - (r : ℤ)) * ((3 : ℤ) ^ k - (2 : ℤ) ^ k) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma factor_strict_arch {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    3 ^ k * (a * 2 ^ k - 1) < 2 ^ k * (a * 3 ^ k - 1) := by
  have h2lt3 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h2lt3Z : (2 : ℤ) ^ k < (3 : ℤ) ^ k := by exact_mod_cast h2lt3
  have h1 : 1 ≤ a * 2 ^ k := Nat.mul_pos ha (by positivity)
  have h2 : 1 ≤ a * 3 ^ k := Nat.mul_pos ha (by positivity)
  zify [h1, h2]
  have hdiff : (2 : ℤ) ^ k * ((a : ℤ) * 3 ^ k - 1) -
      (3 : ℤ) ^ k * ((a : ℤ) * 2 ^ k - 1) = (3 : ℤ) ^ k - (2 : ℤ) ^ k := by ring
  linarith

/-- **Theorem C(3a) (Strict archimedean lower bound):** `3^K < 2^(K + L)`. -/
theorem twoTorus_archimedean_lower : 3 ^ C.K < 2 ^ (C.K + C.L) := by
  have hprod_lt :
      ∏ j : Fin m, (3 ^ (C.k j) * (C.a j * 2 ^ (C.k j) - 1)) <
        ∏ j : Fin m, (2 ^ (C.k j) * (C.a j * 3 ^ (C.k j) - 1)) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, C.hm⟩, Finset.mem_univ _⟩
    have hpos_f : ∀ j : Fin m, 0 < 3 ^ (C.k j) * (C.a j * 2 ^ (C.k j) - 1) := fun j => by
      have hpos : 0 < C.a j * 2 ^ (C.k j) - 1 := by rw [← C.hn_eq j]; exact C.hn_pos j
      exact Nat.mul_pos (by positivity) hpos
    have hlt_f : ∀ j : Fin m, 3 ^ (C.k j) * (C.a j * 2 ^ (C.k j) - 1) <
        2 ^ (C.k j) * (C.a j * 3 ^ (C.k j) - 1) := fun j => factor_strict_arch (C.ha_pos j) (C.hk j)
    generalize (Finset.univ : Finset (Fin m)) = S at hne ⊢
    induction S using Finset.induction_on with
    | empty => exact absurd hne Finset.not_nonempty_empty
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · simpa using hlt_f a
        · exact Nat.mul_lt_mul_of_lt_of_lt (hlt_f a) (ih hsne)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod_lt
  rw [← C.twoTorus_product_identity] at hprod_lt
  have hrew : 2 ^ C.K * (2 ^ C.L * ∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) =
      2 ^ (C.K + C.L) * ∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1) := by
    rw [pow_add, mul_assoc]
  rw [show ∑ j : Fin m, C.k j = C.K from rfl] at hprod_lt
  rw [hrew] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- **Generalized circuit ceiling from any pointwise lower bounds `1 ≤ r_j ≤ a_j`:**
`2^L * ∏ (r_j * 2^(k_j) - 1) ≤ ∏ (r_j * 3^(k_j) - 1)`. -/
theorem twoTorus_circuit_ceiling_of_lower (r : Fin m → ℕ)
    (hr_pos : ∀ j, 1 ≤ r j) (hr_le : ∀ j, r j ≤ C.a j) :
    2 ^ C.L * ∏ j : Fin m, (r j * 2 ^ (C.k j) - 1) ≤
      ∏ j : Fin m, (r j * 3 ^ (C.k j) - 1) := by
  have hprod_le :
      ∏ j : Fin m, ((C.a j * 3 ^ (C.k j) - 1) * (r j * 2 ^ (C.k j) - 1)) ≤
        ∏ j : Fin m, ((r j * 3 ^ (C.k j) - 1) * (C.a j * 2 ^ (C.k j) - 1)) :=
    Finset.prod_le_prod' (fun j _ => factor_monotone (hr_pos j) (hr_le j) (C.hk j))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← C.twoTorus_product_identity] at hprod_le
  have hP_pos : 0 < ∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1) :=
    Finset.prod_pos (fun j _ => by rw [← C.hn_eq j]; exact C.hn_pos j)
  have hlhs : 2 ^ C.L * (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) *
      (∏ j : Fin m, (r j * 2 ^ (C.k j) - 1)) =
      (2 ^ C.L * ∏ j : Fin m, (r j * 2 ^ (C.k j) - 1)) *
        (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) := by ring
  rw [hlhs] at hprod_le
  exact Nat.le_of_mul_le_mul_right hprod_le hP_pos

/-- **Theorem C(3b) (Circuit ceiling):** `2^L * ∏ (2^(k_j) - 1) ≤ ∏ (3^(k_j) - 1)`. -/
theorem twoTorus_circuit_ceiling :
    2 ^ C.L * ∏ j : Fin m, (2 ^ (C.k j) - 1) ≤ ∏ j : Fin m, (3 ^ (C.k j) - 1) := by
  simpa using C.twoTorus_circuit_ceiling_of_lower (fun _ => 1) (fun _ => le_rfl) C.ha_pos

/-! ### Canonical `2`-adic residue sharpening `ρ_j` -/

/-- The canonical odd residue `ρ(k, ℓ) ∈ [1, 2^(ℓ+1))` solving
`ρ * 3^k ≡ 1 + 2^ℓ [MOD 2^(ℓ+1)]`. -/
def twoAdicResidue (k ℓ : ℕ) : ℕ :=
  (((1 + 2 ^ ℓ : ZMod (2 ^ (ℓ + 1))) * ((3 : ZMod (2 ^ (ℓ + 1))) ^ k)⁻¹)).val

lemma twoAdicResidue_lt (k ℓ : ℕ) : twoAdicResidue k ℓ < 2 ^ (ℓ + 1) := by
  have : NeZero (2 ^ (ℓ + 1)) := ⟨by positivity⟩
  exact ZMod.val_lt _

lemma twoAdicResidue_spec (k ℓ : ℕ) :
    ((twoAdicResidue k ℓ : ZMod (2 ^ (ℓ + 1))) * (3 : ZMod (2 ^ (ℓ + 1))) ^ k) =
      (1 + 2 ^ ℓ : ZMod (2 ^ (ℓ + 1))) := by
  have : NeZero (2 ^ (ℓ + 1)) := ⟨by positivity⟩
  have hunit : IsUnit ((3 : ZMod (2 ^ (ℓ + 1))) ^ k) := by
    have hcop : Nat.Coprime (3 ^ k) (2 ^ (ℓ + 1)) :=
      (by decide : Nat.Coprime 3 2).pow k (ℓ + 1)
    have h := (ZMod.isUnit_iff_coprime (3 ^ k) (2 ^ (ℓ + 1))).mpr hcop
    simpa [Nat.cast_pow] using h
  simp only [twoAdicResidue, ZMod.natCast_zmod_val]
  rw [mul_assoc, ZMod.inv_mul_of_unit _ hunit, mul_one]

lemma twoAdicResidue_eq_of_mod {k ℓ r : ℕ} (hr_lt : r < 2 ^ (ℓ + 1))
    (hcongr : r * 3 ^ k ≡ 1 + 2 ^ ℓ [MOD 2 ^ (ℓ + 1)]) :
    twoAdicResidue k ℓ = r := by
  have : NeZero (2 ^ (ℓ + 1)) := ⟨by positivity⟩
  have hz : ((r : ZMod (2 ^ (ℓ + 1))) * (3 : ZMod (2 ^ (ℓ + 1))) ^ k) =
      (1 + 2 ^ ℓ : ZMod (2 ^ (ℓ + 1))) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongr
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h
  have hunit : IsUnit ((3 : ZMod (2 ^ (ℓ + 1))) ^ k) := by
    have hcop : Nat.Coprime (3 ^ k) (2 ^ (ℓ + 1)) :=
      (by decide : Nat.Coprime 3 2).pow k (ℓ + 1)
    have h := (ZMod.isUnit_iff_coprime (3 ^ k) (2 ^ (ℓ + 1))).mpr hcop
    simpa [Nat.cast_pow] using h
  have heqZ : (twoAdicResidue k ℓ : ZMod (2 ^ (ℓ + 1))) = (r : ZMod (2 ^ (ℓ + 1))) :=
    hunit.mul_right_cancel ((twoAdicResidue_spec k ℓ).trans hz.symm)
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp heqZ
  rw [Nat.ModEq, Nat.mod_eq_of_lt (twoAdicResidue_lt k ℓ), Nat.mod_eq_of_lt hr_lt] at hmod
  exact hmod

lemma twoAdicResidue_odd (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Odd (twoAdicResidue k ℓ) := by
  have hspec := twoAdicResidue_spec k ℓ
  have hmod : twoAdicResidue k ℓ * 3 ^ k ≡ 1 + 2 ^ ℓ [MOD 2 ^ (ℓ + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hspec
  have h2dvd : 2 ∣ 2 ^ (ℓ + 1) := dvd_pow_self 2 (by omega)
  have hmod2 : twoAdicResidue k ℓ * 3 ^ k ≡ 1 + 2 ^ ℓ [MOD 2] := hmod.of_dvd h2dvd
  have h2l : 2 ∣ 2 ^ ℓ := dvd_pow_self 2 (by omega)
  by_contra hnot
  have hev : Even (twoAdicResidue k ℓ) := Nat.not_odd_iff_even.mp hnot
  obtain ⟨t, ht⟩ := hev
  obtain ⟨s, hs⟩ := h2l
  have h0 : (twoAdicResidue k ℓ * 3 ^ k) % 2 = 0 := by
    rw [ht]
    have : (t + t) * 3 ^ k = 2 * (t * 3 ^ k) := by ring
    rw [this]; omega
  have h1 : (1 + 2 ^ ℓ) % 2 = 1 := by rw [hs]; omega
  rw [Nat.ModEq, h0, h1] at hmod2
  omega

lemma twoAdicResidue_pos (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 1 ≤ twoAdicResidue k ℓ := by
  obtain ⟨t, ht⟩ := twoAdicResidue_odd k ℓ hℓ
  omega

lemma twoAdicResidue_le_a (j : Fin m) :
    twoAdicResidue (C.k j) (C.ℓ j) ≤ C.a j := by
  have : NeZero (2 ^ (C.ℓ j + 1)) := ⟨by positivity⟩
  have htop := C.htop j
  have ha3 : 1 ≤ C.a j * 3 ^ (C.k j) := Nat.mul_pos (C.ha_pos j) (by positivity)
  have ha3_eq : C.a j * 3 ^ (C.k j) = 2 ^ (C.ℓ j) * C.n (nextIdx C.hm j) + 1 := by omega
  obtain ⟨q, hq⟩ := C.hn_odd (nextIdx C.hm j)
  have hcongr : C.a j * 3 ^ (C.k j) ≡ 1 + 2 ^ (C.ℓ j) [MOD 2 ^ (C.ℓ j + 1)] := by
    rw [ha3_eq, hq]
    have hmul : 2 ^ (C.ℓ j) * (2 * q + 1) + 1 = (1 + 2 ^ (C.ℓ j)) + q * 2 ^ (C.ℓ j + 1) := by
      rw [pow_succ]; ring
    rw [hmul, Nat.ModEq, Nat.add_mul_mod_self_right]
  have hz : ((C.a j : ZMod (2 ^ (C.ℓ j + 1))) * (3 : ZMod (2 ^ (C.ℓ j + 1))) ^ (C.k j)) =
      (1 + 2 ^ (C.ℓ j) : ZMod (2 ^ (C.ℓ j + 1))) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongr
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h
  have hunit : IsUnit ((3 : ZMod (2 ^ (C.ℓ j + 1))) ^ (C.k j)) := by
    have hcop : Nat.Coprime (3 ^ (C.k j)) (2 ^ (C.ℓ j + 1)) :=
      (by decide : Nat.Coprime 3 2).pow (C.k j) (C.ℓ j + 1)
    have h := (ZMod.isUnit_iff_coprime (3 ^ (C.k j)) (2 ^ (C.ℓ j + 1))).mpr hcop
    simpa [Nat.cast_pow] using h
  have ha_mod : (C.a j : ZMod (2 ^ (C.ℓ j + 1))) =
      (twoAdicResidue (C.k j) (C.ℓ j) : ZMod (2 ^ (C.ℓ j + 1))) := by
    have hmul := hz.trans (twoAdicResidue_spec (C.k j) (C.ℓ j)).symm
    exact hunit.mul_right_cancel hmul
  have hmod_nat : C.a j % 2 ^ (C.ℓ j + 1) = twoAdicResidue (C.k j) (C.ℓ j) := by
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp ha_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (twoAdicResidue_lt _ _)] at h1
    exact h1
  rw [← hmod_nat]
  exact Nat.mod_le _ _

/-- **2-adic residue sharpening of Theorem C:**
`2^L * ∏ (ρ_j * 2^(k_j) - 1) ≤ ∏ (ρ_j * 3^(k_j) - 1)` where `ρ_j = twoAdicResidue (k_j) (ℓ_j)`. -/
theorem twoTorus_twoAdic_residue_sharpening :
    2 ^ C.L * ∏ j : Fin m, (twoAdicResidue (C.k j) (C.ℓ j) * 2 ^ (C.k j) - 1) ≤
      ∏ j : Fin m, (twoAdicResidue (C.k j) (C.ℓ j) * 3 ^ (C.k j) - 1) :=
  C.twoTorus_circuit_ceiling_of_lower
    (fun j => twoAdicResidue (C.k j) (C.ℓ j))
    (fun j => twoAdicResidue_pos (C.k j) (C.ℓ j) (C.hℓ j))
    C.twoAdicResidue_le_a

/-! ### Theorem C(4): Equality rigidity at `{1}` -/

private lemma three_pow_mod_three (k : ℕ) (hk : 1 ≤ k) : 3 ^ k % 3 = 0 := by
  have : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  exact Nat.mod_eq_zero_of_dvd this

private lemma two_pow_mod_three_of_even {k : ℕ} (he : Even k) : 2 ^ k % 3 = 1 := by
  obtain ⟨t, rfl⟩ := he
  induction t with
  | zero => decide
  | succ t ih =>
    have : 2 ^ (t + 1 + (t + 1)) = 4 * 2 ^ (t + t) := by
      rw [show t + 1 + (t + 1) = (t + t) + 2 by omega, pow_add]; ring
    rw [this, Nat.mul_mod, ih]

private lemma three_pow_mod_eight_of_odd {k : ℕ} (ho : Odd k) : 3 ^ k % 8 = 3 := by
  obtain ⟨t, rfl⟩ := ho
  induction t with
  | zero => decide
  | succ t ih =>
    have : 3 ^ (2 * (t + 1) + 1) = 9 * 3 ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]; ring
    rw [this, Nat.mul_mod, ih]

private lemma prod_lt_prod_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i)
    (hpos : ∀ i ∈ s, 0 < g i)
    (hex : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  obtain ⟨i₀, hi₀, hlt⟩ := hex
  rw [← Finset.mul_prod_erase s f hi₀, ← Finset.mul_prod_erase s g hi₀]
  have hrest_le : ∏ i ∈ s.erase i₀, f i ≤ ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_le_prod' (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  have hrest_pos : 0 < ∏ i ∈ s.erase i₀, g i :=
    Finset.prod_pos (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest_le) (Nat.mul_lt_mul_of_pos_right hlt hrest_pos)

/-- **Theorem C(4) (Rigidity at `{1}`):** Equality in the circuit ceiling holds iff
every circuit is `(k_j, ℓ_j) = (1, 1)` with bottom `n_j = 1`. -/
theorem twoTorus_circuit_ceiling_eq_iff :
    2 ^ C.L * ∏ j : Fin m, (2 ^ (C.k j) - 1) = ∏ j : Fin m, (3 ^ (C.k j) - 1) ↔
      ∀ j : Fin m, C.k j = 1 ∧ C.ℓ j = 1 ∧ C.n j = 1 := by
  constructor
  · intro heq
    -- First show `a j = 1` for every `j`.
    have hprod_eq :
        ∏ j : Fin m, ((C.a j * 3 ^ (C.k j) - 1) * (2 ^ (C.k j) - 1)) =
          ∏ j : Fin m, ((3 ^ (C.k j) - 1) * (C.a j * 2 ^ (C.k j) - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← C.twoTorus_product_identity]
      calc
        2 ^ C.L * (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) *
            (∏ j : Fin m, (2 ^ (C.k j) - 1))
            = (2 ^ C.L * ∏ j : Fin m, (2 ^ (C.k j) - 1)) *
                (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) := by ring
        _ = (∏ j : Fin m, (3 ^ (C.k j) - 1)) *
              (∏ j : Fin m, (C.a j * 2 ^ (C.k j) - 1)) := by rw [heq]
    have ha_one : ∀ j : Fin m, C.a j = 1 := by
      intro j₀
      by_contra hne
      have ha_ge2 : 2 ≤ C.a j₀ := by have := C.ha_pos j₀; omega
      have hstrict :
          (C.a j₀ * 3 ^ (C.k j₀) - 1) * (2 ^ (C.k j₀) - 1) <
            (3 ^ (C.k j₀) - 1) * (C.a j₀ * 2 ^ (C.k j₀) - 1) := by
        have h2lt3 : 2 ^ (C.k j₀) < 3 ^ (C.k j₀) :=
          Nat.pow_lt_pow_left (by norm_num) (by have := C.hk j₀; omega)
        have h2lt3Z : (2 : ℤ) ^ (C.k j₀) < (3 : ℤ) ^ (C.k j₀) := by exact_mod_cast h2lt3
        have haZ : (2 : ℤ) ≤ (C.a j₀ : ℤ) := by exact_mod_cast ha_ge2
        have h1 : 1 ≤ C.a j₀ * 3 ^ (C.k j₀) := Nat.mul_pos (C.ha_pos j₀) (by positivity)
        have h2 : 1 ≤ 2 ^ (C.k j₀) := Nat.one_le_pow _ _ (by norm_num)
        have h3 : 1 ≤ 3 ^ (C.k j₀) := Nat.one_le_pow _ _ (by norm_num)
        have h4 : 1 ≤ C.a j₀ * 2 ^ (C.k j₀) := Nat.mul_pos (C.ha_pos j₀) (by positivity)
        zify [h1, h2, h3, h4]
        have hdiff : ((3 : ℤ) ^ (C.k j₀) - 1) * ((C.a j₀ : ℤ) * 2 ^ (C.k j₀) - 1) -
            ((C.a j₀ : ℤ) * 3 ^ (C.k j₀) - 1) * ((2 : ℤ) ^ (C.k j₀) - 1) =
            ((C.a j₀ : ℤ) - 1) * ((3 : ℤ) ^ (C.k j₀) - (2 : ℤ) ^ (C.k j₀)) := by ring
        have hpos : 0 < ((C.a j₀ : ℤ) - 1) * ((3 : ℤ) ^ (C.k j₀) - (2 : ℤ) ^ (C.k j₀)) :=
          mul_pos (by linarith) (by linarith)
        linarith
      have hlt_all :
          ∏ j : Fin m, ((C.a j * 3 ^ (C.k j) - 1) * (2 ^ (C.k j) - 1)) <
            ∏ j : Fin m, ((3 ^ (C.k j) - 1) * (C.a j * 2 ^ (C.k j) - 1)) := by
        apply prod_lt_prod_nat
        · intro j _
          simpa using factor_monotone (r := 1) le_rfl (C.ha_pos j) (C.hk j)
        · intro j _
          have h1 : 0 < 3 ^ (C.k j) - 1 := by
            have : 3 ≤ 3 ^ (C.k j) :=
              le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (C.hk j))
            omega
          have h2 : 0 < C.a j * 2 ^ (C.k j) - 1 := by
            rw [← C.hn_eq j]; exact C.hn_pos j
          exact Nat.mul_pos h1 h2
        · exact ⟨j₀, Finset.mem_univ j₀, hstrict⟩
      omega
    -- Now every circuit satisfies `3^(k_j) - 1 = 2^(ℓ_j) * (2^(k_{j+1}) - 1)`.
    have hrel : ∀ j : Fin m, 3 ^ (C.k j) - 1 = 2 ^ (C.ℓ j) * (2 ^ (C.k (nextIdx C.hm j)) - 1) := by
      intro j
      have h1 := C.htop j
      rw [ha_one j, one_mul, C.hn_eq, ha_one, one_mul] at h1
      exact h1
    -- Step 1: every `k (nextIdx j)` is odd (mod 3).
    have hk_odd_next : ∀ j : Fin m, Odd (C.k (nextIdx C.hm j)) := by
      intro j
      by_contra hnot
      have hev : Even (C.k (nextIdx C.hm j)) := Nat.not_odd_iff_even.mp hnot
      have h3dvd : 3 ∣ 2 ^ (C.k (nextIdx C.hm j)) - 1 := by
        have hmod := two_pow_mod_three_of_even hev
        have hpos : 1 ≤ 2 ^ (C.k (nextIdx C.hm j)) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have h3dvd_lhs : 3 ∣ 3 ^ (C.k j) - 1 := by
        rw [hrel j]
        exact dvd_mul_of_dvd_right h3dvd _
      have hmod3 := three_pow_mod_three (C.k j) (C.hk j)
      have hpos3 : 1 ≤ 3 ^ (C.k j) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hk_odd : ∀ j : Fin m, Odd (C.k j) := by
      intro j
      obtain ⟨i, rfl⟩ := (nextIdx_bijective C.hm).surjective j
      exact hk_odd_next i
    -- Step 2: since `k_j` is odd, `3^(k_j) ≡ 3 (mod 8)`, so `4 ∤ 3^(k_j) - 1`, hence `ℓ_j = 1`.
    have hℓ_one : ∀ j : Fin m, C.ℓ j = 1 := by
      intro j
      have hmod8 := three_pow_mod_eight_of_odd (hk_odd j)
      have hpos3 : 1 ≤ 3 ^ (C.k j) := Nat.one_le_pow _ _ (by norm_num)
      have h4ndvd : ¬ 4 ∣ 3 ^ (C.k j) - 1 := by omega
      by_contra hne
      have hge2 : 2 ≤ C.ℓ j := by have := C.hℓ j; omega
      have h4dvd : 4 ∣ 2 ^ (C.ℓ j) := by
        simpa using Nat.pow_dvd_pow 2 hge2
      exact h4ndvd (by rw [hrel j]; exact dvd_mul_of_dvd_left h4dvd _)
    -- Step 3: `3^(k_j) + 1 = 2^(k_{j+1} + 1)`, and `3^(k_j) + 1 ≡ 4 (mod 8)`, so `k_{j+1} = 1`.
    have hk_one_next : ∀ j : Fin m, C.k (nextIdx C.hm j) = 1 := by
      intro j
      have hr := hrel j
      rw [hℓ_one j, pow_one] at hr
      have hpos3 : 1 ≤ 3 ^ (C.k j) := Nat.one_le_pow _ _ (by norm_num)
      have hpos2 : 1 ≤ 2 ^ (C.k (nextIdx C.hm j)) := Nat.one_le_pow _ _ (by norm_num)
      have heq2 : 3 ^ (C.k j) + 1 = 2 ^ (C.k (nextIdx C.hm j) + 1) := by
        rw [pow_succ']; omega
      have hmod8 := three_pow_mod_eight_of_odd (hk_odd j)
      have h8ndvd : ¬ 8 ∣ 3 ^ (C.k j) + 1 := by omega
      by_contra hne
      have hge2 : 2 ≤ C.k (nextIdx C.hm j) := by have := C.hk (nextIdx C.hm j); omega
      have h8dvd : 8 ∣ 2 ^ (C.k (nextIdx C.hm j) + 1) := by
        simpa using Nat.pow_dvd_pow 2 (show 3 ≤ C.k (nextIdx C.hm j) + 1 by omega)
      exact h8ndvd (heq2 ▸ h8dvd)
    intro j
    obtain ⟨i, rfl⟩ := (nextIdx_bijective C.hm).surjective j
    have hk1 := hk_one_next i
    have hℓ1 := hℓ_one (nextIdx C.hm i)
    have hn1 : C.n (nextIdx C.hm i) = 1 := by
      rw [C.hn_eq, ha_one, hk1]; norm_num
    exact ⟨hk1, hℓ1, hn1⟩
  · intro hall
    have hL : C.L = m := by
      unfold CircuitCycle.L
      simp [fun j => (hall j).2.1]
    rw [hL]
    simp [fun j => (hall j).1]

/-! ### Theorem C(5): Exact `2m`-corner identities and `m = 1` specialization -/

/-- Partial rise sum `K_pref r = ∑_{i < r} k_i`. -/
def Kpref (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if h : i < m then C.k ⟨i, h⟩ else 0

/-- Partial drop sum `L_pref r = ∑_{i < r} ℓ_i`. -/
def Lpref (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if h : i < m then C.ℓ ⟨i, h⟩ else 0

lemma Kpref_zero : C.Kpref 0 = 0 := rfl
lemma Lpref_zero : C.Lpref 0 = 0 := rfl

lemma Kpref_succ {r : ℕ} (hr : r < m) :
    C.Kpref (r + 1) = C.Kpref r + C.k ⟨r, hr⟩ := by
  simp [Kpref, Finset.sum_range_succ, hr]

lemma Lpref_succ {r : ℕ} (hr : r < m) :
    C.Lpref (r + 1) = C.Lpref r + C.ℓ ⟨r, hr⟩ := by
  simp [Lpref, Finset.sum_range_succ, hr]

lemma Kpref_m : C.Kpref m = C.K := by
  unfold Kpref K
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < m then C.k ⟨i, h⟩ else 0) m]
  exact Finset.sum_congr rfl (fun j _ => dif_pos j.2)

lemma Lpref_m : C.Lpref m = C.L := by
  unfold Lpref L
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < m then C.ℓ ⟨i, h⟩ else 0) m]
  exact Finset.sum_congr rfl (fun j _ => dif_pos j.2)

lemma Kpref_le_K {r : ℕ} (hr : r ≤ m) : C.Kpref r ≤ C.K := by
  rw [← C.Kpref_m]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

/-- Single-circuit linear transition for bottoms:
`2^(k_j + ℓ_j) * n_{j+1} + 2^(k_j) = 3^(k_j) * (n_j + 1)`. -/
lemma circuit_linear_step (j : Fin m) :
    2 ^ (C.k j + C.ℓ j) * C.n (nextIdx C.hm j) + 2 ^ (C.k j) =
      3 ^ (C.k j) * (C.n j + 1) := by
  have ha3 : 1 ≤ C.a j * 3 ^ (C.k j) := Nat.mul_pos (C.ha_pos j) (by positivity)
  have h1 : C.a j * 3 ^ (C.k j) = 2 ^ (C.ℓ j) * C.n (nextIdx C.hm j) + 1 := by
    have := C.htop j; omega
  calc
    2 ^ (C.k j + C.ℓ j) * C.n (nextIdx C.hm j) + 2 ^ (C.k j)
        = 2 ^ (C.k j) * (2 ^ (C.ℓ j) * C.n (nextIdx C.hm j) + 1) := by
          rw [pow_add]; ring
    _ = 2 ^ (C.k j) * (C.a j * 3 ^ (C.k j)) := by rw [← h1]
    _ = 3 ^ (C.k j) * (C.a j * 2 ^ (C.k j)) := by ring
    _ = 3 ^ (C.k j) * (C.n j + 1) := by rw [← C.hbottom j]

/-- **Theorem C(5a) (Exact `2m`-corner identity for `D * n_0`):**
`(2^(K + L) - 3^K) * n_0 = ∑_{j < m} (3^(k_j) - 2^(k_j)) * 3^(K - K_{j+1}) * 2^(K_j + L_j)`. -/
theorem twoTorus_corner_bottom :
    (2 ^ (C.K + C.L) - 3 ^ C.K) * C.n ⟨0, C.hm⟩ =
      ∑ j ∈ Finset.range m,
        if hj : j < m then
          (3 ^ (C.k ⟨j, hj⟩) - 2 ^ (C.k ⟨j, hj⟩)) *
            3 ^ (C.K - C.Kpref (j + 1)) * 2 ^ (C.Kpref j + C.Lpref j)
        else 0 := by
  have htel : ∀ r ≤ m,
      3 ^ (C.K - C.Kpref r) * 2 ^ (C.Kpref r + C.Lpref r) * C.n ⟨r % m, Nat.mod_lt _ C.hm⟩ =
        3 ^ C.K * C.n ⟨0, C.hm⟩ +
          ∑ j ∈ Finset.range r,
            if hj : j < m then
              (3 ^ (C.k ⟨j, hj⟩) - 2 ^ (C.k ⟨j, hj⟩)) *
                3 ^ (C.K - C.Kpref (j + 1)) * 2 ^ (C.Kpref j + C.Lpref j)
            else 0 := by
    intro r hr
    induction r with
    | zero =>
      simp [Kpref_zero, Lpref_zero, Nat.zero_mod]
    | succ r ih =>
      have hrlt : r < m := by omega
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, dif_pos hrlt, ← add_assoc]
      have hmod_r : r % m = r := Nat.mod_eq_of_lt hrlt
      have hnext_eq : (⟨(r + 1) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = nextIdx C.hm ⟨r, hrlt⟩ := rfl
      have hKstep : C.K - C.Kpref r = (C.K - C.Kpref (r + 1)) + C.k ⟨r, hrlt⟩ := by
        have hle := C.Kpref_le_K hr
        rw [C.Kpref_succ hrlt] at hle ⊢
        omega
      have hstep := C.circuit_linear_step ⟨r, hrlt⟩
      have h2le3 : 2 ^ (C.k ⟨r, hrlt⟩) ≤ 3 ^ (C.k ⟨r, hrlt⟩) :=
        Nat.pow_le_pow_left (by norm_num) _
      have hdiff_step :
          2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) * C.n (nextIdx C.hm ⟨r, hrlt⟩) =
            3 ^ (C.k ⟨r, hrlt⟩) * C.n ⟨r, hrlt⟩ + (3 ^ (C.k ⟨r, hrlt⟩) - 2 ^ (C.k ⟨r, hrlt⟩)) := by
        have hmul : 3 ^ (C.k ⟨r, hrlt⟩) * (C.n ⟨r, hrlt⟩ + 1) =
            3 ^ (C.k ⟨r, hrlt⟩) * C.n ⟨r, hrlt⟩ + 3 ^ (C.k ⟨r, hrlt⟩) := by ring
        omega
      rw [hnext_eq]
      have hpow2 : 2 ^ (C.Kpref (r + 1) + C.Lpref (r + 1)) =
          2 ^ (C.Kpref r + C.Lpref r) * 2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) := by
        rw [C.Kpref_succ hrlt, C.Lpref_succ hrlt, ← pow_add]; congr 1; ring
      calc
        3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref (r + 1) + C.Lpref (r + 1)) *
            C.n (nextIdx C.hm ⟨r, hrlt⟩)
            = 3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref r + C.Lpref r) *
                (2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) * C.n (nextIdx C.hm ⟨r, hrlt⟩)) := by
              rw [hpow2]; ring
        _ = 3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref r + C.Lpref r) *
              (3 ^ (C.k ⟨r, hrlt⟩) * C.n ⟨r, hrlt⟩ +
                (3 ^ (C.k ⟨r, hrlt⟩) - 2 ^ (C.k ⟨r, hrlt⟩))) := by
              rw [hdiff_step]
        _ = 3 ^ (C.K - C.Kpref r) * 2 ^ (C.Kpref r + C.Lpref r) * C.n ⟨r, hrlt⟩ +
              (3 ^ (C.k ⟨r, hrlt⟩) - 2 ^ (C.k ⟨r, hrlt⟩)) *
                3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref r + C.Lpref r) := by
              rw [hKstep, pow_add]; ring
        _ = 3 ^ C.K * C.n ⟨0, C.hm⟩ +
              (∑ j ∈ Finset.range r,
                if hj : j < m then
                  (3 ^ (C.k ⟨j, hj⟩) - 2 ^ (C.k ⟨j, hj⟩)) *
                    3 ^ (C.K - C.Kpref (j + 1)) * 2 ^ (C.Kpref j + C.Lpref j)
                else 0) +
              (3 ^ (C.k ⟨r, hrlt⟩) - 2 ^ (C.k ⟨r, hrlt⟩)) *
                3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref r + C.Lpref r) := by
              have hfin : (⟨r, hrlt⟩ : Fin m) = ⟨r % m, Nat.mod_lt _ C.hm⟩ := by
                ext; exact hmod_r.symm
              rw [hfin, ih']
  have hfull := htel m le_rfl
  rw [C.Kpref_m, C.Lpref_m, Nat.sub_self, pow_zero, one_mul] at hfull
  have hmodm : (⟨m % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨0, C.hm⟩ := by
    ext; exact Nat.mod_self m
  rw [hmodm] at hfull
  have hD : 3 ^ C.K < 2 ^ (C.K + C.L) := C.twoTorus_archimedean_lower
  rw [Nat.sub_mul]
  omega

/-- **Theorem C(5b) (Exact `2m`-corner identity for `D * (n_0 + 1)`):**
`(2^(K + L) - 3^K) * (n_0 + 1) = ∑_{j < m} (2^(ℓ_j) - 1) * 3^(K - K_{j+1}) * 2^(K_{j+1} + L_j)`. -/
theorem twoTorus_corner_bottom_add_one :
    (2 ^ (C.K + C.L) - 3 ^ C.K) * (C.n ⟨0, C.hm⟩ + 1) =
      ∑ j ∈ Finset.range m,
        if hj : j < m then
          (2 ^ (C.ℓ ⟨j, hj⟩) - 1) *
            3 ^ (C.K - C.Kpref (j + 1)) * 2 ^ (C.Kpref (j + 1) + C.Lpref j)
        else 0 := by
  have htel : ∀ r ≤ m,
      3 ^ (C.K - C.Kpref r) * 2 ^ (C.Kpref r + C.Lpref r) * (C.n ⟨r % m, Nat.mod_lt _ C.hm⟩ + 1) =
        3 ^ C.K * (C.n ⟨0, C.hm⟩ + 1) +
          ∑ j ∈ Finset.range r,
            if hj : j < m then
              (2 ^ (C.ℓ ⟨j, hj⟩) - 1) *
                3 ^ (C.K - C.Kpref (j + 1)) * 2 ^ (C.Kpref (j + 1) + C.Lpref j)
            else 0 := by
    intro r hr
    induction r with
    | zero =>
      simp [Kpref_zero, Lpref_zero, Nat.zero_mod]
    | succ r ih =>
      have hrlt : r < m := by omega
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, dif_pos hrlt, ← add_assoc]
      have hmod_r : r % m = r := Nat.mod_eq_of_lt hrlt
      have hnext_eq : (⟨(r + 1) % m, Nat.mod_lt _ C.hm⟩ : Fin m) = nextIdx C.hm ⟨r, hrlt⟩ := rfl
      have hKstep : C.K - C.Kpref r = (C.K - C.Kpref (r + 1)) + C.k ⟨r, hrlt⟩ := by
        have hle := C.Kpref_le_K hr
        rw [C.Kpref_succ hrlt] at hle ⊢
        omega
      have hstep := C.circuit_linear_step ⟨r, hrlt⟩
      have hdiff_step :
          2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) * (C.n (nextIdx C.hm ⟨r, hrlt⟩) + 1) =
            3 ^ (C.k ⟨r, hrlt⟩) * (C.n ⟨r, hrlt⟩ + 1) +
              (2 ^ (C.ℓ ⟨r, hrlt⟩) - 1) * 2 ^ (C.k ⟨r, hrlt⟩) := by
        have hmul : (2 ^ (C.ℓ ⟨r, hrlt⟩) - 1) * 2 ^ (C.k ⟨r, hrlt⟩) + 2 ^ (C.k ⟨r, hrlt⟩) =
            2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) := by
          rw [Nat.sub_mul, one_mul, pow_add]
          have : 2 ^ (C.k ⟨r, hrlt⟩) ≤ 2 ^ (C.ℓ ⟨r, hrlt⟩) * 2 ^ (C.k ⟨r, hrlt⟩) :=
            Nat.le_mul_of_pos_left _ (by positivity)
          linarith [Nat.sub_add_cancel this]
        linarith
      rw [hnext_eq]
      have hpow2 : 2 ^ (C.Kpref (r + 1) + C.Lpref (r + 1)) =
          2 ^ (C.Kpref r + C.Lpref r) * 2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) := by
        rw [C.Kpref_succ hrlt, C.Lpref_succ hrlt, ← pow_add]; congr 1; ring
      have hpow2b : 2 ^ (C.Kpref r + C.Lpref r) * 2 ^ (C.k ⟨r, hrlt⟩) =
          2 ^ (C.Kpref (r + 1) + C.Lpref r) := by
        rw [C.Kpref_succ hrlt, ← pow_add]; congr 1; ring
      calc
        3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref (r + 1) + C.Lpref (r + 1)) *
            (C.n (nextIdx C.hm ⟨r, hrlt⟩) + 1)
            = 3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref r + C.Lpref r) *
                (2 ^ (C.k ⟨r, hrlt⟩ + C.ℓ ⟨r, hrlt⟩) * (C.n (nextIdx C.hm ⟨r, hrlt⟩) + 1)) := by
              rw [hpow2]; ring
        _ = 3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref r + C.Lpref r) *
              (3 ^ (C.k ⟨r, hrlt⟩) * (C.n ⟨r, hrlt⟩ + 1) +
                (2 ^ (C.ℓ ⟨r, hrlt⟩) - 1) * 2 ^ (C.k ⟨r, hrlt⟩)) := by
              rw [hdiff_step]
        _ = 3 ^ (C.K - C.Kpref r) * 2 ^ (C.Kpref r + C.Lpref r) * (C.n ⟨r, hrlt⟩ + 1) +
              (2 ^ (C.ℓ ⟨r, hrlt⟩) - 1) *
                3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref (r + 1) + C.Lpref r) := by
              rw [hKstep, pow_add, ← hpow2b]; ring
        _ = 3 ^ C.K * (C.n ⟨0, C.hm⟩ + 1) +
              (∑ j ∈ Finset.range r,
                if hj : j < m then
                  (2 ^ (C.ℓ ⟨j, hj⟩) - 1) *
                    3 ^ (C.K - C.Kpref (j + 1)) * 2 ^ (C.Kpref (j + 1) + C.Lpref j)
                else 0) +
              (2 ^ (C.ℓ ⟨r, hrlt⟩) - 1) *
                3 ^ (C.K - C.Kpref (r + 1)) * 2 ^ (C.Kpref (r + 1) + C.Lpref r) := by
              have hfin : (⟨r, hrlt⟩ : Fin m) = ⟨r % m, Nat.mod_lt _ C.hm⟩ := by
                ext; exact hmod_r.symm
              rw [hfin, ih']
  have hfull := htel m le_rfl
  rw [C.Kpref_m, C.Lpref_m, Nat.sub_self, pow_zero, one_mul] at hfull
  have hmodm : (⟨m % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨0, C.hm⟩ := by
    ext; exact Nat.mod_self m
  rw [hmodm] at hfull
  have hD : 3 ^ C.K < 2 ^ (C.K + C.L) := C.twoTorus_archimedean_lower
  rw [Nat.sub_mul]
  omega

/-- For `m = 1` (`1`-circuit cycle), `D * a = 2^ℓ - 1` and `2^(k + ℓ) - 3^k ≤ 2^ℓ - 1`. -/
theorem oneCircuit_denominator_mul_a (C1 : CircuitCycle 1) :
    let k := C1.k 0
    let ℓ := C1.ℓ 0
    let a := C1.a 0
    3 ^ k < 2 ^ (k + ℓ) ∧ (2 ^ (k + ℓ) - 3 ^ k) * a = 2 ^ ℓ - 1 ∧
      2 ^ (k + ℓ) - 3 ^ k ≤ 2 ^ ℓ - 1 := by
  dsimp only
  have hK : C1.K = C1.k 0 := by simp [CircuitCycle.K]
  have hL : C1.L = C1.ℓ 0 := by simp [CircuitCycle.L]
  have hpos : 3 ^ C1.k 0 < 2 ^ (C1.k 0 + C1.ℓ 0) := by
    simpa [hK, hL] using C1.twoTorus_archimedean_lower
  have hcorner := C1.twoTorus_corner_bottom_add_one
  have h0 : (⟨0, C1.hm⟩ : Fin 1) = 0 := rfl
  rw [Finset.sum_range_one, dif_pos (by decide : 0 < 1), hK, hL,
      C1.Kpref_succ (by decide : 0 < 1), C1.Kpref_zero, C1.Lpref_zero,
      zero_add, add_zero, h0, Nat.sub_self, pow_zero, mul_one] at hcorner
  have hbot : C1.n 0 + 1 = C1.a 0 * 2 ^ (C1.k 0) := C1.hbottom 0
  rw [hbot] at hcorner
  have hmul : (2 ^ (C1.k 0 + C1.ℓ 0) - 3 ^ C1.k 0) * C1.a 0 * 2 ^ C1.k 0 =
      (2 ^ C1.ℓ 0 - 1) * 2 ^ C1.k 0 := by
    simpa [mul_assoc] using hcorner
  have hDa : (2 ^ (C1.k 0 + C1.ℓ 0) - 3 ^ C1.k 0) * C1.a 0 = 2 ^ C1.ℓ 0 - 1 :=
    Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ C1.k 0) hmul
  have hle : 2 ^ (C1.k 0 + C1.ℓ 0) - 3 ^ C1.k 0 ≤ 2 ^ C1.ℓ 0 - 1 := by
    calc
      2 ^ (C1.k 0 + C1.ℓ 0) - 3 ^ C1.k 0
          ≤ (2 ^ (C1.k 0 + C1.ℓ 0) - 3 ^ C1.k 0) * C1.a 0 :=
        Nat.le_mul_of_pos_right _ (C1.ha_pos 0)
      _ = 2 ^ C1.ℓ 0 - 1 := hDa
  exact ⟨hpos, hDa, hle⟩

end CircuitCycle

/-! ## Section 3: Explicit controls (`7/23` rational lap and `3x - 1` cycle `{5, 7}`) -/

/-- **Denominator-sensitivity control (`7/23` rational lap):**
The 2-circuit `7/23` rational lap has `(k_0, ℓ_0) = (1, 1)` and `(k_1, ℓ_1) = (1, 2)`
(`K = 2, L = 3`, `D = 2^5 - 3^2 = 23`), and FAILS the circuit ceiling (`8 ≤ 4` is false). -/
theorem rational_lap_7_23_fails_ceiling :
    ¬ (2 ^ (1 + 2) * ((2 ^ 1 - 1) * (2 ^ 1 - 1)) ≤ (3 ^ 1 - 1) * (3 ^ 1 - 1)) := by
  decide

/-- The `7/23` rational lap has `2`-adic residues `ρ(1, 1) = 1` and `ρ(1, 2) = 7`, and
fails the sharpened ceiling even harder (`104 ≤ 40` is false). -/
theorem rational_lap_7_23_fails_twoAdic :
    CircuitCycle.twoAdicResidue 1 1 = 1 ∧
    CircuitCycle.twoAdicResidue 1 2 = 7 ∧
    ¬ (2 ^ (1 + 2) * ((1 * 2 ^ 1 - 1) * (7 * 2 ^ 1 - 1)) ≤
        (1 * 3 ^ 1 - 1) * (7 * 3 ^ 1 - 1)) := by
  refine ⟨?_, ?_, by decide⟩
  · exact CircuitCycle.twoAdicResidue_eq_of_mod (by norm_num) (by decide)
  · exact CircuitCycle.twoAdicResidue_eq_of_mod (by norm_num) (by decide)

/-- **Sign-sensitivity control (`3x - 1` cycle `{5, 7}`):**
For `3x - 1`, `{5, 7}` has `(k, ℓ) = (2, 1)` with `2^(k + ℓ) = 8 < 9 = 3^k` (archimedean
inequality reversed) and `(3^2 + 1) = 2^1 * (2^2 + 1)` (ceiling reversed). Together with
`syracuseNeg_fixed_one` (no circuit closes at `{1}`), Theorem C is genuinely sign-sensitive. -/
theorem neg_collatz_5_7_reversed :
    2 ^ (2 + 1) < 3 ^ 2 ∧ 2 ^ 1 * (2 ^ 2 + 1) = 3 ^ 2 + 1 := by
  decide

/-! ## Section 4: Unconditional Steiner 1-circuit theorem (Book proof) -/

/-- Elementary rational upper bound `(1 + 1/A)^k ≤ A / (A - k)` for `k < A`,
via `(1 + x)(1 - x) ≤ 1` and Bernoulli's inequality `(1 - x)^k ≥ 1 - k x`. -/
private lemma one_add_inv_pow_le {A k : ℕ} (hA : 0 < A) (hkA : k < A) :
    (1 + (1 : ℝ) / (A : ℝ)) ^ k ≤ (A : ℝ) / ((A : ℝ) - (k : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    simp [div_self hApos.ne']
  have hA2 : 2 ≤ A := by omega
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hAsub : (0 : ℝ) < (A : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (A : ℝ) := by exact_mod_cast hkA
    linarith
  set x : ℝ := 1 / (A : ℝ)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := by
    rw [div_lt_one hApos]
    exact_mod_cast (show 1 < A by omega)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hprod : (1 + x) * (1 - x) ≤ 1 := by nlinarith
  have hstep : 1 + x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) h1mx_pos]
    calc
      1 - x = (1 - x) * 1 := (mul_one _).symm
      _ ≤ 1 / (1 + x) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      _ = (1 + x)⁻¹ := one_div _
  have hpow : (1 + x) ^ k ≤ ((1 - x) ^ k)⁻¹ := by
    calc
      (1 + x) ^ k ≤ ((1 - x)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hstep k
      _ = ((1 - x) ^ k)⁻¹ := by rw [inv_pow]
  have hbern : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    have h := one_add_mul_le_pow (a := -x) (by linarith : (-2 : ℝ) ≤ -x) k
    simpa [sub_eq_add_neg, mul_neg] using h
  have h1mkx_pos : 0 < 1 - (k : ℝ) * x := by
    have : 1 - (k : ℝ) * x = ((A : ℝ) - (k : ℝ)) / (A : ℝ) := by
      dsimp [x]; field_simp
    rw [this]; positivity
  calc
    (1 + x) ^ k ≤ ((1 - x) ^ k)⁻¹ := hpow
    _ ≤ (1 - (k : ℝ) * x)⁻¹ := inv_anti₀ h1mkx_pos hbern
    _ = (A : ℝ) / ((A : ℝ) - (k : ℝ)) := by
      have : 1 - (k : ℝ) * x = ((A : ℝ) - (k : ℝ)) / (A : ℝ) := by
        dsimp [x]; field_simp
      rw [this, inv_div]

/-- **Single lower-convergent interval killer:**
Any lower convergent `2^p < 3^q` with `A * 3^q ≤ (A + 1) * 2^p` rules out EVERY
`1`-circuit pair `(k, ℓ)` in `[k₀, k₁]` simultaneously whenever
`A / (A - k₁) < 2 * (1 - q / 2^k₀)`. -/
private theorem exclude_interval_of_lower_convergent
    {p q A k₀ k₁ k ℓ : ℕ}
    (hconv : 2 ^ p < 3 ^ q)
    (happrox : A * 3 ^ q ≤ (A + 1) * 2 ^ p)
    (hA : 0 < A)
    (hk₁A : k₁ < A)
    (hmargin : A * 2 ^ k₀ < 2 * (A - k₁) * (2 ^ k₀ - q))
    (hq2k₀ : q ≤ 2 ^ k₀)
    (hk_lo : k₀ ≤ k)
    (hk_hi : k ≤ k₁)
    (hpos : 3 ^ k < 2 ^ (k + ℓ))
    (hceil : 2 ^ (k + ℓ) - 3 ^ k ≤ 2 ^ ℓ - 1) : False := by
  set m := k + ℓ
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, pow_zero] at hconv
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
    omega
  -- Step 1 (pure integer): `2^p < 3^q` and `3^k < 2^m` give `m * q ≥ k * p + 1`.
  have hmq : k * p + 1 ≤ m * q := by
    have h1 : 2 ^ (k * p) < 2 ^ (m * q) := by
      calc
        2 ^ (k * p) = (2 ^ p) ^ k := by rw [pow_mul']
        _ ≤ (3 ^ q) ^ k := Nat.pow_le_pow_left hconv.le k
        _ = (3 ^ k) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ m) ^ q := Nat.pow_lt_pow_left hpos (by omega)
        _ = 2 ^ (m * q) := by rw [← pow_mul]
    have hlt : k * p < m * q := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
      omega
    omega
  -- Step 2: `(2^k - 1) * 2^m < 2^k * 3^k`.
  have hceil_mul : (2 ^ k - 1) * 2 ^ m < 2 ^ k * 3 ^ k := by
    have h2l_pos : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hm_eq : 2 ^ m = 2 ^ k * 2 ^ ℓ := pow_add 2 k ℓ
    have h2l_le_m : 2 ^ ℓ ≤ 2 ^ m := by
      rw [hm_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : (2 ^ k - 1) * 2 ^ m = 2 ^ k * (2 ^ m - 2 ^ ℓ) := by
      zify [h2k_pos, h2l_le_m]
      have hmZ : (2 : ℤ) ^ m = (2 : ℤ) ^ k * (2 : ℤ) ^ ℓ := by rw [← pow_add]
      rw [hmZ]; ring
    have hsub_lt : 2 ^ m - 2 ^ ℓ < 3 ^ k := by omega
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_left hsub_lt (by positivity)
  -- Step 3: cast to `ℝ` and raise to power `q`.
  have hreal_step : (1 - (1 : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ m < (3 : ℝ) ^ k := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ m < (2 : ℝ) ^ k * (3 : ℝ) ^ k := by
      exact_mod_cast hceil_mul
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    have hrew : (1 - (1 : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ m =
        (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ m) / (2 : ℝ) ^ k := by field_simp
    rw [hrew, div_lt_iff₀ h2k_pos]
    linarith
  have h1m_nonneg : 0 ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have h2 : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  have hpowq :
      (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ q * (2 : ℝ) ^ (m * q) < (3 : ℝ) ^ (q * k) := by
    have h := pow_lt_pow_left₀ hreal_step (mul_nonneg h1m_nonneg (by positivity)) (by omega : q ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k q] at h
    exact h
  -- Lower bound LHS: `2^(m*q) ≥ 2 * (2^p)^k` and `(1 - 2^(-k))^q ≥ 1 - q / 2^k₀`.
  have h2mq : 2 * ((2 : ℝ) ^ p) ^ k ≤ (2 : ℝ) ^ (m * q) := by
    have hnat : 2 * (2 ^ p) ^ k ≤ 2 ^ (m * q) := by
      calc
        2 * (2 ^ p) ^ k = 2 ^ (k * p + 1) := by rw [pow_succ', pow_mul']
        _ ≤ 2 ^ (m * q) := Nat.pow_le_pow_right (by norm_num) hmq
    exact_mod_cast hnat
  have hbern_q : 1 - (q : ℝ) / (2 : ℝ) ^ k₀ ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ q := by
    have hb := one_add_mul_le_pow (a := -((1 : ℝ) / (2 : ℝ) ^ k))
      (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
        have h2 : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h1
        linarith) q
    have h2mono : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_lo
    have hdiv : (q : ℝ) / (2 : ℝ) ^ k ≤ (q : ℝ) / (2 : ℝ) ^ k₀ :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2mono
    have hsimp : 1 - (q : ℝ) / (2 : ℝ) ^ k ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ q := by
      have : 1 + (q : ℝ) * -((1 : ℝ) / (2 : ℝ) ^ k) = 1 - (q : ℝ) / (2 : ℝ) ^ k := by ring
      rw [← this]
      simpa [sub_eq_add_neg] using hb
    linarith
  have h1mq_nonneg : 0 ≤ 1 - (q : ℝ) / (2 : ℝ) ^ k₀ := by
    have hqcast : (q : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hq2k₀
    have : (q : ℝ) / (2 : ℝ) ^ k₀ ≤ 1 := (div_le_one (by positivity)).mpr hqcast
    linarith
  -- Upper bound RHS: `(3^q)^k ≤ (1 + 1/A)^k * (2^p)^k ≤ (A / (A - k₁)) * (2^p)^k`.
  have h3q_le : (3 : ℝ) ^ q ≤ (1 + (1 : ℝ) / (A : ℝ)) * (2 : ℝ) ^ p := by
    have hcast : (A : ℝ) * (3 : ℝ) ^ q ≤ ((A : ℝ) + 1) * (2 : ℝ) ^ p := by
      exact_mod_cast happrox
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hrew : (1 + (1 : ℝ) / (A : ℝ)) * (2 : ℝ) ^ p =
        (((A : ℝ) + 1) * (2 : ℝ) ^ p) / (A : ℝ) := by field_simp
    rw [hrew, le_div_iff₀ hApos]
    linarith
  have hrhs_le : (3 : ℝ) ^ (q * k) ≤ ((A : ℝ) / ((A : ℝ) - (k₁ : ℝ))) * ((2 : ℝ) ^ p) ^ k := by
    have hpow_3 : (3 : ℝ) ^ (q * k) ≤ (1 + (1 : ℝ) / (A : ℝ)) ^ k * ((2 : ℝ) ^ p) ^ k := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h3q_le k
    have hAk : (1 + (1 : ℝ) / (A : ℝ)) ^ k ≤ (A : ℝ) / ((A : ℝ) - (k : ℝ)) :=
      one_add_inv_pow_le hA (lt_of_le_of_lt hk_hi hk₁A)
    have hAk1 : (A : ℝ) / ((A : ℝ) - (k : ℝ)) ≤ (A : ℝ) / ((A : ℝ) - (k₁ : ℝ)) := by
      have hsub1 : (0 : ℝ) < (A : ℝ) - (k₁ : ℝ) := by
        have : (k₁ : ℝ) < (A : ℝ) := by exact_mod_cast hk₁A
        linarith
      have hsub2 : (A : ℝ) - (k₁ : ℝ) ≤ (A : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk_hi
        linarith
      exact div_le_div_of_nonneg_left (by positivity) hsub1 hsub2
    exact le_trans hpow_3 (mul_le_mul_of_nonneg_right (le_trans hAk hAk1) (by positivity))
  -- Combine lower and upper bounds and cancel `(2^p)^k > 0`.
  have hcombined :
      2 * (1 - (q : ℝ) / (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ p) ^ k <
        ((A : ℝ) / ((A : ℝ) - (k₁ : ℝ))) * ((2 : ℝ) ^ p) ^ k := by
    calc
      2 * (1 - (q : ℝ) / (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ p) ^ k
          = (1 - (q : ℝ) / (2 : ℝ) ^ k₀) * (2 * ((2 : ℝ) ^ p) ^ k) := by ring
      _ ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ k) ^ q * (2 : ℝ) ^ (m * q) :=
        mul_le_mul hbern_q h2mq (by positivity) (pow_nonneg h1m_nonneg q)
      _ < (3 : ℝ) ^ (q * k) := hpowq
      _ ≤ ((A : ℝ) / ((A : ℝ) - (k₁ : ℝ))) * ((2 : ℝ) ^ p) ^ k := hrhs_le
  have hcancel : 2 * (1 - (q : ℝ) / (2 : ℝ) ^ k₀) < (A : ℝ) / ((A : ℝ) - (k₁ : ℝ)) :=
    lt_of_mul_lt_mul_right hcombined (by positivity)
  -- Contradicts `hmargin : A * 2^k₀ < 2 * (A - k₁) * (2^k₀ - q)`.
  have hmarginR :
      (A : ℝ) * (2 : ℝ) ^ k₀ < 2 * ((A : ℝ) - (k₁ : ℝ)) * ((2 : ℝ) ^ k₀ - (q : ℝ)) := by
    have h := (show ((A * 2 ^ k₀ : ℕ) : ℝ) < ((2 * (A - k₁) * (2 ^ k₀ - q) : ℕ) : ℝ) by
      exact_mod_cast hmargin)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk₁A.le, Nat.cast_sub hq2k₀] at h
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h
  have hsubA : (0 : ℝ) < (A : ℝ) - (k₁ : ℝ) := by
    have : (k₁ : ℝ) < (A : ℝ) := by exact_mod_cast hk₁A
    linarith
  have h2k₀_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
  have hmul_margin :
      2 * (1 - (q : ℝ) / (2 : ℝ) ^ k₀) * ((A : ℝ) - (k₁ : ℝ)) * (2 : ℝ) ^ k₀ <
        (A : ℝ) * (2 : ℝ) ^ k₀ := by
    have h1 := mul_lt_mul_of_pos_right hcancel hsubA
    rw [div_mul_cancel₀ _ hsubA.ne'] at h1
    exact mul_lt_mul_of_pos_right h1 h2k₀_pos
  have hsimp_lhs :
      2 * (1 - (q : ℝ) / (2 : ℝ) ^ k₀) * ((A : ℝ) - (k₁ : ℝ)) * (2 : ℝ) ^ k₀ =
        2 * ((A : ℝ) - (k₁ : ℝ)) * ((2 : ℝ) ^ k₀ - (q : ℝ)) := by
    field_simp
  linarith

set_option exponentiation.threshold 2048 in
private lemma conv_19_12_lt : 2 ^ 19 < 3 ^ 12 := by norm_num

set_option exponentiation.threshold 2048 in
private lemma conv_19_12_approx : 70 * 3 ^ 12 ≤ (70 + 1) * 2 ^ 19 := by norm_num

private lemma conv_19_12_margin : 70 * 2 ^ 6 < 2 * (70 - 15) * (2 ^ 6 - 12) := by norm_num

set_option exponentiation.threshold 2048 in
private lemma conv_1054_665_lt : 2 ^ 1054 < 3 ^ 665 := by norm_num

set_option exponentiation.threshold 2048 in
private lemma conv_1054_665_approx : 20000 * 3 ^ 665 ≤ (20000 + 1) * 2 ^ 1054 := by norm_num

private lemma conv_1054_665_margin :
    20000 * 2 ^ 12 < 2 * (20000 - 1000) * (2 ^ 12 - 665) := by norm_num

set_option exponentiation.threshold 2048 in
private lemma base_923 : 923 ^ 10 ≤ 2 ^ 99 := by norm_num

private lemma step_pow_ten {k : ℕ} (hk : 20 ≤ k) : (k + 1) ^ 10 ≤ 2 * k ^ 10 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1 : (1 + (1 : ℝ) / (k : ℝ)) ^ 10 ≤ (k : ℝ) / ((k : ℝ) - 10) :=
    one_add_inv_pow_le (by omega) (by omega)
  have h2 : (k : ℝ) / ((k : ℝ) - 10) ≤ 2 := by
    have hsub : (0 : ℝ) < (k : ℝ) - 10 := by
      have : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [div_le_iff₀ hsub]
    have : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h3 : (((k : ℝ) + 1) / (k : ℝ)) ^ 10 ≤ 2 := by
    have : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp
    rw [this]; exact le_trans h1 h2
  rw [div_pow, div_le_iff₀ (by positivity)] at h3
  have hcast : (((k + 1) ^ 10 : ℕ) : ℝ) ≤ ((2 * k ^ 10 : ℕ) : ℝ) := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h3
  exact_mod_cast hcast

private lemma rhin_dominates_from_923 {k : ℕ} (hk : 923 ≤ k) :
    2 ^ 824 * k ^ 10 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    calc
      2 ^ 824 * 923 ^ 10 ≤ 2 ^ 824 * 2 ^ 99 := Nat.mul_le_mul_left _ base_923
      _ = 2 ^ (824 + 99) := (pow_add 2 824 99).symm
      _ = 2 ^ 923 := by congr 1
  | succ k hk ih =>
    calc
      2 ^ 824 * (k + 1) ^ 10 ≤ 2 ^ 824 * (2 * k ^ 10) :=
        Nat.mul_le_mul_left _ (step_pow_ten (by omega))
      _ = 2 * (2 ^ 824 * k ^ 10) := by rw [← mul_assoc, mul_comm (2 ^ 824) 2, mul_assoc]
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Diophantine closure of Steiner's 1-circuit inequality:**
For all `k ≥ 1, ℓ ≥ 1`, if `3^k < 2^(k + ℓ)` and `2^(k + ℓ) - 3^k ≤ 2^ℓ - 1`, then
`k = 1 ∧ ℓ = 1`. -/
theorem no_nontrivial_one_circuit_ineq {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hpos : 3 ^ k < 2 ^ (k + ℓ))
    (hceil : 2 ^ (k + ℓ) - 3 ^ k ≤ 2 ^ ℓ - 1) : k = 1 ∧ ℓ = 1 := by
  have hk1 : k = 1 := by
    by_contra hne
    have hge2 : 2 ≤ k := by omega
    by_cases hk5 : k ≤ 5
    · -- Direct check for `k ∈ {2, 3, 4, 5}`:
      have h2l_le : 2 ^ ℓ ≤ 2 ^ (k + ℓ - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlo : 2 ^ (k + ℓ - 1) < 3 ^ k := by
        have hhalf : 2 ^ (k + ℓ) = 2 * 2 ^ (k + ℓ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
      interval_cases k
      · -- k = 2: `3^2 = 9`, `2^(1+ℓ) < 9 < 2^(2+ℓ)` forces `ℓ = 2`, `16 - 9 = 7 > 3`.
        have hℓ2 : ℓ = 2 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : ℓ = 1 := by omega
            subst this; norm_num at hpos
          · have h16 : 2 ^ 4 ≤ 2 ^ (2 + ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h9 : 3 ^ 2 = 9 := by norm_num
            have h16' : 2 ^ 4 = 16 := by norm_num
            omega
        subst hℓ2; norm_num at hceil
      · -- k = 3: `3^3 = 27`, `2^(2+ℓ) < 27 < 2^(3+ℓ)` forces `ℓ = 2`, `32 - 27 = 5 > 3`.
        have hℓ2 : ℓ = 2 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : ℓ = 1 := by omega
            subst this; norm_num at hpos
          · have h32 : 2 ^ 5 ≤ 2 ^ (3 + ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h27 : 3 ^ 3 = 27 := by norm_num
            have h32' : 2 ^ 5 = 32 := by norm_num
            omega
        subst hℓ2; norm_num at hceil
      · -- k = 4: `3^4 = 81`, `2^(3+ℓ) < 81 < 2^(4+ℓ)` forces `ℓ = 3`, `128 - 81 = 47 > 7`.
        have hℓ3 : ℓ = 3 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have h64 : 2 ^ (4 + ℓ) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h81 : 3 ^ 4 = 81 := by norm_num
            have h64' : 2 ^ 6 = 64 := by norm_num
            omega
          · have h128 : 2 ^ 7 ≤ 2 ^ (4 + ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h81 : 3 ^ 4 = 81 := by norm_num
            have h128' : 2 ^ 7 = 128 := by norm_num
            omega
        subst hℓ3; norm_num at hceil
      · -- k = 5: `3^5 = 243`, `2^(4+ℓ) < 243 < 2^(5+ℓ)` forces `ℓ = 3`, `256 - 243 = 13 > 7`.
        have hℓ3 : ℓ = 3 := by
          by_contra h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have h128 : 2 ^ (5 + ℓ) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h243 : 3 ^ 5 = 243 := by norm_num
            have h128' : 2 ^ 7 = 128 := by norm_num
            omega
          · have h256 : 2 ^ 8 ≤ 2 ^ (5 + ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h243 : 3 ^ 5 = 243 := by norm_num
            have h256' : 2 ^ 8 = 256 := by norm_num
            omega
        subst hℓ3; norm_num at hceil
    · by_cases hk15 : k ≤ 15
      · exact exclude_interval_of_lower_convergent
          conv_19_12_lt conv_19_12_approx (by norm_num) (by norm_num)
          conv_19_12_margin (by norm_num) (by omega) hk15 hpos hceil
      · by_cases hk922 : k ≤ 922
        · exact exclude_interval_of_lower_convergent
            conv_1054_665_lt conv_1054_665_approx (by norm_num) (by norm_num)
            conv_1054_665_margin (by norm_num) (by omega) (by omega) hpos hceil
        · -- `k ≥ 923`: apply the repo's explicit Rhin bound!
          have hrhin :=
            Collatz.RhinExplicit.linFormHyp_rhin10_unitLcm_all_positive 1 le_rfl k (k + ℓ) hk hpos
          have hlt2l : 2 ^ (k + ℓ) - 3 ^ k < 2 ^ ℓ := by
            have : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by norm_num)
            omega
          have hlt : 2 ^ k * 2 ^ ℓ < 2 ^ 824 * k ^ 10 * 2 ^ ℓ := by
            calc
              2 ^ k * 2 ^ ℓ = 2 ^ (k + ℓ) := (pow_add 2 k ℓ).symm
              _ ≤ 2 ^ 824 * k ^ 10 * (2 ^ (k + ℓ) - 3 ^ k) := hrhin
              _ < 2 ^ 824 * k ^ 10 * 2 ^ ℓ :=
                Nat.mul_lt_mul_of_pos_left hlt2l (by positivity)
          have h2k_lt : 2 ^ k < 2 ^ 824 * k ^ 10 := Nat.lt_of_mul_lt_mul_right hlt
          have hdom := rhin_dominates_from_923 (by omega : 923 ≤ k)
          omega
  subst hk1
  have hℓ1 : ℓ = 1 := by
    have hpow : 2 ^ (1 + ℓ) = 2 * 2 ^ ℓ := by rw [pow_add, pow_one]
    have hle2 : 2 ^ ℓ ≤ 2 := by omega
    by_contra hne
    have hge2 : 2 ≤ ℓ := by omega
    have h4 : 4 ≤ 2 ^ ℓ := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge2
    omega
  exact ⟨rfl, hℓ1⟩

/-- Helper: cyclic periodicity of `syracuseStep^[k] n = n` under arbitrary shifts. -/
private lemma syracuse_cycle_shift {n k : ℕ} (hper : syracuseStep^[k] n = n) (s : ℕ) :
    syracuseStep^[k] (syracuseStep^[s] n) = syracuseStep^[s] n := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]

/-- Helper: if `syracuseGeTwoCount n k = 1`, there is a unique index `i < k` with
`2 ≤ syracuseVal (syracuseStep^[i] n)`. -/
private lemma exists_unique_geTwo_of_count_eq_one {n k : ℕ} (h1 : syracuseGeTwoCount n k = 1) :
    ∃ i < k, 2 ≤ syracuseVal (syracuseStep^[i] n) ∧
      ∀ j < k, j ≠ i → syracuseVal (syracuseStep^[j] n) < 2 := by
  unfold syracuseGeTwoCount at h1
  rw [Finset.card_eq_one] at h1
  obtain ⟨i, hi⟩ := h1
  have himem : i ∈ (Finset.range k).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) := by
    rw [hi]; exact Finset.mem_singleton_self i
  rw [Finset.mem_filter, Finset.mem_range] at himem
  refine ⟨i, himem.1, himem.2, ?_⟩
  intro j hjk hji
  by_contra hge
  push Not at hge
  have hjmem : j ∈ (Finset.range k).filter (fun j => 2 ≤ syracuseVal (syracuseStep^[j] n)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hge⟩
  rw [hi, Finset.mem_singleton] at hjmem
  exact hji hjmem

/-- **Unconditional Steiner 1-circuit theorem (shift-invariant, on literal `syracuseStep`):**
Every positive odd Syracuse cycle containing exactly one `v₂ ≥ 2` step is the trivial
cycle `{1}` (`n = 1` and `k = 1`). -/
theorem steiner_one_circuit_syracuse {n k : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    (hper : syracuseStep^[k] n = n)
    (hone : syracuseGeTwoCount n k = 1) : n = 1 ∧ k = 1 := by
  obtain ⟨i, hik, hi_ge, hother⟩ := exists_unique_geTwo_of_count_eq_one hone
  set b := syracuseStep^[i + 1] n with hb_def
  have hb_odd : Odd b := odd_syracuseStep_iter hn (i + 1)
  have hb_per : syracuseStep^[k] b = b := syracuse_cycle_shift hper (i + 1)
  have hshift_eq : ∀ j < k, syracuseStep^[j] b = syracuseStep^[(i + 1 + j) % k] n := by
    intro j _
    rw [hb_def, ← Function.iterate_add_apply, add_comm j (i + 1)]
    have hdiv := Nat.div_add_mod (i + 1 + j) k
    have hmod_step : ∀ q r : ℕ, syracuseStep^[k * q + r] n = syracuseStep^[r] n := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, add_right_comm, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [← hdiv]
    exact hmod_step ((i + 1 + j) / k) ((i + 1 + j) % k)
  have hrun : ∀ j < k - 1, syracuseVal (syracuseStep^[j] b) = 1 := by
    intro j hj
    rw [hshift_eq j (by omega)]
    have hmod_lt : (i + 1 + j) % k < k := Nat.mod_lt _ (by omega)
    have hmod_ne : (i + 1 + j) % k ≠ i := by
      by_cases hsum : i + 1 + j < k
      · rw [Nat.mod_eq_of_lt hsum]; omega
      · have hmod_eq : (i + 1 + j) % k = i + 1 + j - k := by
          have : i + 1 + j = (i + 1 + j - k) + k := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]; omega
    have hlt2 := hother _ hmod_lt hmod_ne
    have hpos1 := syracuseVal_pos (odd_syracuseStep_iter hn ((i + 1 + j) % k))
    omega
  have hclose_eq : syracuseStep^[k - 1] b = syracuseStep^[i] n := by
    rw [hshift_eq (k - 1) (by omega)]
    have hmod : (i + 1 + (k - 1)) % k = i := by
      have : i + 1 + (k - 1) = i + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hik]
    rw [hmod]
  have hclose : 2 ≤ syracuseVal (syracuseStep^[k - 1] b) := by
    rw [hclose_eq]; exact hi_ge
  obtain ⟨hℓ_pos, a, ha_odd, ha_pos, hbot, htop⟩ := circuit_from_syracuse hb_odd hk hrun hclose
  rw [hb_per] at htop
  set ℓ := syracuseVal (syracuseStep^[k - 1] b) - 1
  let C1 : CircuitCycle 1 :=
    { hm := by decide
      k := fun _ => k
      ℓ := fun _ => ℓ
      a := fun _ => a
      n := fun _ => b
      hk := fun _ => hk
      hℓ := fun _ => hℓ_pos
      ha_odd := fun _ => ha_odd
      hn_odd := fun _ => hb_odd
      hbottom := fun _ => hbot
      htop := fun _ => htop }
  obtain ⟨hpos, hDa, hceil⟩ := C1.oneCircuit_denominator_mul_a
  obtain ⟨hk1, hℓ1⟩ := no_nontrivial_one_circuit_ineq hk hℓ_pos hpos hceil
  have ha1 : a = 1 := by
    change (2 ^ (k + ℓ) - 3 ^ k) * a = 2 ^ ℓ - 1 at hDa
    rw [hk1, hℓ1] at hDa
    norm_num at hDa
    exact hDa
  have hb1 : b = 1 := by
    rw [hk1, ha1] at hbot; omega
  have hi0 : i = 0 := by omega
  have hn1 : n = 1 := by
    have : syracuseStep^[1] n = n := by rwa [hk1] at hper
    rw [hb_def, hi0] at hb1
    exact this.symm.trans hb1
  exact ⟨hn1, hk1⟩

/-- **Literal `Collatz.step` corollary:** Every positive odd 1-circuit Syracuse cycle is the
literal Collatz cycle `1 → 4 → 2 → 1`. -/
theorem steiner_one_circuit_collatz {n k : ℕ} (hn : Odd n) (hk : 1 ≤ k)
    (hper : syracuseStep^[k] n = n)
    (hone : syracuseGeTwoCount n k = 1) :
    n = 1 ∧ Collatz.step^[3] n = n := by
  obtain ⟨rfl, _⟩ := steiner_one_circuit_syracuse hn hk hper hone
  exact ⟨rfl, by decide⟩

end TwoTorusCircuit
end Langlands
