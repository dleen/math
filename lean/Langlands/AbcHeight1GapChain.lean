import Langlands.AbcCircuitBounds

/-!
# `abc`-Conditional Gap-Chain Doubling for Height-1 Integer Collatz Cycles

In `cycle-uncrossed-integer-gaps.md` (Equation (1)), the unconditional integer
gap-chain argument on an inversion-free primitive positive integer Collatz cycle
of period `r`, total clock `s`, maximum `X`, and `E` nonzero gap-force
transitions gives
  `r * log 3 < E * log (6 * X / r)`, i.e. `E > r / log_3(6 * X / r)`.

This module proves, conditional on the verbatim `AbcInequality` statement from
`statements_only/AbcInequalityRationals.lean` (via `Langlands.AbcCircuitBounds`):

1. **Exact transition gcd (`gcd_eq_natAbs_of_small_force`):** at every compressed
   height-1 gap transition `2^Q * m' = 3^(L+1) * m + u` with `Q ≥ 1` and
   `u ∈ {±1, ±2, ±3}` (covering both interior transitions `u = ±2` and the anchor
   transitions `u_0 ∈ {1, 3}`, `u_{r-1} ∈ {0, -2}`), we have the exact identity
   `Nat.gcd (2^Q * m') (3^(L+1) * m) = u.natAbs`, so dividing out `|u|` yields a
   primitive `abc` triple with small term `1`.
2. **Whole-cycle `abc` gap-chain doubling (`abc_gap_chain_small_force_bound`,
   `abc_gap_chain_E_lower`, `abc_gap_chain_doubling_of_statement`):** multiplying
   the `abc` inequalities over all `E` compressed transitions, canceling
   `∏ m_k`, and applying AM–GM to `∑ 3^{L_k} m_k ≤ X` gives
     `2^s * 3^((1 + 2ε) r) ≤ K_ε^E * (X / E)^((1 + 2ε) E)`
   with `K_ε = C_ε * 6^(1+ε) * 3^(2 + 2ε)`. Since `2^s > 3^r`, this doubles the
   leading constant in Equation (1) from `1` to `2 + 2ε`:
     `(2 + 2ε) * r * log 3 < E * ((1 + 2ε) * log (X / E) + log K_ε)`.
3. **General-force / second-order mixed-difference version
   (`abc_gap_chain_general_bound`):** applies verbatim to positive second-order
   mixed differences `H_{j,m}` (`|F_{j,m}| ≤ 8`, total mass `z_m - X`).

On a rational lap of reduced denominator `χ > 1`, clearing denominators
multiplies the forces `u_k` by `χ` while keeping the transition gcd equal to
`|u_k|`, adding a factor `χ^(1+2ε) * rad(χ)^(1+ε)` per transition; thus this
bound genuinely exploits global `p ≥ 5` integrality.
-/

namespace Langlands.AbcHeight1GapChain

open Finset Real Langlands.AbcCircuitBounds
open scoped BigOperators

/-! ### Elementary radical and gcd lemmas -/

private lemma naturalRadical_le_self' {m : ℕ} (hm : 0 < m) : naturalRadical m ≤ m := by
  unfold naturalRadical
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma naturalRadical_dvd_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  have hpos : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, p :=
    Finset.one_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).one_lt.le
  exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)

private lemma naturalRadical_pow_le {a : ℕ} (k : ℕ) :
    naturalRadical (a ^ k) ≤ naturalRadical a := by
  cases k with
  | zero =>
    unfold naturalRadical
    simp only [pow_zero, Nat.primeFactors_one, Finset.prod_empty]
    exact Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  | succ k =>
    unfold naturalRadical
    rw [Nat.primeFactors_pow a (Nat.succ_ne_zero k)]

private lemma naturalRadical_two_mul_three_mul {Q L m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    naturalRadical (2 ^ Q * m₁ * (3 ^ L * m₂)) ≤ 6 * m₁ * m₂ := by
  have h2 : 0 < 2 ^ Q := by positivity
  have h3 : 0 < 3 ^ L := by positivity
  calc
    naturalRadical (2 ^ Q * m₁ * (3 ^ L * m₂))
        ≤ naturalRadical (2 ^ Q * m₁) * naturalRadical (3 ^ L * m₂) :=
          naturalRadical_dvd_mul_le (Nat.mul_pos h2 hm₁) (Nat.mul_pos h3 hm₂)
    _ ≤ (naturalRadical (2 ^ Q) * naturalRadical m₁) *
          (naturalRadical (3 ^ L) * naturalRadical m₂) :=
          Nat.mul_le_mul (naturalRadical_dvd_mul_le h2 hm₁) (naturalRadical_dvd_mul_le h3 hm₂)
    _ ≤ (naturalRadical 2 * m₁) * (naturalRadical 3 * m₂) := by
          gcongr
          · exact naturalRadical_pow_le Q
          · exact naturalRadical_le_self' hm₁
          · exact naturalRadical_pow_le L
          · exact naturalRadical_le_self' hm₂
    _ = 6 * m₁ * m₂ := by
          have hrad2 : naturalRadical 2 = 2 := by
            unfold naturalRadical
            rw [Nat.Prime.primeFactors (by decide : Nat.Prime 2)]
            simp
          have hrad3 : naturalRadical 3 = 3 := by
            unfold naturalRadical
            rw [Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
            simp
          rw [hrad2, hrad3]
          ring

private lemma naturalRadical_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    naturalRadical a ≤ naturalRadical b := by
  unfold naturalRadical
  exact Finset.prod_le_prod_of_subset_of_one_le
    (Nat.primeFactors_mono hab hb.ne')
    (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

/-! ### Exact gcd identity at small-force compressed transitions -/

private lemma gcd_dvd_natAbs_sub {A B : ℕ} {u : ℤ} (heq : (A : ℤ) = (B : ℤ) + u) :
    Nat.gcd A B ∣ u.natAbs := by
  set d := Nat.gcd A B
  have hdA : (d : ℤ) ∣ (A : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left A B)
  have hdB : (d : ℤ) ∣ (B : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right A B)
  have hdu : (d : ℤ) ∣ u := by
    have : u = (A : ℤ) - (B : ℤ) := by omega
    rw [this]
    exact dvd_sub hdA hdB
  exact Int.natCast_dvd.mp hdu

/-- **Exact transition gcd for small forces `|u| ∈ {1, 2, 3}`:**
whenever `2^Q * m_out = 3^(L+1) * m_in + u` with `Q ≥ 1` and `1 ≤ |u| ≤ 3`,
the gcd of the two main terms equals `|u|` identically. -/
theorem gcd_eq_natAbs_of_small_force {Q L m_in m_out : ℕ} {u : ℤ}
    (hQ : 1 ≤ Q) (hu1 : 1 ≤ u.natAbs) (hu3 : u.natAbs ≤ 3)
    (heq : ((2 ^ Q * m_out : ℕ) : ℤ) = ((3 ^ (L + 1) * m_in : ℕ) : ℤ) + u) :
    Nat.gcd (2 ^ Q * m_out) (3 ^ (L + 1) * m_in) = u.natAbs := by
  set A := 2 ^ Q * m_out
  set B := 3 ^ (L + 1) * m_in
  have hdvd_u : Nat.gcd A B ∣ u.natAbs := gcd_dvd_natAbs_sub heq
  have hu_dvd : u.natAbs ∣ Nat.gcd A B := by
    apply Nat.dvd_gcd
    · have hU : u.natAbs = 1 ∨ u.natAbs = 2 ∨ u.natAbs = 3 := by omega
      rcases hU with h1 | h2 | h3
      · rw [h1]; exact one_dvd A
      · rw [h2]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m_out
      · rw [h3]
        have h3B : (3 : ℤ) ∣ (B : ℤ) :=
          Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero L)) m_in)
        have h3u : (3 : ℤ) ∣ u := by
          rcases Int.natAbs_eq u with hpos | hneg
          · rw [hpos, h3]; exact dvd_refl 3
          · rw [hneg, h3]; exact ⟨-1, by norm_num⟩
        exact Int.natCast_dvd_natCast.mp (heq ▸ dvd_add h3B h3u)
    · have hU : u.natAbs = 1 ∨ u.natAbs = 2 ∨ u.natAbs = 3 := by omega
      rcases hU with h1 | h2 | h3
      · rw [h1]; exact one_dvd B
      · rw [h2]
        have h2A : (2 : ℤ) ∣ (A : ℤ) :=
          Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m_out)
        have h2u : (2 : ℤ) ∣ u := by
          rcases Int.natAbs_eq u with hpos | hneg
          · rw [hpos, h2]; exact dvd_refl 2
          · rw [hneg, h2]; exact ⟨-1, by norm_num⟩
        have hBeq : (B : ℤ) = (A : ℤ) - u := by omega
        exact Int.natCast_dvd_natCast.mp (hBeq ▸ dvd_sub h2A h2u)
      · rw [h3]
        exact dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero L)) m_in
  exact Nat.dvd_antisymm hdvd_u hu_dvd

/-! ### Single compressed transition `abc` bound -/

/-- **General compressed-transition `abc` bound:**
for any `2^Q * m_out = 3^(L+1) * m_in + u` with nonzero integer force `u`,
dividing by `d = gcd(2^Q * m_out, 3^(L+1) * m_in)` gives
  `2^Q * m_out ≤ C * |u| * (6 * (|u|/d) * m_in * m_out)^(1+ε)`. -/
theorem abc_compressed_transition_general {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (habc : NaturalInequalityAt ε C)
    {Q L m_in m_out : ℕ} {u : ℤ}
    (hm_in : 0 < m_in) (hm_out : 0 < m_out) (hu : u ≠ 0)
    (heq : ((2 ^ Q * m_out : ℕ) : ℤ) = ((3 ^ (L + 1) * m_in : ℕ) : ℤ) + u) :
    ((2 ^ Q * m_out : ℕ) : ℝ) ≤
      C * (u.natAbs : ℝ) *
        (6 * ((u.natAbs / Nat.gcd (2 ^ Q * m_out) (3 ^ (L + 1) * m_in) : ℕ) : ℝ) *
          (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε) := by
  set A := 2 ^ Q * m_out
  set B := 3 ^ (L + 1) * m_in
  set U := u.natAbs
  set d := Nat.gcd A B
  have hApos : 0 < A := Nat.mul_pos (by positivity) hm_out
  have hBpos : 0 < B := Nat.mul_pos (by positivity) hm_in
  have hUpos : 0 < U := Int.natAbs_pos.mpr hu
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left B hApos
  have hdA : d ∣ A := Nat.gcd_dvd_left A B
  have hdB : d ∣ B := Nat.gcd_dvd_right A B
  have hdU : d ∣ U := gcd_dvd_natAbs_sub heq
  set a := A / d
  set b := B / d
  set u' := U / d
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hApos hdA) hdpos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hBpos hdB) hdpos
  have hu'_pos : 0 < u' := Nat.div_pos (Nat.le_of_dvd hUpos hdU) hdpos
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hdpos
  have hrad_le : naturalRadical (a * b * u') ≤ 6 * u' * m_in * m_out := by
    have h1 : naturalRadical (a * b * u') ≤ naturalRadical (a * b) * naturalRadical u' :=
      naturalRadical_dvd_mul_le (Nat.mul_pos ha_pos hb_pos) hu'_pos
    have h2 : naturalRadical (a * b) ≤ naturalRadical (A * B) :=
      naturalRadical_of_dvd (Nat.mul_pos hApos hBpos)
        (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hdA) (Nat.div_dvd_of_dvd hdB))
    have h3 : naturalRadical (A * B) ≤ 6 * m_out * m_in :=
      naturalRadical_two_mul_three_mul hm_out hm_in
    have h4 : naturalRadical u' ≤ u' := naturalRadical_le_self' hu'_pos
    calc
      naturalRadical (a * b * u') ≤ naturalRadical (a * b) * naturalRadical u' := h1
      _ ≤ (6 * m_out * m_in) * u' := Nat.mul_le_mul (h2.trans h3) h4
      _ = 6 * u' * m_in * m_out := by ring
  have hrad_rpow :
      (naturalRadical (a * b * u') : ℝ) ^ (1 + ε) ≤
        (6 * (u' : ℝ) * (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
    exact_mod_cast hrad_le
  have hd_le_U : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.le_of_dvd hUpos hdU
  have hA_eq : (A : ℝ) = (d : ℝ) * (a : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdA).symm
  rcases Int.natAbs_eq u with hupos | huneg
  · have hsum_nat : B + U = A := by omega
    have hsum : b + u' = a := by
      apply Nat.eq_of_mul_eq_mul_left hdpos
      rw [Nat.mul_add, Nat.mul_div_cancel' hdB, Nat.mul_div_cancel' hdU, Nat.mul_div_cancel' hdA]
      exact hsum_nat
    have hcop_bu' : b.Coprime u' := by
      have h : b.Coprime (b + u') := hsum ▸ hcop_ab.symm
      exact (Nat.coprime_self_add_right.mp h)
    have habc_a := habc b u' a hb_pos hu'_pos hcop_bu' hsum
    have hmul_eq : b * u' * a = a * b * u' := by ring
    rw [hmul_eq] at habc_a
    rw [hA_eq]
    calc
      (d : ℝ) * (a : ℝ)
          ≤ (U : ℝ) * (C * (naturalRadical (a * b * u') : ℝ) ^ (1 + ε)) :=
            mul_le_mul hd_le_U habc_a (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (U : ℝ) * (C * (6 * (u' : ℝ) * (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε)) := by
            gcongr
      _ = C * (U : ℝ) * (6 * (u' : ℝ) * (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε) := by ring
  · have hsum_nat : A + U = B := by omega
    have hsum : a + u' = b := by
      apply Nat.eq_of_mul_eq_mul_left hdpos
      rw [Nat.mul_add, Nat.mul_div_cancel' hdA, Nat.mul_div_cancel' hdU, Nat.mul_div_cancel' hdB]
      exact hsum_nat
    have hcop_au' : a.Coprime u' := by
      have h : a.Coprime (a + u') := hsum ▸ hcop_ab
      exact (Nat.coprime_self_add_right.mp h)
    have habc_b := habc a u' b ha_pos hu'_pos hcop_au' hsum
    have hmul_eq : a * u' * b = a * b * u' := by ring
    rw [hmul_eq] at habc_b
    have ha_le_b : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show a ≤ b by omega)
    rw [hA_eq]
    calc
      (d : ℝ) * (a : ℝ)
          ≤ (U : ℝ) * (b : ℝ) :=
            mul_le_mul hd_le_U ha_le_b (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (U : ℝ) * (C * (naturalRadical (a * b * u') : ℝ) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left habc_b (Nat.cast_nonneg _)
      _ ≤ (U : ℝ) * (C * (6 * (u' : ℝ) * (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε)) := by
            gcongr
      _ = C * (U : ℝ) * (6 * (u' : ℝ) * (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε) := by ring

/-- **Small-force compressed transition bound (`|u| ∈ {1, 2, 3}`):**
since `gcd(2^Q * m_out, 3^(L+1) * m_in) = |u|`, the factor `|u|/d = 1` vanishes
from the radical completely. -/
theorem abc_compressed_transition_small_force {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (habc : NaturalInequalityAt ε C)
    {Q L m_in m_out : ℕ} {u : ℤ}
    (hQ : 1 ≤ Q) (hm_in : 0 < m_in) (hm_out : 0 < m_out)
    (hu1 : 1 ≤ u.natAbs) (hu3 : u.natAbs ≤ 3)
    (heq : ((2 ^ Q * m_out : ℕ) : ℤ) = ((3 ^ (L + 1) * m_in : ℕ) : ℤ) + u) :
    ((2 ^ Q * m_out : ℕ) : ℝ) ≤
      C * (u.natAbs : ℝ) * (6 * (m_in : ℝ) * (m_out : ℝ)) ^ (1 + ε) := by
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu1
  have hgcd := gcd_eq_natAbs_of_small_force hQ hu1 hu3 heq
  have hgen := abc_compressed_transition_general hε hC habc hm_in hm_out hu_ne heq
  rw [hgcd, Nat.div_self (by omega)] at hgen
  simpa using hgen

/-! ### Whole-cycle compressed gap chain and AM–GM doubling -/

/-- Abstract compressed gap-transition cycle with `E ≥ 1` nonzero-force
transitions. Captures both 1st-order height-1 gap chains (`u_k ∈ {±1, ±2, ±3}`,
total mass `X`) and positive 2nd-order mixed-difference chains (`|F_{j,m}| ≤ 8`,
total mass `z_m - X`). -/
structure CompressedGapCycle (E : ℕ) where
  hE : 0 < E
  r : ℕ
  s : ℕ
  X : ℝ
  hX : 0 < X
  L : Fin E → ℕ
  Q : Fin E → ℕ
  m : Fin E → ℕ
  u : Fin E → ℤ
  hQ_pos : ∀ k, 1 ≤ Q k
  hm_pos : ∀ k, 0 < m k
  hu_ne : ∀ k, u k ≠ 0
  hsum_L : ∑ k : Fin E, (L k + 1) = r
  hsum_Q : ∑ k : Fin E, Q k = s
  hsum_mass : ∑ k : Fin E, (3 : ℝ) ^ (L k) * (m k : ℝ) ≤ X
  htrans : ∀ k : Fin E,
    ((2 ^ Q k * m ⟨(k.val + 1) % E, Nat.mod_lt _ hE⟩ : ℕ) : ℤ) =
      ((3 ^ (L k + 1) * m k : ℕ) : ℤ) + u k

private lemma prod_succ_fin {E : ℕ} (hE : 0 < E) (f : Fin E → ℝ) :
    ∏ k : Fin E, f ⟨(k.val + 1) % E, Nat.mod_lt _ hE⟩ = ∏ k : Fin E, f k := by
  let σ : Fin E ≃ Fin E :=
    { toFun := fun k => ⟨(k.val + 1) % E, Nat.mod_lt _ hE⟩
      invFun := fun k => ⟨(k.val + (E - 1)) % E, Nat.mod_lt _ hE⟩
      left_inv := fun k => by
        ext
        simp only [Nat.mod_add_mod]
        have hk : k.val < E := k.isLt
        have h1 : k.val + 1 + (E - 1) = k.val + E := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      right_inv := fun k => by
        ext
        simp only [Nat.mod_add_mod]
        have hk : k.val < E := k.isLt
        have h1 : k.val + (E - 1) + 1 = k.val + E := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
  exact Fintype.prod_equiv σ _ _ (fun _ => rfl)

private lemma finset_prod_rpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma prod_am_gm_fin {E : ℕ} (hE : 0 < E) {f : Fin E → ℝ} {X : ℝ}
    (hf : ∀ k, 0 ≤ f k) (hsum : ∑ k : Fin E, f k ≤ X) :
    ∏ k : Fin E, f k ≤ (X / (E : ℝ)) ^ E := by
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
  have hweights : ∑ _k : Fin E, (1 / (E : ℝ)) = 1 := by
    simp [hEpos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin E => (1 / (E : ℝ))) (z := f)
    (fun _ _ => by positivity) hweights (fun k _ => hf k)
  have hprod_rpow :
      (∏ k : Fin E, f k ^ (1 / (E : ℝ))) = (∏ k : Fin E, f k) ^ (1 / (E : ℝ)) := by
    rw [finset_prod_rpow _ _ _ (fun k _ => hf k)]
  rw [hprod_rpow] at hgm
  have harith : (∑ k : Fin E, (1 / (E : ℝ)) * f k) ≤ X / (E : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum hEpos.le
  have hle : (∏ k : Fin E, f k) ^ (1 / (E : ℝ)) ≤ X / (E : ℝ) := hgm.trans harith
  have hprod_nonneg : 0 ≤ ∏ k : Fin E, f k := Finset.prod_nonneg fun k _ => hf k
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hle E
  rw [one_div, Real.rpow_inv_natCast_pow hprod_nonneg hE.ne'] at hpow
  exact hpow

/-- Core cycle-product assembly: given a uniform per-transition factor `K0 > 0`
such that `2^{Q_k} m_{k+1} ≤ K0 * (m_k * m_{k+1})^(1+ε)` at every transition,
multiplying over `Fin E`, canceling `∏ m_k`, and applying AM–GM yields
  `2^s * 3^((1 + 2ε) r) ≤ (K0 * 3^(1 + 2ε))^E * (X / E)^((1 + 2ε) E)`. -/
private theorem cycle_product_assembly {E : ℕ} (G : CompressedGapCycle E)
    {ε K0 : ℝ} (hε : 0 < ε) (hK0 : 0 < K0)
    (hstep : ∀ k : Fin E,
      (2 : ℝ) ^ G.Q k * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ) ≤
        K0 * ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε)) :
    (2 : ℝ) ^ G.s * (3 : ℝ) ^ ((1 + 2 * ε) * (G.r : ℝ)) ≤
      (K0 * (3 : ℝ) ^ (1 + 2 * ε)) ^ E *
        (G.X / (E : ℝ)) ^ ((1 + 2 * ε) * (E : ℝ)) := by
  let P : ℝ := ∏ k : Fin E, (G.m k : ℝ)
  have hPpos : 0 < P := Finset.prod_pos fun k _ => by exact_mod_cast G.hm_pos k
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast G.hE
  -- Multiply the E transition bounds
  have hmul :
      (∏ k : Fin E, (2 : ℝ) ^ G.Q k * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ≤
        ∏ k : Fin E, K0 *
          ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by
    let F : Fin E → ℝ := fun k =>
      (2 : ℝ) ^ G.Q k * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)
    let H : Fin E → ℝ := fun k =>
      K0 * ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε)
    change ∏ k : Fin E, F k ≤ ∏ k : Fin E, H k
    gcongr with k
    exact hstep k
  have hL :
      (∏ k : Fin E, (2 : ℝ) ^ G.Q k * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) =
        (2 : ℝ) ^ G.s * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, G.hsum_Q,
      prod_succ_fin G.hE (fun k => (G.m k : ℝ))]
  have hR :
      (∏ k : Fin E, K0 *
        ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε)) =
        K0 ^ E * (P * P) ^ (1 + ε) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← finset_prod_rpow _ _ _ (fun k _ => by positivity),
      Finset.prod_mul_distrib, prod_succ_fin G.hE (fun k => (G.m k : ℝ))]
  rw [hL, hR] at hmul
  -- Cancel P from both sides
  have hcancel : (2 : ℝ) ^ G.s ≤ K0 ^ E * P ^ (1 + 2 * ε) := by
    have hPsplit : (P * P) ^ (1 + ε) = P * P ^ (1 + 2 * ε) := by
      have hsq : P * P = P ^ (2 : ℝ) := by rw [← sq, Real.rpow_two]
      rw [hsq, ← Real.rpow_mul hPpos.le]
      calc
        P ^ ((2 : ℝ) * (1 + ε)) = P ^ ((1 : ℝ) + (1 + 2 * ε)) := by congr 1; ring
        _ = P ^ (1 : ℝ) * P ^ (1 + 2 * ε) := Real.rpow_add hPpos _ _
        _ = P * P ^ (1 + 2 * ε) := by rw [Real.rpow_one]
    rw [hPsplit] at hmul
    exact le_of_mul_le_mul_right (by linarith) hPpos
  -- AM–GM on ∑ 3^{L_k} m_k ≤ X
  have hsum_L_only : ∑ k : Fin E, G.L k = G.r - E := by
    have h := G.hsum_L
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    omega
  have hE_le_r : E ≤ G.r := by
    have h := G.hsum_L
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    omega
  have hamgm := prod_am_gm_fin G.hE
    (f := fun k => (3 : ℝ) ^ G.L k * (G.m k : ℝ))
    (fun k => by positivity) G.hsum_mass
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_L_only] at hamgm
  -- Raise AM–GM to power (1 + 2ε)
  have hrpow_amgm :
      (3 : ℝ) ^ ((1 + 2 * ε) * ((G.r - E : ℕ) : ℝ)) * P ^ (1 + 2 * ε) ≤
        (G.X / (E : ℝ)) ^ ((1 + 2 * ε) * (E : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hamgm (by linarith : (0 : ℝ) ≤ 1 + 2 * ε)
    rw [Real.mul_rpow (by positivity) hPpos.le,
      ← Real.rpow_natCast (3 : ℝ) (G.r - E), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast (G.X / (E : ℝ)) E,
      ← Real.rpow_mul (div_nonneg G.hX.le hEpos.le)] at h1
    simpa only [mul_comm ((G.r - E : ℕ) : ℝ), mul_comm (E : ℝ)] using h1
  -- Combine `hcancel` and `hrpow_amgm`
  have h3_split :
      (3 : ℝ) ^ ((1 + 2 * ε) * (G.r : ℝ)) =
        (3 : ℝ) ^ ((1 + 2 * ε) * (E : ℝ)) * (3 : ℝ) ^ ((1 + 2 * ε) * ((G.r - E : ℕ) : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    have hsub : ((G.r - E : ℕ) : ℝ) = (G.r : ℝ) - (E : ℝ) := Nat.cast_sub hE_le_r
    rw [hsub]; ring
  have h3E : (3 : ℝ) ^ ((1 + 2 * ε) * (E : ℝ)) = ((3 : ℝ) ^ (1 + 2 * ε)) ^ E := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 + 2 * ε)) E,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [h3_split, h3E]
  calc
    (2 : ℝ) ^ G.s * (((3 : ℝ) ^ (1 + 2 * ε)) ^ E *
        (3 : ℝ) ^ ((1 + 2 * ε) * ((G.r - E : ℕ) : ℝ)))
        ≤ (K0 ^ E * P ^ (1 + 2 * ε)) * (((3 : ℝ) ^ (1 + 2 * ε)) ^ E *
            (3 : ℝ) ^ ((1 + 2 * ε) * ((G.r - E : ℕ) : ℝ))) := by gcongr
    _ = (K0 * (3 : ℝ) ^ (1 + 2 * ε)) ^ E *
          ((3 : ℝ) ^ ((1 + 2 * ε) * ((G.r - E : ℕ) : ℝ)) * P ^ (1 + 2 * ε)) := by
          rw [mul_pow]; ring
    _ ≤ (K0 * (3 : ℝ) ^ (1 + 2 * ε)) ^ E *
          (G.X / (E : ℝ)) ^ ((1 + 2 * ε) * (E : ℝ)) := by gcongr

/-- **Whole-cycle `abc` gap-chain product bound (general bounded forces `|u_k| ≤ Umax`):**
applies to both 1st-order gaps and positive 2nd-order mixed differences `H_{j,m}` (`Umax = 8`). -/
theorem abc_gap_chain_general_bound {E : ℕ} (G : CompressedGapCycle E)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (habc : NaturalInequalityAt ε C)
    {Umax : ℕ} (hUmax : 1 ≤ Umax) (hu_bound : ∀ k, (G.u k).natAbs ≤ Umax) :
    (2 : ℝ) ^ G.s * (3 : ℝ) ^ ((1 + 2 * ε) * (G.r : ℝ)) ≤
      (C * (Umax : ℝ) * (6 * (Umax : ℝ)) ^ (1 + ε) * (3 : ℝ) ^ (1 + 2 * ε)) ^ E *
        (G.X / (E : ℝ)) ^ ((1 + 2 * ε) * (E : ℝ)) := by
  have hUpos : (0 : ℝ) < (Umax : ℝ) := by exact_mod_cast hUmax
  refine cycle_product_assembly G hε (by positivity) fun k => ?_
  have hgen := abc_compressed_transition_general hε hC habc (G.hm_pos k)
    (G.hm_pos ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩) (G.hu_ne k) (G.htrans k)
  have hdiv_le_nat : (G.u k).natAbs /
      Nat.gcd (2 ^ G.Q k * G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩)
        (3 ^ (G.L k + 1) * G.m k) ≤ Umax :=
    (Nat.div_le_self _ _).trans (hu_bound k)
  have hu_le : ((G.u k).natAbs : ℝ) ≤ (Umax : ℝ) := by exact_mod_cast hu_bound k
  have hLHS : ((2 ^ G.Q k * G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℕ) : ℝ) =
      (2 : ℝ) ^ G.Q k * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ) := by push_cast; rfl
  rw [hLHS] at hgen
  have hprod_split :
      (6 * (Umax : ℝ) * (G.m k : ℝ) *
          (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) =
        (6 * (Umax : ℝ)) ^ (1 + ε) *
          ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by
    rw [mul_assoc (6 * (Umax : ℝ)), Real.mul_rpow (by positivity) (by positivity)]
  refine hgen.trans ?_
  calc
    C * ((G.u k).natAbs : ℝ) *
        (6 * (((G.u k).natAbs / Nat.gcd (2 ^ G.Q k * G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩)
          (3 ^ (G.L k + 1) * G.m k) : ℕ) : ℝ) * (G.m k : ℝ) *
            (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε)
        ≤ C * (Umax : ℝ) *
            (6 * (Umax : ℝ) * (G.m k : ℝ) *
              (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by
          gcongr
    _ = (C * (Umax : ℝ) * (6 * (Umax : ℝ)) ^ (1 + ε)) *
          ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by
          rw [hprod_split]; ring

/-- **Sharper height-1 small-force `abc` gap-chain product bound (`|u_k| ∈ {1, 2, 3}`):**
uses the exact gcd cancellation `gcd = |u_k|` to drop `|u_k|/d = 1` from the radical,
giving constant `K_ε = C * 6^(1+ε) * 3^(2 + 2ε)`. -/
theorem abc_gap_chain_small_force_bound {E : ℕ} (G : CompressedGapCycle E)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (habc : NaturalInequalityAt ε C)
    (hu_small : ∀ k, (G.u k).natAbs ≤ 3) :
    (2 : ℝ) ^ G.s * (3 : ℝ) ^ ((1 + 2 * ε) * (G.r : ℝ)) ≤
      (C * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε)) ^ E *
        (G.X / (E : ℝ)) ^ ((1 + 2 * ε) * (E : ℝ)) := by
  have hK : C * 3 * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (1 + 2 * ε) =
      C * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε) := by
    have h3 : (3 : ℝ) * (3 : ℝ) ^ (1 + 2 * ε) = (3 : ℝ) ^ (2 + 2 * ε) := by
      calc
        (3 : ℝ) * (3 : ℝ) ^ (1 + 2 * ε)
            = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (1 + 2 * ε) := by rw [Real.rpow_one]
        _ = (3 : ℝ) ^ (1 + (1 + 2 * ε)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 3) _ _).symm
        _ = (3 : ℝ) ^ (2 + 2 * ε) := by congr 1; ring
    calc
      C * 3 * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (1 + 2 * ε)
          = C * (6 : ℝ) ^ (1 + ε) * ((3 : ℝ) * (3 : ℝ) ^ (1 + 2 * ε)) := by ring
      _ = C * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε) := by rw [h3]
  rw [← hK]
  refine cycle_product_assembly G hε (by positivity) fun k => ?_
  have hu1 : 1 ≤ (G.u k).natAbs := Int.natAbs_pos.mpr (G.hu_ne k)
  have hsm := abc_compressed_transition_small_force hε hC habc (G.hQ_pos k) (G.hm_pos k)
    (G.hm_pos ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩) hu1 (hu_small k) (G.htrans k)
  have hLHS : ((2 ^ G.Q k * G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℕ) : ℝ) =
      (2 : ℝ) ^ G.Q k * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ) := by push_cast; rfl
  rw [hLHS] at hsm
  have hu_le : ((G.u k).natAbs : ℝ) ≤ 3 := by exact_mod_cast hu_small k
  have hprod_split :
      (6 * (G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) =
        (6 : ℝ) ^ (1 + ε) *
          ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by
    rw [mul_assoc (6 : ℝ), Real.mul_rpow (by norm_num) (by positivity)]
  refine hsm.trans ?_
  calc
    C * ((G.u k).natAbs : ℝ) *
        (6 * (G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε)
        ≤ C * 3 * (6 * (G.m k : ℝ) *
            (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by gcongr
    _ = (C * 3 * (6 : ℝ) ^ (1 + ε)) *
          ((G.m k : ℝ) * (G.m ⟨(k.val + 1) % E, Nat.mod_lt _ G.hE⟩ : ℝ)) ^ (1 + ε) := by
          rw [hprod_split]; ring

/-- **Explicit logarithmic doubling corollary:**
whenever `2^s > 3^r` (every positive odd `3x+1` cycle) and `|u_k| ≤ 3`,
  `(2 + 2ε) * r * log 3 < E * ((1 + 2ε) * log (X / E) + log K_ε)`.
This doubles the leading constant of `cycle-uncrossed-integer-gaps.md` Eq. (1)
from `1` to `2 + 2ε`. -/
theorem abc_gap_chain_E_lower {E : ℕ} (G : CompressedGapCycle E)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) (habc : NaturalInequalityAt ε C)
    (hpos_drift : 3 ^ G.r < 2 ^ G.s) (hu_small : ∀ k, (G.u k).natAbs ≤ 3) :
    (2 + 2 * ε) * (G.r : ℝ) * Real.log 3 <
      (E : ℝ) * ((1 + 2 * ε) * Real.log (G.X / (E : ℝ)) +
        Real.log (C * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε))) := by
  set Kε : ℝ := C * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε)
  have hKpos : 0 < Kε := by positivity
  have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast G.hE
  have hXEpos : 0 < G.X / (E : ℝ) := div_pos G.hX hEpos
  have hprod := abc_gap_chain_small_force_bound G hε hC habc hu_small
  have hdriftR : (3 : ℝ) ^ G.r < (2 : ℝ) ^ G.s := by exact_mod_cast hpos_drift
  have hstrict :
      (3 : ℝ) ^ ((2 + 2 * ε) * (G.r : ℝ)) <
        Kε ^ E * (G.X / (E : ℝ)) ^ ((1 + 2 * ε) * (E : ℝ)) := by
    have hsplit : (3 : ℝ) ^ ((2 + 2 * ε) * (G.r : ℝ)) =
        (3 : ℝ) ^ G.r * (3 : ℝ) ^ ((1 + 2 * ε) * (G.r : ℝ)) := by
      rw [← Real.rpow_natCast (3 : ℝ) G.r, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1; ring
    rw [hsplit]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hdriftR (by positivity)) hprod
  have hlog := Real.log_lt_log (by positivity) hstrict
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 3),
    Real.log_mul (pow_pos hKpos E).ne' (Real.rpow_pos_of_pos hXEpos _).ne',
    Real.log_pow, Real.log_rpow hXEpos] at hlog
  linarith

/-- **Direct instantiation with verbatim `AbcInequality`** from
`statements_only/AbcInequalityRationals.lean`: for every `n : ℕ` (taking
`ε = 1 / (n + 1)` and `C = tower 3 (12 * n + 90)`), every positive small-force
height-1 `CompressedGapCycle E` satisfies the doubled gap-chain lower bound. -/
theorem abc_gap_chain_doubling_of_statement (habc : AbcInequality) (n : ℕ)
    {E : ℕ} (G : CompressedGapCycle E)
    (hpos_drift : 3 ^ G.r < 2 ^ G.s) (hu_small : ∀ k, (G.u k).natAbs ≤ 3) :
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    let K : ℝ := (tower 3 (12 * n + 90) : ℕ) * (6 : ℝ) ^ (1 + ε) * (3 : ℝ) ^ (2 + 2 * ε)
    (2 + 2 * ε) * (G.r : ℝ) * Real.log 3 <
      (E : ℝ) * ((1 + 2 * ε) * Real.log (G.X / (E : ℝ)) + Real.log K) := by
  have htpos : 0 < tower 3 (12 * n + 90) := by
    have h1 : ∀ h x, 0 < x → 0 < tower h x := by
      intro h
      induction h with
      | zero => intro x hx; exact hx
      | succ h _ => intro x _; unfold tower; positivity
    exact h1 3 (12 * n + 90) (by omega)
  exact abc_gap_chain_E_lower G (by positivity) (by exact_mod_cast htpos) (habc n)
    hpos_drift hu_small

end Langlands.AbcHeight1GapChain
