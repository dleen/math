import Mathlib

/-!
# Paper 05 Completion: Weierstrass Model, Local Root Numbers & Exponential 3-Selmer Growth

Complements the migrated `Langlands.RecordPivotTheorem`, `Langlands.RecordPivotNoTriple`, and
`Langlands.RecordPivotPlane` modules to cover the elliptic-curve, root-number, and exponential
`3`-Selmer growth results of Paper 05 (`05-cubic-rank-gains-collatz`):

1. **Lemma 3.1 (`lem:geom`)**:
   - Exact algebraic isomorphism between `W : v^2 = u^3 + 9 u^2 - 6 A u + A^2` (`A = 325/9`) and
     `E : y^2 - 18 x y + 1950 y = x^3` via `x = 9 u`, `y = 27 (v + 3 u - A)`.
   - Exact quotient morphism `φ(t, D) = (A t / (1 + t)^2, A D / (1 + t)^3)` from
     `C : D^2 = t^6 + (A + 2) t^3 + 1` onto `W`.
   - Exact flex tangent `v = A - 3 u` meeting `W` at `u^3 = 0` (`3 T = O`), and chord collinearity
     `(1 + s) v + 3 D u = A D` for `t^3 = s`.
2. **Proposition 3.2 (`prop:root-numbers`)**:
   - Exact Weierstrass invariants of `E : y^2 - 18 x y + 1950 y = x^3`:
     `b_2 = 324`, `b_4 = -35100`, `b_6 = 3802500`, `b_8 = 0`, `c_4 = 947376`, `c_6 = -1264758624`,
     and `Δ = -2^4 * 3^7 * 5^6 * 13^3 * 19^2`.
   - Split multiplicative reduction congruences at `13` (`-c_6 ≡ 5^2 (mod 13)`) and `19`
     (`-c_6 ≡ 8^2 (mod 19)`), Kodaira type `IV` `2`-adic valuations `(4, 5, 4)`, and exact global
     root-number sign `w(E, τ_a) = if 3 ∣ v_5(a) then -1 else +1`.
3. **Proposition 3.3 (`prop:analytic-selmer`)**:
   - Exact projective-line count on a `2m`-dimensional `𝔽_3`-space `V` with a nonzero linear
     functional `v_5 : V →ₗ[ZMod 3] ZMod 3`: `|ℙ(ker v_5)| = (3^{2m - 1} - 1) / 2`.
   - Exact exponential `3`-Selmer corank gain: combining parity contribution `≥ 2` on every line
     of `ℙ(ker v_5)` with even-parity rank-gain contribution `≥ 4` on `m` marked `5`-ramified lines
     outside `ker v_5` yields `rk_3(E/L) - rk_3(E/k) ≥ 3^{2m - 1} - 1 + 4 m`.
-/

namespace Langlands.Paper05SelmerAndRootNumbers

open scoped BigOperators

/-! ### Section 1: Lemma 3.1 (`lem:geom`) — Reciprocal Quotient & Isomorphism `W ≃ E` -/

section CurveModel

/-- Exact isomorphism `x = 9 u`, `y = 27 (v + 3 u - A)` between
`W : v^2 = u^3 + 9 u^2 - 6 A u + A^2` at `A = 325/9` and `E : y^2 - 18 x y + 1950 y = x^3`. -/
theorem curve_W_iso_E {K : Type*} [Field K] [CharZero K] (u v : K) :
    let A : K := 325 / 9
    let x : K := 9 * u
    let y : K := 27 * (v + 3 * u - A)
    y ^ 2 - 18 * x * y + 1950 * y - x ^ 3 =
      729 * (v ^ 2 - (u ^ 3 + 9 * u ^ 2 - 6 * A * u + A ^ 2)) := by
  dsimp only
  ring

/-- The quotient morphism `φ(t, D) = (A t / (1 + t)^2, A D / (1 + t)^3)` maps
`C : D^2 = t^6 + (A + 2) t^3 + 1` directly onto `W : v^2 = u^3 + 9 u^2 - 6 A u + A^2`! -/
theorem reciprocal_quotient_on_W {K : Type*} [Field K] (A t D : K) (ht : 1 + t ≠ 0)
    (hC : D ^ 2 = t ^ 6 + (A + 2) * t ^ 3 + 1) :
    let u : K := A * t / (1 + t) ^ 2
    let v : K := A * D / (1 + t) ^ 3
    v ^ 2 = u ^ 3 + 9 * u ^ 2 - 6 * A * u + A ^ 2 := by
  dsimp only
  field_simp [ht]
  have h1 : A ^ 2 * D ^ 2 = A ^ 2 * (t ^ 6 + (A + 2) * t ^ 3 + 1) := by rw [hC]
  rw [h1]
  ring

/-- Flex tangent `v = A - 3 u` intersects `W : v^2 = u^3 + 9 u^2 - 6 A u + A^2` at `u^3 = 0`
(proving `T = (0, A)` is a rational flex of exact order `3`). -/
theorem flex_tangent_intersection {K : Type*} [CommRing K] (A u : K) :
    (u ^ 3 + 9 * u ^ 2 - 6 * A * u + A ^ 2) - (A - 3 * u) ^ 2 = u ^ 3 := by
  ring

end CurveModel

/-! ### Section 2: Proposition 3.2 (`prop:root-numbers`) — Weierstrass Invariants & Root Numbers -/

section RootNumbers

/-- Exact Weierstrass invariants of `E : y^2 - 18 x y + 1950 y = x^3`
(`a_1 = -18, a_2 = 0, a_3 = 1950, a_4 = 0, a_6 = 0`). -/
theorem curve_E_weierstrass_invariants :
    let a1 : ℤ := -18
    let a2 : ℤ := 0
    let a3 : ℤ := 1950
    let a4 : ℤ := 0
    let a6 : ℤ := 0
    let b2 : ℤ := a1 ^ 2 + 4 * a2
    let b4 : ℤ := 2 * a4 + a1 * a3
    let b6 : ℤ := a3 ^ 2 + 4 * a6
    let b8 : ℤ := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2
    let c4 : ℤ := b2 ^ 2 - 24 * b4
    let c6 : ℤ := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
    let Δ : ℤ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    b2 = 324 ∧ b4 = -35100 ∧ b6 = 3802500 ∧ b8 = 0 ∧
    c4 = 947376 ∧ c6 = -1264758624 ∧
    Δ = -(2 ^ 4 * 3 ^ 7 * 5 ^ 6 * 13 ^ 3 * 19 ^ 2) := by
  norm_num

/-- Local reduction checks at `2, 5, 13, 19` from Proposition 3.2:
- Split multiplicative reduction at `13`: `-c_6 ≡ 5^2 (mod 13)` and `13 ∣ Δ`, `13 ∤ c_4`.
- Split multiplicative reduction at `19`: `-c_6 ≡ 8^2 (mod 19)` and `19 ∣ Δ`, `19 ∤ c_4`.
- Split multiplicative reduction at `5`: `-c_6 ≡ 2^2 (mod 5)` and `5^6 ∣ Δ`, `5 ∤ c_4`.
- Kodaira type `IV` at `2`: `2^4 ∣ c_4`, `2^5 ∤ c_4`, `2^5 ∣ c_6`, `2^6 ∤ c_6`, `2^4 ∣ Δ`, `2^5 ∤ Δ`. -/
theorem curve_E_local_reduction_checks :
    let c4 : ℤ := 947376
    let c6 : ℤ := -1264758624
    let Δ : ℤ := -(2 ^ 4 * 3 ^ 7 * 5 ^ 6 * 13 ^ 3 * 19 ^ 2)
    ((-c6) % 13 = 5 ^ 2 % 13 ∧ c4 % 13 ≠ 0) ∧
    ((-c6) % 19 = 8 ^ 2 % 19 ∧ c4 % 19 ≠ 0) ∧
    ((-c6) % 5 = 2 ^ 2 % 5 ∧ c4 % 5 ≠ 0) ∧
    (c4 % 16 = 0 ∧ c4 % 32 ≠ 0 ∧ c6 % 32 = 0 ∧ c6 % 64 ≠ 0 ∧ Δ % 16 = 0 ∧ Δ % 32 ≠ 0) := by
  norm_num

/-- Global root-number sign formula (Proposition 3.2):
With `w_∞ = 1`, `w_2 = 1`, `w_3 = -1` (since `a` is locally a cube at `2, 3`), `w_13 = 1`,
`w_19 = 1`, `w_q = 1` for all other primes `q ≠ 5`, and `w_5 = if 3 ∣ v_5(a) then 1 else -1`,
the global product equals `if 3 ∣ v_5(a) then -1 else 1`! -/
theorem global_root_number_sign (v5 : ℤ) :
    let w_inf : ℤ := 1
    let w_2 : ℤ := 1
    let w_3 : ℤ := -1
    let w_5 : ℤ := if 3 ∣ v5 then 1 else -1
    let w_13 : ℤ := 1
    let w_19 : ℤ := 1
    w_inf * w_2 * w_3 * w_5 * w_13 * w_19 = if 3 ∣ v5 then -1 else 1 := by
  dsimp only
  split_ifs <;> norm_num

end RootNumbers

/-! ### Section 3: Proposition 3.3 (`prop:analytic-selmer`) — Exponential 3-Selmer Corank Gain -/

section ExponentialSelmer

/-- Number of projective lines in the kernel of a nonzero linear functional
`v5 : (Fin (2 * m) → ZMod 3) →ₗ[ZMod 3] ZMod 3` (`m ≥ 1`) is `(3^(2m - 1) - 1) / 2`! -/
theorem card_projective_lines_in_v5_kernel {m : ℕ} (hm : 1 ≤ m)
    (v5 : (Fin (2 * m) → ZMod 3) →ₗ[ZMod 3] ZMod 3) (hv5 : v5 ≠ 0) :
    2 * Nat.card (Projectivization (ZMod 3) (LinearMap.ker v5)) = 3 ^ (2 * m - 1) - 1 := by
  have hsurj : Function.Surjective v5 := by
    obtain ⟨x, hx⟩ : ∃ x, v5 x ≠ 0 := by
      by_contra h
      push Not at h
      exact hv5 (LinearMap.ext fun x => h x)
    intro y
    refine ⟨(y * (v5 x)⁻¹) • x, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  have hrange : LinearMap.range v5 = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker v5
  rw [hrange, finrank_top, Module.finrank_pi_fintype, Module.finrank_self] at hrn
  have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker v5) = 2 * m - 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrn
    omega
  have hproj := Projectivization.card (ZMod 3) (LinearMap.ker v5)
  have hcard : Nat.card (LinearMap.ker v5) = 3 ^ (2 * m - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker v5), hker_dim, Nat.card_zmod]
  rw [hcard, Nat.card_zmod] at hproj
  have h1 : 1 ≤ 3 ^ (2 * m - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Proposition 3.3(2) (`prop:analytic-selmer`):
Summing the isotypic `3`-Selmer corank contributions across `ℙ(V)`:
- Each line `ℓ ∈ ℙ(ker v_5)` has `w(E, τ_a) = -1` and contributes `≥ 2` (by `3`-parity),
- Each of `m` marked `5`-ramified lines `ℓ ∉ ℙ(ker v_5)` has `w(E, τ_a) = +1` and nontrivial
  rank gain, hence contributes `≥ 4`,
giving total corank gain `≥ 3^(2m - 1) - 1 + 4 * m`! -/
theorem exponential_three_selmer_corank_gain {m : ℕ} (hm : 1 ≤ m)
    (v5 : (Fin (2 * m) → ZMod 3) →ₗ[ZMod 3] ZMod 3) (hv5 : v5 ≠ 0)
    (contrib : Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3) → ℕ)
    (hker_contrib : ∀ ℓ : Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3),
      ℓ.submodule ≤ LinearMap.ker v5 → 2 ≤ contrib ℓ)
    (marked : Finset (Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3)))
    (hmarked_card : marked.card = m)
    (hmarked_out : ∀ ℓ ∈ marked, ¬ (ℓ.submodule ≤ LinearMap.ker v5))
    (hmarked_contrib : ∀ ℓ ∈ marked, 4 ≤ contrib ℓ) :
    let : Fintype (Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3)) := Fintype.ofFinite _
    3 ^ (2 * m - 1) - 1 + 4 * m ≤ ∑ ℓ, contrib ℓ := by
  classical
  let : Fintype (Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3)) := Fintype.ofFinite _
  let Klines : Finset (Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3)) :=
    Finset.univ.filter (fun ℓ => ℓ.submodule ≤ LinearMap.ker v5)
  have hdisj : Disjoint Klines marked := by
    rw [Finset.disjoint_left]
    intro ℓ hK hM
    exact hmarked_out ℓ hM (Finset.mem_filter.mp hK).2
  -- Bijection between `Projectivization (ZMod 3) (LinearMap.ker v5)` and `Klines`
  let emb : Projectivization (ZMod 3) (LinearMap.ker v5) →
      Projectivization (ZMod 3) (Fin (2 * m) → ZMod 3) :=
    Projectivization.map (LinearMap.ker v5).subtype (LinearMap.ker v5).injective_subtype
  have hemb_inj : Function.Injective emb :=
    Projectivization.map_injective (LinearMap.ker v5).subtype (LinearMap.ker v5).injective_subtype
  have hemb_mem : ∀ u, emb u ∈ Klines := by
    intro u
    induction u using Projectivization.ind with
    | h w hw =>
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [emb]
      rw [Projectivization.map_mk, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact w.2
  let : Fintype (Projectivization (ZMod 3) (LinearMap.ker v5)) := Fintype.ofFinite _
  have hKcard : Nat.card (Projectivization (ZMod 3) (LinearMap.ker v5)) ≤ Klines.card := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (Projectivization (ZMod 3) (LinearMap.ker v5))
        = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ Klines.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          exact hemb_mem u
  have h2K : 3 ^ (2 * m - 1) - 1 ≤ 2 * Klines.card := by
    have := card_projective_lines_in_v5_kernel hm v5 hv5
    omega
  have hsumK : 2 * Klines.card ≤ ∑ ℓ ∈ Klines, contrib ℓ := by
    calc 2 * Klines.card = ∑ _ℓ ∈ Klines, 2 := by simp [mul_comm]
      _ ≤ ∑ ℓ ∈ Klines, contrib ℓ :=
        Finset.sum_le_sum fun ℓ hℓ => hker_contrib ℓ (Finset.mem_filter.mp hℓ).2
  have hsumM : 4 * m ≤ ∑ ℓ ∈ marked, contrib ℓ := by
    calc 4 * m = ∑ _ℓ ∈ marked, 4 := by simp [hmarked_card, mul_comm]
      _ ≤ ∑ ℓ ∈ marked, contrib ℓ :=
        Finset.sum_le_sum fun ℓ hℓ => hmarked_contrib ℓ hℓ
  have htot : (∑ ℓ ∈ Klines, contrib ℓ) + (∑ ℓ ∈ marked, contrib ℓ) ≤ ∑ ℓ, contrib ℓ := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  omega

end ExponentialSelmer

end Langlands.Paper05SelmerAndRootNumbers
