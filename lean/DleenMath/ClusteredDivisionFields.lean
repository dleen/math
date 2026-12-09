import Mathlib
import DleenMath.DivisionTowerBook
import DleenMath.OverlappingKummerTowers

/-!
# Paper 07: Archimedean Clustering and Exponential Growth of Elliptic Division Fields

Formalizes the algebraic, group-theoretic, representation-theoretic, and analytic theorems of
Paper 07 (`07-clustered-points-division-fields`), building on `DleenMath.DivisionTowerBook`
(Paper 03) and `DleenMath.OverlappingKummerTowers` (Paper 06):

1. Halved derived-depth delay `C_ℓ = 2a(2^ℓ - 1)` and exact derived-series Kummer descent
   (Proposition 2.2, Step 1).
2. Common-scalar Sah descent: exact `3`-adic valuation `v_3((1 + 3^{a_0})^3 - 1) = a_0 + 1`
   with `3`-coprime cofactor `u`, exact cocycle descent modulo torsion, and height floor
   `h(P) ≥ 3^{2(n - C_ℓ - c_1)} c_h` (Proposition 2.2, Step 2).
3. Theorem 1.1 (`thm:main`): Pigeonhole row-and-parity extraction `m = ⌈N/6⌉`, anchored
   logarithmic weight contraction `w_{i+1}/w_i ≤ u_{i+1}/u_i ≤ 1/2`, parallelogram height bound,
   exact logarithmic depth threshold, and doubled exponential division-field growth `|G_n| ≥ 2^{N/12 - 1}`.
4. Corollary 1.2 (`cor:kummer`): Metabelian Kummer-payment base (`G^{(2)}` vanishes on every
   metabelian quotient, so `F^{ab} F^{Kum} ⊆ Fix(G_F^{(2)})` and `C_1 = 2a`).
5. Theorem 1.3 (`thm:capacity`): One-point receiver dimension bounds `R ≤ 2g` and `R + 2s ≤ 2g`
   from faithful semisimple weight-space dimensions and symplectic opposite-weight pairing.
6. Corollary 1.4 (`thm:receiver`): Band containment `[P, 9 P^2]`, scalar-line selection
   `d = ⌈N / (60 * 3^{a_T})⌉`, exact collinearity `(1 + s) v + 3 D_0 u = A D_0` & distinct
   abscissae for `s > 1`, Smith rank growth `lim_{h → ∞} h^{-1} ∑ (h - e_i)_+ = R`, and
   linear receiver dimension lower bound `g ≥ ⌈N / (60 * 3^{a_T})⌉`.
-/

namespace DleenMath.ClusteredDivisionFields

open scoped BigOperators
open DleenMath.DivisionTowerBook

/-! ### Section 1: Halved Derived-Depth Delay & Proposition 2.2 (`prop:descent`) -/

section Descent

/-- The halved derived-depth delay `C_ℓ = 2 a (2^ℓ - 1)`. -/
def derivedDelay (a ℓ : ℕ) : ℕ := 2 * a * (2 ^ ℓ - 1)

lemma derivedDelay_zero (a : ℕ) : derivedDelay a 0 = 0 := by
  simp [derivedDelay]

lemma derivedDelay_one (a : ℕ) : derivedDelay a 1 = 2 * a := by
  simp [derivedDelay]

/-- Exact telescoping sum: `∑_{j=0}^{ℓ-1} 2^{j+1} a = 2 a (2^ℓ - 1)`. -/
theorem derivedDelay_eq_sum (a ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * a = derivedDelay a ℓ := by
  induction ℓ with
  | zero => simp [derivedDelay]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold derivedDelay
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    zify [h1, Nat.one_le_pow (n + 1) 2 (by norm_num)]
    rw [pow_succ]
    ring

/-- Proposition 2.2, Step 1 (Abstract halved derived-depth Kummer descent):
If `T` is a `3`-torsion-free additive group and subsets `H_0, ..., H_ℓ ⊆ T` satisfy
`3^{2^{j+1} a} • U_j(H_j) ⊆ H_{j+1}` for automorphisms `U_j : T ≃+ T`, then
`H_ℓ ⊆ 3^n • T` with `n ≥ C_ℓ` implies `H_0 ⊆ 3^{n - C_ℓ} • T`. -/
theorem derived_depth_kummer_descent
    {T : Type*} [AddCommGroup T]
    (htf : ∀ (k : ℕ) (x y : T), (3 ^ k) • x = (3 ^ k) • y → x = y)
    (a ℓ n : ℕ) (hn : derivedDelay a ℓ ≤ n)
    (H : ℕ → Set T) (U : ℕ → T ≃+ T)
    (hstep : ∀ j < ℓ, ∀ x ∈ H j, (3 ^ (2 ^ (j + 1) * a)) • U j x ∈ H (j + 1))
    (htop : ∀ y ∈ H ℓ, ∃ z : T, y = (3 ^ n) • z) :
    ∀ x ∈ H 0, ∃ z : T, x = (3 ^ (n - derivedDelay a ℓ)) • z := by
  have hback : ∀ d ≤ ℓ, ∀ y ∈ H (ℓ - d),
      ∃ z : T, y = (3 ^ (n - (derivedDelay a ℓ - derivedDelay a (ℓ - d)))) • z := by
    intro d
    induction d with
    | zero =>
      intro _ y hy
      simpa using htop y hy
    | succ d ih =>
      intro hd y hy
      have hjd : ℓ - (d + 1) < ℓ := by omega
      have hsucc : ℓ - (d + 1) + 1 = ℓ - d := by omega
      have hy' : (3 ^ (2 ^ (ℓ - (d + 1) + 1) * a)) • U (ℓ - (d + 1)) y ∈ H (ℓ - d) := by
        rw [← hsucc]
        exact hstep (ℓ - (d + 1)) hjd y hy
      obtain ⟨z, hz⟩ := ih (by omega) _ hy'
      set j := ℓ - (d + 1)
      have hdel_le : derivedDelay a j ≤ derivedDelay a (j + 1) := by
        unfold derivedDelay
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1)
      have hdel_step : derivedDelay a (j + 1) = derivedDelay a j + 2 ^ (j + 1) * a := by
        rw [← derivedDelay_eq_sum, ← derivedDelay_eq_sum, Finset.sum_range_succ]
      have hdel_top : derivedDelay a (j + 1) ≤ derivedDelay a ℓ := by
        unfold derivedDelay
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1)
      set b := 2 ^ (j + 1) * a
      set e := n - (derivedDelay a ℓ - derivedDelay a j)
      have hexp : n - (derivedDelay a ℓ - derivedDelay a (ℓ - d)) = b + e := by
        have : ℓ - d = j + 1 := hsucc.symm
        rw [this]
        omega
      rw [hexp, pow_add, mul_comm (3 ^ b) (3 ^ e), mul_nsmul] at hz
      have hcancel : U j y = (3 ^ e) • z := htf b _ _ hz
      refine ⟨(U j).symm z, ?_⟩
      calc y = (U j).symm (U j y) := ((U j).symm_apply_apply y).symm
        _ = (U j).symm ((3 ^ e) • z) := by rw [hcancel]
        _ = (3 ^ e) • (U j).symm z := map_nsmul (U j).symm (3 ^ e) z
  have h0 := hback ℓ le_rfl
  simpa [derivedDelay_zero] using h0

/-- Exact `3`-adic factorization of `(1 + 3^{a_0})^3 - 1` for `a_0 ≥ 1`:
`λ - 1 = 3^{a_0 + 1} * u` with `u = 1 + 3^{a_0} + 3^{2a_0 - 1}` and `Nat.Coprime u 3`. -/
theorem common_scalar_cube_factorization (a0 : ℕ) (ha0 : 1 ≤ a0) :
    let lam : ℕ := (1 + 3 ^ a0) ^ 3
    let u : ℕ := 1 + 3 ^ a0 + 3 ^ (2 * a0 - 1)
    lam - 1 = 3 ^ (a0 + 1) * u ∧ Nat.Coprime u 3 := by
  dsimp only
  constructor
  · have hpow : 3 ^ (a0 + 1) * 3 ^ (2 * a0 - 1) = (3 ^ a0) ^ 3 := by
      rw [← pow_add, ← pow_mul]
      congr 1; omega
    have hpow2 : 3 ^ (a0 + 1) * 3 ^ a0 = 3 * (3 ^ a0) ^ 2 := by
      rw [pow_succ, sq]; ring
    have heq : 1 + 3 ^ (a0 + 1) * (1 + 3 ^ a0 + 3 ^ (2 * a0 - 1)) = (1 + 3 ^ a0) ^ 3 := by
      calc 1 + 3 ^ (a0 + 1) * (1 + 3 ^ a0 + 3 ^ (2 * a0 - 1))
          = 1 + 3 ^ (a0 + 1) + 3 ^ (a0 + 1) * 3 ^ a0 + 3 ^ (a0 + 1) * 3 ^ (2 * a0 - 1) := by ring
        _ = 1 + 3 * 3 ^ a0 + 3 * (3 ^ a0) ^ 2 + (3 ^ a0) ^ 3 := by
            rw [hpow2, hpow, pow_succ]; ring
        _ = (1 + 3 ^ a0) ^ 3 := by ring
    omega
  · have hdvd1 : 3 ∣ 3 ^ a0 := dvd_pow_self 3 (by omega)
    have hdvd2 : 3 ∣ 3 ^ (2 * a0 - 1) := dvd_pow_self 3 (by omega)
    have hmod : (1 + 3 ^ a0 + 3 ^ (2 * a0 - 1)) % 3 = 1 := by
      omega
    rw [Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr fun h => by omega

/-- Proposition 2.2, Step 2 (Exact Sah-descent identity in an additive group `E` with `G_L`-action):
If `P = 3^{n_0} • R`, `γ` fixes `P` and acts on `c(τ) = τ R - R` by multiplication by `λ`,
and `γ` commutes with `τ` on `R`, then `Z = (λ - 1) • R - (γ R - R)` is `G_L`-invariant and
satisfies `3^{n_0 - k} • Z = u • P - 3^{n_0 - k} • (γ R - R)` where `λ - 1 = 3^k * u`.
Combined with Bézout `a' * u + b' * 3^{n_0 - k} = 1`, this expresses `P` as
`3^{n_0 - k} • (a' • Z + b' • P)` modulo `3^{n_0 - k} • (γ R - R)` (which is `3^{k}`-torsion). -/
theorem sah_descent_algebraic
    {E G : Type*} [AddCommGroup E]
    (act : G → E →+ E) (γ : E →+ E)
    (R P : E) (n0 k u : ℕ) (hk : k ≤ n0)
    (hPR : P = (3 ^ n0) • R)
    (hγP : γ P = P)
    (hsah : ∀ τ : G, (3 ^ k * u) • (act τ R - R) = act τ (γ R - R) - (γ R - R))
    (hcop : Nat.Coprime u 3) :
    let Z : E := (3 ^ k * u) • R - (γ R - R)
    (∀ τ : G, act τ Z = Z) ∧
    (3 ^ n0) • (γ R - R) = 0 ∧
    ∃ (a' b' : ℤ),
      P - (3 ^ (n0 - k)) • (a' • Z + b' • P) = (a' * (3 ^ (n0 - k) : ℤ)) • (γ R - R) := by
  intro Z
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    dsimp only [Z]
    have h1 : act τ ((3 ^ k * u) • R - (γ R - R)) - ((3 ^ k * u) • R - (γ R - R)) =
        (3 ^ k * u) • (act τ R - R) - (act τ (γ R - R) - (γ R - R)) := by
      simp only [map_sub, map_nsmul, smul_sub]
      abel
    rw [hsah τ, sub_self] at h1
    exact sub_eq_zero.mp h1
  · calc (3 ^ n0) • (γ R - R)
        = (3 ^ n0) • γ R - (3 ^ n0) • R := smul_sub _ _ _
      _ = γ ((3 ^ n0) • R) - (3 ^ n0) • R := by rw [map_nsmul]
      _ = γ P - P := by rw [← hPR]
      _ = 0 := by rw [hγP, sub_self]
  · have hcop_pow : Nat.Coprime u (3 ^ (n0 - k)) := hcop.pow_right (n0 - k)
    have hgcd : Int.gcd (u : ℤ) ((3 ^ (n0 - k) : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop_pow
    let a' : ℤ := Int.gcdA (u : ℤ) ((3 ^ (n0 - k) : ℕ) : ℤ)
    let b' : ℤ := Int.gcdB (u : ℤ) ((3 ^ (n0 - k) : ℕ) : ℤ)
    have hbez : (u : ℤ) * a' + ((3 ^ (n0 - k) : ℕ) : ℤ) * b' = 1 := by
      have h := Int.gcd_eq_gcd_ab (u : ℤ) ((3 ^ (n0 - k) : ℕ) : ℤ)
      rw [hgcd] at h
      exact h.symm
    have hZrel : (3 ^ (n0 - k)) • Z = u • P - (3 ^ (n0 - k)) • (γ R - R) := by
      dsimp only [Z]
      rw [smul_sub, ← mul_nsmul]
      have hexp : 3 ^ k * u * 3 ^ (n0 - k) = u * 3 ^ n0 := by
        calc 3 ^ k * u * 3 ^ (n0 - k)
            = u * (3 ^ (n0 - k) * 3 ^ k) := by ring
          _ = u * 3 ^ (n0 - k + k) := by rw [← pow_add]
          _ = u * 3 ^ n0 := by rw [Nat.sub_add_cancel hk]
      rw [hexp, mul_comm u (3 ^ n0), mul_nsmul, ← hPR]
    refine ⟨a', b', ?_⟩
    have hstep1 : (3 ^ (n0 - k)) • (a' • Z + b' • P) =
        ((a' * (u : ℤ) + b' * ((3 ^ (n0 - k) : ℕ) : ℤ))) • P -
        (a' * (3 ^ (n0 - k) : ℤ)) • (γ R - R) := by
      rw [smul_add]
      have hA : (3 ^ (n0 - k)) • (a' • Z) = a' • ((3 ^ (n0 - k)) • Z) := by
        rw [← natCast_zsmul, ← natCast_zsmul, smul_comm]
      have hB : (3 ^ (n0 - k)) • (b' • P) = (b' * ((3 ^ (n0 - k) : ℕ) : ℤ)) • P := by
        rw [← natCast_zsmul, smul_smul, mul_comm]
      have hC : a' • (u • P) = (a' * (u : ℤ)) • P := by
        rw [← natCast_zsmul, smul_smul]
      have hD : a' • ((3 ^ (n0 - k)) • (γ R - R)) = (a' * (3 ^ (n0 - k) : ℤ)) • (γ R - R) := by
        rw [← natCast_zsmul, smul_smul]; norm_cast
      rw [hA, hB, hZrel, smul_sub, hC, hD, add_zsmul]
      abel
    have hcoeff : a' * (u : ℤ) + b' * ((3 ^ (n0 - k) : ℕ) : ℤ) = 1 := by
      linarith
    rw [hstep1, hcoeff, one_zsmul]
    abel

/-- Height lower bound conclusion of Proposition 2.2 (`prop:descent`):
If `hhat(P) = 3^{2(n - C_ℓ - c_1)} * hhat(Y)` and `hhat(Y) ≥ c_h`, then
`hhat(P) ≥ 3^{2(n - C_ℓ - c_1)} * c_h`. -/
theorem descent_height_lower_bound
    {hP hY ch : ℝ} {n C_l c1 : ℕ}
    (hquad : hP = (3 : ℝ) ^ (2 * (n - C_l - c1)) * hY)
    (hgap : ch ≤ hY) :
    (3 : ℝ) ^ (2 * (n - C_l - c1)) * ch ≤ hP := by
  rw [hquad]
  exact mul_le_mul_of_nonneg_left hgap (by positivity)

end Descent

/-! ### Section 2: Theorem 1.1 (`thm:main`) — Anchored Clustering & Doubled Exponential Growth -/

section TheoremMain

/-- Pigeonhole partition by row (`3` choices) and dyadic-level parity (`2` choices):
from `N` elements mapped into `Fin 3 × Fin 2`, some fiber has size `m` with `N ≤ 6 * m`. -/
theorem row_parity_pigeonhole {α : Type*} [Fintype α]
    (cls : α → Fin 3 × Fin 2) :
    ∃ c : Fin 3 × Fin 2, Fintype.card α ≤ 6 * (Finset.univ.filter fun x => cls x = c).card := by
  classical
  have hsum : ∑ c : Fin 3 × Fin 2, (Finset.univ.filter fun x => cls x = c).card = Fintype.card α := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
  have hne : (Finset.univ : Finset (Fin 3 × Fin 2)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨c, _, hcmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin 3 × Fin 2 => (Finset.univ.filter fun x => cls x = c).card) hne
  refine ⟨c, ?_⟩
  calc Fintype.card α
      = ∑ d : Fin 3 × Fin 2, (Finset.univ.filter fun x => cls x = d).card := hsum.symm
    _ ≤ ∑ _d : Fin 3 × Fin 2, (Finset.univ.filter fun x => cls x = c).card :=
        Finset.sum_le_sum fun d _ => hcmax d (Finset.mem_univ d)
    _ = 6 * (Finset.univ.filter fun x => cls x = c).card := by simp

/-- Same-parity distinct dyadic levels `j_{i+1} ≥ j_i + 2` force ratio `p_{i+1} / p_i ≥ 8/3`. -/
theorem same_parity_dyadic_ratio {j1 j2 : ℕ} {p1 p2 : ℝ}
    (hgap : j1 + 2 ≤ j2)
    (hp1 : p1 ≤ (2 : ℝ) ^ j1) (hp1_pos : 0 < p1)
    (hp2 : (2 / 3 : ℝ) * (2 : ℝ) ^ j2 ≤ p2) :
    (8 / 3 : ℝ) ≤ p2 / p1 := by
  rw [le_div_iff₀ hp1_pos]
  have hpow : (4 : ℝ) * (2 : ℝ) ^ j1 ≤ (2 : ℝ) ^ j2 := by
    calc (4 : ℝ) * (2 : ℝ) ^ j1 = (2 : ℝ) ^ (j1 + 2) := by rw [pow_add]; norm_num; ring
      _ ≤ (2 : ℝ) ^ j2 := pow_le_pow_right₀ (by norm_num) hgap
  linarith

/-- Anchored logarithmic weight contraction:
If `0 < u_m < u_{i+1} ≤ u_i / 2`, then `w_i = u_i - u_m > 0` satisfies `w_{i+1} / w_i ≤ u_{i+1} / u_i ≤ 1/2`. -/
theorem anchored_weight_contraction {u1 u2 um : ℝ}
    (hum : 0 < um) (h2m : um < u2) (h12 : u2 ≤ u1 / 2) :
    0 < u1 - um ∧ 0 < u2 - um ∧ (u2 - um) / (u1 - um) ≤ u2 / u1 ∧ u2 / u1 ≤ 1 / 2 := by
  have hu1 : 0 < u1 := by linarith
  have h1m : 0 < u1 - um := by linarith
  have h2m' : 0 < u2 - um := by linarith
  refine ⟨h1m, h2m', ?_, ?_⟩
  · rw [div_le_div_iff₀ h1m hu1]
    nlinarith
  · rw [div_le_iff₀ hu1]
    linarith

/-- Exact logarithmic depth threshold of Theorem 1.1 (`thm:main`):
If `n ≥ C_ℓ + c_1 + (1/2) * log_3(8 * max(r, 1) * J / c_h)`, then
`8 * r * J ≤ 3^{2(n - C_ℓ - c_1)} * c_h`. -/
theorem theorem_main_depth_threshold {n C_l c1 r : ℕ} {J ch : ℝ}
    (hJ : 0 < J) (hch : 0 < ch)
    (hn : (C_l + c1 : ℝ) + (1 / 2 : ℝ) * Real.logb 3 (8 * (max r 1 : ℕ) * J / ch) ≤ (n : ℝ)) :
    8 * (r : ℝ) * J ≤ (3 : ℝ) ^ (2 * (n - C_l - c1)) * ch := by
  have hrmax : (r : ℝ) ≤ (max r 1 : ℕ) := by exact_mod_cast le_max_left r 1
  have hmax_pos : (0 : ℝ) < (max r 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right r 1)
  have harg_pos : 0 < 8 * (max r 1 : ℕ) * J / ch := by positivity
  by_cases hC : C_l + c1 ≤ n
  · have hsub : ((n - C_l - c1 : ℕ) : ℝ) = (n : ℝ) - (C_l + c1 : ℝ) := by
      have : n - C_l - c1 = n - (C_l + c1) := Nat.sub_sub n C_l c1
      rw [this, Nat.cast_sub hC]; push_cast; ring
    have hlog_le : Real.logb 3 (8 * (max r 1 : ℕ) * J / ch) ≤ ((2 * (n - C_l - c1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hsub]
      linarith
    have h3 : (8 * (max r 1 : ℕ) * J / ch) ≤ (3 : ℝ) ^ (2 * (n - C_l - c1)) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hlog_le
      rw [Real.rpow_logb (by norm_num) (by norm_num) harg_pos, Real.rpow_natCast] at h1
      exact h1
    have h4 : 8 * (max r 1 : ℕ) * J ≤ (3 : ℝ) ^ (2 * (n - C_l - c1)) * ch :=
      (div_le_iff₀ hch).mp h3
    nlinarith
  · have hCgt : n < C_l + c1 := Nat.lt_of_not_le hC
    have hzero : n - C_l - c1 = 0 := by omega
    rw [hzero, mul_zero, pow_zero, one_mul]
    have hlog_neg : Real.logb 3 (8 * (max r 1 : ℕ) * J / ch) ≤ 0 := by
      have : (n : ℝ) ≤ (C_l + c1 : ℝ) := by exact_mod_cast hCgt.le
      linarith
    have hle1 : 8 * (max r 1 : ℕ) * J / ch ≤ 1 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hlog_neg
      rw [Real.rpow_logb (by norm_num) (by norm_num) harg_pos, Real.rpow_zero] at h1
      exact h1
    have h4 : 8 * (max r 1 : ℕ) * J ≤ ch := by
      rwa [div_le_one hch] at hle1
    nlinarith

/-- Theorem 1.1 (`thm:main`, complete packing consequence):
Combining Paper 03's open-ball centered-height packing theorem (`d = 2`, `H = 4J`) with
anchored lacunary weights `w`, torsion gap `δtors`, `N ≤ 6 * m`, and `r = m - 1`,
any finite group `G` admitting `ZMod(3^n)^2` Kummer characters satisfying the height gap
for nontorsion collisions satisfies `|G|^2 ≥ 2^{m - 2}`, hence `(|G| : ℝ) ≥ 2^{(N : ℝ)/12 - 1}`. -/
theorem doubled_exponential_division_degree
    {E G : Type*} [AddCommGroup E] [Module ℝ E] [Group G] [Fintype G]
    (Q : LinearMap.BilinForm ℝ E)
    (N m : ℕ) (hm : 2 ≤ m) (hN : N ≤ 6 * m)
    {n : ℕ}
    (D : Fin (m - 1) → E) (J : ℝ)
    (hQuad : ∀ x, 0 ≤ Q x x)
    (hR : ∀ i, Q (D i) (D i) ≤ 4 * J)
    (hJ : 0 < J)
    (w : Fin (m - 1) → ℝ) (hw : ∀ i, 0 < w i)
    (hl : ∀ i (hi : i.val + 1 < m - 1), 2 * w ⟨i.val + 1, hi⟩ ≤ w i)
    {δtors : ℝ} (hδ : 2 * w ⟨0, by omega⟩ ≤ δtors)
    (κ : (Fin (m - 1) → Bool) → (G →* Multiplicative (Fin 2 → ZMod (3 ^ n))))
    (hGap : ∀ ε₁ ε₂, κ ε₁ = κ ε₂ →
      0 < |subsetSum w ε₁ - subsetSum w ε₂| →
      |subsetSum w ε₁ - subsetSum w ε₂| < δtors →
      2 * ((m - 1 : ℕ) : ℝ) * (4 * J) ≤
        Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂)) :
    (2 : ℝ) ^ ((N : ℝ) / 12 - 1) ≤ (Fintype.card G : ℝ) := by
  have hr : 0 < m - 1 := by omega
  have hpack := clustered_points_exponential_division_degree_general
    (A := G) (r := m - 1) (m := 3 ^ n) 2 hr Q hQuad D (H := 4 * J) (by linarith) hR
    w hw hl hδ κ hGap
  have hexp_eq : (m - 1) - 1 = m - 2 := by omega
  rw [hexp_eq] at hpack
  have hreal : (2 : ℝ) ^ (m - 2 : ℕ) ≤ ((Fintype.card G : ℝ)) ^ 2 := by
    exact_mod_cast hpack
  have hsq : ((2 : ℝ) ^ ((N : ℝ) / 12 - 1)) ^ 2 ≤ ((Fintype.card G : ℝ)) ^ 2 := by
    have hpow2 : ((2 : ℝ) ^ ((N : ℝ) / 12 - 1)) ^ 2 = (2 : ℝ) ^ ((N : ℝ) / 6 - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [hpow2]
    have hle_exp : (N : ℝ) / 6 - 2 ≤ ((m - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      have hNR : (N : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hN
      push_cast; linarith
    calc (2 : ℝ) ^ ((N : ℝ) / 6 - 2)
        ≤ (2 : ℝ) ^ (((m - 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle_exp
      _ = (2 : ℝ) ^ (m - 2 : ℕ) := Real.rpow_natCast 2 (m - 2)
      _ ≤ (Fintype.card G : ℝ) ^ 2 := hreal
  have hnonneg : 0 ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((N : ℝ) / 12 - 1)]

end TheoremMain

/-! ### Section 3: Corollary 1.2 (`cor:kummer`) — Metabelian Kummer-Payment Base -/

section Metabelian

/-- Corollary 1.2 (`cor:kummer`, group-theoretic core):
If `K ≤ H ≤ G` are subgroups with `[G, G] ≤ H` and `[H, H] ≤ K` (so `G / K` is
metabelian), then the second derived subgroup `[[G, G], [G, G]]` lies in `K`.
In particular `G_{F^{ab} F^{Kum}} ≥ G_F^{(2)}`, so `T F^{ab} F^{Kum} ⊆ K_1` with delay `C_1 = 2a`. -/
theorem second_derived_le_of_metabelian
    {G : Type*} [Group G] (H K : Subgroup G)
    (hGH_ab : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ H)
    (hHK_ab : ∀ x ∈ H, ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ K) :
    ∀ g ∈ commutator G, ∀ h ∈ commutator G, g * h * g⁻¹ * h⁻¹ ∈ K := by
  have hcomm_le : commutator G ≤ H := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro x ⟨a, b, rfl⟩
    exact hGH_ab a b
  intro g hg h hh
  exact hHK_ab g (hcomm_le hg) h (hcomm_le hh)

end Metabelian

/-! ### Section 4: Theorem 1.3 (`thm:capacity`) — One-Point Receiver at All Depths -/

section ReceiverCapacity

/-- Faithful diagonalizable weight bound (first key inequality in Theorem 1.3):
If a finite-dimensional vector space `V` decomposes as `V_0 ⊕ V_1` where `V_0 = V^{𝔷}` and
`V_1 = ⨁_{i : Fin t} W_i` with nonzero weights `α_i ∈ 𝔷^*` spanning `𝔷^*` (faithfulness),
and each weight space `W_i` has `dim W_i ≥ 1`, then `dim 𝔷 + dim V_0 ≤ dim V`. -/
theorem faithful_weight_dimension_bound
    {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    {t : ℕ} (weights : Fin t → Module.Dual K Z)
    (hspan : Submodule.span K (Set.range weights) = ⊤)
    (dimW : Fin t → ℕ) (hpos : ∀ i, 1 ≤ dimW i)
    (dimV0 dimV : ℕ) (hdecomp : dimV = dimV0 + ∑ i : Fin t, dimW i) :
    Module.finrank K Z + dimV0 ≤ dimV := by
  classical
  have hdual : Module.finrank K (Module.Dual K Z) = Module.finrank K Z :=
    Subspace.dual_finrank_eq
  have hrank : Module.finrank K (Module.Dual K Z) ≤ t := by
    have h1 := finrank_span_le_card (R := K) (s := Set.range weights)
    rw [hspan, finrank_top] at h1
    have h2 : (Set.range weights).toFinset.card ≤ t := by
      rw [Set.toFinset_card]
      calc Fintype.card (Set.range weights)
          ≤ Fintype.card (Fin t) := Fintype.card_range_le weights
        _ = t := Fintype.card_fin t
    exact h1.trans h2
  have hsum : t ≤ ∑ i : Fin t, dimW i := by
    calc t = ∑ _i : Fin t, 1 := by simp
      _ ≤ ∑ i : Fin t, dimW i := Finset.sum_le_sum fun i _ => hpos i
  omega

/-- Symplectic opposite-weight-pair dimension bound (second key inequality in Theorem 1.3):
If a commuting diagonalizable algebra `𝔱` of dimension `d_z + s` acts faithfully on a
symplectic complement `U^⊥` whose nonzero weights occur in `p` opposite pairs `{±α_i}`
(`α_i ∈ 𝔱^*` spanning `𝔱^*`), then `dim U^⊥ ≥ 2 (d_z + s)`.
Combining with `R ≤ d_z + dim U` and `dim U + dim U^⊥ = 2 g` gives `R + 2 s ≤ 2 g`. -/
theorem symplectic_receiver_additive_bound
    {K T : Type*} [Field K] [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    {p : ℕ} (posWeights : Fin p → Module.Dual K T)
    (hspan : Submodule.span K (Set.range posWeights) = ⊤)
    (dimPair : Fin p → ℕ) (hpair : ∀ i, 2 ≤ dimPair i)
    (dz s R g dimU dimUperp : ℕ)
    (hTdim : Module.finrank K T = dz + s)
    (hUperp : dimUperp = ∑ i : Fin p, dimPair i)
    (hVdim : dimU + dimUperp = 2 * g)
    (hR : R ≤ dz + dimU) :
    R + 2 * s ≤ 2 * g := by
  classical
  have hdual : Module.finrank K (Module.Dual K T) = dz + s := by
    rw [Subspace.dual_finrank_eq, hTdim]
  have hrank : dz + s ≤ p := by
    rw [← hdual]
    have h1 := finrank_span_le_card (R := K) (s := Set.range posWeights)
    rw [hspan, finrank_top] at h1
    have h2 : (Set.range posWeights).toFinset.card ≤ p := by
      rw [Set.toFinset_card]
      calc Fintype.card (Set.range posWeights)
          ≤ Fintype.card (Fin p) := Fintype.card_range_le posWeights
        _ = p := Fintype.card_fin p
    exact h1.trans h2
  have hsum : 2 * p ≤ dimUperp := by
    rw [hUperp]
    calc 2 * p = ∑ _i : Fin p, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin p, dimPair i := Finset.sum_le_sum fun i _ => hpair i
  omega

end ReceiverCapacity

/-! ### Section 5: Corollary 1.4 (`thm:receiver`) — Linear Receiver Dimension on Physical Bands -/

section LinearReceiver

/-- Band containment in Corollary 1.4:
If `j ∈ [⌈J/2⌉, J]` and `(2 * 2^j - 1) / 3 ≤ p ≤ 2^j`, then with
`P = 2^{⌈J/2⌉} / 3`, we have `P ≤ p ≤ 9 * P^2`. -/
theorem physical_band_containment {J j : ℕ} {p : ℝ}
    (hj_lo : (J + 1) / 2 ≤ j) (hj_hi : j ≤ J)
    (hp_lo : (2 * (2 : ℝ) ^ j - 1) / 3 ≤ p) (hp_hi : p ≤ (2 : ℝ) ^ j) :
    let P : ℝ := (2 : ℝ) ^ ((J + 1) / 2) / 3
    P ≤ p ∧ p ≤ 9 * P ^ 2 := by
  dsimp only
  have hpow_lo : (2 : ℝ) ^ ((J + 1) / 2) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) hj_lo
  have hpow_hi : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ ((J + 1) / 2)) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  constructor
  · linarith
  · calc p ≤ (2 : ℝ) ^ j := hp_hi
      _ ≤ ((2 : ℝ) ^ ((J + 1) / 2)) ^ 2 := hpow_hi
      _ = 9 * ((2 : ℝ) ^ ((J + 1) / 2) / 3) ^ 2 := by ring

/-- Exact collinearity / trace-zero identity on `W_{r,+}` in Corollary 1.4:
For `u = A t / (1 + t)^2` and `v = A D_0 / (1 + t)^3` with `t^3 = s` and `1 + t ≠ 0`,
`(1 + s) * v + 3 * D_0 * u = A * D_0` identically! -/
theorem plus_point_collinearity {K : Type*} [Field K] (A D0 t s : K)
    (ht3 : t ^ 3 = s) (ht1 : 1 + t ≠ 0) :
    let u := A * t / (1 + t) ^ 2
    let v := A * D0 / (1 + t) ^ 3
    (1 + s) * v + 3 * D0 * u = A * D0 := by
  dsimp only
  field_simp [ht1]
  rw [← ht3]
  ring

/-- Distinct abscissae on `W_{r,+}` for `s > 1`:
If `t^3 = t'^3 = s` with `t ≠ t'`, `1 + t ≠ 0`, `1 + t' ≠ 0`, and `s^2 ≠ 1`,
then `t / (1 + t)^2 ≠ t' / (1 + t')^2`. -/
theorem plus_point_distinct_abscissae {K : Type*} [Field K] (t t' s : K)
    (ht : t ^ 3 = s) (ht' : t' ^ 3 = s) (hne : t ≠ t')
    (h1 : 1 + t ≠ 0) (h1' : 1 + t' ≠ 0) (hs : s ^ 2 ≠ 1) :
    t / (1 + t) ^ 2 ≠ t' / (1 + t') ^ 2 := by
  intro heq
  rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h1')] at heq
  have hfac : (t - t') * (1 - t * t') = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with h0 | hprod
  · exact hne (sub_eq_zero.mp h0)
  · have htt' : t * t' = 1 := (sub_eq_zero.mp hprod).symm
    have hs2 : s ^ 2 = 1 := by
      calc s ^ 2 = t ^ 3 * t' ^ 3 := by rw [ht, ht', sq]
        _ = (t * t') ^ 3 := by ring
        _ = 1 ^ 3 := by rw [htt']
        _ = 1 := one_pow 3
    exact hs hs2

/-- Exact finite-depth Smith asymptotic in Corollary 1.4:
For `R` elementary exponents `e : Fin R → ℕ`, we have `∑_i (h - e_i) ≤ h * R` for all `h`,
and `(∑_i (h - e_i) : ℝ) / h → R` as `h → ∞`. -/
theorem smith_asymptotic_rank {R : ℕ} (e : Fin R → ℕ) :
    (∀ h : ℕ, ∑ i : Fin R, (h - e i) ≤ h * R) ∧
    Filter.Tendsto (fun h : ℕ => ((∑ i : Fin R, (h - e i) : ℕ) : ℝ) / (h : ℝ))
      Filter.atTop (nhds (R : ℝ)) := by
  constructor
  · intro h
    calc ∑ i : Fin R, (h - e i) ≤ ∑ _i : Fin R, h := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = h * R := by simp [mul_comm]
  · set E : ℕ := ∑ i : Fin R, e i
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((E : ℝ) / ε)
    refine ⟨max N 1, fun h hh => ?_⟩
    have hh1 : 1 ≤ h := le_trans (le_max_right N 1) hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hupper : ∑ i : Fin R, (h - e i) ≤ h * R := by
      calc ∑ i : Fin R, (h - e i) ≤ ∑ _i : Fin R, h := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
        _ = h * R := by simp [mul_comm]
    have hlower : h * R ≤ (∑ i : Fin R, (h - e i)) + E := by
      calc h * R = ∑ _i : Fin R, h := by simp [mul_comm]
        _ ≤ ∑ i : Fin R, ((h - e i) + e i) := Finset.sum_le_sum fun i _ => le_tsub_add
        _ = (∑ i : Fin R, (h - e i)) + E := by rw [Finset.sum_add_distrib]
    have hupperR : ((∑ i : Fin R, (h - e i) : ℕ) : ℝ) ≤ (h : ℝ) * (R : ℝ) := by exact_mod_cast hupper
    have hlowerR : (h : ℝ) * (R : ℝ) - (E : ℝ) ≤ ((∑ i : Fin R, (h - e i) : ℕ) : ℝ) := by
      have : ((h * R : ℕ) : ℝ) ≤ (((∑ i : Fin R, (h - e i)) + E : ℕ) : ℝ) := by exact_mod_cast hlower
      rw [Nat.cast_add, Nat.cast_mul] at this
      linarith
    rw [Real.dist_eq, abs_lt]
    have hEh : (E : ℝ) / (h : ℝ) < ε := by
      rw [div_lt_iff₀ hh_pos]
      have hNh : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hh
      have hElt : (E : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hh_pos]
      have : (E : ℝ) < ε * (h : ℝ) := by rwa [div_lt_iff₀ hh_pos] at hEh
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hh_pos]
      nlinarith

/-- Scalar-line counting + Corollary 1.4 linear receiver dimension bound:
If each scalar line occurs at most `60 * 3^{a_T}` times among `N` departures, then at least
`d = (N + 60 * 3^{a_T} - 1) / (60 * 3^{a_T})` departures have distinct scalar lines, and
combining `R ≥ 2 d` with Theorem 1.3 (`R ≤ 2 g`) gives `g ≥ ⌈N / (60 * 3^{a_T})⌉`. -/
theorem linear_receiver_dimension_bound
    {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (line : α → β) (aT g R : ℕ)
    (hcap : ∀ b : β, (Finset.univ.filter fun x => line x = b).card ≤ 60 * 3 ^ aT)
    (hR_ge : 2 * (Finset.univ.image line).card ≤ R)
    (hR_le : R ≤ 2 * g) :
    (Fintype.card α + 60 * 3 ^ aT - 1) / (60 * 3 ^ aT) ≤ g := by
  set M := 60 * 3 ^ aT
  have hMpos : 0 < M := by positivity
  have hN : Fintype.card α ≤ (Finset.univ.image line).card * M := by
    have hsum : ∑ b ∈ Finset.univ.image line, (Finset.univ.filter fun x => line x = b).card =
        Fintype.card α := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_filter.mpr fun x _ h1 h2 => hne (h1.symm.trans h2)
    calc Fintype.card α
        = ∑ b ∈ Finset.univ.image line, (Finset.univ.filter fun x => line x = b).card := hsum.symm
      _ ≤ ∑ _b ∈ Finset.univ.image line, M := Finset.sum_le_sum fun b _ => hcap b
      _ = (Finset.univ.image line).card * M := by simp
  have hd_le_g : (Finset.univ.image line).card ≤ g := by omega
  have hceil : (Fintype.card α + M - 1) / M ≤ (Finset.univ.image line).card := by
    rw [Nat.div_le_iff_le_mul_add_pred hMpos]
    have : M * (Finset.univ.image line).card = (Finset.univ.image line).card * M := mul_comm _ _
    omega
  exact le_trans hceil hd_le_g

end LinearReceiver

end DleenMath.ClusteredDivisionFields
