import DleenMath.IntervalEndpoints.Moving
import DleenMath.SubspaceBiluAdapter

/-!
# `lem:sparse` from the `S`-adic Subspace Theorem

This file proves Paper 18's finite sparse congruence `SparseCongruenceInput P q` for coprime
`P, q` with `2 ≤ q ≤ |P|`, from the integer-vector `S`-adic Subspace Theorem of
`DleenMath.SubspaceBiluAdapter` (itself derived from the proved
`rawSchmidtSubspaceTheorem`). Consequently the moving-start theorem `thm:moving` and its
local-changes corollary hold unconditionally.

## Proof

Suppose the bound fails. Along a nonprincipal ultrafilter the number `d` of nonzero digits and
their ordered values are fixed, so the congruence reads
`q^m ∣ P^m u + ∑ i, K i * X i` with `S`-units `X i = P^(m-1-j_i) q^(j_i)`,
`S = {∞} ∪ {ℓ ∣ Pq}`. At `∞` and at the primes not dividing `q` take coordinate forms; at
the primes of `q` replace the first coordinate by `X₀ + ∑ K i X i`. The product of all
local values is at most `|u| q^(-m)`, which the Subspace Theorem forbids unless a fixed integer
relation `g₀ P^m u + ∑ gᵢ Xᵢ = 0` holds along the ultrafilter. If `g₀ ≠ 0` then `|u|` is
bounded. Otherwise one `S`-unit term is eliminated using the relation, at the cost of a fixed
integer factor in `u`, and induction on `d` concludes. The case `d = 0` is coprimality.

This elimination replaces the paper's clustering of digits by gaps: no ordering or gap
information is used.
-/

namespace DleenMath.IntervalEndpoints

open Filter Module
open scoped BigOperators Topology

section SparseCore

/-- Ultrafilter pigeonhole over a finite set. -/
theorem ultra_exists_mem {α : Type*} {U : Ultrafilter ℕ} (s : Finset α) (p : α → ℕ → Prop)
    (h : ∀ᶠ k in (U : Filter ℕ), ∃ x ∈ s, p x k) :
    ∃ x ∈ s, ∀ᶠ k in (U : Filter ℕ), p x k := by
  by_contra hne
  have hne' : ∀ x ∈ s, ∀ᶠ k in (U : Filter ℕ), ¬ p x k := fun x hx =>
    Ultrafilter.eventually_not.mpr fun h' => hne ⟨x, hx, h'⟩
  have hall : ∀ᶠ k in (U : Filter ℕ), ∀ x ∈ s, ¬ p x k :=
    (Filter.eventually_all_finset s).mpr hne'
  obtain ⟨k, ⟨x, hx, hpx⟩, hk⟩ := (h.and hall).exists
  exact hk x hx hpx

/-- Product formula for the `S`-units `P^a q^b`, `S` the primes of `Pq`. -/
theorem sUnit_prod {P q : ℤ} (hP : P ≠ 0) (hq : q ≠ 0) (a b : ℕ) :
    |((P ^ a * q ^ b : ℤ) : ℝ)| *
      ∏ ℓ ∈ Nat.primesOf (P * q).natAbs,
        ((padicNorm (ℓ : ℕ) ((P ^ a * q ^ b : ℤ) : ℚ) : ℚ) : ℝ) = 1 := by
  set z : ℤ := P ^ a * q ^ b with hz
  have hz0 : z ≠ 0 := mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hq)
  have hn0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
  have hPq0 : (P * q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hP hq)
  have hpad : ∀ ℓ : Nat.Primes,
      padicNorm (ℓ : ℕ) (z : ℚ) = padicNorm (ℓ : ℕ) ((z.natAbs : ℕ) : ℚ) := by
    intro ℓ
    have hc : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
    rw [hc]
    rcases abs_choice (z : ℚ) with h | h <;> rw [h]
    exact (padicNorm.neg _).symm
  have hprod : ∏ ℓ ∈ Nat.primesOf (P * q).natAbs, padicNorm (ℓ : ℕ) ((z.natAbs : ℕ) : ℚ) =
      ((z.natAbs : ℕ) : ℚ)⁻¹ := by
    apply Rat.prod_padicNorm_natCast _ _ hn0
    intro ℓ hℓ
    rw [Nat.mem_primesOf_iff_dvd hPq0]
    have : (ℓ : ℕ) ∣ P.natAbs ^ a * q.natAbs ^ b := by
      simpa [hz, Int.natAbs_mul, Int.natAbs_pow] using hℓ
    rw [Int.natAbs_mul]
    rcases (Nat.Prime.dvd_mul ℓ.2).mp this with h | h
    · exact Dvd.dvd.mul_right (ℓ.2.dvd_of_dvd_pow h) _
    · exact Dvd.dvd.mul_left (ℓ.2.dvd_of_dvd_pow h) _
  have habs : |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [hpad]
  rw [habs, show (∏ ℓ ∈ Nat.primesOf (P * q).natAbs,
      ((padicNorm (ℓ : ℕ) ((z.natAbs : ℕ) : ℚ) : ℚ) : ℝ)) =
      ((∏ ℓ ∈ Nat.primesOf (P * q).natAbs, padicNorm (ℓ : ℕ) ((z.natAbs : ℕ) : ℚ) : ℚ) : ℝ) by
    push_cast; rfl, hprod]
  have : ((z.natAbs : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn0
  push_cast
  field_simp

/-- The local value of the first form at a prime is at most that of `(Pq)^m`. -/
theorem padic_first_le {P q u Y : ℤ} {m : ℕ} (hcop : IsCoprime P q) (ℓ : Nat.Primes)
    (hY : q ^ m ∣ Y) :
    padicNorm (ℓ : ℕ) (if (ℓ : ℤ) ∣ q then (Y : ℚ) else ((P ^ m * u : ℤ) : ℚ)) ≤
      padicNorm (ℓ : ℕ) ((P ^ m * q ^ m : ℤ) : ℚ) := by
  have hprime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp ℓ.2
  have hsplit : padicNorm (ℓ : ℕ) ((P ^ m * q ^ m : ℤ) : ℚ) =
      padicNorm (ℓ : ℕ) ((P ^ m : ℤ) : ℚ) * padicNorm (ℓ : ℕ) ((q ^ m : ℤ) : ℚ) := by
    rw [Int.cast_mul, padicNorm.mul]
  rw [hsplit]
  split_ifs with h
  · have hP : padicNorm (ℓ : ℕ) ((P ^ m : ℤ) : ℚ) = 1 := by
      rw [padicNorm.int_eq_one_iff]
      intro hdiv
      exact hprime.not_isUnit (hcop.isUnit_of_dvd' (hprime.dvd_of_dvd_pow hdiv) h)
    obtain ⟨t, rfl⟩ := hY
    rw [hP, one_mul, Int.cast_mul, padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int t)
  · have hq : padicNorm (ℓ : ℕ) ((q ^ m : ℤ) : ℚ) = 1 := by
      rw [padicNorm.int_eq_one_iff]
      exact fun hdiv => h (hprime.dvd_of_dvd_pow hdiv)
    rw [hq, mul_one, Int.cast_mul, padicNorm.mul]
    exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int u)

/-- The forms `x, X₁, …, Xₙ` are independent whenever `x` is `1` on the first basis vector. -/
theorem linearIndependent_cons_tail {n : ℕ} (x : Dual ℚ (Fin (n + 1) → ℚ))
    (hx : x (Pi.single 0 1) = 1) :
    LinearIndependent ℚ (Fin.cons x
      (fun i : Fin n => (LinearMap.proj i.succ : Dual ℚ (Fin (n + 1) → ℚ))) :
        Fin (n + 1) → Dual ℚ (Fin (n + 1) → ℚ)) := by
  rw [linearIndependent_finCons]
  constructor
  · exact (Rat.linearIndependent_proj (ι := Fin (n + 1)) (F := ℚ)).comp _ (Fin.succ_injective n)
  · intro hmem
    have hle : Submodule.span ℚ (Set.range fun i : Fin n =>
        (LinearMap.proj i.succ : Dual ℚ (Fin (n + 1) → ℚ))) ≤
        LinearMap.ker (Module.Dual.eval ℚ (Fin (n + 1) → ℚ) (Pi.single 0 1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [Fin.succ_ne_zero]
    have := hle hmem
    simp [hx] at this

/-- Splitting off the first coordinate in the double product of local values. -/
theorem prod_split {n : ℕ} {ι : Type*} (S : Finset ι) (a : Fin (n + 1) → ℝ)
    (F : ι → Fin (n + 1) → ℝ) :
    (∏ j, a j) * ∏ ℓ ∈ S, ∏ j, F ℓ j =
      (a 0 * ∏ ℓ ∈ S, F ℓ 0) * ∏ i : Fin n, (a i.succ * ∏ ℓ ∈ S, F ℓ i.succ) := by
  simp only [Fin.prod_univ_succ (n := n), Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := S)]
  ring

theorem eventually_le_m {U : Ultrafilter ℕ} {c M : ℝ} {q : ℤ} (hq : 2 ≤ q) (hc : 1 < c)
    (hM : 0 ≤ M) {u : ℕ → ℤ} {m : ℕ → ℕ}
    (h2 : ∀ᶠ k in (U : Filter ℕ), |(u k : ℝ)| * c ^ m k ≤ M * (q : ℝ) ^ m k)
    (h3 : ∀ C : ℝ, ∀ᶠ k in (U : Filter ℕ), C < |(u k : ℝ)|) (N : ℕ) :
    ∀ᶠ k in (U : Filter ℕ), N ≤ m k := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
  filter_upwards [h2, h3 (M * (q : ℝ) ^ N)] with k h2k h3k
  by_contra hlt
  push Not at hlt
  have hc1 : 1 ≤ c ^ m k := one_le_pow₀ hc.le
  have h1 : |(u k : ℝ)| ≤ |(u k : ℝ)| * c ^ m k := le_mul_of_one_le_right (abs_nonneg _) hc1
  have h4 : M * (q : ℝ) ^ m k ≤ M * (q : ℝ) ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hlt.le) hM
  linarith

theorem eventually_lt_pow_m {U : Ultrafilter ℕ} {m : ℕ → ℕ}
    (hm : ∀ N, ∀ᶠ k in (U : Filter ℕ), N ≤ m k) {r : ℝ} (hr : 1 < r) (R : ℝ) :
    ∀ᶠ k in (U : Filter ℕ), R < r ^ m k := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop R)
  filter_upwards [hm N] with k hk using hN _ hk

/-- The real-number bookkeeping of the Subspace step. -/
theorem small_lt_rpow {Pr u Q M c A B δ N : ℝ} {m : ℕ}
    (hQ : 0 < Q) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ)
    (hPr : Pr ≤ u / Q ^ m) (hu : u * c ^ m ≤ M * Q ^ m)
    (h6 : M * A ^ δ < (c / B ^ δ) ^ m) (hN0 : 0 < N) (hN : N ≤ A * B ^ m) :
    Pr < N ^ (-δ) := by
  have hPr2 : Pr ≤ M / c ^ m :=
    hPr.trans ((div_le_div_iff₀ (pow_pos hQ m) (pow_pos hc m)).mpr hu)
  have hb0 : 0 < B ^ δ := Real.rpow_pos_of_pos hB δ
  have hAd : 0 < A ^ δ := Real.rpow_pos_of_pos hA δ
  have key : M / c ^ m < (A ^ δ)⁻¹ / (B ^ δ) ^ m := by
    rw [div_lt_div_iff₀ (pow_pos hc m) (pow_pos hb0 m)]
    rw [div_pow, lt_div_iff₀ (pow_pos hb0 m)] at h6
    calc M * (B ^ δ) ^ m = (M * A ^ δ * (B ^ δ) ^ m) * (A ^ δ)⁻¹ := by field_simp
      _ < c ^ m * (A ^ δ)⁻¹ := mul_lt_mul_of_pos_right h6 (inv_pos.mpr hAd)
      _ = _ := by ring
  have heq : (A ^ δ)⁻¹ / (B ^ δ) ^ m = (A * B ^ m) ^ (-δ) := by
    rw [Real.mul_rpow hA.le (pow_nonneg hB.le m), Real.rpow_neg hA.le,
      Real.rpow_neg (pow_nonneg hB.le m), ← Real.rpow_natCast_mul hB.le, mul_comm (m : ℝ) δ,
      Real.rpow_mul_natCast hB.le, div_eq_mul_inv]
  have hmono : (A * B ^ m) ^ (-δ) ≤ N ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hN0 hN (by linarith)
  rw [heq] at key
  linarith

/-- The inductive core of `lem:sparse` along an ultrafilter. -/
theorem sparse_core (P q : ℤ) (hq : 2 ≤ q) (hcop : IsCoprime P q) (U : Ultrafilter ℕ)
    {c : ℝ} (hc : 1 < c) :
    ∀ (d : ℕ) (M : ℝ) (K : Fin d → ℤ) (u : ℕ → ℤ) (m : ℕ → ℕ) (X : ℕ → Fin d → ℤ),
      0 ≤ M →
      (∀ᶠ k in (U : Filter ℕ), q ^ m k ∣ P ^ m k * u k + ∑ i, K i * X k i) →
      (∀ᶠ k in (U : Filter ℕ), |(u k : ℝ)| * c ^ m k ≤ M * (q : ℝ) ^ m k) →
      (∀ C : ℝ, ∀ᶠ k in (U : Filter ℕ), C < |(u k : ℝ)|) →
      (∀ᶠ k in (U : Filter ℕ), ∀ i, |X k i| ≤ |P| ^ m k) →
      (∀ᶠ k in (U : Filter ℕ), ∀ i, |(X k i : ℝ)| *
        ∏ ℓ ∈ Nat.primesOf (P * q).natAbs, ((padicNorm (ℓ : ℕ) (X k i : ℚ) : ℚ) : ℝ) = 1) →
      False := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop)
    omega
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show (1 : ℤ) < q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  have hP1 : (1 : ℝ) ≤ |(P : ℝ)| := by
    have : (1 : ℤ) ≤ |P| := Int.one_le_abs hP0
    exact_mod_cast this
  intro d
  induction d with
  | zero =>
    intro M K u m X hM h1 h2 h3 _ _
    have hm := eventually_le_m hq hc hM h2 h3
    have hF : ∀ᶠ k in (U : Filter ℕ), False := by
      filter_upwards [h1, h2, h3 0, eventually_lt_pow_m hm hc M] with k h1k h2k h3k h4k
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1k
      have hdvd : q ^ m k ∣ u k :=
        (hcop.symm.pow (m := m k) (n := m k)).dvd_of_dvd_mul_left h1k
      have hu0 : u k ≠ 0 := by
        intro h
        rw [h] at h3k
        simp at h3k
      have hle : |q ^ m k| ≤ |u k| := by
        have := Int.natAbs_le_of_dvd_ne_zero hdvd hu0
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        exact_mod_cast this
      have hle' : (q : ℝ) ^ m k ≤ |(u k : ℝ)| := by
        rw [abs_of_pos (pow_pos (by omega : (0 : ℤ) < q) _)] at hle
        exact_mod_cast hle
      have hqm : 0 < (q : ℝ) ^ m k := pow_pos hqpos _
      have hcm : 0 ≤ c ^ m k := pow_nonneg (by linarith) _
      have : (q : ℝ) ^ m k * c ^ m k ≤ (q : ℝ) ^ m k * M := by nlinarith
      have := le_of_mul_le_mul_left this hqm
      linarith
    exact hF.exists.elim fun _ h => h
  | succ d ih =>
    intro M K u m X hM h1 h2 h3 h4 h5
    have hm := eventually_le_m hq hc hM h2 h3
    let S := Nat.primesOf (P * q).natAbs
    let tl : Fin (d + 1) → Dual ℚ (Fin (d + 1 + 1) → ℚ) := fun i => LinearMap.proj i.succ
    let L0 : Dual ℚ (Fin (d + 1 + 1) → ℚ) :=
      LinearMap.proj 0 + ∑ i : Fin (d + 1), (K i : ℚ) • LinearMap.proj i.succ
    let Linf : Fin (d + 1 + 1) → Dual ℚ (Fin (d + 1 + 1) → ℚ) := Fin.cons (LinearMap.proj 0) tl
    let Lfin : Nat.Primes → Fin (d + 1 + 1) → Dual ℚ (Fin (d + 1 + 1) → ℚ) := fun ℓ =>
      Fin.cons (if (ℓ : ℤ) ∣ q then L0 else LinearMap.proj 0) tl
    have hLinf : LinearIndependent ℚ Linf := linearIndependent_cons_tail _ (by simp)
    have hLfin : ∀ ℓ ∈ S, LinearIndependent ℚ (Lfin ℓ) := by
      intro ℓ _
      apply linearIndependent_cons_tail
      split_ifs
      · simp [L0, Fin.succ_ne_zero]
      · simp
    let B : ℝ := |(P : ℝ)| * q
    have hB1 : 1 < B := by nlinarith
    obtain ⟨δ, hδ, hb⟩ : ∃ δ : ℝ, 0 < δ ∧ B ^ δ < c := by
      have hlog : 0 < Real.logb B c := Real.logb_pos hB1 hc
      refine ⟨Real.logb B c / 2, by positivity, ?_⟩
      calc B ^ (Real.logb B c / 2) < B ^ Real.logb B c :=
            Real.rpow_lt_rpow_of_exponent_lt hB1 (by linarith)
        _ = c := Real.rpow_logb (by linarith) hB1.ne' (by linarith)
    have hb0 : 0 < B ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    have hr : 1 < c / B ^ δ := (one_lt_div hb0).mpr hb
    obtain ⟨T, hT, hcover⟩ := SubspaceBilu.integer_subspace_theorem (n := d + 1 + 1)
      (by omega) S Linf hLinf Lfin hLfin hδ
    let Z : ℕ → Fin (d + 1 + 1) → ℤ := fun k => Fin.cons (P ^ m k * u k) (X k)
    have hcov : ∀ᶠ k in (U : Filter ℕ), ∃ W ∈ T, (fun j => ((Z k j : ℤ) : ℚ)) ∈ W := by
      filter_upwards [h1, h2, h4, h5, eventually_lt_pow_m hm hr (M * (M + 1) ^ δ)]
        with k h1k h2k h4k h5k h6k
      let Zq : Fin (d + 1 + 1) → ℚ := fun j => ((Z k j : ℤ) : ℚ)
      have hX0 : X k 0 ≠ 0 := by
        intro h
        have := h5k 0
        rw [h] at this
        simp at this
      have hZ0 : Z k ≠ 0 := by
        intro hZ
        apply hX0
        have := congrFun hZ (Fin.succ 0)
        simpa [Z] using this
      have hNpos : 0 < ⨆ j, |((Z k j : ℤ) : ℝ)| := by
        have h1 : 0 < |((Z k (Fin.succ 0) : ℤ) : ℝ)| := by
          simp only [Z, Fin.cons_succ]
          exact abs_pos.mpr (by exact_mod_cast hX0)
        exact h1.trans_le (le_ciSup (f := fun j => |((Z k j : ℤ) : ℝ)|)
          (Set.finite_range _).bddAbove (Fin.succ 0))
      have hu_le : |(u k : ℝ)| ≤ M * (q : ℝ) ^ m k :=
        le_trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hc.le)) h2k
      have hNle : (⨆ j, |((Z k j : ℤ) : ℝ)|) ≤ (M + 1) * B ^ m k := by
        apply ciSup_le
        intro j
        have hqm1 : (1 : ℝ) ≤ (q : ℝ) ^ m k := one_le_pow₀ hq1.le
        have hPm0 : 0 ≤ |(P : ℝ)| ^ m k := by positivity
        have hBm : B ^ m k = |(P : ℝ)| ^ m k * (q : ℝ) ^ m k := mul_pow _ _ _
        induction j using Fin.cases with
        | zero =>
          simp only [Z, Fin.cons_zero]
          push_cast
          rw [abs_mul, abs_pow, hBm]
          nlinarith [mul_le_mul_of_nonneg_left hu_le hPm0]
        | succ i =>
          simp only [Z, Fin.cons_succ]
          have hXi : |(X k i : ℝ)| ≤ |(P : ℝ)| ^ m k := by
            have := h4k i
            exact_mod_cast this
          rw [hBm]
          nlinarith [mul_le_mul_of_nonneg_left hqm1 hPm0]
      have hone : ∏ i : Fin (d + 1), (|((Linf i.succ Zq : ℚ) : ℝ)| *
          ∏ l ∈ S, ((padicNorm (l : ℕ) (Lfin l i.succ Zq) : ℚ) : ℝ)) = 1 :=
        Finset.prod_eq_one fun i _ => by simpa [Linf, Lfin, tl, Zq, Z] using h5k i
      have hfirst : |((Linf 0 Zq : ℚ) : ℝ)| = |(P : ℝ)| ^ m k * |(u k : ℝ)| := by
        simp [Linf, Zq, Z, abs_mul, abs_pow]
      have hval : ∀ l ∈ S, ((padicNorm (l : ℕ) (Lfin l 0 Zq) : ℚ) : ℝ) ≤
          ((padicNorm (l : ℕ) ((P ^ m k * q ^ m k : ℤ) : ℚ) : ℚ) : ℝ) := by
        intro l _
        have hL : Lfin l 0 Zq = if (l : ℤ) ∣ q then
            ((P ^ m k * u k + ∑ i, K i * X k i : ℤ) : ℚ) else ((P ^ m k * u k : ℤ) : ℚ) := by
          by_cases h : (l : ℤ) ∣ q <;>
            simp [Lfin, L0, Zq, Z, h, smul_eq_mul, LinearMap.sum_apply]
        rw [hL]
        exact_mod_cast padic_first_le (u := u k) (m := m k) hcop l h1k
      have hunit := sUnit_prod hP0 hq0 (m k) (m k)
      have hPq : |((P ^ m k * q ^ m k : ℤ) : ℝ)| = |(P : ℝ)| ^ m k * (q : ℝ) ^ m k := by
        push_cast
        rw [abs_mul, abs_pow, abs_pow, abs_of_pos hqpos]
      rw [hPq] at hunit
      set Pr' := ∏ l ∈ S, ((padicNorm (l : ℕ) ((P ^ m k * q ^ m k : ℤ) : ℚ) : ℚ) : ℝ) with hPr'
      have hqm : 0 < (q : ℝ) ^ m k := pow_pos hqpos _
      have hPPr : |(P : ℝ)| ^ m k * Pr' = 1 / (q : ℝ) ^ m k := by
        field_simp
        linarith [hunit]
      have hprod : (∏ j, |((Linf j Zq : ℚ) : ℝ)|) *
          ∏ l ∈ S, ∏ j, ((padicNorm (l : ℕ) (Lfin l j Zq) : ℚ) : ℝ) <
          (⨆ j, |((Z k j : ℤ) : ℝ)|) ^ (-δ) := by
        have hPr : (∏ j, |((Linf j Zq : ℚ) : ℝ)|) *
            ∏ l ∈ S, ∏ j, ((padicNorm (l : ℕ) (Lfin l j Zq) : ℚ) : ℝ) ≤
            |(u k : ℝ)| / (q : ℝ) ^ m k := by
          refine (prod_split S _ _).trans_le ?_
          rw [hone, mul_one, hfirst]
          calc |(P : ℝ)| ^ m k * |(u k : ℝ)| *
                ∏ l ∈ S, ((padicNorm (l : ℕ) (Lfin l 0 Zq) : ℚ) : ℝ)
              ≤ |(P : ℝ)| ^ m k * |(u k : ℝ)| * Pr' :=
                mul_le_mul_of_nonneg_left
                  (Finset.prod_le_prod₀ (fun (l : Nat.Primes) _ => by
                    have := padicNorm.nonneg (p := (l : ℕ)) (Lfin l 0 Zq)
                    exact_mod_cast this) hval)
                  (by positivity)
            _ = |(u k : ℝ)| * (|(P : ℝ)| ^ m k * Pr') := by ring
            _ = |(u k : ℝ)| / (q : ℝ) ^ m k := by rw [hPPr]; ring
        exact small_lt_rpow hqpos (by linarith) (by linarith) (by linarith) hδ hPr h2k h6k
          hNpos hNle
      exact hcover (Z k) hZ0 hprod
    obtain ⟨W, hWT, hW⟩ := ultra_exists_mem T (fun W k => (fun j => ((Z k j : ℤ) : ℚ)) ∈ W) hcov
    obtain ⟨ℓ, hℓ, hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hT W hWT))
    obtain ⟨g, hg, hrel⟩ := SubspaceBilu.exists_int_relation ℓ hℓ
    have hrelk : ∀ᶠ k in (U : Filter ℕ),
        g 0 * (P ^ m k * u k) + ∑ i : Fin (d + 1), g i.succ * X k i = 0 := by
      filter_upwards [hW] with k hk
      have := hrel (Z k) (LinearMap.mem_ker.mp (hker hk))
      simpa [Fin.sum_univ_succ, Z] using this
    by_cases hg0 : g 0 = 0
    · have : ∃ r : Fin (d + 1), g r.succ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        apply hg
        funext j
        induction j using Fin.cases with
        | zero => exact hg0
        | succ i => exact hnone i
      obtain ⟨r, hr⟩ := this
      apply ih (|(g r.succ : ℝ)| * M)
        (fun i => g r.succ * K (r.succAbove i) - K r * g (r.succAbove i).succ)
        (fun k => g r.succ * u k) m (fun k i => X k (r.succAbove i))
        (mul_nonneg (abs_nonneg _) hM)
      · filter_upwards [h1, hrelk] with k h1k hk
        rw [hg0, zero_mul, zero_add] at hk
        have hs : ∑ i : Fin d, (g r.succ * K (r.succAbove i) - K r * g (r.succAbove i).succ) *
              X k (r.succAbove i) =
            g r.succ * ∑ i : Fin d, K (r.succAbove i) * X k (r.succAbove i) -
              K r * ∑ i : Fin d, g (r.succAbove i).succ * X k (r.succAbove i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have e : P ^ m k * (g r.succ * u k) + ∑ i : Fin d,
              (g r.succ * K (r.succAbove i) - K r * g (r.succAbove i).succ) *
                X k (r.succAbove i) =
            g r.succ * (P ^ m k * u k + ∑ i, K i * X k i) - K r * ∑ i : Fin (d + 1), g i.succ * X k i := by
          rw [Fin.sum_univ_succAbove (fun i : Fin (d + 1) => K i * X k i) r,
            Fin.sum_univ_succAbove (fun i : Fin (d + 1) => g i.succ * X k i) r, hs]
          ring
        rw [e, hk, mul_zero, sub_zero]
        exact Dvd.dvd.mul_left h1k _
      · filter_upwards [h2] with k hk
        push_cast
        rw [abs_mul, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      · intro C
        filter_upwards [h3 C] with k hk
        push_cast
        rw [abs_mul]
        have h1 : (1 : ℝ) ≤ |(g r.succ : ℝ)| := by
          have := Int.one_le_abs hr
          exact_mod_cast this
        nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (u k : ℝ))]
      · filter_upwards [h4] with k hk i using hk _
      · filter_upwards [h5] with k hk i using hk _
    · have hF : ∀ᶠ k in (U : Filter ℕ), False := by
        filter_upwards [hrelk, h4, h3 (∑ i : Fin (d + 1), |(g i.succ : ℝ)|)] with k hk h4k h3k
        have hPm : 0 < |P| ^ m k := pow_pos (abs_pos.mpr hP0) _
        have hle : |P| ^ m k * |u k| ≤ |P| ^ m k * ∑ i : Fin (d + 1), |g i.succ| := by
          have e : g 0 * (P ^ m k * u k) = -∑ i : Fin (d + 1), g i.succ * X k i := by linarith
          have h1 : |g 0 * (P ^ m k * u k)| ≤ ∑ i : Fin (d + 1), |g i.succ| * |P| ^ m k := by
            rw [e, abs_neg]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (h4k i) (abs_nonneg _)
          rw [abs_mul, abs_mul, abs_pow, ← Finset.sum_mul] at h1
          have hg1 : 1 ≤ |g 0| := Int.one_le_abs hg0
          nlinarith [mul_nonneg (sub_nonneg.mpr hg1)
            (mul_nonneg (pow_nonneg (abs_nonneg P) (m k)) (abs_nonneg (u k)))]
        have h' := le_of_mul_le_mul_left hle hPm
        have h'' : |(u k : ℝ)| ≤ ∑ i : Fin (d + 1), |(g i.succ : ℝ)| := by exact_mod_cast h'
        linarith
      exact hF.exists.elim fun _ h => h

end SparseCore

/-- **`lem:sparse`, unconditionally.** For coprime `P, q` with `2 ≤ q ≤ |P|`, the finite
sparse congruence holds; the proof uses the `S`-adic Subspace Theorem derived from
`rawSchmidtSubspaceTheorem`. -/
theorem sparseCongruenceInput_unconditional (P q : ℤ) (hq : 2 ≤ q) (hPq : q ≤ |P|)
    (hcop : IsCoprime P q) : SparseCongruenceInput P q := by
  classical
  refine ⟨fun B D ε hε => ?_⟩
  by_contra hC
  push Not at hC
  choose u m b _hm1 hB hD hdvd hsize hbig using fun k : ℕ => hC (k : ℝ)
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show (1 : ℤ) < q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop)
    omega
  have h3 : ∀ C : ℝ, ∀ᶠ k in (U : Filter ℕ), C < |(u k : ℝ)| := by
    intro C
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈C⌉₊)] with k hk
    have h1 := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    linarith [hbig k]
  let s : ℕ → Finset ℕ := fun k => (Finset.range (m k)).filter fun j => b k j ≠ 0
  obtain ⟨d, -, hd⟩ := ultra_exists_mem (U := U) (Finset.range (D + 1))
    (fun x k => (s k).card = x)
    (Eventually.of_forall fun k =>
      ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (hD k)), rfl⟩)
  let pos : ℕ → Fin d → ℕ := fun k i =>
    if h : (s k).card = d then (s k).orderEmbOfFin h i else 0
  have hpos : ∀ k (h : (s k).card = d) i, pos k i = (s k).orderEmbOfFin h i := by
    intro k h i
    simp only [pos, dite_eq_left h]
  have hposmem : ∀ k (h : (s k).card = d) i, pos k i ∈ s k := by
    intro k h i
    rw [hpos k h]
    exact Finset.orderEmbOfFin_mem _ _ _
  let κ : ℕ → Fin d → ℤ := fun k i => b k (pos k i)
  obtain ⟨K, -, hK⟩ := ultra_exists_mem (U := U) (Fintype.piFinset fun _ : Fin d => B)
    (fun x k => κ k = x) (by
      filter_upwards [hd] with k hk
      refine ⟨κ k, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
      have hm := Finset.mem_filter.mp (hposmem k hk i)
      exact (hB k _ (Finset.mem_range.mp hm.1)).resolve_right hm.2)
  let X : ℕ → Fin d → ℤ := fun k i => P ^ (m k - 1 - pos k i) * q ^ (pos k i)
  let c : ℝ := (q : ℝ) ^ ε
  have hc : 1 < c := Real.one_lt_rpow hq1 hε
  apply sparse_core P q hq hcop U hc d 1 K u m X zero_le_one
  · filter_upwards [hd, hK] with k hk hKk
    have hsum : wordCode P q (b k) (m k) = ∑ i, K i * X k i := by
      rw [wordCode_eq_sum, ← Finset.sum_filter_of_ne (p := fun j => b k j ≠ 0)
        (fun j _ hf h0 => hf (by simp [h0]))]
      change ∑ j ∈ s k, P ^ (m k - 1 - j) * q ^ j * b k j = _
      rw [← Finset.map_orderEmbOfFin_univ (s k) hk, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hKk]
      simp only [κ, X, hpos k hk]
      simp only [RelEmbedding.coe_toEmbedding]
      ring
    rw [← hsum]
    exact hdvd k
  · filter_upwards with k
    calc |(u k : ℝ)| * c ^ m k ≤ (q : ℝ) ^ ((1 - ε) * m k) * c ^ m k :=
          mul_le_mul_of_nonneg_right (hsize k) (by positivity)
      _ = 1 * (q : ℝ) ^ m k := by
          rw [← Real.rpow_mul_natCast hqpos.le, ← Real.rpow_add hqpos,
            show (1 - ε) * (m k : ℝ) + ε * m k = (m k : ℝ) by ring, Real.rpow_natCast, one_mul]
  · exact h3
  · filter_upwards [hd] with k hk i
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (hposmem k hk i)).1
    have hP1 : 1 ≤ |P| := Int.one_le_abs hP0
    simp only [X]
    rw [abs_mul, abs_pow, abs_pow, abs_of_pos (by omega : (0 : ℤ) < q)]
    calc |P| ^ (m k - 1 - pos k i) * q ^ pos k i
        ≤ |P| ^ (m k - 1 - pos k i) * |P| ^ pos k i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hPq _) (by positivity)
      _ = |P| ^ (m k - 1 - pos k i + pos k i) := (pow_add _ _ _).symm
      _ ≤ |P| ^ m k := pow_le_pow_right₀ hP1 (by omega)
  · filter_upwards with k i
    exact sUnit_prod hP0 (by omega) _ _

/-- `thm:moving`, unconditionally, for coprime `P, q` with `2 ≤ q < |P|`. -/
theorem moving_start_unconditional (P q : ℤ) (x : ℕ → ℤ)
    (hq : 2 ≤ q) (hP : (q : ℝ) < |(P : ℝ)|) (hcop : IsCoprime P q)
    (A : ℕ) (hA : ∀ n, |carry P q x n| ≤ (A : ℤ))
    (hx : Unbounded x) (w : ℝ)
    (hw : Real.log (|(P : ℝ)| / q) / Real.log q < w) (D : ℕ) :
    {ah : ℕ × ℕ | 1 ≤ ah.2 ∧
      mismatches (carry P q x) ah.1 (ah.1 + ah.2) ⌈w * (ah.1 + ah.2)⌉₊ ≤ D}.Finite := by
  have hPq : q ≤ |P| := by
    have : (q : ℝ) < ((|P| : ℤ) : ℝ) := by rwa [Int.cast_abs]
    exact_mod_cast this.le
  exact moving_start_of_sparse P q x hq hP
    (sparseCongruenceInput_unconditional P q hq hPq hcop) A hA hx w hw D

/-- `cor:changes` in its local form, unconditionally. -/
theorem eventually_many_local_changes_unconditional (P q : ℤ) (x : ℕ → ℤ)
    (hq : 2 ≤ q) (hP : (q : ℝ) < |(P : ℝ)|) (hcop : IsCoprime P q)
    (A : ℕ) (hA : ∀ n, |carry P q x n| ≤ (A : ℤ))
    (hx : Unbounded x) (w : ℝ)
    (hw : Real.log (|(P : ℝ)| / q) / Real.log q < w) (D : ℕ) :
    ∀ᶠ a : ℕ in atTop,
      D < mismatches (carry P q x) a (a + 1) ⌈w * (a + 1 : ℕ)⌉₊ := by
  have hPq : q ≤ |P| := by
    have : (q : ℝ) < ((|P| : ℤ) : ℝ) := by rwa [Int.cast_abs]
    exact_mod_cast this.le
  exact eventually_many_local_changes P q x hq hP
    (sparseCongruenceInput_unconditional P q hq hPq hcop) A hA hx w hw D

end DleenMath.IntervalEndpoints
