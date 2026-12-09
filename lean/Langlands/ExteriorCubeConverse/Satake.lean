import Mathlib

/-!
# Paper 28, Theorem C and Corollary 10.1: transfer interface and the exponent bound

* **Exponent arithmetic** (proved): for a unitary cuspidal `π` on `GL_3` the three Satake
  exponents at a good place are `a, 0, -a` (`unitary_exponents`: a multiset of reals
  summing to zero, stable under negation, of odd size three); the adjoint has largest
  exponent `2|a|` (`adjoint_max_exponent`); Luo–Rudnick–Sarnak for `GL_r`, `r ≤ 8`, gives
  `1/2 - 1/(r²+1) ≤ 1/2 - 1/65` (`lrs_uniform`); hence `|a| ≤ 1/4 - 1/130`
  (`exponent_bound`, `corollary_exponent_bound`).
* **The `5.6`-unitarity step** (proved): a twist `|det|^t` of a unitary cusp inside the
  adjoint forces `2|a| ≥ |t|`, and the source trace has modulus at least
  `q^{|a|} - 1 - q^{-|a|}` (`trace_lower_bound`).
* **Theorem C** is stated as an explicit implication between hypothesis structures: the
  global automorphic inputs (Gan's reduction §7.3–7.4, Bin Xu's similitude packets,
  Gee–Taïbi, Halleck-Dubé's weighted fundamental lemma, Mœglin–Waldspurger stabilization,
  Arthur noncancellation, Lapid's criterion) are fields of `TransferInputs`, never axioms.
  The proved finite layers of Theorem C live in `Roots.lean`.
-/

namespace Langlands.ExteriorCubeConverse.Satake

/-! ## Unitary exponents -/

/-- A degree-three unitary parameter has exponent multiset stable under negation (the
contragredient is the complex conjugate); with three exponents one of them is zero and the
others are `±a`. -/
theorem unitary_exponents (x y z : ℝ) (hneg : ({-x, -y, -z} : Multiset ℝ) = {x, y, z}) :
    ∃ a : ℝ, ({x, y, z} : Multiset ℝ) = {a, 0, -a} := by
  have hsum : -x + -y + -z = x + y + z := by
    have := congrArg Multiset.sum hneg
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
    linarith
  have hx : x ∈ ({-x, -y, -z} : Multiset ℝ) := by rw [hneg]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with hx | hx | hx
  · -- x = 0
    have hx0 : x = 0 := by linarith
    refine ⟨y, ?_⟩
    have hz : z = -y := by linarith
    rw [hx0, hz]
    simp only [Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _
  · -- x = -y, so z = 0
    have hz : z = 0 := by linarith
    refine ⟨x, ?_⟩
    rw [hz, show y = -x by linarith]
    simp only [Multiset.insert_eq_cons]
    exact congrArg _ (Multiset.cons_swap _ _ _)
  · have hy : y = 0 := by linarith
    refine ⟨x, ?_⟩
    rw [hy, show z = -x by linarith]

/-- The adjoint exponents `e_i - e_j` of `(a, 0, -a)` have maximal absolute value `2|a|`. -/
theorem adjoint_max_exponent (a : ℝ) :
    (∀ i ∈ ([a, 0, -a] : List ℝ), ∀ j ∈ ([a, 0, -a] : List ℝ), |i - j| ≤ 2 * |a|) ∧
      |a - (-a)| = 2 * |a| := by
  have h2 : |a - -a| = 2 * |a| := by rw [show a - -a = 2 * a by ring, abs_mul]; norm_num
  have h2' : |-a - a| = 2 * |a| := by rw [show -a - a = -(2 * a) by ring, abs_neg, abs_mul]; norm_num
  have ha := abs_nonneg a
  refine ⟨?_, h2⟩
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp only [sub_self, abs_zero, sub_zero, zero_sub, abs_neg, h2, h2'] <;> linarith

/-- Luo–Rudnick–Sarnak exponent `1/2 - 1/(r² + 1)` for `GL_r`; uniformly `≤ 1/2 - 1/65`
for `r ≤ 8`. -/
theorem lrs_uniform (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 8) :
    (1 : ℚ) / 2 - 1 / ((r : ℚ) ^ 2 + 1) ≤ 1 / 2 - 1 / 65 := by
  have : (r : ℚ) ≤ 8 := by exact_mod_cast hr
  have h0 : (0 : ℚ) ≤ r := by positivity
  have : (r : ℚ) ^ 2 + 1 ≤ 65 := by nlinarith
  have hp : (0 : ℚ) < (r : ℚ) ^ 2 + 1 := by positivity
  have : 1 / (65 : ℚ) ≤ 1 / ((r : ℚ) ^ 2 + 1) := one_div_le_one_div_of_le hp this
  linarith

/-- The arithmetic of Corollary 10.1: `2|a| ≤ 1/2 - 1/65 ⟹ |a| ≤ 1/4 - 1/130`. -/
theorem exponent_bound (a : ℝ) (h : 2 * |a| ≤ 1 / 2 - 1 / 65) : |a| ≤ 1 / 4 - 1 / 130 := by
  linarith

theorem exponent_bound_value : (1 : ℚ) / 4 - 1 / 130 = 63 / 260 := by norm_num

/-- The bound is strictly better than the trivial `1/2` and than `1/4`. -/
theorem exponent_bound_lt : (63 : ℚ) / 260 < 1 / 4 := by norm_num

/-! ## Unitarity of the summands -/

/-- If the source exponents are `a, 0, -a` and `q > 1`, the source trace has modulus at least
`q^{|a|} - 1 - q^{-|a|}` (reverse triangle inequality on the three eigenvalue moduli). -/
theorem trace_lower_bound (q a : ℝ) (_hq : 1 < q) (z₁ z₂ z₃ : ℂ)
    (h₁ : ‖z₁‖ = q ^ |a|) (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = q ^ (-|a|)) :
    q ^ |a| - 1 - q ^ (-|a|) ≤ ‖z₁ + z₂ + z₃‖ := by
  have t1 : ‖z₁‖ - ‖z₂ + z₃‖ ≤ ‖z₁ + (z₂ + z₃)‖ := by
    have := norm_sub_norm_le z₁ (-(z₂ + z₃))
    rwa [norm_neg, sub_neg_eq_add] at this
  have t2 : ‖z₂ + z₃‖ ≤ ‖z₂‖ + ‖z₃‖ := norm_add_le _ _
  rw [add_assoc]
  linarith

/-- A twist `|det|^t` of a unitary cusp inside the adjoint shifts every exponent of that
summand by `t`; since its unitary exponents sum to zero, some adjoint exponent is `≥ |t|` in
absolute value, so `|t| ≤ 2|a|`. -/
theorem twist_le_adjoint (t a : ℝ) (n : ℕ) (hn : 0 < n) (u : Fin n → ℝ) (hu : ∑ i, u i = 0)
    (hbound : ∀ i, |u i + t| ≤ 2 * |a|) : |t| ≤ 2 * |a| := by
  have hs : ∑ i, (u i + t) = n * t := by
    rw [Finset.sum_add_distrib, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have : |∑ i, (u i + t)| ≤ n * (2 * |a|) := by
    calc |∑ i, (u i + t)| ≤ ∑ i, |u i + t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, 2 * |a| := Finset.sum_le_sum fun i _ => hbound i
      _ = n * (2 * |a|) := by simp
  rw [hs, abs_mul, Nat.abs_cast] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [abs_nonneg t, abs_nonneg a]

/-! ## Theorem C and Corollary 10.1 as explicit implications -/

/-- The three first-stage twisted endoscopic groups of `(PGSO_8, θ)` (Gan's complete list;
the root-theoretic classification is `Roots.twisted_classification`). -/
inductive FirstStage
  | G2 | SL3 | SO4
  deriving DecidableEq

/-- Proper sources: parabolic induction from a proper Levi, or an ordinary lift from a
proper elliptic endoscopic group (Section 8.1 table). -/
inductive ProperSource
  | parabolic (H : FirstStage)
  | ordinary_G2_PGL3
  | ordinary_G2_SO4
  | ordinary_SL3_cubicTorus
  | ordinary_SO4_quadraticTorus
  deriving DecidableEq

/-- Abstract interface for the automorphic world.  `Source σ` means `σ` is a proper-source
automorphic representation of one of the first-stage groups; `WeakLift σ` means it has a weak
twisted endoscopic lift to split `PGSO_8` with unramified equality in `Spin_8(ℂ)`.

The fields are the external theorems the paper invokes, *not* proved here:
* `levi_transfer`: §7.2 (Levi factorization + normalized induction, Gan §§3.3, 4, 5.1);
* `a2_transfer`: §8.2 (long `A_2` and cyclic-cubic routes via `GL_3 × GL_1` induction);
* `block_transfer`: §9 (Gee–Taïbi, Ramakrishnan, Gelbart–Jacquet, Bin Xu Thms 1.1–1.2,
  4.1, 4.5, Lemma 9.1 with the verified sign condition, Spin refinement). -/
structure TransferInputs (Rep : Type*) where
  kind : Rep → Option ProperSource
  WeakLift : Rep → Prop
  levi_transfer : ∀ σ H, kind σ = some (.parabolic H) → WeakLift σ
  a2_transfer : ∀ σ, kind σ = some .ordinary_G2_PGL3 ∨ kind σ = some .ordinary_SL3_cubicTorus →
    WeakLift σ
  block_transfer : ∀ σ, kind σ = some .ordinary_G2_SO4 ∨ kind σ = some .ordinary_SO4_quadraticTorus →
    WeakLift σ

/-- **Theorem C** (conditional on the explicit transfer inputs): every proper-source
representation of every first-stage group has a weak twisted endoscopic lift. -/
theorem theoremC {Rep : Type*} (T : TransferInputs Rep) (σ : Rep) (s : ProperSource)
    (hs : T.kind σ = some s) : T.WeakLift σ := by
  cases s with
  | parabolic H => exact T.levi_transfer σ H hs
  | ordinary_G2_PGL3 => exact T.a2_transfer σ (Or.inl hs)
  | ordinary_SL3_cubicTorus => exact T.a2_transfer σ (Or.inr hs)
  | ordinary_G2_SO4 => exact T.block_transfer σ (Or.inl hs)
  | ordinary_SO4_quadraticTorus => exact T.block_transfer σ (Or.inr hs)

/-- Inputs of Corollary 10.1: Gan's two-case argument (§7.4) needs the proper-source
transfer (Theorem C) and the weighted fundamental lemma (Halleck-Dubé, with
Mœglin–Waldspurger stabilization and Arthur noncancellation).  `lrsExponent π v` records
the Luo–Rudnick–Sarnak bound at good places for the cuspidal summand carrying the largest
adjoint eigenvalue. -/
structure WeakAdjointInputs (Cusp : Type*) where
  HasWeakAdjoint : Cusp → Prop
  weightedFL : Prop
  weightedFL_holds : weightedFL
  properSourceTransfer : Prop
  properSourceTransfer_holds : properSourceTransfer
  gan_reduction : weightedFL → properSourceTransfer → ∀ π, HasWeakAdjoint π
  /-- Satake exponent `a(π, v)` at a good place (`|eigenvalue| = q_v^a`). -/
  exponent : Cusp → ℕ → ℝ
  /-- LRS for the degree-`r ≤ 8` unitary summand containing the eigenvalue `q^{2|a|}`. -/
  lrs : ∀ π v, HasWeakAdjoint π → ∃ r : ℕ, 1 ≤ r ∧ r ≤ 8 ∧
    2 * |exponent π v| ≤ 1 / 2 - 1 / ((r : ℝ) ^ 2 + 1)

/-- **Corollary 10.1**: every cuspidal `π` on `GL_3` has a weak adjoint lift, and its Satake
exponents satisfy `|a| ≤ 1/4 - 1/130` at almost all unramified places. -/
theorem corollary_exponent_bound {Cusp : Type*} (W : WeakAdjointInputs Cusp) (π : Cusp)
    (v : ℕ) : W.HasWeakAdjoint π ∧ |W.exponent π v| ≤ 1 / 4 - 1 / 130 := by
  have hw := W.gan_reduction W.weightedFL_holds W.properSourceTransfer_holds π
  refine ⟨hw, ?_⟩
  obtain ⟨r, hr1, hr8, hb⟩ := W.lrs π v hw
  have hq := lrs_uniform r hr1 hr8
  have hq' : (1 : ℝ) / 2 - 1 / ((r : ℝ) ^ 2 + 1) ≤ 1 / 2 - 1 / 65 := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this
    exact this
  exact exponent_bound _ (hb.trans hq')

/-- Theorem B(2) automorphy: Lapid's criterion applied with the unrestricted weak adjoint
lift.  Recorded as an implication between explicit hypotheses. -/
structure LapidInputs (Param : Type*) where
  IsH36 : Param → Prop
  LinearLiftAutomorphic : Param → Prop
  /-- the unrestricted weak adjoint lift (Corollary 10.1) -/
  weakAdjointUnrestricted : Prop
  weakAdjointUnrestricted_holds : weakAdjointUnrestricted
  /-- Lapid, §5 Proposition 2 -/
  lapid : weakAdjointUnrestricted → ∀ φ, IsH36 φ → LinearLiftAutomorphic φ

theorem theoremB_automorphy {Param : Type*} (L : LapidInputs Param) (φ : Param) (h : L.IsH36 φ) :
    L.LinearLiftAutomorphic φ := L.lapid L.weakAdjointUnrestricted_holds φ h

end Langlands.ExteriorCubeConverse.Satake



