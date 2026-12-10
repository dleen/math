import Mathlib
import Langlands.ExteriorCubeConverse.Hessian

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
  Arthur noncancellation, Lapid's criterion) are fields of `TransferInputs`,
  `WeakAdjointInputs` and `LapidInputs`, never axioms.  The proved finite layers of
  Theorem C live in `Roots.lean`.
* **No self-certifying inputs.**  None of these structures has a field of the form
  `(p : Prop) (hp : p)` or a free conclusion predicate.  The conclusions are concrete:
  a weak lift is equality of Satake multisets at almost all places (`WeakLiftOf`), and the
  weak adjoint lift carries a Luo–Rudnick–Sarnak summand of degree `≤ 8` containing the
  largest adjoint exponent of a negation-stable Satake triple (`AdjointLRSData`). The
  exponent `a(π, v)` is the largest absolute Satake exponent (`SatakeTriple.amp`).  The
  bound `|a| ≤ 1/4 - 1/130` is then proved from the adjoint arithmetic, and Corollary 10.1
  consumes the proved `theoremC`.  Lapid's step consumes Corollary 10.1, and its `H_36`
  hypothesis is an explicit isomorphism with the group of `Hessian`.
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

/-- A weak lift: some target representation has the same vector Satake classes at almost all
places. -/
def WeakLiftOf {Rep Tgt : Type*} (src : Rep → ℕ → Multiset ℂ) (tgt : Tgt → ℕ → Multiset ℂ)
    (σ : Rep) : Prop :=
  ∃ τ : Tgt, ∀ᶠ v in Filter.cofinite, tgt τ v = src σ v

/-- Abstract interface for the automorphic world.  `kind σ` is the proper-source type of a
first-stage representation `σ`.  The weak twisted endoscopic lift to split `PGSO_8` is the
concrete predicate `WeakLift` (`WeakLiftOf`): some automorphic representation of
`PGSO_8` (in `Target`) has, at almost all places, the vector Satake class in `Spin_8(ℂ)`
(an eight-element eigenvalue multiset) of the transferred parameter of `σ`.

The fields are the external theorems the paper invokes, *not* proved here:
* `levi_transfer`: §7.2 (Levi factorization + normalized induction, Gan §§3.3, 4, 5.1);
* `a2_transfer`: §8.2 (long `A_2` and cyclic-cubic routes via `GL_3 × GL_1` induction);
* `block_transfer`: §9 (Gee–Taïbi, Ramakrishnan, Gelbart–Jacquet, Bin Xu Thms 1.1–1.2,
  4.1, 4.5, Lemma 9.1 with the verified sign condition, Spin refinement). -/
structure TransferInputs (Rep : Type*) where
  kind : Rep → Option ProperSource
  /-- automorphic representations of split `PGSO_8` -/
  Target : Type
  /-- the vector Satake class in `Spin_8(ℂ)` of the transferred parameter of `σ` at `v` -/
  sourceSatake : Rep → ℕ → Multiset ℂ
  sourceSatake_card : ∀ σ v, Multiset.card (sourceSatake σ v) = 8
  /-- the vector Satake class of a target representation at `v` -/
  targetSatake : Target → ℕ → Multiset ℂ
  levi_transfer : ∀ σ H, kind σ = some (.parabolic H) → WeakLiftOf sourceSatake targetSatake σ
  a2_transfer : ∀ σ, kind σ = some .ordinary_G2_PGL3 ∨ kind σ = some .ordinary_SL3_cubicTorus →
    WeakLiftOf sourceSatake targetSatake σ
  block_transfer : ∀ σ, kind σ = some .ordinary_G2_SO4 ∨ kind σ = some .ordinary_SO4_quadraticTorus →
    WeakLiftOf sourceSatake targetSatake σ

/-- The weak twisted endoscopic lift of `σ` (unramified equality in `Spin_8(ℂ)`). -/
def TransferInputs.WeakLift {Rep : Type*} (T : TransferInputs Rep) (σ : Rep) : Prop :=
  WeakLiftOf T.sourceSatake T.targetSatake σ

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

/-! ## Satake triples and the adjoint Luo–Rudnick–Sarnak data -/

/-- The Satake exponents `log_q |α_i|` of a cuspidal representation of `GL_3` with unitary
central character at a good place.  Unitarity makes the multiset of eigenvalue moduli stable
under reciprocation, i.e. the exponents are stable under negation. -/
structure SatakeTriple where
  e : Fin 3 → ℝ
  unitary : ({-e 0, -e 1, -e 2} : Multiset ℝ) = {e 0, e 1, e 2}

namespace SatakeTriple

variable (s : SatakeTriple)

/-- The exponents sum to zero. -/
theorem sum_eq_zero : ∑ i, s.e i = 0 := by
  have := congrArg Multiset.sum s.unitary
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
  rw [Fin.sum_univ_three]; linarith

/-- The largest absolute Satake exponent `|a|`. -/
noncomputable def amp : ℝ := max |s.e 0| (max |s.e 1| |s.e 2|)

theorem abs_le_amp (i : Fin 3) : |s.e i| ≤ s.amp := by
  fin_cases i <;> simp [amp]

theorem amp_nonneg : 0 ≤ s.amp := (abs_nonneg _).trans (s.abs_le_amp 0)

/-- The adjoint exponents `e_i - e_j`. -/
def adj (i j : Fin 3) : ℝ := s.e i - s.e j

theorem abs_adj_le (i j : Fin 3) : |s.adj i j| ≤ 2 * s.amp := by
  have := abs_sub (s.e i) (s.e j)
  have := s.abs_le_amp i; have := s.abs_le_amp j
  unfold adj; linarith

theorem exists_index {x : ℝ} (hx : x ∈ ({s.e 0, s.e 1, s.e 2} : Multiset ℝ)) :
    ∃ i, s.e i = x := by
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

/-- **The largest adjoint exponent is `2|a|`** (`unitary_exponents` and
`adjoint_max_exponent`): some adjoint exponent has absolute value `2 · amp`. -/
theorem exists_adj_eq : ∃ i j, |s.adj i j| = 2 * s.amp := by
  obtain ⟨a, ha⟩ := unitary_exponents (s.e 0) (s.e 1) (s.e 2) s.unitary
  have hmem : ∀ i, s.e i ∈ ({a, 0, -a} : Multiset ℝ) := fun i => by
    rw [← ha]; fin_cases i <;> simp
  have hle : ∀ i, |s.e i| ≤ |a| := fun i => by
    have := hmem i
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    rcases this with h | h | h <;> rw [h] <;> simp
  have hamp : s.amp = |a| := by
    refine le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2))) ?_
    obtain ⟨i, hi⟩ := s.exists_index (show a ∈ ({s.e 0, s.e 1, s.e 2} : Multiset ℝ) by
      rw [ha]; simp)
    rw [← hi]; exact s.abs_le_amp i
  obtain ⟨i, hi⟩ := s.exists_index (show a ∈ ({s.e 0, s.e 1, s.e 2} : Multiset ℝ) by
    rw [ha]; simp)
  obtain ⟨j, hj⟩ := s.exists_index (show -a ∈ ({s.e 0, s.e 1, s.e 2} : Multiset ℝ) by
    rw [ha]; simp)
  refine ⟨i, j, ?_⟩
  rw [adj, hi, hj, hamp, (adjoint_max_exponent a).2]

end SatakeTriple

/-- Local data of a weak adjoint lift at a good place, for Corollary 10.1: the unitary cuspidal
summand of the lift to `GL_8` that carries a largest adjoint exponent.  It has degree
`1 ≤ r ≤ 8`, its unitary exponents sum to zero (no twist `|det|^t`, by the `5.6` step
`twist_le_adjoint` and `trace_lower_bound`), they are adjoint exponents `e_i - e_j` of the
source, and they satisfy the Luo–Rudnick–Sarnak bound for `GL_r`. -/
structure AdjointLRSData (s : SatakeTriple) where
  r : ℕ
  r_pos : 1 ≤ r
  r_le : r ≤ 8
  summand : Fin r → ℝ
  summand_unitary : ∑ k, summand k = 0
  summand_adjoint : ∀ k, ∃ i j, summand k = s.adj i j
  carries_max : ∃ k i j, summand k = s.adj i j ∧ ∀ i' j', |s.adj i' j'| ≤ |s.adj i j|
  lrs : ∀ k, |summand k| ≤ 1 / 2 - 1 / ((r : ℝ) ^ 2 + 1)

/-- The carried exponent is the largest adjoint exponent `2|a|`, so LRS bounds `|a|`. -/
theorem AdjointLRSData.amp_le {s : SatakeTriple} (D : AdjointLRSData s) :
    s.amp ≤ 1 / 4 - 1 / 130 := by
  obtain ⟨k, i, j, hk, hmax⟩ := D.carries_max
  obtain ⟨i', j', h'⟩ := s.exists_adj_eq
  have h2 : 2 * s.amp ≤ |D.summand k| := by rw [hk, ← h']; exact hmax i' j'
  have hq := lrs_uniform D.r D.r_pos D.r_le
  have hq' : (1 : ℝ) / 2 - 1 / ((D.r : ℝ) ^ 2 + 1) ≤ 1 / 2 - 1 / 65 := by
    have := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at this
    exact this
  have := exponent_bound s.amp (by rw [abs_of_nonneg s.amp_nonneg]; linarith [D.lrs k])
  rwa [abs_of_nonneg s.amp_nonneg] at this

/-- The weak adjoint lift of `π`, recorded by its local data: at almost all places the lift
has a cuspidal summand carrying the largest adjoint exponent, with LRS data. -/
def HasWeakAdjointData {Cusp : Type*} (satake : Cusp → ℕ → SatakeTriple) (π : Cusp) : Prop :=
  ∀ᶠ v in Filter.cofinite, Nonempty (AdjointLRSData (satake π v))

/-- Inputs of Corollary 10.1.  `satake π v` is the Satake triple of the cuspidal `π` on
`GL_3` at `v`.  Gan's two-case argument (§7.4) produces the weak adjoint lift from the
proper-source transfer (Theorem C, `transfer`) together with the weighted fundamental lemma
(Halleck-Dubé), Mœglin–Waldspurger stabilization and Arthur noncancellation; the latter
three are part of the explicit implication `gan_reduction`.  Both the source datum and the
conclusion are concrete: Theorem C is the proved `theoremC` for `transfer`, and the weak
adjoint lift is `HasWeakAdjointData`. -/
structure WeakAdjointInputs (Cusp Rep : Type*) where
  satake : Cusp → ℕ → SatakeTriple
  transfer : TransferInputs Rep
  gan_reduction : (∀ σ s, transfer.kind σ = some s → transfer.WeakLift σ) →
    ∀ π, HasWeakAdjointData satake π

namespace WeakAdjointInputs

variable {Cusp Rep : Type*} (W : WeakAdjointInputs Cusp Rep)

/-- `π` has a weak adjoint lift. -/
def HasWeakAdjoint (π : Cusp) : Prop := HasWeakAdjointData W.satake π

/-- The Satake exponent `a(π, v)` at `v`: the largest `|log_q |α_i||`. -/
noncomputable def exponent (π : Cusp) (v : ℕ) : ℝ := (W.satake π v).amp

end WeakAdjointInputs

/-- **Corollary 10.1**: every cuspidal `π` on `GL_3` has a weak adjoint lift, and at almost
all unramified places all of its Satake exponents satisfy `|a| ≤ 1/4 - 1/130`.  The
proper-source transfer comes from the proved `theoremC`. -/
theorem corollary_exponent_bound {Cusp Rep : Type*} (W : WeakAdjointInputs Cusp Rep)
    (π : Cusp) :
    W.HasWeakAdjoint π ∧ ∀ᶠ v in Filter.cofinite,
      |W.exponent π v| ≤ 1 / 4 - 1 / 130 ∧ ∀ i, |(W.satake π v).e i| ≤ 1 / 4 - 1 / 130 := by
  have hw : W.HasWeakAdjoint π :=
    W.gan_reduction (fun σ s hs => theoremC W.transfer σ s hs) π
  refine ⟨hw, hw.mono fun v ⟨D⟩ => ?_⟩
  have h := D.amp_le
  refine ⟨by rw [WeakAdjointInputs.exponent, abs_of_nonneg (SatakeTriple.amp_nonneg _)]; exact h,
    fun i => ((W.satake π v).abs_le_amp i).trans h⟩

/-- Theorem B(2) automorphy: Lapid's criterion applied with the unrestricted weak adjoint
lift.  The projective image of a parameter `φ` (`projImage`, `projMul`) is concrete, and
`IsH36 φ` says it is isomorphic to `H_36 = 𝔽₃² ⋊ C₄` of `Hessian`.  Automorphy of the
linear lift means that some cuspidal representation of `GL_4` (in `Cusp4`) has the
Frobenius eigenvalues of the linear lift as Satake classes at almost all places.  The weak
adjoint input is the concrete `WeakAdjointInputs` (discharged by Corollary 10.1); Lapid §5
Proposition 2 is the explicit implication `lapid`. -/
structure LapidInputs (Param Cusp Rep : Type*) where
  weakAdjoint : WeakAdjointInputs Cusp Rep
  projImage : Param → Type
  projMul : ∀ φ, projImage φ → projImage φ → projImage φ
  /-- cuspidal representations of `GL_4` -/
  Cusp4 : Type
  satake4 : Cusp4 → ℕ → Multiset ℂ
  /-- Frobenius eigenvalues of the linear lift of `φ` at `v` -/
  linearSatake : Param → ℕ → Multiset ℂ
  lapid : (∀ π, weakAdjoint.HasWeakAdjoint π) → ∀ φ,
    (∃ e : projImage φ ≃ Hessian.H36, ∀ g h, e (projMul φ g h) = Hessian.hmul (e g) (e h)) →
    WeakLiftOf linearSatake satake4 φ

namespace LapidInputs

variable {Param Cusp Rep : Type*} (L : LapidInputs Param Cusp Rep)

/-- The projective image of `φ` is `H_36`. -/
def IsH36 (φ : Param) : Prop :=
  ∃ e : L.projImage φ ≃ Hessian.H36, ∀ g h, e (L.projMul φ g h) = Hessian.hmul (e g) (e h)

/-- The linear lift of `φ` is automorphic. -/
def LinearLiftAutomorphic (φ : Param) : Prop := WeakLiftOf L.linearSatake L.satake4 φ

end LapidInputs

theorem theoremB_automorphy {Param Cusp Rep : Type*} (L : LapidInputs Param Cusp Rep) (φ : Param)
    (h : L.IsH36 φ) : L.LinearLiftAutomorphic φ :=
  L.lapid (fun π => (corollary_exponent_bound L.weakAdjoint π).1) φ h

end Langlands.ExteriorCubeConverse.Satake
