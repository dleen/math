import Langlands.CartierBasinDistance

/-!
# Exact Finite-Support Cartier Variational Duality and Predecessor-Subtree Flow

For any finite support `S : Finset ℕ+` containing the `{1, 2}` cycle, let
`stayingBasin S` be the set of positive integers in `S` whose shortcut Collatz
orbit reaches `1` without leaving `S`, and let
`stayingMass η S = ∑ m ∈ stayingBasin S, (dirWeight η m)⁻¹`.

This module proves:

1. **Exact lower bound (`finite_cartier_energy_ge`):** every trial vector `u`
   supported on `S` satisfies
   `(stayingMass η S)⁻¹ ≤ ‖dirMonomial η 1 - subCartierOp η u‖ ^ 2`.
2. **Exact predecessor-subtree optimizer (`subtreeFlow_energy_eq`,
   `subtreeFlow_coord_eq_predecessor_sum`):** the optimal trial vector supported
   on `S` is explicitly constructed by transporting reciprocal-weight mass along
   minimal return paths to `1`, so its monomial coordinate at every non-root
   `n ∈ stayingBasin S` is the exact predecessor-subtree mass flow
   `-(stayingMass η S)⁻¹ * ∑_{m : path m → 1 visits n} (dirWeight η m)⁻¹`.
3. **Exact finite-support infimum (`finite_cartier_iInf_eq_inv_stayingMass`):**
   the infimum over all `S`-supported trials equals `(stayingMass η S)⁻¹`.
4. **No interchange of limits (`finite_cartier_normalized_tendsto_atTop`):**
   for any fixed finite support `S`, the normalized finite-support minimum
   diverges to `+∞` as `η → 1⁺`.
5. **Coverage necessity (`finite_support_trial_stayingMass_ge`):** any
   finitely supported trial achieving normalized energy `≤ B` forces
   `(η - 1) * stayingMass η S ≥ B⁻¹`.
-/

namespace Langlands.CartierFiniteFlowDuality

open Filter Set Finset Collatz DirichletCartierRange CartierBasinDistance
open scoped BigOperators Topology Classical InnerProductSpace

/-- Positive integer `2 : ℕ+`. -/
private abbrev twoPNat : ℕ+ := ⟨2, by decide⟩

private lemma shortcutStepPNat_one : shortcutStepPNat 1 = twoPNat :=
  Subtype.ext (by change shortcutStep 1 = 2; decide)

private lemma shortcutStepPNat_two : shortcutStepPNat twoPNat = 1 :=
  Subtype.ext (by change shortcutStep 2 = 1; decide)

/-- An element `m` stays in `S` and hits `1` under `shortcutStepPNat`. -/
def StaysAndHitsOne (S : Finset ℕ+) (m : ℕ+) : Prop :=
  ∃ k : ℕ, (∀ j ≤ k, shortcutStepPNat^[j] m ∈ S) ∧ shortcutStepPNat^[k] m = 1

/-- The finite staying basin of `1` inside `S`. -/
noncomputable def stayingBasin (S : Finset ℕ+) : Finset ℕ+ :=
  S.filter fun m => StaysAndHitsOne S m

lemma mem_stayingBasin {S : Finset ℕ+} {m : ℕ+} :
    m ∈ stayingBasin S ↔ m ∈ S ∧ StaysAndHitsOne S m := by
  simp [stayingBasin]

lemma one_mem_stayingBasin {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) :
    (1 : ℕ+) ∈ stayingBasin S := by
  rw [mem_stayingBasin]
  exact ⟨h1, 0, fun j hj => by rw [Nat.le_zero.mp hj]; simpa using h1, rfl⟩

lemma two_mem_stayingBasin {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) (h2 : twoPNat ∈ S) :
    twoPNat ∈ stayingBasin S := by
  rw [mem_stayingBasin]
  refine ⟨h2, 1, fun j hj => ?_, shortcutStepPNat_two⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · simpa using h2
  · rw [Function.iterate_one, shortcutStepPNat_two]
    exact h1

/-- On any finite set containing `{1, 2}`, membership in `stayingBasin S` is
invariant under one forward step `shortcutStepPNat` for elements of `S`. -/
lemma shortcutStepPNat_mem_stayingBasin_iff {S : Finset ℕ+}
    (h1 : (1 : ℕ+) ∈ S) (h2 : twoPNat ∈ S) {m : ℕ+} (hm : m ∈ S) :
    shortcutStepPNat m ∈ stayingBasin S ↔ m ∈ stayingBasin S := by
  constructor
  · intro hnext
    obtain ⟨_, k, hstay, hhit⟩ := mem_stayingBasin.mp hnext
    rw [mem_stayingBasin]
    refine ⟨hm, k + 1, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa using hm
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hstay j (Nat.le_of_succ_le_succ hj)
    · rw [Function.iterate_succ_apply]
      exact hhit
  · intro hcur
    by_cases hm1 : m = 1
    · subst hm1
      simpa [shortcutStepPNat_one] using two_mem_stayingBasin h1 h2
    · obtain ⟨_, k, hstay, hhit⟩ := mem_stayingBasin.mp hcur
      cases k with
      | zero => exact absurd hhit hm1
      | succ k =>
        rw [mem_stayingBasin]
        refine ⟨?_, k, ?_, ?_⟩
        · simpa using hstay 1 (Nat.succ_le_succ (Nat.zero_le k))
        · intro j hj
          have := hstay (j + 1) (Nat.succ_le_succ hj)
          rwa [Function.iterate_succ_apply] at this
        · rwa [Function.iterate_succ_apply] at hhit

/-- Reciprocal Dirichlet weight mass of `stayingBasin S`. -/
noncomputable def stayingMass (η : ℝ) (S : Finset ℕ+) : ℝ :=
  ∑ m ∈ stayingBasin S, (dirWeight η m.1)⁻¹

lemma stayingMass_pos (η : ℝ) {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) :
    0 < stayingMass η S := by
  unfold stayingMass
  apply Finset.sum_pos'
  · intro m _
    exact inv_nonneg.mpr (dirWeight_pos η m.2).le
  · exact ⟨1, one_mem_stayingBasin h1, inv_pos.mpr (dirWeight_pos η (1 : ℕ+).2)⟩

/-! ### Minimal hitting time and path telescoping vector -/

/-- Minimal number of steps for `m ∈ stayingBasin S` to hit `1` while staying in `S`. -/
noncomputable def hitTime (S : Finset ℕ+) (m : ℕ+) : ℕ :=
  if h : StaysAndHitsOne S m then Nat.find h else 0

lemma hitTime_stay {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S)
    {j : ℕ} (hj : j ≤ hitTime S m) :
    shortcutStepPNat^[j] m ∈ S := by
  have h := (mem_stayingBasin.mp hm).2
  simp only [hitTime, h, ↓reduceDIte] at hj
  exact (Nat.find_spec h).1 j hj

lemma hitTime_eq_one {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S) :
    shortcutStepPNat^[hitTime S m] m = 1 := by
  have h := (mem_stayingBasin.mp hm).2
  simp only [hitTime, h, ↓reduceDIte]
  exact (Nat.find_spec h).2

lemma hitTime_ne_one_of_lt {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S)
    {j : ℕ} (hj : j < hitTime S m) :
    shortcutStepPNat^[j] m ≠ 1 := by
  have h := (mem_stayingBasin.mp hm).2
  simp only [hitTime, h, ↓reduceDIte] at hj
  intro heq
  have hmin := Nat.find_min h hj
  exact hmin ⟨fun i hi => (Nat.find_spec h).1 i (hi.trans hj.le), heq⟩

lemma hitTime_mem_stayingBasin {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S)
    {j : ℕ} (hj : j ≤ hitTime S m) :
    shortcutStepPNat^[j] m ∈ stayingBasin S := by
  rw [mem_stayingBasin]
  refine ⟨hitTime_stay hm hj, hitTime S m - j, ?_, ?_⟩
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact hitTime_stay hm (by omega)
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    exact hitTime_eq_one hm

lemma hitTime_injOn {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S) :
    Set.InjOn (fun j => shortcutStepPNat^[j] m) (Finset.range (hitTime S m)) := by
  intro i hi j hj hij
  dsimp only at hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (Ne.symm hne) (by omega)
  have h := (mem_stayingBasin.mp hm).2
  set k := hitTime S m
  have hk_def : k = Nat.find h := by simp [k, hitTime, h]
  have hlt_k : k - (j - i) < k := by omega
  have hfaster : (∀ t ≤ k - (j - i), shortcutStepPNat^[t] m ∈ S) ∧
      shortcutStepPNat^[k - (j - i)] m = 1 := by
    constructor
    · intro t ht
      by_cases hti : t ≤ i
      · exact hitTime_stay hm (by omega)
      · have hshift : shortcutStepPNat^[t] m = shortcutStepPNat^[t + (j - i)] m := by
          calc
            shortcutStepPNat^[t] m
                = shortcutStepPNat^[t - i] (shortcutStepPNat^[i] m) := by
                  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
            _ = shortcutStepPNat^[t - i] (shortcutStepPNat^[j] m) := by rw [hij]
            _ = shortcutStepPNat^[t + (j - i)] m := by
                  rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hshift]
        exact hitTime_stay hm (by omega)
    · have hge : i ≤ k - (j - i) := by omega
      have hshift : shortcutStepPNat^[k - (j - i)] m = shortcutStepPNat^[k] m := by
        calc
          shortcutStepPNat^[k - (j - i)] m
              = shortcutStepPNat^[k - (j - i) - i] (shortcutStepPNat^[i] m) := by
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
          _ = shortcutStepPNat^[k - (j - i) - i] (shortcutStepPNat^[j] m) := by rw [hij]
          _ = shortcutStepPNat^[k] m := by
                rw [← Function.iterate_add_apply]; congr 1; omega
      rw [hshift]
      exact hitTime_eq_one hm
  exact Nat.find_min h (hk_def ▸ hlt_k) hfaster

/-- The monomial-basis telescoping sum along the minimal return path of `m` to `1`. -/
noncomputable def pathVector (η : ℝ) (S : Finset ℕ+) (m : ℕ+) : L2N :=
  ∑ j ∈ Finset.range (hitTime S m), dirMonomial η (shortcutStepPNat^[j] m)

lemma subCartierOp_pathVector (η : ℝ) {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S) :
    subCartierOp η (pathVector η S m) = dirMonomial η m - dirMonomial η 1 := by
  unfold pathVector
  rw [map_sum]
  have hterm (j : ℕ) :
      subCartierOp η (dirMonomial η (shortcutStepPNat^[j] m)) =
        dirMonomial η (shortcutStepPNat^[j] m) -
          dirMonomial η (shortcutStepPNat^[j + 1] m) := by
    simp [subCartierOp, cartierOp_dirMonomial, Function.iterate_succ_apply']
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun j => dirMonomial η (shortcutStepPNat^[j] m)) (hitTime S m)]
  simp [hitTime_eq_one hm]

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → L2N) (n : ℕ+) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

lemma pathVector_apply (η : ℝ) {S : Finset ℕ+} {m : ℕ+} (hm : m ∈ stayingBasin S) (n : ℕ+) :
    pathVector η S m n =
      if ∃ j < hitTime S m, shortcutStepPNat^[j] m = n then
        ((Real.sqrt (dirWeight η n.1) : ℝ) : ℂ)
      else 0 := by
  unfold pathVector
  rw [lp_sum_apply]
  simp_rw [dirMonomial_apply]
  by_cases hex : ∃ j < hitTime S m, shortcutStepPNat^[j] m = n
  · obtain ⟨j₀, hj₀, hjm⟩ := hex
    have hex' : ∃ j < hitTime S m, shortcutStepPNat^[j] m = n := ⟨j₀, hj₀, hjm⟩
    simp only [hex', ↓reduceIte]
    rw [Finset.sum_eq_single j₀]
    · simp [hjm]
    · intro j hj hjne
      have hne : n ≠ shortcutStepPNat^[j] m := by
        intro heq
        exact hjne (hitTime_injOn hm hj (Finset.mem_range.mpr hj₀) (heq.symm.trans hjm.symm))
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj₀) hnot
  · simp only [hex, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : n ≠ shortcutStepPNat^[j] m := fun heq =>
      hex ⟨j, Finset.mem_range.mp hj, heq.symm⟩
    simp [hne]

/-- The exact finite-support predecessor-subtree mass flow optimizer. -/
noncomputable def subtreeFlow (η : ℝ) (S : Finset ℕ+) : L2N :=
  -(((stayingMass η S : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ m ∈ stayingBasin S, (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • pathVector η S m

/-- `subtreeFlow η S` vanishes outside `(stayingBasin S).erase 1`, hence outside `S`. -/
lemma subtreeFlow_apply_eq_zero_of_not_mem (η : ℝ) (S : Finset ℕ+) {n : ℕ+}
    (hn : n ∉ (stayingBasin S).erase 1) :
    subtreeFlow η S n = 0 := by
  unfold subtreeFlow
  rw [lp.coeFn_smul, Pi.smul_apply, lp_sum_apply]
  have h : (∑ m ∈ stayingBasin S,
      ((((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • pathVector η S m) n) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [lp.coeFn_smul, Pi.smul_apply, pathVector_apply η hm]
    have hno : ¬ ∃ j < hitTime S m, shortcutStepPNat^[j] m = n := by
      rintro ⟨j, hj, rfl⟩
      apply hn
      exact Finset.mem_erase.mpr ⟨hitTime_ne_one_of_lt hm hj, hitTime_mem_stayingBasin hm hj.le⟩
    simp [hno]
  rw [h, smul_zero]

lemma subtreeFlow_supported (η : ℝ) (S : Finset ℕ+) {n : ℕ+} (hn : n ∉ S) :
    subtreeFlow η S n = 0 := by
  apply subtreeFlow_apply_eq_zero_of_not_mem
  intro hmem
  exact hn (mem_stayingBasin.mp (Finset.mem_of_mem_erase hmem)).1

/-- **Exact predecessor-subtree mass flow formula:** at every node `n`, the
monomial-basis coordinate of `subtreeFlow η S` is minus the normalized sum of
reciprocal weights over all `m ∈ stayingBasin S` whose minimal path `m → 1`
visits `n`. -/
theorem subtreeFlow_coord_eq_predecessor_sum (η : ℝ) (S : Finset ℕ+) (n : ℕ+) :
    subtreeFlow η S n =
      ((-(stayingMass η S)⁻¹ *
        ∑ m ∈ (stayingBasin S).filter (fun m => ∃ j < hitTime S m, shortcutStepPNat^[j] m = n),
          (dirWeight η m.1)⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt (dirWeight η n.1) : ℝ) : ℂ) := by
  unfold subtreeFlow
  rw [lp.coeFn_smul, Pi.smul_apply, lp_sum_apply]
  have hsum :
      (∑ m ∈ stayingBasin S, ((((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • pathVector η S m) n) =
        ∑ m ∈ (stayingBasin S).filter
            (fun m => ∃ j < hitTime S m, shortcutStepPNat^[j] m = n),
          (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (dirWeight η n.1) : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [lp.coeFn_smul, Pi.smul_apply, pathVector_apply η hm, smul_eq_mul]
    split_ifs <;> simp
  rw [hsum, smul_eq_mul, ← Finset.sum_mul]
  push_cast
  ring

/-! ### Exact residual and energy of `subtreeFlow` -/

/-- Exact residual of the predecessor-subtree mass flow: proportional to the
reciprocal-weighted sum of monomials on `stayingBasin S`. -/
theorem subtreeFlow_residual_eq (η : ℝ) {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) :
    dirMonomial η 1 - subCartierOp η (subtreeFlow η S) =
      (((stayingMass η S)⁻¹ : ℝ) : ℂ) •
        ∑ m ∈ stayingBasin S, (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • dirMonomial η m := by
  have hM : (stayingMass η S : ℂ) ≠ 0 := by exact_mod_cast (stayingMass_pos η h1).ne'
  unfold subtreeFlow
  rw [map_smul, map_sum]
  have hstep :
      (∑ m ∈ stayingBasin S, subCartierOp η ((((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • pathVector η S m)) =
        (∑ m ∈ stayingBasin S, (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • dirMonomial η m) -
          (stayingMass η S : ℂ) • dirMonomial η 1 := by
    have h1' : ∀ m ∈ stayingBasin S,
        subCartierOp η ((((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • pathVector η S m) =
          (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • dirMonomial η m -
            (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • dirMonomial η 1 := by
      intro m hm
      rw [map_smul, subCartierOp_pathVector η hm, smul_sub]
    rw [Finset.sum_congr rfl h1', Finset.sum_sub_distrib, ← Finset.sum_smul]
    congr 2
    unfold stayingMass
    push_cast
    rfl
  rw [hstep, neg_smul, sub_neg_eq_add, smul_sub, smul_smul]
  have hinv : (((stayingMass η S)⁻¹ : ℝ) : ℂ) * (stayingMass η S : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hM
  rw [hinv, one_smul]
  abel

private lemma norm_sq_sum_monomials (η : ℝ) (T : Finset ℕ+) (c : ℕ+ → ℂ) :
    ‖∑ m ∈ T, c m • dirMonomial η m‖ ^ 2 = ∑ m ∈ T, ‖c m‖ ^ 2 * dirWeight η m.1 := by
  have horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      ⟪c i • dirMonomial η i, c j • dirMonomial η j⟫_ℂ = 0 := by
    intro i _ j _ hij
    rw [inner_smul_left, inner_smul_right, dirMonomial, dirMonomial, lp.inner_single_left]
    simp [lp.single_apply, hij]
  have hnorm_single (m : ℕ+) :
      ‖c m • dirMonomial η m‖ ^ 2 = ‖c m‖ ^ 2 * dirWeight η m.1 := by
    rw [norm_smul, mul_pow, dirMonomial, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (dirWeight_pos η m.2).le]
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hperp : ⟪c a • dirMonomial η a, ∑ m ∈ s, c m • dirMonomial η m⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun m hm =>
        horth a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm)
          (fun heq => ha (heq ▸ hm))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (c a • dirMonomial η a) (∑ m ∈ s, c m • dirMonomial η m) hperp
    have hpyth2 :
        ‖c a • dirMonomial η a + ∑ m ∈ s, c m • dirMonomial η m‖ ^ 2 =
          ‖c a • dirMonomial η a‖ ^ 2 + ‖∑ m ∈ s, c m • dirMonomial η m‖ ^ 2 := by
      simpa only [pow_two] using hpyth
    rw [hpyth2, hnorm_single a, ih (fun i hi j hj =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

/-- **Exact energy attainment:** `subtreeFlow η S` achieves squared residual
energy `(stayingMass η S)⁻¹`. -/
theorem subtreeFlow_energy_eq (η : ℝ) {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) :
    ‖dirMonomial η 1 - subCartierOp η (subtreeFlow η S)‖ ^ 2 = (stayingMass η S)⁻¹ := by
  rw [subtreeFlow_residual_eq η h1, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (stayingMass_pos η h1).le),
    norm_sq_sum_monomials]
  have hsum :
      (∑ m ∈ stayingBasin S, ‖(((dirWeight η m.1)⁻¹ : ℝ) : ℂ)‖ ^ 2 * dirWeight η m.1) =
        stayingMass η S := by
    unfold stayingMass
    apply Finset.sum_congr rfl
    intro m _
    have hw := dirWeight_pos η m.2
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_pow]
    field_simp [hw.ne']
  rw [hsum]
  have hM := (stayingMass_pos η h1).ne'
  field_simp [hM]

/-! ### Exact lower bound via the finite staying-basin functional -/

/-- The finite staying-basin functional `∑_{n ∈ stayingBasin S} w_η(n)⁻¹ · z^n`. -/
noncomputable def stayingBasinVector (η : ℝ) (S : Finset ℕ+) : L2N :=
  ∑ m ∈ stayingBasin S, (((dirWeight η m.1)⁻¹ : ℝ) : ℂ) • dirMonomial η m

private lemma inner_dirMonomial_stayingBasinVector (η : ℝ) (S : Finset ℕ+) (n : ℕ+) :
    ⟪dirMonomial η n, stayingBasinVector η S⟫_ℂ = if n ∈ stayingBasin S then 1 else 0 := by
  unfold stayingBasinVector
  rw [inner_sum]
  by_cases hn : n ∈ stayingBasin S
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · rw [inner_smul_right, dirMonomial, lp.inner_single_left]
      simp only [lp.single_apply, Pi.single_apply, ↓reduceIte]
      rw [RCLike.inner_apply, Complex.conj_ofReal]
      have hw := dirWeight_pos η n.2
      have hsq : (Real.sqrt (dirWeight η n.1) : ℂ) * (Real.sqrt (dirWeight η n.1) : ℂ) =
          (dirWeight η n.1 : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt hw.le
      rw [hsq]
      exact_mod_cast inv_mul_cancel₀ hw.ne'
    · intro m _ hmn
      rw [inner_smul_right, dirMonomial, dirMonomial, lp.inner_single_left]
      simp [lp.single_apply, hmn.symm]
    · intro hnot; exact absurd hn hnot
  · simp only [hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro m hm
    have hmn : m ≠ n := fun heq => hn (heq ▸ hm)
    rw [inner_smul_right, dirMonomial, dirMonomial, lp.inner_single_left]
    simp [lp.single_apply, hmn.symm]

private lemma norm_sq_stayingBasinVector (η : ℝ) (S : Finset ℕ+) :
    ‖stayingBasinVector η S‖ ^ 2 = stayingMass η S := by
  unfold stayingBasinVector
  rw [norm_sq_sum_monomials]
  unfold stayingMass
  apply Finset.sum_congr rfl
  intro m _
  have hw := dirWeight_pos η m.2
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_pow]
  field_simp [hw.ne']

private lemma eq_sum_dirMonomial_of_supported (η : ℝ) {S : Finset ℕ+} {u : L2N}
    (hu : ∀ n : ℕ+, n ∉ S → u n = 0) :
    u = ∑ m ∈ S, (u m / ((Real.sqrt (dirWeight η m.1) : ℝ) : ℂ)) • dirMonomial η m := by
  ext n
  rw [lp_sum_apply]
  by_cases hn : n ∈ S
  · rw [Finset.sum_eq_single n]
    · simp only [lp.coeFn_smul, Pi.smul_apply, dirMonomial_apply, ↓reduceIte, smul_eq_mul]
      have hne : ((Real.sqrt (dirWeight η n.1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (dirWeight_pos η n.2)).ne'
      exact (div_mul_cancel₀ (u n) hne).symm
    · intro m _ hmn
      simp [dirMonomial_apply, hmn.symm]
    · intro hnot; exact absurd hn hnot
  · rw [hu n hn]
    symm
    apply Finset.sum_eq_zero
    intro m hm
    have hnm : n ≠ m := fun heq => hn (heq ▸ hm)
    simp [dirMonomial_apply, hnm]

/-- **Exact finite-support lower bound:** every trial vector `u` supported on `S`
(where `{1, 2} ⊆ S`) has squared Cartier residual at least `(stayingMass η S)⁻¹`. -/
theorem finite_cartier_energy_ge (η : ℝ) {S : Finset ℕ+}
    (h1 : (1 : ℕ+) ∈ S) (h2 : twoPNat ∈ S) {u : L2N}
    (hu : ∀ n : ℕ+, n ∉ S → u n = 0) :
    (stayingMass η S)⁻¹ ≤ ‖dirMonomial η 1 - subCartierOp η u‖ ^ 2 := by
  have horth : ⟪subCartierOp η u, stayingBasinVector η S⟫_ℂ = 0 := by
    rw [eq_sum_dirMonomial_of_supported η hu, map_sum, sum_inner]
    apply Finset.sum_eq_zero
    intro m hm
    rw [map_smul, inner_smul_left]
    simp only [subCartierOp, sub_apply, ContinuousLinearMap.id_apply,
      cartierOp_dirMonomial, inner_sub_left, inner_dirMonomial_stayingBasinVector,
      shortcutStepPNat_mem_stayingBasin_iff h1 h2 hm, sub_self, mul_zero]
  have hinner : ⟪dirMonomial η 1 - subCartierOp η u, stayingBasinVector η S⟫_ℂ = 1 := by
    rw [inner_sub_left, horth, sub_zero, inner_dirMonomial_stayingBasinVector]
    simp [one_mem_stayingBasin h1]
  have hcs := @norm_inner_le_norm ℂ L2N _ _ _
    (dirMonomial η 1 - subCartierOp η u) (stayingBasinVector η S)
  rw [hinner, norm_one] at hcs
  have hsq : (1 : ℝ) ≤ (‖dirMonomial η 1 - subCartierOp η u‖ * ‖stayingBasinVector η S‖) ^ 2 := by
    nlinarith [norm_nonneg (dirMonomial η 1 - subCartierOp η u),
      norm_nonneg (stayingBasinVector η S)]
  rw [mul_pow, norm_sq_stayingBasinVector] at hsq
  have hM := stayingMass_pos η h1
  rw [inv_le_iff_one_le_mul₀ hM]
  linarith

/-- **Exact finite-support Cartier variational duality:** the infimum over all
trial vectors supported on `S` (with `{1, 2} ⊆ S`) equals `(stayingMass η S)⁻¹`. -/
theorem finite_cartier_iInf_eq_inv_stayingMass (η : ℝ) {S : Finset ℕ+}
    (h1 : (1 : ℕ+) ∈ S) (h2 : twoPNat ∈ S) :
    (⨅ u : {u : L2N // ∀ n : ℕ+, n ∉ S → u n = 0},
        ‖dirMonomial η 1 - subCartierOp η u.1‖ ^ 2) =
      (stayingMass η S)⁻¹ := by
  let f : {u : L2N // ∀ n : ℕ+, n ∉ S → u n = 0} → ℝ :=
    fun u => ‖dirMonomial η 1 - subCartierOp η u.1‖ ^ 2
  have : Nonempty {u : L2N // ∀ n : ℕ+, n ∉ S → u n = 0} := ⟨⟨0, by simp⟩⟩
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨u, rfl⟩; exact sq_nonneg _⟩
  apply le_antisymm
  · let uStar : {u : L2N // ∀ n : ℕ+, n ∉ S → u n = 0} :=
      ⟨subtreeFlow η S, fun n hn => subtreeFlow_supported η S hn⟩
    exact (ciInf_le hbdd uStar).trans_eq (subtreeFlow_energy_eq η h1)
  · exact le_ciInf fun u => finite_cartier_energy_ge η h1 h2 u.2

/-! ### No interchange of limits and coverage necessity -/

lemma stayingMass_le_card (η : ℝ) (hη : 0 ≤ η) (S : Finset ℕ+) :
    stayingMass η S ≤ (stayingBasin S).card := by
  unfold stayingMass
  calc
    ∑ m ∈ stayingBasin S, (dirWeight η m.1)⁻¹
        ≤ ∑ _m ∈ stayingBasin S, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m _
          have hm1 : (1 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast m.2
          have hlog : (1 : ℝ) ≤ (1 + Real.log (m.1 : ℝ)) ^ η :=
            Real.one_le_rpow (one_le_one_add_log m.2) hη
          have hw1 : (1 : ℝ) ≤ dirWeight η m.1 := by
            unfold dirWeight
            nlinarith
          exact inv_le_one_of_one_le₀ hw1
    _ = (stayingBasin S).card := by simp

/-- **No interchange of limits:** for any fixed finite support `S` containing
`{1, 2}`, the normalized finite-support minimum `(stayingMass η S)⁻¹ / (η - 1)`
diverges to `+∞` as `η → 1⁺`. -/
theorem finite_cartier_normalized_tendsto_atTop {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) :
    Tendsto (fun η : ℝ => (stayingMass η S)⁻¹ / (η - 1)) (𝓝[>] 1) atTop := by
  have hcard_pos : (0 : ℝ) < (stayingBasin S).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_stayingBasin h1⟩
  have hinv_tendsto : Tendsto (fun η : ℝ => ((stayingBasin S).card : ℝ)⁻¹ * (η - 1)⁻¹)
      (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun η : ℝ => η - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      have h1' : Tendsto (fun η : ℝ => η - 1) (𝓝[>] 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [sub_self] at h1'
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1'
        (by filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η); exact sub_pos.mpr hη)
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hcard_pos)
      (tendsto_inv_nhdsGT_zero.comp hsub)
  refine Filter.tendsto_atTop_mono' _ ?_ hinv_tendsto
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  rw [div_eq_mul_inv]
  have hle : ((stayingBasin S).card : ℝ)⁻¹ ≤ (stayingMass η S)⁻¹ :=
    inv_anti₀ (stayingMass_pos η h1) (stayingMass_le_card η (by linarith) S)
  exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (sub_pos.mpr hη).le)

/-- **Quantitative coverage necessity:** any finitely supported trial vector `u`
at exponent `η > 1` with normalized residual energy `≤ B` forces the finite
staying basin `stayingBasin S` to carry normalized Dirichlet mass at least `B⁻¹`. -/
theorem finite_support_trial_stayingMass_ge {η B : ℝ} (hη : 1 < η) (hB : 0 < B)
    {S : Finset ℕ+} (h1 : (1 : ℕ+) ∈ S) (h2 : twoPNat ∈ S) {u : L2N}
    (hu : ∀ n : ℕ+, n ∉ S → u n = 0)
    (hE : ‖dirMonomial η 1 - subCartierOp η u‖ ^ 2 / (η - 1) ≤ B) :
    B⁻¹ ≤ (η - 1) * stayingMass η S := by
  have hge := finite_cartier_energy_ge η h1 h2 hu
  have hη_pos : 0 < η - 1 := sub_pos.mpr hη
  have hM_pos : 0 < stayingMass η S := stayingMass_pos η h1
  have h1' : (stayingMass η S)⁻¹ / (η - 1) ≤ B :=
    (div_le_div_of_nonneg_right hge hη_pos.le).trans hE
  have h2' : ((η - 1) * stayingMass η S)⁻¹ ≤ B := by
    have heq : ((η - 1) * stayingMass η S)⁻¹ = (stayingMass η S)⁻¹ / (η - 1) := by
      rw [mul_inv, div_eq_mul_inv, mul_comm]
    rwa [heq]
  rwa [inv_le_comm₀ (mul_pos hη_pos hM_pos) hB] at h2'

end Langlands.CartierFiniteFlowDuality
