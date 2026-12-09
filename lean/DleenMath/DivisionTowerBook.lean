import Mathlib

/-!
# Division tower arguments

The exterior evaluation and rotation lifting arguments apply to finite layers.
The real and quadratic estimates supply the subset sums used in the Kummer count.
-/

namespace DleenMath.DivisionTowerBook

open scoped BigOperators

noncomputable section

section Exterior

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Evaluate formal linear combinations of brackets in every alternating coordinate. -/
def exteriorEval (ω : ι → AlternatingMap F V F (Fin 2)) :
    ((V × V) →₀ F) →ₗ[F] (ι → F) :=
  Finsupp.linearCombination F (fun xy i => ω i ![xy.1, xy.2])

private theorem dual_apply_eq_sum [Fintype ι] [DecidableEq ι]
    (φ : Module.Dual F (ι → F)) (v : ι → F) :
    φ v = ∑ i, φ (Pi.single i 1) * v i := by
  have hv : (∑ i, v i • (Pi.single i 1 : ι → F)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hv, map_sum]
  simp [mul_comm]

/-- A finite family of scalar-valued functions is independent exactly when its
evaluation vectors span the full coordinate space. -/
theorem eval_surjective_iff_linearIndependent {X : Type*} [Fintype ι] (f : ι → X → F) :
    Function.Surjective (Finsupp.linearCombination F (fun x i => f i x)) ↔
      LinearIndependent F f := by
  classical
  let T := Finsupp.linearCombination F (fun x i => f i x)
  change Function.Surjective T ↔ _
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hs c hsum i
    let φ : (ι → F) →ₗ[F] F := ∑ j, c j • LinearMap.proj j
    have hφ : φ.comp T = 0 := by
      apply Finsupp.lhom_ext
      intro x a
      have hx := congrFun hsum x
      change φ (T (Finsupp.single x a)) = 0
      rw [show T (Finsupp.single x a) = a • (fun i => f i x) from
        Finsupp.linearCombination_single _ _ _, map_smul]
      simpa [φ, LinearMap.sum_apply, Finset.sum_apply] using congrArg (a • ·) hx
    obtain ⟨u, hu⟩ := hs (Pi.single i 1)
    have hz := DFunLike.congr_fun hφ u
    simpa [φ, LinearMap.sum_apply, hu, Pi.single_apply, mul_ite] using hz
  · intro hind
    by_contra h
    have hlt : T.range < ⊤ :=
      lt_top_iff_ne_top.mpr (fun ht => h (LinearMap.range_eq_top.mp ht))
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    let c : ι → F := fun i => φ (Pi.single i 1)
    have hsum : ∑ i, c i • f i = 0 := by
      funext x
      have hm := Submodule.mem_map_of_mem (f := φ)
        (LinearMap.mem_range_self T (Finsupp.single x 1))
      rw [hmap, Submodule.mem_bot] at hm
      change φ (Finsupp.linearCombination F (fun x i => f i x) (Finsupp.single x 1)) = 0 at hm
      rw [Finsupp.linearCombination_single, one_smul, dual_apply_eq_sum] at hm
      simpa [Finset.sum_apply, c] using hm
    apply hφ
    apply LinearMap.ext
    intro v
    rw [dual_apply_eq_sum]
    change ∑ i, c i * v i = 0
    simp [hind c hsum]

private def alternatingToFun {k : ℕ} :
    AlternatingMap F V F (Fin k) →ₗ[F] ((Fin k → V) → F) where
  toFun ω := ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Joint evaluation on formal linear combinations of inputs works at every arity. -/
theorem alternating_eval_surjective_iff {k : ℕ} [Fintype ι]
    (ω : ι → AlternatingMap F V F (Fin k)) :
    Function.Surjective (Finsupp.linearCombination F (fun v i => ω i v)) ↔
      LinearIndependent F ω := by
  rw [eval_surjective_iff_linearIndependent]
  exact ⟨fun h => LinearIndependent.of_comp alternatingToFun h,
    fun h => h.map' alternatingToFun (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)⟩

private theorem exterior_eval_surjective_iff [Fintype ι]
    (ω : ι → AlternatingMap F V F (Fin 2)) :
    Function.Surjective (exteriorEval ω) ↔ LinearIndependent F ω := by
  rw [← alternating_eval_surjective_iff ω, ← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
    exteriorEval, Finsupp.range_linearCombination, Finsupp.range_linearCombination]
  suffices Set.range (fun (xy : V × V) i => ω i ![xy.1, xy.2]) =
      Set.range (fun (v : Fin 2 → V) i => ω i v) by rw [this]
  ext a
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨![x, y], rfl⟩
  · rintro ⟨v, rfl⟩
    have hv : ![v 0, v 1] = v := by
      funext i
      fin_cases i <;> rfl
    exact ⟨(v 0, v 1), congrArg (fun t i => ω i t) hv⟩

/-- Independent bracket coordinates give every joint value on formal commutators. -/
theorem exterior_eval_surjective_of_linearIndependent [Fintype ι]
    {ω : ι → AlternatingMap F V F (Fin 2)} (hω : LinearIndependent F ω) :
    Function.Surjective (exteriorEval ω) :=
  (exterior_eval_surjective_iff ω).2 hω

/-- A nonzero relation prevents joint bracket evaluation from being surjective. -/
theorem dependent_exterior_control [Fintype ι]
    {ω : ι → AlternatingMap F V F (Fin 2)}
    (hω : ∃ c : ι → F, c ≠ 0 ∧ ∑ i, c i • ω i = 0) :
    ¬ Function.Surjective (exteriorEval ω) :=
  fun hs => hω.elim fun c ⟨hc, he⟩ =>
    hc (funext (Fintype.linearIndependent_iff.mp ((exterior_eval_surjective_iff ω).1 hs) c he))

end Exterior

section Rotation

variable {L : Type*} [AddCommGroup L] {p h : ℕ} {H M₀ : AddSubgroup L}

/-- Surjectivity modulo a stable subgroup and nilpotence there force the quotient to vanish. -/
theorem subgroup_eq_top_of_stable_endomorphism (φ : L →+ L)
    (hStable : ∀ x ∈ H, φ x ∈ H) (hNilp : ∀ x : L, φ^[h] x ∈ H)
    (hStep : ∀ x : L, ∃ y ∈ H, ∃ z : L, x = y + φ z) : H = ⊤ := by
  have approx (k : ℕ) (x : L) : ∃ y ∈ H, ∃ z : L, x = y + φ^[k] z := by
    induction k generalizing x with
    | zero => exact ⟨0, H.zero_mem, x, by simp⟩
    | succ k ih =>
        obtain ⟨y, hy, z, hz⟩ := hStep x
        obtain ⟨u, hu, v, hv⟩ := ih z
        exact ⟨y + φ u, H.add_mem hy (hStable u hu), v, by
          rw [hz, hv, map_add, add_assoc, Function.iterate_succ_apply']⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, z, rfl⟩ := approx h x
  exact H.add_mem hy (hNilp z)

/-- Ranges of the auxiliary endomorphisms supply approximation modulo `φ`. -/
theorem local_rotation_nakayama_endomorphism (φ : L →+ L)
    (hStable : ∀ x ∈ H, φ x ∈ H) (hNilp : ∀ x : L, φ^[h] x ∈ H)
    (hMod : H ⊔ M₀ = ⊤) (Φ : Set (L →+ L))
    (hPreserve : ∀ τ ∈ Φ, ∀ x ∈ H, τ x ∈ H)
    (hResidue : ∀ τ ∈ Φ, ∀ m ∈ M₀, τ m ∈ φ.range)
    (hSpan : M₀ ≤ ⨆ τ ∈ Φ, τ.range) : H = ⊤ := by
  have hrange : (⨆ τ ∈ Φ, τ.range) ≤ H ⊔ φ.range := iSup_le fun τ => iSup_le fun hτ => by
    rw [τ.range_eq_map, ← hMod, AddSubgroup.map_sup]
    exact sup_le_sup (AddSubgroup.map_le_iff_le_comap.mpr (hPreserve τ hτ))
      (AddSubgroup.map_le_iff_le_comap.mpr (hResidue τ hτ))
  have htop : H ⊔ φ.range = ⊤ := top_unique (hMod ▸
    (sup_le le_sup_left (hSpan.trans hrange) : H ⊔ M₀ ≤ H ⊔ φ.range))
  exact subgroup_eq_top_of_stable_endomorphism φ hStable hNilp fun x => by
    obtain ⟨y, hy, _, ⟨z, rfl⟩, he⟩ := AddSubgroup.mem_sup.mp
      ((AddSubgroup.eq_top_iff' _).mp htop x)
    exact ⟨y, hy, z, he.symm⟩

private def nsmulEnd (p : ℕ) : L →+ L where
  toFun x := p • x
  map_zero' := nsmul_zero p
  map_add' x y := nsmul_add x y p

private theorem iterate_nsmulEnd (p h : ℕ) (x : L) :
    (nsmulEnd p)^[h] x = (p ^ h) • x := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact (mul_nsmul' _ _ _).symm

/-- Repeated approximation modulo multiplication by `p` stops at depth `h`. -/
theorem subgroup_eq_top_of_add_mod_p
    (hTop : ∀ x : L, (p ^ h) • x ∈ H)
    (hMod : ∀ x : L, ∃ y ∈ H, x - y ∈ M₀)
    (hLift : ∀ m ∈ M₀, ∃ y ∈ H, ∃ z : L, m = y + p • z) :
    H = ⊤ := by
  apply subgroup_eq_top_of_stable_endomorphism (nsmulEnd p) (fun _ hx => H.nsmul_mem hx p)
    (fun x => iterate_nsmulEnd p h x ▸ hTop x)
  intro x
  obtain ⟨y, hy, hm⟩ := hMod x
  obtain ⟨u, hu, z, hz⟩ := hLift _ hm
  exact ⟨u + y, H.add_mem hu hy, z, by
    change x = u + y + p • z
    rw [add_right_comm, ← hz, sub_add_cancel]⟩

/-- The finite-depth local-rotation lifting criterion. -/
theorem local_rotation_nakayama_finite
    (hTop : ∀ x : L, (p ^ h) • x ∈ H)
    (hMod : ∀ x : L, ∃ y ∈ H, x - y ∈ M₀)
    (hLift : ∀ m ∈ M₀, ∃ y ∈ H, ∃ z : L, m = y + p • z) :
    H = ⊤ :=
  subgroup_eq_top_of_add_mod_p hTop hMod hLift

private def diagonalEnd {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (φ : ∀ i, A i →+ A i) : (∀ i, A i) →+ (∀ i, A i) where
  toFun x i := φ i (x i)
  map_zero' := funext fun i => map_zero (φ i)
  map_add' x y := funext fun i => map_add (φ i) (x i) (y i)

private theorem diagonalEnd_iterate {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (φ : ∀ i, A i →+ A i) (h : ℕ) (x : ∀ i, A i) (i : ι) :
    ((diagonalEnd φ)^[h] x) i = (φ i)^[h] (x i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
      simp only [Function.iterate_succ_apply']
      change φ i (((diagonalEnd φ)^[h] x) i) = _
      rw [ih]

/-- A rotation chosen for one block can act on every other block as well.
The diagonal endomorphism must stabilize the joint subgroup. -/
theorem local_rotation_nakayama_blocks {ι Γ : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, AddCommGroup (A i)] {h : ℕ}
    (φ : ∀ i, A i →+ A i) (act : Γ → ∀ i, A i →+ A i) (H : AddSubgroup (∀ i, A i))
    (M₀ : ∀ i, AddSubgroup (A i))
    (hStable : ∀ γ y, y ∈ H → (fun i => act γ i (y i)) ∈ H)
    (hφ : ∀ y ∈ H, (fun i => φ i (y i)) ∈ H)
    (hTop : ∀ x : ∀ i, A i, (fun i => (φ i)^[h] (x i)) ∈ H)
    (hMod : ∀ x : ∀ i, A i, ∃ y ∈ H, ∀ i, x i - y i ∈ M₀ i)
    (hResidue : ∀ γ i m, m ∈ M₀ i → ∃ z : A i, act γ i m - m = φ i z)
    (hBlock : ∀ i m, m ∈ M₀ i → ∃ (γ : Γ) (x : A i), act γ i x - x = m) :
    H = ⊤ := by
  classical
  let M : AddSubgroup (∀ i, A i) := AddSubgroup.pi Set.univ M₀
  let τ (γ : Γ) := diagonalEnd (act γ) - AddMonoidHom.id _
  have hNilp (x : ∀ i, A i) : (diagonalEnd φ)^[h] x ∈ H := by
    rw [show (diagonalEnd φ)^[h] x = _ from funext (diagonalEnd_iterate φ h x)]
    exact hTop x
  refine local_rotation_nakayama_endomorphism (M₀ := M) (diagonalEnd φ) hφ hNilp ?_ (Set.range τ) ?_ ?_ ?_
  · apply top_unique
    intro x _
    obtain ⟨y, hy, hm⟩ := hMod x
    exact AddSubgroup.mem_sup.mpr ⟨y, hy, x - y, fun i _ => hm i, add_sub_cancel _ _⟩
  · rintro _ ⟨γ, rfl⟩ y hy
    exact H.sub_mem (hStable γ y hy) hy
  · rintro _ ⟨γ, rfl⟩ m hm
    choose z hz using fun i => hResidue γ i (m i) (hm i (Set.mem_univ i))
    exact ⟨z, funext fun i => (hz i).symm⟩
  · intro m hm
    have hsingle (i : ι) : Pi.single i (m i) ∈ ⨆ σ ∈ Set.range τ, σ.range := by
      obtain ⟨γ, x, hx⟩ := hBlock i (m i) (hm i (Set.mem_univ i))
      apply (le_iSup₂ (f := fun σ (_ : σ ∈ Set.range τ) => σ.range) (τ γ) ⟨γ, rfl⟩)
      refine ⟨Pi.single i x, funext fun j => ?_⟩
      change act γ j (Pi.single i x j) - Pi.single i x j = Pi.single i (m i) j
      by_cases hj : j = i
      · subst j
        simpa using hx
      · simp [Pi.single_eq_of_ne hj]
    rw [← show (∑ i, Pi.single i (m i)) = m from
      funext fun j => by simp [Finset.sum_apply, Finset.sum_pi_single]]
    exact (⨆ σ ∈ Set.range τ, σ.range).sum_mem (fun i _ => hsingle i)

/-- The scalar block criterion specializes the diagonal endomorphism to multiplication by `p`. -/
theorem local_rotation_nakayama_blocks_nsmul {ι Γ : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, AddCommGroup (A i)] {p h : ℕ}
    (act : Γ → ∀ i, A i →+ A i) (H : AddSubgroup (∀ i, A i))
    (M₀ : ∀ i, AddSubgroup (A i))
    (hStable : ∀ γ y, y ∈ H → (fun i => act γ i (y i)) ∈ H)
    (hTop : ∀ x : ∀ i, A i, (p ^ h) • x ∈ H)
    (hMod : ∀ x : ∀ i, A i, ∃ y ∈ H, ∀ i, x i - y i ∈ M₀ i)
    (hResidue : ∀ γ i m, m ∈ M₀ i → ∃ z : A i, act γ i m - m = p • z)
    (hBlock : ∀ i m, m ∈ M₀ i → ∃ (γ : Γ) (x : A i), act γ i x - x = m) :
    H = ⊤ :=
  local_rotation_nakayama_blocks (h := h) (fun _ => nsmulEnd p) act H M₀ hStable
    (fun y hy => H.nsmul_mem hy p) (fun x => by
      rw [show (fun i => (nsmulEnd p)^[h] (x i)) = (p ^ h) • x from
        funext fun i => iterate_nsmulEnd p h (x i)]
      exact hTop x)
    hMod hResidue hBlock

private abbrev RotationExample := ZMod 3 × ZMod 3

private def unstableShift : RotationExample →+ RotationExample where
  toFun x := (0, x.1)
  map_zero' := rfl
  map_add' _ _ := by simp

private def signRotation : RotationExample →+ RotationExample where
  toFun x := (x.1, -x.2)
  map_zero' := by simp
  map_add' _ _ := by simp [add_comm]

/-- The horizontal subgroup meets all the other lifting hypotheses, but the
square-zero shift sends its first basis vector to the vertical axis. -/
theorem unstable_endomorphism_counterexample :
    let H := (AddMonoidHom.snd (ZMod 3) (ZMod 3)).ker
    let M₀ := (AddMonoidHom.fst (ZMod 3) (ZMod 3)).ker
    let φ := unstableShift
    let γ := signRotation
    let τ := γ - AddMonoidHom.id _
    (∀ x ∈ H, γ x ∈ H) ∧
    (∀ x ∈ M₀, τ x ∈ φ.range) ∧
    (M₀.map τ = M₀) ∧ H ⊔ M₀ = ⊤ ∧ (∀ x, φ^[2] x = 0) ∧
    (∃ x ∈ H, φ x ∉ H) ∧ H ≠ ⊤ := by
  dsimp only
  have hτ (x : RotationExample) :
      ((signRotation - AddMonoidHom.id RotationExample : RotationExample →+ RotationExample) :
        RotationExample → RotationExample) x = (0, x.2) := by
    have htwo : (-2 : ZMod 3) = 1 := by decide
    ext
    · exact sub_self _
    · change -x.2 - x.2 = x.2
      calc
        _ = (-2 : ZMod 3) * x.2 := by ring
        _ = _ := by rw [htwo, one_mul]
  refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    change -x.2 = 0
    rw [show x.2 = 0 from hx, neg_zero]
  · intro x _
    exact ⟨(x.2, 0), (hτ x).symm⟩
  · ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      rw [hτ]
      rfl
    · intro hx
      exact ⟨x, hx, (hτ x).trans (Prod.ext (show (0 : ZMod 3) = x.1 from hx.symm) rfl)⟩
  · apply top_unique
    intro x _
    exact AddSubgroup.mem_sup.mpr ⟨(x.1, 0), rfl, (0, x.2), rfl, by simp⟩
  · exact ⟨(1, 0), rfl, one_ne_zero⟩
  · intro he
    have hm : (0, 1) ∈ (AddMonoidHom.snd (ZMod 3) (ZMod 3)).ker := by simp [he]
    exact one_ne_zero (show (1 : ZMod 3) = 0 from hm)

end Rotation

section Geometry

variable {F V α : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Among finitely many subspaces, there is an inclusion-maximal selection in direct sum. -/
theorem exists_maximal_directSum_subspaces [Fintype α] (U : α → Submodule F V) :
    ∃ S : Finset α, iSupIndep (fun a : S => U a) ∧
      ∀ T : Finset α, S ⊂ T → ¬ iSupIndep (fun a : T => U a) := by
  classical
  let choices := (Finset.univ : Finset α).powerset.filter (fun s => s.SupIndep U)
  obtain ⟨S, hS, hMax⟩ := Finset.exists_max_image choices Finset.card
    ⟨∅, by simp [choices]⟩
  refine ⟨S, (Finset.mem_filter.mp hS).2.independent, fun T hST hT => ?_⟩
  exact (Finset.card_lt_card hST).not_ge (hMax T (by simp [choices, hT.supIndep]))

/-- Each nonzero subspace meets the span of any maximal direct sum in a line.
Counting these incidences over the projectivization of the span gives the bound. -/
theorem greedy_directSum_subspace_bound [Fintype F] [FiniteDimensional F V] [Fintype α]
    (U : α → Submodule F V) (d C : ℕ)
    (hNonzero : ∀ a, U a ≠ ⊥) (hDim : ∀ a, Module.finrank F (U a) ≤ d)
    (hFiber : ∀ ℓ : Submodule F V, Module.finrank F ℓ = 1 →
      Nat.card {a // ℓ ≤ U a} ≤ C)
    (S : Finset α) (hS : iSupIndep (fun a : S => U a))
    (hMax : ∀ T : Finset α, S ⊂ T → ¬ iSupIndep (fun a : T => U a)) :
    (Fintype.card F - 1) * Fintype.card α ≤ C * (Fintype.card F ^ (d * S.card) - 1) := by
  classical
  let W := S.sup U
  have hmeet (a : α) : U a ⊓ W ≠ ⊥ := by
    by_cases ha : a ∈ S
    · rw [inf_eq_left.mpr (Finset.le_sup ha)]
      exact hNonzero a
    · intro hb
      exact hMax (insert a S) (Finset.ssubset_insert ha)
        (hS.supIndep.insert (disjoint_iff.mpr hb)).independent
  let includeLine := Projectivization.map (σ := RingHom.id F)
    W.subtype (LinearMap.ker_eq_bot.mp W.ker_subtype)
  let fiber (ℓ : Projectivization F W) :=
    Finset.univ.filter (fun a => (includeLine ℓ).submodule ≤ U a)
  let : Finite W := Module.finite_of_finite F
  let := Fintype.ofFinite (Projectivization F W)
  have hfiber (ℓ : Projectivization F W) : (fiber ℓ).card ≤ C := by
    change (Finset.univ.filter (fun a => (includeLine ℓ).submodule ≤ U a)).card ≤ C
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hFiber _ (Projectivization.finrank_submodule _)
  have hcover : Finset.univ ⊆ (Finset.univ : Finset (Projectivization F W)).biUnion fiber := by
    intro a _
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hmeet a)
    let vW : W := ⟨v, hv.2⟩
    have hnW : vW ≠ 0 := fun he => hn (congrArg Subtype.val he)
    refine Finset.mem_biUnion.mpr ⟨Projectivization.mk F vW hnW, Finset.mem_univ _, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [includeLine]
    rw [Projectivization.map_mk, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]
    exact hv.1
  have hcount : Fintype.card α ≤ Nat.card (Projectivization F W) * C :=
    (Finset.card_le_card hcover).trans (by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Finset.card_biUnion_le_card_mul _ _ C (fun ℓ _ => hfiber ℓ))
  have hdim (T : Finset α) : Module.finrank F ↥(T.sup U) ≤ d * T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
        rw [Finset.sup_insert, Finset.card_insert_of_notMem ha, Nat.mul_succ]
        exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (by simpa [Nat.add_comm] using Nat.add_le_add (hDim a) ih)
  have hW : Module.finrank F W ≤ d * S.card := hdim S
  calc
    _ ≤ (Fintype.card F - 1) * (Nat.card (Projectivization F W) * C) :=
      Nat.mul_le_mul_left _ hcount
    _ = C * (Nat.card W - 1) := by
      rw [Projectivization.card F W, Nat.card_eq_fintype_card (α := F)]
      ac_rfl
    _ ≤ _ := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by
        exact Fintype.card_pos) hW) _)

/-- A maximal direct sum of planes over the three-element field gives the plane bound. -/
theorem greedy_plane_selection_bound {V α : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] [Fintype α]
    (U : α → Submodule (ZMod 3) V) (C : ℕ) (hDim : ∀ a, Module.finrank (ZMod 3) (U a) = 2)
    (hFiber : ∀ ℓ : Submodule (ZMod 3) V, Module.finrank (ZMod 3) ℓ = 1 →
      Nat.card {a // ℓ ≤ U a} ≤ C)
    (S : Finset α) (hS : iSupIndep (fun a : S => U a))
    (hMax : ∀ T : Finset α, S ⊂ T → ¬ iSupIndep (fun a : T => U a)) :
    2 * Fintype.card α ≤ C * (3 ^ (2 * S.card) - 1) := by
  have hNonzero (a : α) : U a ≠ ⊥ := by
    intro he
    have h := hDim a
    rw [he, finrank_bot] at h
    omega
  simpa [ZMod.card] using
    greedy_directSum_subspace_bound U 2 C hNonzero (fun a => (hDim a).le) hFiber S hS hMax

/-- The wedge of two linear functionals, given by the two-by-two determinant. -/
def wedgeTwo (a b : V →ₗ[F] F) : AlternatingMap F V F (Fin 2) :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi (Fin.cases a (fun _ => b)))

private theorem wedgeTwo_apply (a b : V →ₗ[F] F) (v : Fin 2 → V) :
    wedgeTwo a b v = a (v 0) * b (v 1) - a (v 1) * b (v 0) := by
  let coords : V →ₗ[F] (Fin 2 → F) := LinearMap.pi (Fin.cases a (fun _ => b))
  let A : Matrix (Fin 2) (Fin 2) F := fun i j => coords (v i) j
  change A.det = _
  rw [Matrix.det_fin_two A]
  change a (v 0) * b (v 1) - b (v 0) * a (v 1) = _
  rw [mul_comm (b (v 0))]

/-- Bases of planes in direct sum have ambient dual coordinates whose wedges
are linearly independent. Each wedge takes value one on its own basis and zero on the others. -/
theorem directSum_planes_independent_wedge [Fintype α] [DecidableEq α]
    (P : α → Submodule F V) (b : ∀ i, Module.Basis (Fin 2) F (P i))
    (hP : iSupIndep P) :
    ∃ a c : α → V →ₗ[F] F,
      (∀ i j, a i (b j 0) = if i = j then 1 else 0) ∧
      (∀ i j, a i (b j 1) = 0) ∧ (∀ i j, c i (b j 0) = 0) ∧
      (∀ i j, c i (b j 1) = if i = j then 1 else 0) ∧
      LinearIndependent F (fun i => wedgeTwo (a i) (c i)) := by
  classical
  let v (i : α) (j : Fin 2) : V := b i j
  have hb (i : α) : Submodule.span F (Set.range (v i)) = P i := by
    rw [show v i = (P i).subtype ∘ b i from rfl, Set.range_comp, ← Submodule.map_span,
      (b i).span_eq, Submodule.map_top, Submodule.range_subtype]
  have hv : LinearIndependent F (fun ij : α × Fin 2 => v ij.1 ij.2) := by
    have hs := linearIndependent_iUnion_finite
      (fun i => (b i).linearIndependent.map' (P i).subtype (P i).ker_subtype)
      (fun i t _ hi => by
        change Disjoint (Submodule.span F (Set.range (v i)))
          (⨆ j ∈ t, Submodule.span F (Set.range (v j)))
        simp only [hb]
        exact hP.disjoint_biSup hi)
    exact hs.comp (Equiv.sigmaEquivProd α (Fin 2)).symm
      (Equiv.sigmaEquivProd α (Fin 2)).symm.injective
  have hcoord (i : α × Fin 2) : ∃ f : V →ₗ[F] F,
      ∀ j : α × Fin 2, f (v j.1 j.2) = if i = j then 1 else 0 := by
    let B := Module.Basis.span hv
    obtain ⟨f, hf⟩ := (B.coord i).exists_extend
    refine ⟨f, fun j => ?_⟩
    have he := DFunLike.congr_fun hf (B j)
    simpa [B, Finsupp.single_apply, eq_comm] using he
  choose f hf using hcoord
  let a i := f (i, 0)
  let c i := f (i, 1)
  have ha₀ (i j : α) : a i (b j 0) = if i = j then 1 else 0 := by
    simpa [a, v] using hf (i, 0) (j, 0)
  have ha₁ (i j : α) : a i (b j 1) = 0 := by simpa [a, v] using hf (i, 0) (j, 1)
  have hc₀ (i j : α) : c i (b j 0) = 0 := by simpa [c, v] using hf (i, 1) (j, 0)
  have hc₁ (i j : α) : c i (b j 1) = if i = j then 1 else 0 := by
    simpa [c, v] using hf (i, 1) (j, 1)
  refine ⟨a, c, ha₀, ha₁, hc₀, hc₁, Fintype.linearIndependent_iff.mpr fun t ht j => ?_⟩
  have hdet (i : α) : wedgeTwo (a i) (c i) ![(b j 0 : V), (b j 1 : V)] =
      if i = j then 1 else 0 := by
    rw [wedgeTwo_apply]
    by_cases hij : i = j <;> simp [ha₀, ha₁, hc₀, hc₁, hij]
  have he := DFunLike.congr_fun
    (congrArg (AlternatingMap.toMultilinearMapLM (S := F)) ht)
    ![(b j 0 : V), (b j 1 : V)]
  simpa [map_sum, sum_apply, hdet, mul_ite] using he

end Geometry

section Lacunarity

private theorem abs_sign_mul_le {a : ℤ} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    {w : ℝ} (hw : 0 ≤ w) : |(a : ℝ) * w| ≤ w := by
  rcases ha with rfl | rfl | rfl <;> simp [abs_of_nonneg hw, hw]

private theorem abs_sign_sum_le {r : ℕ} (w : Fin r → ℝ) (η : Fin r → ℤ)
    (hw : ∀ i, 0 < w i) (hη : ∀ i, η i = -1 ∨ η i = 0 ∨ η i = 1) :
    |∑ i, (η i : ℝ) * w i| ≤ ∑ i, w i :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_sign_mul_le (hη i) (hw i).le)

private def tailWeight {r : ℕ} (w : Fin r → ℝ) (i : Fin r) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => i < j), w j

private theorem tailWeight_zero {r : ℕ} (w : Fin (r + 1) → ℝ) :
    tailWeight w 0 = ∑ j : Fin r, w j.succ := by
  simp [tailWeight, Finset.sum_filter, Fin.sum_univ_succ]

private theorem tailWeight_succ {r : ℕ} (w : Fin (r + 1) → ℝ) (i : Fin r) :
    tailWeight w i.succ = tailWeight (fun j : Fin r => w j.succ) i := by
  simp [tailWeight, Finset.sum_filter, Fin.sum_univ_succ]

private theorem sign_sum_lower_bound {r : ℕ} (w : Fin r → ℝ) (hw : ∀ i, 0 < w i)
    {b : ℝ} (ht : ∀ i, tailWeight w i ≤ w i - b)
    (η : Fin r → ℤ) (hη : ∀ i, η i = -1 ∨ η i = 0 ∨ η i = 1) (hne : η ≠ 0) :
    b ≤ |∑ i, (η i : ℝ) * w i| := by
  induction r with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ r ih =>
      rw [Fin.sum_univ_succ]
      by_cases h₀ : η 0 = 0
      · have hn : (fun j : Fin r => η j.succ) ≠ 0 := by
          intro hz
          apply hne
          funext i
          exact Fin.cases h₀ (fun j => congrFun hz j) i
        simpa [h₀] using ih (fun j => w j.succ) (fun j => hw j.succ)
          (fun j => tailWeight_succ w j ▸ ht j.succ) (fun j => η j.succ)
          (fun j => hη j.succ) hn
      · have htail := abs_sign_sum_le (fun j : Fin r => w j.succ)
          (fun j => η j.succ) (fun j => hw j.succ) (fun j => hη j.succ)
        have hgap := ht 0
        rw [tailWeight_zero] at hgap
        have hh : |(η 0 : ℝ) * w 0| = w 0 := by
          rcases hη 0 with hh | hh | hh
          · simp [hh, abs_of_pos (hw 0)]
          · exact (h₀ hh).elim
          · simp [hh, abs_of_pos (hw 0)]
        have htriangle := abs_sub_abs_le_abs_sub ((η 0 : ℝ) * w 0)
          (-(∑ i : Fin r, (η i.succ : ℝ) * w i.succ))
        rw [hh, abs_neg, sub_neg_eq_add] at htriangle
        linarith only [htail, hgap, htriangle]

/-- Each nonzero sign vector has a nonzero sum when every weight dominates its tail. -/
theorem superincreasing_sign_sum_bounds {r : ℕ} (hr : 0 < r) (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i)
    (ht : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => i < j), w j) < w i)
    (η : Fin r → ℤ) (hη : ∀ i, η i = -1 ∨ η i = 0 ∨ η i = 1) (hne : η ≠ 0) :
    0 < |∑ i, (η i : ℝ) * w i| ∧ |∑ i, (η i : ℝ) * w i| ≤ ∑ i, w i := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => w i - tailWeight w i)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨(sub_pos.mpr (ht k)).trans_le (sign_sum_lower_bound w hw ?_ η hη hne),
    abs_sign_sum_le w η hw hη⟩
  exact fun i => le_sub_comm.mp (hk i (Finset.mem_univ i))

private theorem lacunary_tail_gap {r : ℕ} (w : Fin (r + 1) → ℝ)
    (hl : ∀ i (hi : i.val + 1 < r + 1), 2 * w ⟨i.val + 1, hi⟩ ≤ w i) :
    ∀ i, tailWeight w i ≤ w i - w (Fin.last r) := by
  induction r with
  | zero =>
      intro i
      have : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      simp [tailWeight_zero, show Fin.last 0 = 0 from rfl]
  | succ r ih =>
      have ht := ih (fun j => w j.succ)
        (fun j hj => hl j.succ (by simpa using Nat.succ_lt_succ hj))
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [tailWeight_zero, Fin.sum_univ_succ]
        have ht₀ := ht 0
        rw [tailWeight_zero] at ht₀
        have h₀ := hl 0 (show 1 < r + 1 + 1 by omega)
        change 2 * w (0 : Fin (r + 1)).succ ≤ w 0 at h₀
        change _ ≤ w 0 - w (Fin.last (r + 1))
        have hlast : (Fin.last r).succ = Fin.last (r + 1) := rfl
        rw [hlast] at ht₀
        linarith only [ht₀, h₀]
      · rw [tailWeight_succ]
        exact ht j

/-- The tail telescopes down to the last weight, which supplies a positive gap
even when every adjacent inequality is an equality. -/
theorem lacunary_sign_sum_bounds {r : ℕ} (hr : 0 < r) (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i)
    (hl : ∀ i (hi : i.val + 1 < r), 2 * w ⟨i.val + 1, hi⟩ ≤ w i)
    (η : Fin r → ℤ) (hη : ∀ i, η i = -1 ∨ η i = 0 ∨ η i = 1) (hne : η ≠ 0) :
    w ⟨r - 1, by omega⟩ ≤ |∑ i, (η i : ℝ) * w i| ∧
      |∑ i, (η i : ℝ) * w i| ≤ 2 * w ⟨0, hr⟩ - w ⟨r - 1, by omega⟩ := by
  cases r with
  | zero => omega
  | succ r =>
      have ht := lacunary_tail_gap w hl
      change w (Fin.last r) ≤ _ ∧ _ ≤ 2 * w 0 - w (Fin.last r)
      refine ⟨sign_sum_lower_bound w hw ht η hη hne, (abs_sign_sum_le w η hw hη).trans ?_⟩
      have h₀ := ht 0
      rw [tailWeight_zero] at h₀
      rw [Fin.sum_univ_succ]
      linarith only [h₀]

/-- All-positive signs on dyadic weights attain the upper telescoping bound. -/
theorem dyadic_upper_factor_sharp {r : ℕ} (hr : 0 < r) :
    (∑ i : Fin r, (1 / 2 : ℝ) ^ i.val) = 2 - (1 / 2 : ℝ) ^ (r - 1) := by
  rw [Fin.sum_univ_eq_sum_range]
  have hsum := geom_sum_mul_neg (1 / 2 : ℝ) r
  have hpow : (1 / 2 : ℝ) ^ r = (1 / 2 : ℝ) ^ (r - 1) * (1 / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [hpow] at hsum
  linarith only [hsum]

open Filter in
open scoped Topology in
/-- The upper dyadic witnesses approach twice their first weight. -/
theorem dyadic_upper_factor_sharp_limit :
    Tendsto (fun n : ℕ => ∑ i : Fin (n + 1), (1 / 2 : ℝ) ^ i.val) atTop (𝓝 2) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub hp
  rw [sub_zero] at h
  exact h.congr fun n => (dyadic_upper_factor_sharp (r := n + 1) (by omega)).symm

/-- Replacing the first power of two by the sum of all the smaller powers
produces a collision. The first adjacent ratio is the largest one. -/
theorem ratio_threshold_collision_witness {n : ℕ} (hn : 2 ≤ n) :
    let w : Fin (n + 1) → ℝ := Fin.cons (2 ^ n - 1) (fun j : Fin n => 2 ^ (n - 1 - j.val))
    let η : Fin (n + 1) → ℤ := Fin.cons 1 (fun _ => -1)
    (∀ i, 0 < w i) ∧
    (∀ i (hi : i.val + 1 < n + 1),
      w ⟨i.val + 1, hi⟩ / w i ≤ (2 : ℝ) ^ (n - 1) / (2 ^ n - 1)) ∧
    η ≠ 0 ∧ (∀ i, η i = -1 ∨ η i = 0 ∨ η i = 1) ∧ ∑ i, (η i : ℝ) * w i = 0 := by
  let w : Fin (n + 1) → ℝ := Fin.cons (2 ^ n - 1) (fun j : Fin n => 2 ^ (n - 1 - j.val))
  let η : Fin (n + 1) → ℤ := Fin.cons 1 (fun _ => -1)
  change (∀ i, 0 < w i) ∧ _ ∧ η ≠ 0 ∧ _ ∧ _
  have hp : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hhead : 0 < (2 : ℝ) ^ n - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  refine ⟨fun i => Fin.cases hhead (fun _ => by change 0 < (2 : ℝ) ^ _; positivity) i,
    ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases (fun hi => ?_) (fun j hi => ?_) i
    · have hn₀ : 0 < n := by omega
      change w (Fin.succ ⟨0, hn₀⟩) / w 0 ≤ _
      simp only [w, Fin.cons_succ, Fin.cons_zero, Nat.sub_zero, le_refl]
    · let k : Fin n := ⟨j.val + 1, by have := hi; change j.val + 1 + 1 < n + 1 at this; omega⟩
      change w k.succ / w j.succ ≤ _
      have hpow : (2 : ℝ) ^ (n - 1 - j.val) = 2 ^ (n - 1 - k.val) * 2 := by
        rw [← pow_succ]
        congr 1
        have hj : j.val + 1 < n := k.isLt
        change n - 1 - j.val = n - 1 - (j.val + 1) + 1
        omega
      simp only [w, Fin.cons_succ, hpow]
      have hk : (2 : ℝ) ^ (n - 1 - k.val) ≠ 0 := by positivity
      rw [show (2 : ℝ) ^ (n - 1 - k.val) / (2 ^ (n - 1 - k.val) * 2) = 1 / 2 by
        field_simp]
      apply (le_div_iff₀ hhead).2
      rw [hp]
      linarith
  · intro he
    have h := congrFun he 0
    norm_num [η] at h
  · intro i
    exact Fin.cases (by simp) (fun _ => by simp) i
  · change (∑ i, (η i : ℝ) * w i) = 0
    have hsum : (∑ j : Fin n, (2 : ℝ) ^ (n - 1 - j.val)) = 2 ^ n - 1 := by
      calc
        _ = ∑ j : Fin n, (2 : ℝ) ^ j.val :=
          Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin n)) _ _
            (fun j => by simp [Fin.revPerm, Fin.val_rev]; omega)
        _ = _ := by
          rw [Fin.sum_univ_eq_sum_range]
          simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using geom_sum_mul (2 : ℝ) n
    rw [Fin.sum_univ_succ]
    simp only [η, w, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, Int.cast_neg,
      neg_mul, Finset.sum_neg_distrib, hsum]
    abel

open Filter in
open scoped Topology in
/-- The uniform ratios of the collision witnesses approach one half from above. -/
theorem ratio_threshold_collision_limit :
    (∀ n : ℕ, 2 ≤ n → (1 / 2 : ℝ) < 2 ^ (n - 1) / (2 ^ n - 1)) ∧
      Tendsto (fun n : ℕ => (2 : ℝ) ^ (n - 1) / (2 ^ n - 1)) atTop (𝓝 (1 / 2)) := by
  have hpos {n : ℕ} (hn : 0 < n) : 0 < (2 : ℝ) ^ n - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne')
  constructor
  · intro n hn
    apply (lt_div_iff₀ (hpos (by omega))).2
    rw [show (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]
    linarith
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hd := (tendsto_const_nhds (x := (2 : ℝ))).sub hp
    rw [sub_zero] at hd
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div hd (by norm_num)).congr fun n => ?_
    change 1 / (2 - (1 / 2 : ℝ) ^ n) = 2 ^ (n + 1 - 1) / (2 ^ (n + 1) - 1)
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [div_pow, one_pow, Nat.add_sub_cancel, pow_succ,
      show 2 - 1 / (2 : ℝ) ^ n = (2 ^ n * 2 - 1) / 2 ^ n by
        field_simp [hpow],
      div_div_eq_mul_div, one_mul]

/-- Equality at the first half-ratio alone allows an exact collision. -/
theorem non_lacunary_collision_control :
    let w : Fin 3 → ℝ := ![2, 1, 1]
    let η : Fin 3 → ℤ := ![1, -1, -1]
    w 1 = (1 / 2 : ℝ) * w 0 ∧ (1 / 2 : ℝ) * w 1 < w 2 ∧ η ≠ 0 ∧
      (∀ i, η i = -1 ∨ η i = 0 ∨ η i = 1) ∧ ∑ i, (η i : ℝ) * w i = 0 := by
  dsimp
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro h
    have he := congrFun h (0 : Fin 3)
    norm_num at he
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ]

end Lacunarity

section Height

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sum of the selected vectors. -/
def subsetSum {r : ℕ} (D : Fin r → E) (ε : Fin r → Bool) : E :=
  ∑ i, (if ε i then (1 : ℝ) else 0) • D i

/-- The subset sum measured from half the sum of all vectors. -/
def centeredSum {r : ℕ} (D : Fin r → E) (ε : Fin r → Bool) : E :=
  ∑ i, (if ε i then (1 / 2 : ℝ) else -1 / 2) • D i

/-- Pairing the two choices of each sign cancels the corresponding mixed terms. -/
theorem centered_subset_sum_average (Q : LinearMap.BilinForm ℝ E) {r : ℕ} (D : Fin r → E) :
    ∑ ε : Fin r → Bool, Q (centeredSum D ε) (centeredSum D ε) =
      (2 ^ r : ℝ) * ((1 / 4 : ℝ) * ∑ i, Q (D i) (D i)) := by
  induction r with
  | zero => simp [centeredSum]
  | succ r ih =>
      let tail (ε : Fin r → Bool) := centeredSum (fun i => D i.succ) ε
      have hpair (ε : Fin r → Bool) :
          (∑ b : Bool, Q (centeredSum D (Fin.cons b ε)) (centeredSum D (Fin.cons b ε))) =
          2 * Q (tail ε) (tail ε) + (1 / 2 : ℝ) * Q (D 0) (D 0) := by
        simp only [Fintype.sum_bool, centeredSum, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ, if_true, Bool.false_eq_true, if_false]
        change Q ((1 / 2 : ℝ) • D 0 + tail ε) ((1 / 2 : ℝ) • D 0 + tail ε) +
          Q ((-1 / 2 : ℝ) • D 0 + tail ε) ((-1 / 2 : ℝ) • D 0 + tail ε) = _
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      calc
        _ = ∑ t : Bool × (Fin r → Bool),
            Q (centeredSum D (Fin.cons t.1 t.2)) (centeredSum D (Fin.cons t.1 t.2)) :=
          Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Bool)).symm _ _
            (fun ε => by simp [Fin.consEquiv])
        _ = ∑ ε : Fin r → Bool,
            (2 * Q (tail ε) (tail ε) + (1 / 2 : ℝ) * Q (D 0) (D 0)) := by
          rw [Fintype.sum_prod_type_right]
          simp_rw [hpair]
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          dsimp [tail]
          rw [ih, Fin.sum_univ_succ (fun i => Q (D i) (D i))]
          simp [pow_succ]
          ring

/-- The Boolean choices whose centered quadratic height is at most `r * H / 2`. -/
def heightBall {r : ℕ} (Q : LinearMap.BilinForm ℝ E) (D : Fin r → E) (H : ℝ) :
    Finset (Fin r → Bool) :=
  Finset.univ.filter (fun ε => Q (centeredSum D ε) (centeredSum D ε) ≤ (r : ℝ) * H / 2)

private theorem centeredSum_eq_sub {r : ℕ} (D : Fin r → E) (ε : Fin r → Bool) :
    centeredSum D ε = subsetSum D ε - ∑ i, (1 / 2 : ℝ) • D i := by
  rw [centeredSum, subsetSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul]
  congr 1
  cases ε i <;> norm_num

private theorem subset_difference_height_le (Q : LinearMap.BilinForm ℝ E)
    (hQ : ∀ x, 0 ≤ Q x x) {r : ℕ} (D : Fin r → E) (ε₁ ε₂ : Fin r → Bool) :
    Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂) ≤
      2 * (Q (centeredSum D ε₁) (centeredSum D ε₁) +
        Q (centeredSum D ε₂) (centeredSum D ε₂)) := by
  let x := centeredSum D ε₁
  let y := centeredSum D ε₂
  have hd : subsetSum D ε₁ - subsetSum D ε₂ = x - y := by
    dsimp [x, y]
    rw [centeredSum_eq_sub, centeredSum_eq_sub]
    abel
  have hpar : Q (x - y) (x - y) + Q (x + y) (x + y) = 2 * (Q x x + Q y y) := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    ring
  rw [hd]
  linarith only [hpar, hQ (x + y)]

/-- At least half the choices lie in the ball, with the stated height bound on differences. -/
theorem height_ball_half_subset_sums (Q : LinearMap.BilinForm ℝ E)
    (hQ : ∀ x, 0 ≤ Q x x) {r : ℕ} (D : Fin r → E) {H : ℝ}
    (hD : ∀ i, Q (D i) (D i) ≤ H) :
    2 ^ r ≤ 2 * (heightBall Q D H).card ∧
      ∀ ε₁ ∈ heightBall Q D H, ∀ ε₂ ∈ heightBall Q D H,
        Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂) ≤
          2 * (r : ℝ) * H := by
  classical
  constructor
  · let q (ε : Fin r → Bool) := Q (centeredSum D ε) (centeredSum D ε)
    let R := (r : ℝ) * H / 2
    let bad := Finset.univ.filter fun ε => ¬ q ε ≤ R
    have hcard : (heightBall Q D H).card + bad.card = 2 ^ r := by
      simpa [heightBall, bad, q, R, Fintype.card_fun] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → Bool)))
          (fun ε => q ε ≤ R)
    by_contra! hn
    have ht : 2 ^ r < 2 * bad.card := by omega
    have hne : bad.Nonempty := Finset.card_pos.mp (by omega)
    have hlt : (bad.card : ℝ) * R < ∑ ε ∈ bad, q ε := by
      simpa using Finset.sum_lt_sum_of_nonempty hne
        (fun ε hε => lt_of_not_ge (Finset.mem_filter.mp hε).2)
    have hsum : (∑ i, Q (D i) (D i)) ≤ (r : ℝ) * H := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
    have htotal : (∑ ε, q ε) ≤ (2 ^ r : ℝ) * ((r : ℝ) * H / 4) := by
      rw [show (∑ ε, q ε) = _ from centered_subset_sum_average Q D]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have hsub : (∑ ε ∈ bad, q ε) ≤ ∑ ε, q ε :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ε _ _ => hQ _)
    have hn' : (2 ^ r : ℝ) ≤ 2 * (bad.card : ℝ) := by exact_mod_cast ht.le
    have hR : 0 ≤ R :=
      div_nonneg ((Finset.sum_nonneg fun i _ => hQ (D i)).trans hsum) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hn' hR
    dsimp [R] at hlt hmul
    nlinarith only [hlt, htotal, hsub, hmul]
  · intro ε₁ h₁ ε₂ h₂
    have hx := (Finset.mem_filter.mp h₁).2
    have hy := (Finset.mem_filter.mp h₂).2
    exact (subset_difference_height_le Q hQ D ε₁ ε₂).trans (by linarith only [hx, hy])

/-- Centered choices of quadratic height strictly less than `t * r * H / 4`. -/
def heightOpenBall {r : ℕ} (Q : LinearMap.BilinForm ℝ E) (D : Fin r → E) (H t : ℝ) :
    Finset (Fin r → Bool) :=
  Finset.univ.filter (fun ε => Q (centeredSum D ε) (centeredSum D ε) < t * (r : ℝ) * H / 4)

/-- The open threshold `t` retains at least a fraction `1 - 1/t` of all labels and
gives strict pairwise difference height below `t * r * H`. -/
theorem height_open_ball_threshold_subset_sums (Q : LinearMap.BilinForm ℝ E)
    (hQ : ∀ x, 0 ≤ Q x x) {r : ℕ} (hr : 0 < r) (D : Fin r → E) {H t : ℝ}
    (hH : 0 < H) (ht : 1 < t) (hD : ∀ i, Q (D i) (D i) ≤ H) :
    (1 - 1 / t) * (2 ^ r : ℝ) ≤ ((heightOpenBall Q D H t).card : ℝ) ∧
      ∀ ε₁ ∈ heightOpenBall Q D H t, ∀ ε₂ ∈ heightOpenBall Q D H t,
        Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂) <
          t * (r : ℝ) * H := by
  classical
  let q (ε : Fin r → Bool) := Q (centeredSum D ε) (centeredSum D ε)
  let R := (r : ℝ) * H / 4
  let bad := Finset.univ.filter fun ε => ¬ q ε < t * (r : ℝ) * H / 4
  constructor
  · have hcard : (heightOpenBall Q D H t).card + bad.card = 2 ^ r := by
      simpa [heightOpenBall, bad, q, Fintype.card_fun] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → Bool)))
          (fun ε => q ε < t * (r : ℝ) * H / 4)
    have hcard' : ((heightOpenBall Q D H t).card : ℝ) + (bad.card : ℝ) = 2 ^ r := by
      exact_mod_cast hcard
    have hsum : (∑ i, Q (D i) (D i)) ≤ (r : ℝ) * H := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
    have htotal : (∑ ε, q ε) ≤ (2 ^ r : ℝ) * R := by
      rw [show (∑ ε, q ε) = _ from centered_subset_sum_average Q D]
      exact mul_le_mul_of_nonneg_left (by dsimp [R]; linarith only [hsum]) (by positivity)
    have hR : 0 < R := by dsimp [R]; positivity
    have hlow : ((bad.card : ℝ) * t) * R ≤ ∑ ε ∈ bad, q ε := by
      calc
        _ = ∑ _ε ∈ bad, t * (r : ℝ) * H / 4 := by simp [R]; ring
        _ ≤ _ := Finset.sum_le_sum fun ε hε => le_of_not_gt (Finset.mem_filter.mp hε).2
    have hsub : (∑ ε ∈ bad, q ε) ≤ ∑ ε, q ε :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hQ _)
    have hb : (bad.card : ℝ) ≤ 2 ^ r / t :=
      (le_div_iff₀ (by linarith only [ht])).mpr (le_of_mul_le_mul_right
        (hlow.trans (hsub.trans htotal)) hR)
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith only [hb, hcard']
  · intro ε₁ h₁ ε₂ h₂
    have hx := (Finset.mem_filter.mp h₁).2
    have hy := (Finset.mem_filter.mp h₂).2
    exact (subset_difference_height_le Q hQ D ε₁ ε₂).trans_lt (by linarith only [hx, hy])

/-- At the half-count threshold the open ball preserves the integer ceiling
and has strictly smaller difference height than the collision threshold. -/
theorem height_open_ball_half_subset_sums (Q : LinearMap.BilinForm ℝ E)
    (hQ : ∀ x, 0 ≤ Q x x) {r : ℕ} (hr : 0 < r) (D : Fin r → E) {H : ℝ}
    (hH : 0 < H) (hD : ∀ i, Q (D i) (D i) ≤ H) :
    2 ^ (r - 1) ≤ (heightOpenBall Q D H 2).card ∧
      ∀ ε₁ ∈ heightOpenBall Q D H 2, ∀ ε₂ ∈ heightOpenBall Q D H 2,
        Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂) <
          2 * (r : ℝ) * H := by
  obtain ⟨hc, hd⟩ := height_open_ball_threshold_subset_sums Q hQ hr D hH (t := 2) (by norm_num) hD
  refine ⟨?_, hd⟩
  have hp : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have hc' : (2 : ℝ) ^ (r - 1) ≤ ((heightOpenBall Q D H 2).card : ℝ) := by
    rw [hp] at hc
    linarith only [hc]
  exact_mod_cast hc'

end Height

section Characters

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Bundled additive homomorphisms are finite when the source and target are finite. -/
scoped instance fintypeAddMonoidHom {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    [Fintype A] [Fintype B] : Fintype (A →+ B) := by
  classical
  exact Fintype.ofInjective (fun f : A →+ B => (f : A → B)) DFunLike.coe_injective

private def cyclicCharacterEquiv (m : ℕ) [NeZero m] :
    Multiplicative (ZMod m) ≃* rootsOfUnity m ℂ :=
  MulEquiv.ofBijective
    ((rootsOfUnityCircleEquiv m).toMonoidHom.comp (ZMod.rootsOfUnityAddChar m).toMonoidHom)
    ((rootsOfUnityCircleEquiv m).bijective.comp (bijective_rootsOfUnityAddChar m))

private def addMonoidHomPiEquiv {A B ι : Type*} [AddZeroClass A] [AddZeroClass B] :
    (A →+ (ι → B)) ≃ (ι → (A →+ B)) where
  toFun f i := (Pi.evalAddMonoidHom (fun _ : ι => B) i).comp f
  invFun := AddMonoidHom.pi
  left_inv _ := AddMonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => AddMonoidHom.ext fun _ => rfl

/-- The cyclic character group has the same cardinality as its source. -/
theorem card_addMonoidHom_zmod_eq {m : ℕ} [NeZero m] [Fintype (G →+ ZMod m)]
    (hexp : ∀ g : G, m • g = 0) :
    Fintype.card (G →+ ZMod m) = Fintype.card G := by
  let A := Multiplicative G
  have hd : Monoid.exponent A ∣ m :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun g => hexp g.toAdd)
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) := HasEnoughRootsOfUnity.of_dvd ℂ hd
  let e := cyclicCharacterEquiv m
  let restrict : (A →* ℂˣ) ≃ (A →* rootsOfUnity m ℂ) :=
    { toFun := fun f => f.codRestrict _ fun g =>
        (mem_rootsOfUnity _ _).mpr (by rw [← map_pow, show g ^ m = 1 from hexp g.toAdd, map_one])
      invFun := fun f => (rootsOfUnity m ℂ).subtype.comp f
      left_inv := fun f => MonoidHom.ext fun _ => rfl
      right_inv := fun f => MonoidHom.ext fun _ => Subtype.ext rfl }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  calc
    _ = Nat.card (A →* ℂˣ) := Nat.card_congr
      (AddMonoidHom.toMultiplicative.trans
        (e.monoidHomCongrRightEquiv.trans restrict.symm))
    _ = Nat.card A := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ
    _ = Nat.card G := Nat.card_congr Multiplicative.toAdd

/-- The independent cyclic coordinates give an exact rank-`d` character count. -/
theorem card_addMonoidHom_zmod_pi_eq {m : ℕ} [NeZero m] (d : ℕ)
    (hexp : ∀ g : G, m • g = 0) :
    Fintype.card (G →+ (Fin d → ZMod m)) = (Fintype.card G) ^ d := by
  rw [Fintype.card_congr addMonoidHomPiEquiv, Fintype.card_fun, Fintype.card_fin,
    card_addMonoidHom_zmod_eq hexp]

/-- The two-coordinate count is the rank-two case. -/
theorem card_addMonoidHom_zmod_sq_eq {m : ℕ} [NeZero m] [Fintype (G →+ ZMod m × ZMod m)]
    (hexp : ∀ g : G, m • g = 0) :
    Fintype.card (G →+ ZMod m × ZMod m) = (Fintype.card G) ^ 2 := by
  rw [Fintype.card_congr (RingEquiv.piFinTwo (fun _ => ZMod m)).toAddEquiv.addMonoidHomCongrRightEquiv.symm]
  exact card_addMonoidHom_zmod_pi_eq 2 hexp

private instance subsingleton_zmod_zero_pi_hom {A : Type*} [Group A] [Finite A] (d : ℕ) :
    Subsingleton (A →* Multiplicative (Fin d → ZMod 0)) where
  allEq f g := by
    let : IsMulTorsionFree (Multiplicative (Fin d → ZMod 0)) :=
      inferInstanceAs (IsMulTorsionFree (Multiplicative (Fin d → ℤ)))
    apply MonoidHom.ext
    intro x
    obtain ⟨n, hn, hx⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
    have himage (χ : A →* Multiplicative (Fin d → ZMod 0)) : IsOfFinOrder (χ x) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hx, map_one]⟩
    exact (himage f).eq_one'.trans (himage g).eq_one'.symm

/-- Rank-`d` characters of a finite group form a finite type for every modulus. -/
scoped instance fintypeZmodPiMonoidHom {A : Type*} [Group A] [Fintype A] (m d : ℕ) :
    Fintype (A →* Multiplicative (Fin d → ZMod m)) := by
  classical
  cases m with
  | zero => exact Fintype.ofSubsingleton 1
  | succ m =>
      let : NeZero (m + 1) := ⟨Nat.succ_ne_zero _⟩
      exact Fintype.ofInjective (fun f => (f : A → Multiplicative (Fin d → ZMod (m + 1))))
        DFunLike.coe_injective

private def monoidHomZmodPiEquiv {A : Type*} [MulOneClass A] (m d : ℕ) :
    (A →* Multiplicative (Fin d → ZMod m)) ≃ (Fin d → (A →* Multiplicative (ZMod m))) where
  toFun f i :=
    { toFun := fun a => Multiplicative.ofAdd (f a).toAdd i
      map_one' := congrFun (congrArg Multiplicative.toAdd f.map_one) i
      map_mul' a b := congrFun (congrArg Multiplicative.toAdd (f.map_mul a b)) i }
  invFun f :=
    { toFun := fun a => Multiplicative.ofAdd (fun i => (f i a).toAdd)
      map_one' := funext fun i => (f i).map_one
      map_mul' a b := funext fun i => (f i).map_mul a b }
  left_inv _ := MonoidHom.ext fun _ => rfl
  right_inv _ := funext fun _ => MonoidHom.ext fun _ => rfl

/-- Characters of an arbitrary finite group factor through its abelianization.
Cyclic characters inject into its complex character group. -/
theorem card_monoidHom_zmod_pi_le {A : Type*} [Group A] [Fintype A] {m : ℕ}
    (d : ℕ) : Fintype.card (A →* Multiplicative (Fin d → ZMod m)) ≤ (Fintype.card A) ^ d := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [show Fintype.card (A →* Multiplicative (Fin d → ZMod 0)) = 1 from
      Fintype.card_ofSubsingleton 1]
    exact Nat.one_le_pow _ _ Fintype.card_pos
  let : NeZero m := ⟨hm⟩
  have hc : Nat.card (A →* Multiplicative (ZMod m)) ≤ Nat.card A := by
    let e := cyclicCharacterEquiv m
    let ρ := (rootsOfUnity m ℂ).subtype.comp e.toMonoidHom
    let B := Group.Abelianization A
    let : Finite B := inferInstance
    let dualEquiv := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B ℂ).some
    have hρ : Function.Injective ρ := Subtype.val_injective.comp e.injective
    calc
      _ ≤ Nat.card B := Nat.card_le_card_of_injective
        (fun f => dualEquiv (ρ.comp (Group.Abelianization.lift f))) (fun _ _ he =>
          Group.Abelianization.lift.injective (MonoidHom.ext fun x =>
            hρ (DFunLike.congr_fun (dualEquiv.injective he) x)))
      _ ≤ _ := Nat.card_le_card_of_surjective (Group.Abelianization.of : A →* B)
        QuotientGroup.mk_surjective
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (monoidHomZmodPiEquiv m d), Nat.card_fun, Nat.card_fin]
  exact Nat.pow_le_pow_left hc _

end Characters

section Degree

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Fintype G]

private def signDifference {r : ℕ} (ε₁ ε₂ : Fin r → Bool) (i : Fin r) : ℤ :=
  (if ε₁ i then 1 else 0) - (if ε₂ i then 1 else 0)

private theorem log_difference_eq_sign_sum {r : ℕ}
    (w : Fin r → ℝ) (ε₁ ε₂ : Fin r → Bool) :
    subsetSum w ε₁ - subsetSum w ε₂ = ∑ i, (signDifference ε₁ ε₂ i : ℝ) * w i := by
  rw [subsetSum, subsetSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h₁ : ε₁ i <;> cases h₂ : ε₂ i <;> simp [signDifference, h₁, h₂]

private theorem clustered_card_le {r : ℕ} (hr : 0 < r)
    (w : Fin r → ℝ) (hw : ∀ i, 0 < w i)
    (hl : ∀ i (hi : i.val + 1 < r), 2 * w ⟨i.val + 1, hi⟩ ≤ w i)
    {δtors : ℝ} (hδ : 2 * w ⟨0, hr⟩ ≤ δtors)
    {K : Type*} [Fintype K] (S : Finset (Fin r → Bool)) (κ : (Fin r → Bool) → K)
    (hGap : ∀ ε₁ ∈ S, ∀ ε₂ ∈ S, κ ε₁ = κ ε₂ →
      0 < |subsetSum w ε₁ - subsetSum w ε₂| →
      |subsetSum w ε₁ - subsetSum w ε₂| < δtors → False) :
    S.card ≤ Fintype.card K := by
  classical
  have hinj : Set.InjOn κ (S : Set (Fin r → Bool)) := by
    intro ε₁ h₁ ε₂ h₂ hk
    by_contra hne
    have hn : signDifference ε₁ ε₂ ≠ 0 := by
      intro he
      apply hne
      funext i
      have hi := congrFun he i
      cases h₁i : ε₁ i <;> cases h₂i : ε₂ i <;> simp_all [signDifference]
    have hs (i : Fin r) :
        signDifference ε₁ ε₂ i = -1 ∨ signDifference ε₁ ε₂ i = 0 ∨
          signDifference ε₁ ε₂ i = 1 := by
      cases h₁i : ε₁ i <;> cases h₂i : ε₂ i <;> simp [signDifference, h₁i, h₂i]
    have hlog := lacunary_sign_sum_bounds hr w hw hl _ hs hn
    rw [← log_difference_eq_sign_sum] at hlog
    obtain ⟨hlo, hup⟩ := hlog
    have hlast := hw ⟨r - 1, by omega⟩
    exact hGap ε₁ h₁ ε₂ h₂ hk (hlast.trans_le hlo) (by linarith only [hup, hδ, hlast])
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_univ _

/-- The open ball and the collision gap force at least `2^(r-1)` distinct
rank-`d` characters. The collision height gap is a hypothesis. -/
theorem clustered_points_exponential_division_degree_general {A : Type*} [Group A] [Fintype A]
    {r m : ℕ} (d : ℕ) (hr : 0 < r)
    (Q : LinearMap.BilinForm ℝ E) (hQ : ∀ x, 0 ≤ Q x x)
    (D : Fin r → E) {H : ℝ} (hH : 0 < H) (hD : ∀ i, Q (D i) (D i) ≤ H)
    (w : Fin r → ℝ) (hw : ∀ i, 0 < w i)
    (hl : ∀ i (hi : i.val + 1 < r), 2 * w ⟨i.val + 1, hi⟩ ≤ w i)
    {δtors : ℝ} (hδ : 2 * w ⟨0, hr⟩ ≤ δtors)
    (κ : (Fin r → Bool) → (A →* Multiplicative (Fin d → ZMod m)))
    (hGap : ∀ ε₁ ε₂, κ ε₁ = κ ε₂ →
      0 < |subsetSum w ε₁ - subsetSum w ε₂| →
      |subsetSum w ε₁ - subsetSum w ε₂| < δtors →
      2 * (r : ℝ) * H ≤
        Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂)) :
    2 ^ (r - 1) ≤ (Fintype.card A) ^ d := by
  obtain ⟨hHalf, hDist⟩ := height_open_ball_half_subset_sums Q hQ hr D hH hD
  exact hHalf.trans ((clustered_card_le hr w hw hl hδ (heightOpenBall Q D H 2) κ
    (fun ε₁ h₁ ε₂ h₂ hk hp hs => (hDist ε₁ h₁ ε₂ h₂).not_ge (hGap ε₁ ε₂ hk hp hs))).trans
    (card_monoidHom_zmod_pi_le d))

/-- The rank-two additive version uses the closed ball and a strict collision gap. -/
theorem clustered_points_exponential_division_degree {r m : ℕ} [NeZero m]
    (hr : 0 < r) (Q : LinearMap.BilinForm ℝ E) (hQ : ∀ x, 0 ≤ Q x x)
    (D : Fin r → E) {B : ℝ} (hD : ∀ i, Q (D i) (D i) ≤ B)
    (w : Fin r → ℝ) (hw : ∀ i, 0 < w i)
    (hl : ∀ i (hi : i.val + 1 < r), 2 * w ⟨i.val + 1, hi⟩ < w i)
    {δtors : ℝ} (hδ : 2 * w ⟨0, hr⟩ < δtors)
    (hexp : ∀ g : G, m • g = 0)
    (κ : (Fin r → Bool) → (G →+ ZMod m × ZMod m))
    (hGap : ∀ ε₁ ε₂, κ ε₁ = κ ε₂ →
      0 < |subsetSum w ε₁ - subsetSum w ε₂| →
      |subsetSum w ε₁ - subsetSum w ε₂| < δtors →
      2 * (r : ℝ) * B <
        Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂)) :
    2 ^ (r - 1) ≤ (Fintype.card G) ^ 2 := by
  obtain ⟨hHalf, hDist⟩ := height_ball_half_subset_sums Q hQ D hD
  have hcount := clustered_card_le hr w hw (fun i hi => (hl i hi).le) hδ.le (heightBall Q D B) κ
    (fun ε₁ h₁ ε₂ h₂ hk hp hs => (hDist ε₁ h₁ ε₂ h₂).not_gt (hGap ε₁ ε₂ hk hp hs))
  rw [card_addMonoidHom_zmod_sq_eq hexp] at hcount
  have hp : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hr]
  omega

end Degree


section Class2Central

open scoped commutatorElement

/-- **Paper 03, Corollary 2.2 (Class-2 central surjectivity):**
Let `p` be a prime, `G` a group surjecting via `π : G →* Multiplicative V` onto an `𝔽_p`-vector
space `V` with central kernel `K = π.ker` embedded via `e : K →* Multiplicative (ι → ZMod p)`.
Let `ω : ι → (V × V → ZMod p)` be the coordinate commutator forms induced by `⁅g, h⁆ ↦ e(⁅g, h⁆)`.
If `{ω_j}_{j ∈ ι}` is linearly independent over `ZMod p`, then:
1. `commutator G = π.ker` (products of commutators fill the entire central kernel `K`),
2. `Function.Surjective e` (so `K ≃* Multiplicative (ι → ZMod p)`), and
3. `Nonempty ((G ⧸ commutator G) ≃* Multiplicative V)` (so `G^ab ≅ V`). -/
theorem class2_central_surjectivity {p : ℕ} [Fact p.Prime]
    {G V ι : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V] [Fintype ι]
    (π : G →* Multiplicative V) (hπ : Function.Surjective π)
    (e : π.ker →* Multiplicative (ι → ZMod p)) (he_inj : Function.Injective e)
    (ω : ι → (V × V → ZMod p))
    (hω_comm : ∀ g h : G, ∀ (hmem : ⁅g, h⁆ ∈ π.ker) (j : ι),
      Multiplicative.toAdd (e ⟨⁅g, h⁆, hmem⟩) j =
        ω j (Multiplicative.toAdd (π g), Multiplicative.toAdd (π h)))
    (hω_indep : LinearIndependent (ZMod p) ω) :
    commutator G = π.ker ∧
      Function.Surjective e ∧
      Nonempty ((G ⧸ commutator G) ≃* Multiplicative V) := by
  classical
  -- Step 1: `commutator G ≤ π.ker` since `Multiplicative V` is commutative.
  have hcomm_mem : ∀ g h : G, ⁅g, h⁆ ∈ π.ker := by
    intro g h
    change π (g * h * g⁻¹ * h⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (π g) (π h), mul_assoc (π h), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hcomm_le : commutator G ≤ π.ker := by
    rw [commutator, Subgroup.commutator_le]
    intro g _ h _
    exact hcomm_mem g h
  -- Step 2: View the image of `commutator G` under `e` as an `AddSubgroup` and `ZMod p`-`Submodule`.
  let S_add : AddSubgroup (ι → ZMod p) :=
    { carrier := {y | ∃ c : G, ∃ hc : c ∈ commutator G,
        Multiplicative.toAdd (e ⟨c, hcomm_le hc⟩) = y}
      zero_mem' := ⟨1, Subgroup.one_mem _, by change Multiplicative.toAdd (e 1) = 0; rw [map_one, toAdd_one]⟩
      add_mem' := by
        rintro a b ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
        refine ⟨c₁ * c₂, Subgroup.mul_mem _ hc₁ hc₂, ?_⟩
        have hsub : (⟨c₁ * c₂, hcomm_le (Subgroup.mul_mem _ hc₁ hc₂)⟩ : π.ker) =
            ⟨c₁, hcomm_le hc₁⟩ * ⟨c₂, hcomm_le hc₂⟩ := rfl
        rw [hsub, map_mul, toAdd_mul]
      neg_mem' := by
        rintro a ⟨c, hc, rfl⟩
        refine ⟨c⁻¹, Subgroup.inv_mem _ hc, ?_⟩
        have hsub : (⟨c⁻¹, hcomm_le (Subgroup.inv_mem _ hc)⟩ : π.ker) =
            (⟨c, hcomm_le hc⟩ : π.ker)⁻¹ := rfl
        rw [hsub, map_inv, toAdd_inv] }
  -- Every `AddSubgroup` of a `ZMod p`-module is closed under `ZMod p`-scalar multiplication.
  let S_mod : Submodule (ZMod p) (ι → ZMod p) :=
    { S_add with
      smul_mem' := by
        intro r x hx
        have hsmul : r • x = r.val • x := by
          funext j
          simp [ZMod.natCast_zmod_val]
        rw [hsmul]
        exact S_add.nsmul_mem hx r.val }
  -- Step 3: Every evaluation vector `fun j => ω j (u, v)` lies in `S_mod`.
  have heval_mem : ∀ xy : V × V, (fun j => ω j xy) ∈ S_mod := by
    rintro ⟨u, v⟩
    obtain ⟨g, hg⟩ := hπ (Multiplicative.ofAdd u)
    obtain ⟨h, hh⟩ := hπ (Multiplicative.ofAdd v)
    refine ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h), ?_⟩
    funext j
    rw [hω_comm g h (hcomm_mem g h) j, hg, hh, toAdd_ofAdd, toAdd_ofAdd]
  -- Step 4: By Theorem 2.1 (`eval_surjective_iff_linearIndependent`), `S_mod = ⊤`.
  have hT_surj := (eval_surjective_iff_linearIndependent ω).mpr hω_indep
  have hS_top : ∀ y : ι → ZMod p, y ∈ S_mod := by
    intro y
    obtain ⟨f, hf⟩ := hT_surj y
    rw [← hf]
    change Finsupp.linearCombination (ZMod p) (fun xy j => ω j xy) f ∈ S_mod
    rw [Finsupp.linearCombination_apply]
    exact S_mod.sum_mem fun xy _ => S_mod.smul_mem (f xy) (heval_mem xy)
  -- Step 5: Deduce `Function.Surjective e`, `commutator G = π.ker`, and `G ⧸ G' ≃* Multiplicative V`.
  have he_surj_comm : ∀ y : Multiplicative (ι → ZMod p),
      ∃ c : G, ∃ hc : c ∈ commutator G, e ⟨c, hcomm_le hc⟩ = y := by
    intro y
    obtain ⟨c, hc, hce⟩ := hS_top (Multiplicative.toAdd y)
    refine ⟨c, hc, ?_⟩
    exact Multiplicative.toAdd.injective hce
  have hcomm_eq : commutator G = π.ker := by
    apply le_antisymm hcomm_le
    intro k hk
    obtain ⟨c, hc, hce⟩ := he_surj_comm (e ⟨k, hk⟩)
    have hck : (⟨c, hcomm_le hc⟩ : π.ker) = ⟨k, hk⟩ := he_inj hce
    have hck' : c = k := congrArg Subtype.val hck
    exact hck' ▸ hc
  have he_surj : Function.Surjective e := by
    intro y
    obtain ⟨c, hc, hce⟩ := he_surj_comm y
    exact ⟨⟨c, hcomm_le hc⟩, hce⟩
  have hab : Nonempty ((G ⧸ commutator G) ≃* Multiplicative V) := by
    refine ⟨(QuotientGroup.quotientMulEquivOfEq hcomm_eq).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ)⟩
  exact ⟨hcomm_eq, he_surj, hab⟩

end Class2Central

section DivisibilityCeiling

/-- **Paper 03, Section 4.1 (Exact arithmetic divisibility-descent ceiling):**
Given a quadratic canonical height form `Q ≥ 0` on `E`, points `D_1, ..., D_r` with `Q(D_i) ≤ R`,
lacunary projections `w` below `δ_tors / 2`, a prime/base `p ≥ 2`, uniform height gap `c_h > 0`,
and bounded divisibility-descent loss `c : ℕ`: setting the exact ceiling
`n := c + ⌈(1/2) * log_p(2 * r * R / c_h)⌉` satisfies `p^(2 * (n - c)) * c_h ≥ 2 * r * R` with
no endpoint slack lost, and forces `2^(r - 1) ≤ |G_n|^(2 * g)` (hence
`2^((r - 1) / (2 * g)) ≤ |G_n|`) under the three arithmetic interface hypotheses of Section 4.1. -/
theorem abelian_variety_ceiling_degree_bound {E A : Type*} [AddCommGroup E] [Module ℝ E]
    [Group A] [Fintype A]
    {r g c p : ℕ} (hr : 0 < r) (hg : 0 < g) (hp : 2 ≤ p)
    {R c_h : ℝ} (hR : 0 < R) (hch : 0 < c_h)
    (Q : LinearMap.BilinForm ℝ E) (hQ : ∀ x, 0 ≤ Q x x)
    (D : Fin r → E) (hD : ∀ i, Q (D i) (D i) ≤ R)
    (w : Fin r → ℝ) (hw : ∀ i, 0 < w i)
    (hl : ∀ i (hi : i.val + 1 < r), 2 * w ⟨i.val + 1, hi⟩ ≤ w i)
    {δtors : ℝ} (hδ : 2 * w ⟨0, hr⟩ ≤ δtors)
    (κ : (Fin r → Bool) →
      (A →* Multiplicative (Fin (2 * g) →
        ZMod (p ^ (c + Nat.ceil ((1 / 2 : ℝ) * Real.logb (p : ℝ) (2 * (r : ℝ) * R / c_h)))))))
    (hDescent : ∀ ε₁ ε₂, κ ε₁ = κ ε₂ →
      0 < |subsetSum w ε₁ - subsetSum w ε₂| →
      |subsetSum w ε₁ - subsetSum w ε₂| < δtors →
      ∃ Y : E, c_h ≤ Q Y Y ∧
        (p : ℝ) ^ (2 * Nat.ceil ((1 / 2 : ℝ) * Real.logb (p : ℝ) (2 * (r : ℝ) * R / c_h))) *
            Q Y Y ≤
          Q (subsetSum D ε₁ - subsetSum D ε₂) (subsetSum D ε₁ - subsetSum D ε₂)) :
    let m := Nat.ceil ((1 / 2 : ℝ) * Real.logb (p : ℝ) (2 * (r : ℝ) * R / c_h))
    2 * (r : ℝ) * R ≤ (p : ℝ) ^ (2 * m) * c_h ∧
      2 ^ (r - 1) ≤ (Fintype.card A) ^ (2 * g) ∧
      (2 : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (2 * g : ℝ)) ≤ (Fintype.card A : ℝ) := by
  intro m
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hratio_pos : 0 < 2 * (r : ℝ) * R / c_h := by positivity
  -- Exact ceiling inequality: `2 * r * R ≤ p^(2 * m) * c_h`.
  have hceil : (1 / 2 : ℝ) * Real.logb (p : ℝ) (2 * (r : ℝ) * R / c_h) ≤ (m : ℝ) :=
    Nat.le_ceil _
  have h2m_ge : Real.logb (p : ℝ) (2 * (r : ℝ) * R / c_h) ≤ (2 * m : ℕ) := by
    push_cast; linarith
  have hpow_ge : 2 * (r : ℝ) * R / c_h ≤ (p : ℝ) ^ (2 * m) := by
    have hrpow : 2 * (r : ℝ) * R / c_h ≤ (p : ℝ) ^ ((2 * m : ℕ) : ℝ) :=
      (Real.logb_le_iff_le_rpow hp1 hratio_pos).mp h2m_ge
    rwa [Real.rpow_natCast] at hrpow
  have hgap_const : 2 * (r : ℝ) * R ≤ (p : ℝ) ^ (2 * m) * c_h :=
    (div_le_iff₀ hch).mp hpow_ge
  -- Feed into Theorem 3.3 (`clustered_points_exponential_division_degree_general`).
  have hdeg_nat : 2 ^ (r - 1) ≤ (Fintype.card A) ^ (2 * g) := by
    refine clustered_points_exponential_division_degree_general (2 * g) hr Q hQ D hR hD w hw hl hδ κ ?_
    intro ε₁ ε₂ hκ hpos hlt
    obtain ⟨Y, hYch, hYdiv⟩ := hDescent ε₁ ε₂ hκ hpos hlt
    have hmul : (p : ℝ) ^ (2 * m) * c_h ≤ (p : ℝ) ^ (2 * m) * Q Y Y :=
      mul_le_mul_of_nonneg_left hYch (by positivity)
    exact hgap_const.trans (hmul.trans hYdiv)
  -- Convert `2^(r - 1) ≤ |A|^(2 * g)` into the real root form `2^((r - 1)/(2 * g)) ≤ |A|`.
  have hdeg_real : (2 : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (2 * g : ℝ)) ≤ (Fintype.card A : ℝ) := by
    have h2g_pos : (0 : ℝ) < (2 * g : ℝ) := by positivity
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
    have hnat_r : ((2 : ℝ) ^ (r - 1)) ≤ (Fintype.card A : ℝ) ^ (2 * g) := by exact_mod_cast hdeg_nat
    have hrpow_le : ((2 : ℝ) ^ (r - 1)) ^ (1 / (2 * g : ℝ)) ≤
        ((Fintype.card A : ℝ) ^ (2 * g)) ^ (1 / (2 * g : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hnat_r (by positivity)
    have hL : ((2 : ℝ) ^ (r - 1)) ^ (1 / (2 * g : ℝ)) = (2 : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (2 * g : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (r - 1), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      ring_nf
    have hR' : ((Fintype.card A : ℝ) ^ (2 * g)) ^ (1 / (2 * g : ℝ)) = (Fintype.card A : ℝ) := by
      rw [← Real.rpow_natCast (Fintype.card A : ℝ) (2 * g), ← Real.rpow_mul hcard_nn]
      have hne : (2 * g : ℝ) ≠ 0 := h2g_pos.ne'
      have hexp : ((2 * g : ℕ) : ℝ) * (1 / (2 * g : ℝ)) = 1 := by push_cast; field_simp [hne]
      rw [hexp, Real.rpow_one]
    rwa [hL, hR'] at hrpow_le
  exact ⟨hgap_const, hdeg_nat, hdeg_real⟩

end DivisibilityCeiling

end

end DleenMath.DivisionTowerBook
