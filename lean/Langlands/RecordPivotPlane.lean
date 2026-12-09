import Langlands.CrossingDihedralPoint
import Langlands.RecordPivotDegree

/-!
# Independent marked planes in the common receiver representation

The actual Kummer automorphisms rotate one of the independent radicals
and fix all the others. On the supplied rational representation, subtracting
the average over such a rotation projects onto its trace-zero plane and kills
the other marked planes and the base subspace. Thus the planes contribute
their full dimension even modulo the base.

`MarkedMWData` keeps the arithmetic input explicit: the common rationalized
Mordell--Weil representation, the image of base points, and the individual
marked vectors with their nonzero, field of definition, and trace properties.
The module does not construct that representation or prove those properties
for the receiver points. The Studnia implication
`CrossingDihedralPoint.NonvanishingExcludesStandardPlane`, the analytic
normalization, and the root-number and functional-equation inputs are
separate from this rank calculation.
-/

namespace Langlands.RecordPivotPlane

noncomputable section

open CrossingDihedralPoint RadicalField RecordPivotDegree SeamPrivateRotation

section LinearAlgebra

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The complementary operator to the average over a cubic rotation. -/
private def traceComplement (T : Module.End ℚ V) : Module.End ℚ V :=
  (1 / 3 : ℚ) • ((2 : ℚ) • LinearMap.id - T - T.comp T)

private theorem traceComplement_fixed (T : Module.End ℚ V) (x : V) (hx : T x = x) :
    traceComplement T x = 0 := by
  simp only [traceComplement, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hx]
  module

private theorem traceComplement_trace_zero (T : Module.End ℚ V) (x : V)
    (hx : x + T x + T (T x) = 0) : traceComplement T x = x := by
  simp only [traceComplement, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, rotation_second_column T x hx]
  module

/-- The two vectors of the literal marked plane in the supplied representation. -/
def orbitVectors (T : ι → Module.End ℚ V) (q : ι → V) (i : ι) : Fin 2 → V :=
  ![q i, T i (q i)]

private theorem independent_of_projectors {κ W : Type*} [AddCommGroup W] [Module ℚ W]
    (v : ι → κ → W) (p : ι → Module.End ℚ W)
    (hind : ∀ i, LinearIndependent ℚ (v i)) (hself : ∀ i k, p i (v i k) = v i k)
    (hkill : ∀ i j, i ≠ j → ∀ k, p i (v j k) = 0) :
    LinearIndependent ℚ (fun b : Σ _ : ι, κ => v b.1 b.2) := by
  apply linearIndependent_iUnion_finite hind
  intro i t _ hi
  refine Submodule.disjoint_def.mpr ?_
  intro x hx ht
  have hleft : Submodule.span ℚ (Set.range (v i)) ≤ (p i).eqLocus LinearMap.id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact LinearMap.mem_eqLocus.mpr (hself i k)
  have hright : (⨆ j ∈ t, Submodule.span ℚ (Set.range (v j))) ≤ (p i).ker := by
    refine iSup₂_le fun j hj => Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill i j (fun e => hi (e.symm ▸ hj)) k)
  exact (LinearMap.mem_eqLocus.mp (hleft hx)).symm.trans (LinearMap.mem_ker.mp (hright ht))

/-- Separating rotations give a direct sum of the marked planes, also in the
quotient by a supplied fixed subspace. -/
theorem independent_orbitVectors_mod_base (B : Submodule ℚ V)
    (T : ι → Module.End ℚ V) (q : ι → V) (hq : ∀ i, q i ≠ 0)
    (htrace : ∀ i, q i + T i (q i) + T i (T i (q i)) = 0)
    (hfix : ∀ i j, i ≠ j → ∀ k, T i (orbitVectors T q j k) = orbitVectors T q j k)
    (hB : ∀ i x, x ∈ B → T i x = x) :
    LinearIndependent ℚ (fun b : Σ _ : ι, Fin 2 => B.mkQ (orbitVectors T q b.1 b.2)) := by
  let P (i : ι) := traceComplement (T i)
  have hself (i : ι) (k : Fin 2) : P i (orbitVectors T q i k) = orbitVectors T q i k := by
    fin_cases k
    · exact traceComplement_trace_zero (T i) (q i) (htrace i)
    · apply traceComplement_trace_zero
      change T i (q i) + T i (T i (q i)) + T i (T i (T i (q i))) = 0
      simpa only [map_add, map_zero] using congrArg (T i) (htrace i)
  have hkill (i j : ι) (hij : i ≠ j) (k : Fin 2) : P i (orbitVectors T q j k) = 0 :=
    traceComplement_fixed _ _ (hfix i j hij k)
  have hkillB (i : ι) : B ≤ (P i).ker := fun x hx =>
    LinearMap.mem_ker.mpr (traceComplement_fixed _ x (hB i x hx))
  let project (i : ι) : Module.End ℚ (V ⧸ B) := B.mkQ.comp (B.liftQ (P i) (hkillB i))
  have hproject (i : ι) (x : V) : project i (B.mkQ x) = B.mkQ (P i x) := rfl
  have hind (i : ι) : LinearIndependent ℚ (fun k => B.mkQ (orbitVectors T q i k)) := by
    have hi : LinearIndependent ℚ (orbitVectors T q i) :=
      trace_zero_independent (T i) (q i) (hq i) (htrace i)
    apply hi.map (f := B.mkQ)
    rw [Submodule.ker_mkQ, Submodule.disjoint_def]
    intro x hx hxB
    have hle : Submodule.span ℚ (Set.range (orbitVectors T q i)) ≤
        (P i).eqLocus LinearMap.id := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_eqLocus.mpr (hself i k)
    exact (LinearMap.mem_eqLocus.mp (hle hx)).symm.trans (LinearMap.mem_ker.mp (hkillB i hxB))
  apply independent_of_projectors _ project hind
  · intro i k
    rw [hproject, hself]
  · intro i j hij k
    rw [hproject, hkill i j hij, map_zero]

end LinearAlgebra

section Kummer

variable {ι : Type*} [Fintype ι]

/-- Each independent radicand admits a private automorphism, even when its
valuation pivot vanishes only on the later columns. -/
theorem exists_private_rotations (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hind : LinearIndependent (ZMod 3) (fun i => valuationColumn (a i))) :
    ∃ σ : ι → FullGaloisGroup,
      (∀ i, σ i (generator (a i)) = zeta * generator (a i)) ∧
      ∀ i j, i ≠ j → σ i (generator (a j)) = generator (a j) := by
  classical
  choose σ hσ using fun i : ι => exists_rotation_of_cube_relations_trivial a ha
    (fun c => coeff_eq_zero_of_base_cube a ha hind c) (fun j => if i = j then 1 else 0)
  refine ⟨σ, ?_, ?_⟩
  · intro i
    have hi := hσ i i
    rw [if_pos (show i = i from rfl), ZMod.val_one'' (by decide : (3 : ℕ) ≠ 1), pow_one] at hi
    exact hi
  · intro i j hij
    simpa only [if_neg hij, ZMod.val_zero, pow_zero, one_mul] using hσ i j

/-- The complex character of the actual action on a chosen rational cube root. -/
def receiverCharacter (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) (i : ι) :
    AddChar (Additive FullGaloisGroup) ℂ :=
  BrauerSpectrumSupport.radicalCharacter fullAction (a i) (ha i)

/-- Every marked cubic line supplies two different nontrivial characters,
and the unordered pairs of characters of different lines are disjoint. -/
theorem receiverCharacter_pairs_disjoint (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hind : LinearIndependent (ZMod 3) (fun i => valuationColumn (a i))) :
    (∀ i, receiverCharacter a ha i ≠ 0 ∧ receiverCharacter a ha i ≠ -receiverCharacter a ha i) ∧
      ∀ i j, i ≠ j →
        Disjoint ({receiverCharacter a ha i, -receiverCharacter a ha i} : Set _)
          {receiverCharacter a ha j, -receiverCharacter a ha j} := by
  obtain ⟨σ, hself, hother⟩ := exists_private_rotations a ha hind
  let χ := receiverCharacter a ha
  let g (i : ι) : Additive FullGaloisGroup := Additive.ofMul (σ i)
  have hne (i : ι) : χ i (g i) ≠ 1 := by
    intro h
    have hf := (BrauerSpectrumSupport.radicalCharacter_eq_one_iff fullAction
      (a i) (ha i) (g i)).mp h
    change σ i (generator (a i)) = generator (a i) at hf
    rw [hself i] at hf
    have hz : zeta = 1 := mul_right_cancel₀ (BrauerSpectrumSupport.generator_ne_zero (ha i))
      (hf.trans (one_mul _).symm)
    exact zeta_primitive.ne_one (by decide) hz
  have hfix (i j : ι) (hij : i ≠ j) : χ j (g i) = 1 :=
    (BrauerSpectrumSupport.radicalCharacter_eq_one_iff fullAction
      (a j) (ha j) (g i)).mpr (hother i j hij)
  change (∀ i, χ i ≠ 0 ∧ χ i ≠ -χ i) ∧
    ∀ i j, i ≠ j → Disjoint ({χ i, -χ i} : Set _) {χ j, -χ j}
  constructor
  · intro i
    refine ⟨AddChar.ne_zero_iff.mpr ⟨g i, hne i⟩, ?_⟩
    intro he
    have hv := DFunLike.congr_fun he (g i)
    rw [AddChar.neg_apply'] at hv
    have hc : χ i (g i) ^ 3 = 1 :=
      BrauerSpectrumSupport.radicalCharacter_cube fullAction (a i) (ha i) (g i)
    have hv0 : χ i (g i) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hc
      exact zero_ne_one hc
    have ht : χ i (g i) ^ 2 = 1 := by
      calc
        _ = χ i (g i) * (χ i (g i))⁻¹ := by
          rw [pow_two]
          exact congrArg (fun x => χ i (g i) * x) hv
        _ = 1 := mul_inv_cancel₀ hv0
    apply hne i
    calc
      χ i (g i) = χ i (g i) ^ 2 * χ i (g i) := by rw [ht, one_mul]
      _ = χ i (g i) ^ 3 := (pow_succ _ 2).symm
      _ = 1 := hc
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro ψ hψi hψj
    have hni : ψ (g i) ≠ 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψi
      rcases hψi with rfl | rfl
      · exact hne i
      · intro h
        rw [AddChar.neg_apply'] at h
        apply hne i
        have hi := congrArg (fun z : ℂ => z⁻¹) h
        rw [inv_inv, inv_one] at hi
        exact hi
    apply hni
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hψj
    rcases hψj with rfl | rfl
    · exact hfix i j hij
    · rw [AddChar.neg_apply', hfix i j hij, inv_one]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Geometric and arithmetic realization of the marks in a single supplied
rationalized Mordell--Weil representation. `B` is the image of the base
points; the action can be obtained by restricting the literal automorphisms
to the common finite field. -/
structure MarkedMWData (a : ι → ℚ) (ρ : FullGaloisGroup →* Module.End ℚ V)
    (B : Submodule ℚ V) (q : ι → V) : Prop where
  point_ne_zero : ∀ i, q i ≠ 0
  point_fixed : ∀ g i, g (generator (a i)) = generator (a i) → ρ g (q i) = q i
  trace_zero : ∀ g i, g (generator (a i)) = zeta * generator (a i) →
    q i + ρ g (q i) + ρ g (ρ g (q i)) = 0
  base_fixed : ∀ g x, x ∈ B → ρ g x = x

/-- The actual Kummer rotations assemble the trace-zero planes independently
modulo the image of the base points. -/
theorem independent_marked_planes_mod_base (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hind : LinearIndependent (ZMod 3) (fun i => valuationColumn (a i)))
    (ρ : FullGaloisGroup →* Module.End ℚ V) (B : Submodule ℚ V) (q : ι → V)
    (hdata : MarkedMWData a ρ B q) :
    ∃ σ : ι → FullGaloisGroup,
      (∀ i, σ i (generator (a i)) = zeta * generator (a i)) ∧
      LinearIndependent ℚ (fun b : Σ _ : ι, Fin 2 =>
        B.mkQ (orbitVectors (fun i => ρ (σ i)) q b.1 b.2)) := by
  obtain ⟨σ, hself, hother⟩ := exists_private_rotations a ha hind
  refine ⟨σ, hself, ?_⟩
  apply independent_orbitVectors_mod_base B _ q hdata.point_ne_zero
    (fun i => hdata.trace_zero (σ i) i (hself i))
  · intro i j hij k
    have hj := hdata.point_fixed (σ i) j (hother i j hij)
    fin_cases k
    · exact hj
    · change ρ (σ i) (ρ (σ j) (q j)) = ρ (σ j) (q j)
      calc
        _ = ρ (σ i * σ j) (q j) := by rw [map_mul, Module.End.mul_apply]
        _ = ρ (σ j * σ i) (q j) := by rw [mul_comm (σ i) (σ j)]
        _ = _ := by rw [map_mul, Module.End.mul_apply, hj]
  · exact fun i => hdata.base_fixed (σ i)

theorem two_mul_card_le_marked_rank_gain [FiniteDimensional ℚ V]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hind : LinearIndependent (ZMod 3) (fun i => valuationColumn (a i)))
    (ρ : FullGaloisGroup →* Module.End ℚ V) (B : Submodule ℚ V) (q : ι → V)
    (hdata : MarkedMWData a ρ B q) :
    2 * Fintype.card ι ≤ Module.finrank ℚ (V ⧸ B) := by
  obtain ⟨_, _, hplanes⟩ := independent_marked_planes_mod_base a ha hind ρ B q hdata
  have h := hplanes.fintype_card_le_finrank
  rwa [Fintype.card_congr (Equiv.sigmaEquivProd ι (Fin 2)), Fintype.card_prod,
    Fintype.card_fin, Nat.mul_comm] at h

end Kummer

open RecordPivotPath RecordPivotPrivate

/-- A common rationalized Mordell--Weil realization of the two marked vectors
per retained record pair yields rank gain at least four per pair. -/
theorem paired_marked_rank_gain {h u : ℕ} (hu : 0 < u) (P : Finset ℕ)
    (hpairs : ∀ i ∈ P, ∃ j, IsDyadicPair h u i j)
    (hprivate : ∀ i ∈ P,
      HasPrivatePrime h (state h u (i - 2)) ∧ HasPrivatePrime h (state h u (i - 1)))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : FullGaloisGroup →* Module.End ℚ V) (B : Submodule ℚ V) (q : P × Fin 2 → V)
    (hdata : MarkedMWData (pairedReceiverRadicand h u P) ρ B q) :
    4 * P.card ≤ Module.finrank ℚ (V ⧸ B) := by
  obtain ⟨ha, hind⟩ := pairedReceiverRadicands_independent hu P hpairs hprivate
  have h := two_mul_card_le_marked_rank_gain (pairedReceiverRadicand h u P) ha hind ρ B q hdata
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h
  calc
    4 * P.card = 2 * (P.card * 2) := by ring
    _ ≤ _ := h

end

end Langlands.RecordPivotPlane
