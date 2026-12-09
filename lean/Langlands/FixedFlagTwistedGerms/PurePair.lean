import Langlands.FixedFlagTwistedGerms.PartitionChecks

/-!
# Pure-pair bi-torsor singleton (Theorem B)

Formalization of Theorem B (`th:pair`) of Paper 33.

**Proved unconditionally (combinatorics).**  For an Arthur partition `p = pA(ξ)` with
transpose `λ = p^t`:

* the Arthur partition of the standard lift of a pure pair is `p ∪ p` (even degree) or
  `p ∪ p ∪ [1]` (odd degree), and its transpose is `2λ`, resp. `2λ + [1]`
  (`pairTranspose_even`, `pairTranspose_odd`);
* the Lusztig–Spaltenstein rule for the Levi `GL_r × H_0` (row sum `2λ + μ`, then
  collapse) gives `2λ` on the pinned symplectic stabilizer and `(2λ + [1])_B` on the
  pinned odd orthogonal stabilizer; `2λ` is its own `C`-collapse (`pinned_symplectic`);
* hence the induced partition equals `(pA(Std ψ)^t)_{G^θ}` in each row of the pinned
  table (`induced_eq_collapse_transpose`).

**Proved unconditionally (determinant obstruction).**  `det(ξ ⊕ ξ^∨) = 1` in any
commutative group of characters (`det_pair_trivial`), so a full-degree pure pair cannot
be the standard lift of a quasi-split nonsplit even orthogonal source with nontrivial
discriminant character (`no_full_degree_pure_pair`).

**Hypotheses (not formalized).**  The structure `PurePairGermData` packages the
representation-theoretic inputs of `3: Tadić irreducibility (the bi-torsor extension is a
nonzero multiple of the flip extension), Liu–Shahidi's `GL` wavefront `λ`,
Mœglin–Waldspurger positivity of the maximal coefficients, Theorem A at the pinned point,
and the Ciubotaru–Kim induction of nilpotent orbital measures.  From these, the
wavefront set is the singleton (`wavefront_singleton`).
-/

namespace FixedFlagTwistedGerms

/-! ## Pure pairs and their Arthur partitions -/

/-- Source groups in the pinned table of Liu–Shahidi `1. -/
inductive Source
  | symplectic       -- `Sp_{2n}`, standard lift `GL_{2n+1}`, stabilizer split `SO_{2n+1}`
  | splitOddOrth     -- split `SO_{2n+1}`, standard lift `GL_{2n}`, stabilizer `Sp_{2n}`
  | splitEvenOrth    -- split `SO_{2n}`, standard lift `GL_{2n}`, stabilizer `Sp_{2n}`
  deriving DecidableEq, Repr

/-- Odd standard degree. -/
def Source.oddDegree : Source → Bool
  | .symplectic => true
  | _ => false

/-- The type of the pinned stabilizer `G^θ`. -/
def Source.stabilizerKind : Source → Kind
  | .symplectic => .B
  | _ => .C

/-- The Arthur partition of the standard lift of the pure pair `ξ ⊕ ξ^∨` (even degree)
or `ξ ⊕ 1 ⊕ ξ^∨` (odd degree), given `pA(ξ) = p`: multiset union. -/
def pairArthur (S : Source) (p : List ℕ) : List ℕ :=
  if S.oddDegree then p ++ p ++ [1] else p ++ p

/-- The Lusztig–Spaltenstein row sum `2λ + μ` for the Levi `GL_r × H_0`: `μ = [1]` for a
trivial one-dimensional orthogonal block and `μ = ∅` for a missing block. -/
def lsRowSum (S : Source) (lam : List ℕ) : List ℕ :=
  if S.oddDegree then addRows (double lam) [1] else double lam

theorem pairTranspose_even (p : List ℕ) :
    partTranspose (pairArthur .splitOddOrth p) = double (partTranspose p) ∧
      partTranspose (pairArthur .splitEvenOrth p) = double (partTranspose p) := by
  simp [pairArthur, Source.oddDegree, partTranspose_pair_even]

theorem pairTranspose_odd (p : List ℕ) :
    partTranspose (pairArthur .symplectic p) = addRows (double (partTranspose p)) [1] := by
  simp only [pairArthur, Source.oddDegree, ite_true]
  exact partTranspose_pair_odd p

/-- **The ordinary transpose of the standard lift is the Lusztig–Spaltenstein row sum.** -/
theorem transpose_pairArthur (S : Source) (p : List ℕ) :
    partTranspose (pairArthur S p) = lsRowSum S (partTranspose p) := by
  cases S
  · exact pairTranspose_odd p
  · exact (pairTranspose_even p).1
  · exact (pairTranspose_even p).2

/-- On the pinned symplectic stabilizer the row sum `2λ` is already symplectic. -/
theorem pinned_symplectic (p : List ℕ) :
    IsCollapse .C (lsRowSum .splitOddOrth (partTranspose p)) (double (partTranspose p)) ∧
      IsCollapse .C (lsRowSum .splitEvenOrth (partTranspose p)) (double (partTranspose p)) := by
  simp only [lsRowSum, Source.oddDegree, Bool.false_eq_true, ite_false]
  exact ⟨isCollapse_double_C p, isCollapse_double_C p⟩

/-- **Induced orbit = collapse of the transpose (all pinned rows).**  The induced orbit
partition `(2λ + μ)_{G^θ}` coincides with `(pA(Std ψ)^t)_{G^θ}`. -/
theorem induced_eq_collapse_transpose (S : Source) (p ν : List ℕ) :
    IsCollapse S.stabilizerKind (lsRowSum S (partTranspose p)) ν ↔
      IsCollapse S.stabilizerKind (partTranspose (pairArthur S p)) ν := by
  rw [transpose_pairArthur]

/-- The explicit right-hand side of Theorem B in each row of the pinned table. -/
theorem pinned_table (p : List ℕ) :
    IsCollapse .C (partTranspose (pairArthur .splitOddOrth p)) (double (partTranspose p)) ∧
      IsCollapse .C (partTranspose (pairArthur .splitEvenOrth p)) (double (partTranspose p)) ∧
      (∀ ν, IsCollapse .B (partTranspose (pairArthur .symplectic p)) ν ↔
        IsCollapse .B (addRows (double (partTranspose p)) [1]) ν) := by
  refine ⟨?_, ?_, fun ν => by rw [pairTranspose_odd]⟩
  · rw [(pairTranspose_even p).1]; exact isCollapse_double_C p
  · rw [(pairTranspose_even p).2]; exact isCollapse_double_C p

/-- Through `GL_15` the type-`B` collapse in the symplectic row exists (kernel check). -/
theorem symplectic_row_collapse_exists {p : List ℕ} (hp : isPartition p = true)
    (hsize : p.sum ≤ 7) : ∃ ν, IsCollapse .B (partTranspose (pairArthur .symplectic p)) ν := by
  rw [pairTranspose_odd]
  exact (odd_pair_collapse_exists hp hsize).2

/-! ## The wavefront singleton from the germ inputs -/

/-- Representation-theoretic inputs for Theorem B at the pinned chart, for one admissible
pure pair with `pA(ξ) = p`.  `Orbit` is the set of rational nilpotent orbits of `G^θ`,
`part` their geometric partitions and `coeff` the coefficients `c_O` of the bi-torsor
representation.  The fields are the deep results cited in `3 of the paper. -/
structure PurePairGermData (Orbit : Type*) where
  source : Source
  arthur : List ℕ
  part : Orbit → List ℕ
  coeff : Orbit → ℝ
  /-- The Lusztig–Spaltenstein induced partition. -/
  induced : List ℕ
  /-- Lusztig–Spaltenstein: the induced orbit has partition `(2λ + μ)_{G^θ}`. -/
  induced_is_collapse :
    IsCollapse source.stabilizerKind (lsRowSum source (partTranspose arthur)) induced
  /-- Mœglin–Waldspurger + Ciubotaru–Kim + positivity: some rational orbit with the
  induced partition has a nonzero coefficient. -/
  induced_occurs : ∃ O, part O = induced ∧ coeff O ≠ 0
  /-- Closure: every orbit with nonzero coefficient is dominated by the induced orbit. -/
  dominated : ∀ O, coeff O ≠ 0 → dominates induced (part O) = true
  /-- Partitions of rational orbits are partitions of the same size. -/
  part_isPartition : ∀ O, isPartition (part O) = true
  part_sum : ∀ O, (part O).sum = induced.sum

namespace PurePairGermData

variable {Orbit : Type*}

/-- `𝔭^m`: the dominance-maximal partitions of orbits with nonzero coefficient. -/
def wavefront (D : PurePairGermData Orbit) : Set (List ℕ) :=
  {μ | (∃ O, D.part O = μ ∧ D.coeff O ≠ 0) ∧
    ∀ O, D.coeff O ≠ 0 → dominates (D.part O) μ = true → D.part O = μ}

/-- **Theorem B, conditional on the germ inputs.**  The wavefront set is the singleton
`{(pA(Std ψ)^t)_{G^θ}}`. -/
theorem wavefront_singleton (D : PurePairGermData Orbit) :
    D.wavefront = {D.induced} ∧
      IsCollapse D.source.stabilizerKind (partTranspose (pairArthur D.source D.arthur)) D.induced := by
  refine ⟨?_, by rw [transpose_pairArthur]; exact D.induced_is_collapse⟩
  ext μ
  simp only [wavefront, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨O, rfl, hO⟩, hmax⟩
    obtain ⟨O', hO', hc'⟩ := D.induced_occurs
    have h1 := D.dominated O hO
    have := hmax O' hc' (by rw [hO']; exact h1)
    rw [← this, hO']
  · rintro rfl
    refine ⟨D.induced_occurs, ?_⟩
    intro O hO hdom
    exact dominates_antisymm (D.part_isPartition O) (D.induced_is_collapse.1)
      (by rw [D.part_sum]) hdom (D.dominated O hO)

end PurePairGermData

/-! ## The determinant obstruction -/

/-- The determinant of `ξ ⊕ ξ^∨` is trivial: `det ξ · (det ξ)^{-1} = 1` in the group of
characters. -/
theorem det_pair_trivial {G : Type*} [CommGroup G] (detXi : G) : detXi * detXi⁻¹ = 1 :=
  mul_inv_cancel detXi

/-- **No full-degree pure pair for a nonsplit quasi-split even orthogonal source.**  If
the standard lift of `SO_{2n}^α` has determinant the nontrivial discriminant character
`χ_α`, it is not of the form `ξ ⊕ ξ^∨`. -/
theorem no_full_degree_pure_pair {G : Type*} [CommGroup G] (chi : G) (hchi : chi ≠ 1)
    (detXi : G) (hlift : chi = detXi * detXi⁻¹) : False :=
  hchi (by rw [hlift, det_pair_trivial])

/-- The Witt index of the nonsplit `SO_{2n}^α` point is `n - 1 < n`, so by Theorem A
the `r = n` maximal-plane germ vanishes: there is no rational isotropic `n`-plane.
Abstractly: a subspace of dimension greater than the Witt index is not totally
isotropic. -/
theorem no_maximal_plane_of_witt_index {n wittIndex : ℕ} (hw : wittIndex = n - 1) (hn : 0 < n)
    (isoDims : Set ℕ) (hbound : ∀ r ∈ isoDims, r ≤ wittIndex) : n ∉ isoDims := by
  intro hmem
  have := hbound n hmem
  omega

end FixedFlagTwistedGerms

