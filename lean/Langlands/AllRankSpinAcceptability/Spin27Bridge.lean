import Langlands.AllRankSpinAcceptability.Fiber
import Langlands.DyadicSpinAcceptability.Polynomial
import Langlands.DyadicSpinAcceptability.Spin8

/-!
# Bridge between the conjugacy notions of Papers 27 and 34

Paper 27 uses two formulations of elementwise and global conjugacy of morphisms
`r s : Γ →* G`:

* `DyadicSpinAcceptability.Structure.LocallyConjugate` / `GloballyConjugate`
  (`b * r g = s g * b`, used for the stability and type theorems), and
* `DyadicSpinAcceptability.Spin8.LocallyConjugate` / `GloballyConjugate`
  (`IsConj` and `u * r x * u⁻¹ = s x`, used for the partner quotient).

Paper 34 phrases partners through the fiber of an equivariant map `f : X → Y`
(`AllRankSpinAcceptability.fiberEquiv`).  This file shows:

* the two Paper 27 formulations agree (`locallyConjugate_iff`, `globallyConjugate_iff`);
* `Structure.Unacceptable r` holds iff the fiber of `Spin8.forgetGlobal` over the local class
  of `r` contains a global class other than that of `r` (`unacceptable_iff_fiber`);
* for a Paper 27 `PartnerClassification`, Paper 34's `fiberEquiv` applies to
  `forgetGlobal`.  Paper 34's `localPairs` / `globalPairs` are Paper 27's `L(r)` / `D(r)`
  (`mem_localPairs_iff`, `mem_globalPairs_iff`), and unacceptability is nontriviality of
  `L(r)/D(r)` (`unacceptable_iff_nontrivial_quotient`).
-/

namespace AllRankSpinAcceptability.Spin27Bridge

open DyadicSpinAcceptability

variable {Γ G : Type*} [Group Γ] [Group G]

theorem locallyConjugate_iff (r s : Γ →* G) :
    Structure.LocallyConjugate r s ↔ Spin8.LocallyConjugate r s := by
  refine forall_congr' fun g => ?_
  rw [isConj_iff]
  refine exists_congr fun b => ?_
  rw [mul_inv_eq_iff_eq_mul]

theorem globallyConjugate_iff (r s : Γ →* G) :
    Structure.GloballyConjugate r s ↔ Spin8.GloballyConjugate r s := by
  refine exists_congr fun b => forall_congr' fun g => ?_
  rw [mul_inv_eq_iff_eq_mul]

/-- Unacceptability in the `Spin8` formulation. -/
theorem unacceptable_iff (r : Γ →* G) :
    Structure.Unacceptable r ↔
      ∃ s : Γ →* G, Spin8.LocallyConjugate r s ∧ ¬ Spin8.GloballyConjugate r s := by
  simp only [Structure.Unacceptable, locallyConjugate_iff, globallyConjugate_iff]

/-- **Unacceptability is a nontrivial fiber.** `r` is unacceptable iff the fiber of
`forgetGlobal` over its local class has a global class other than that of `r`. -/
theorem unacceptable_iff_fiber (r : Γ →* G) :
    Structure.Unacceptable r ↔
      ∃ x : {x : Spin8.GlobalClasses Γ G //
          Spin8.forgetGlobal x = Spin8.forgetGlobal (Quotient.mk _ r)},
        x.val ≠ Quotient.mk _ r := by
  rw [unacceptable_iff]
  constructor
  · rintro ⟨s, hl, hg⟩
    refine ⟨⟨Quotient.mk _ s, ?_⟩, fun h => hg ?_⟩
    · exact Quotient.sound ((Spin8.localSetoid Γ G).iseqv.symm hl)
    · exact (Spin8.globalSetoid Γ G).iseqv.symm (Quotient.exact h)
  · rintro ⟨⟨x, hx⟩, hne⟩
    induction x using Quotient.inductionOn with
    | _ s =>
      refine ⟨s, (Spin8.localSetoid Γ G).iseqv.symm (Quotient.exact hx), fun h => hne ?_⟩
      exact Quotient.sound ((Spin8.globalSetoid Γ G).iseqv.symm h)

section Partner

variable [MulAction (Spin8.ParitySign Γ) (Spin8.GlobalClasses Γ G)]
  [MulAction (Spin8.ParitySign Γ) (Spin8.LocalClasses Γ G)]
  (m : Spin8.PartnerClassification Γ G)

include m in
/-- `forgetGlobal` is equivariant for the parity–sign action. -/
theorem forget_equivariant (p : Spin8.ParitySign Γ) (x : Spin8.GlobalClasses Γ G) :
    Spin8.forgetGlobal (p • x) = p • Spin8.forgetGlobal x := by
  induction x using Quotient.inductionOn with
  | _ r => rw [m.globalFormula]; exact (m.localFormula p r).symm

include m in
/-- Global classes over the same local class are aligned by a parity–sign pair. -/
theorem forget_alignment (r : Γ →* G) (x : Spin8.GlobalClasses Γ G)
    (hx : Spin8.forgetGlobal x = Spin8.forgetGlobal (Quotient.mk _ r)) :
    ∃ p : Spin8.ParitySign Γ, p • Quotient.mk _ r = x := by
  induction x using Quotient.inductionOn with
  | _ s =>
    obtain ⟨p, hp⟩ := m.exhausts r s ((Spin8.localSetoid Γ G).iseqv.symm (Quotient.exact hx))
    exact ⟨p, (m.globalFormula p r).trans (Quotient.sound hp)⟩

/-- Paper 34's fiber theorem applied to Paper 27's forgetful map. -/
noncomputable def fiberEquiv (r : Γ →* G) :
    (localPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r) ⧸
        globalPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r)) ≃
      {x : Spin8.GlobalClasses Γ G //
        Spin8.forgetGlobal x = Spin8.forgetGlobal (Quotient.mk _ r)} :=
  AllRankSpinAcceptability.fiberEquiv Spin8.forgetGlobal (Quotient.mk _ r)
    (forget_equivariant m) (forget_alignment m r)

omit [MulAction (Spin8.ParitySign Γ) (Spin8.GlobalClasses Γ G)] in
/-- Paper 34's `localPairs` is Paper 27's `L(r)`. -/
theorem mem_localPairs_iff (r : Γ →* G) (p : Spin8.ParitySign Γ) :
    p ∈ localPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r) ↔
      p ∈ Spin8.L (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r) := Iff.rfl

/-- Paper 34's `globalPairs` is Paper 27's `D(r)`: both say `p` fixes the global class. -/
theorem mem_globalPairs_iff (r : Γ →* G)
    (p : localPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r)) :
    p ∈ globalPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r) ↔
      (⟨p.1, p.2⟩ : Spin8.L (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r)) ∈
        Spin8.D Spin8.forgetGlobal (Quotient.mk _ r) := Iff.rfl

include m in
/-- **Unacceptability as a nontrivial quotient.** For a Paper 27 partner classification,
`r` is unacceptable (in either Paper 27 formulation) iff Paper 34's quotient
`L(r)/D(r)` is nontrivial. -/
theorem unacceptable_iff_nontrivial_quotient (r : Γ →* G) :
    Structure.Unacceptable r ↔
      Nontrivial (localPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r) ⧸
        globalPairs (A := Spin8.ParitySign Γ) Spin8.forgetGlobal (Quotient.mk _ r)) := by
  rw [(fiberEquiv m r).nontrivial_congr,
    nontrivial_iff_exists_ne (⟨Quotient.mk _ r, rfl⟩ : {x : Spin8.GlobalClasses Γ G //
      Spin8.forgetGlobal x = Spin8.forgetGlobal (Quotient.mk _ r)}),
    unacceptable_iff_fiber]
  exact exists_congr fun x => (Subtype.ext_iff (a1 := x) (a2 := ⟨_, rfl⟩)).not.symm

end Partner

end AllRankSpinAcceptability.Spin27Bridge
