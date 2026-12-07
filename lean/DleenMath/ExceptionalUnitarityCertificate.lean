import DleenMath.ExceptionalUnitarity.Core
import DleenMath.ExceptionalUnitarity.GradingsAndControls
import DleenMath.ExceptionalUnitarity.E8A7Systems
import DleenMath.ExceptionalUnitarity.E8A7InnerRefl1
import DleenMath.ExceptionalUnitarity.E8A7InnerRefl2
import DleenMath.ExceptionalUnitarity.E8A7OuterRefl
import DleenMath.ExceptionalUnitarity.E8A7RootLines

/-!
# Kernel-Checked Finite Certificate for Exceptional Residual Spherical Unitarity (Paper 14)

Top-level umbrella module combining all kernel-verified finite certificates accompanying
*Residual Spherical Unitarity and Satake Containment for Exceptional Langlands–Shahidi
$L$-Functions* (Paper 14):

1. `positive_e8_sl9_certificate` and `all_active_systems_valid`: all 120 positive `E₈`
   roots in `SL₉/μ₃` and all 141 unique active root systems with reduced longest words.
2. `e8_a7_inner_all_2269_exclusions`: all 2,242 inner (`δ = +1`) reflection exclusions
   (94 compact off-target + 2,135 non-compact off-target + 13 non-unitary adjoint)
   with explicit reflection-space witnesses, plus all 27 active root-line exclusions.
3. `e8_a7_outer_all_531_exclusions`: all 531 outer (`δ = -1`) reflection exclusions
   (111 compact + 420 non-compact) with explicit reflection-space witnesses.
4. `e8_a7_bypass_showcase`: flagship `c = diag(1⁶, q^{1/3}, q^{-1/3})` bypass witness
   (exact PSD reflection inertia `(4, 0, 4)` on `SL₉` paired with 120-line negative witness).
5. `exceptional_root_systems_valid` & `all_23_maximal_gradings`: all 4 exceptional root
   systems (`F₄`, `E₆`, `E₇`, `E₈`) and all 23 maximal parabolic gradings (Table 2).
6. `e6_e7_alcove_bounds` & `e8_e7_contact_and_controls`: `E₆`/`E₇` Barbasch–Ciubotaru
   alcove bounds, center parities, lattice exclusions, degree-56 contact roots,
   Example 5.1 non-tempered quadratic witness, `E₆` control, and off-`E₆` negative witness.
7. `e8_d7_halfspin_control`: complete Section 6.3 degree-64 half-spin control.
-/

namespace DleenMath.ExceptionalUnitarity

/-- Combined inner (`δ = +1`) `E₈/A₇` exclusion certificate:
94 compact off-target + 2,135 non-compact off-target + 13 non-unitary adjoint reflection
exclusions (2,242 total), plus all 27 active root-line exclusions (2,269 total). -/
theorem e8_a7_inner_all_2269_exclusions :
    InnerRefl1All.length + InnerRefl2All.length = 2242 ∧
    (InnerRefl1All.filter (fun w => !w.nonzero && !w.onTarget)).length +
      (InnerRefl2All.filter (fun w => !w.nonzero && !w.onTarget)).length = 94 ∧
    (InnerRefl1All.filter (fun w => w.nonzero && !w.onTarget)).length +
      (InnerRefl2All.filter (fun w => w.nonzero && !w.onTarget)).length = 2135 ∧
    (InnerRefl1All.filter (fun w => w.nonzero && w.onTarget)).length +
      (InnerRefl2All.filter (fun w => w.nonzero && w.onTarget)).length = 13 ∧
    all27RootLineWitnesses.length = 27 ∧
    (∀ w ∈ InnerRefl1All,
      NonnegativeSteps9 (sysWordRoots w.sid) (param9 w.D w.domP) ∧
      weyl9 (sysWordRoots w.sid) (param9 w.D w.domP) = (fun i => -param9 w.D w.domP i) ∧
      quadForm9 (long9 (sysWordRoots w.sid) (param9 w.D w.domP)) (coords9 w.negW) < 0 ∧
      linComb9 w.coeffs (sysSimpleRoots w.sid) = w.negW) ∧
    (∀ w ∈ InnerRefl2All,
      NonnegativeSteps9 (sysWordRoots w.sid) (param9 w.D w.domP) ∧
      weyl9 (sysWordRoots w.sid) (param9 w.D w.domP) = (fun i => -param9 w.D w.domP i) ∧
      quadForm9 (long9 (sysWordRoots w.sid) (param9 w.D w.domP)) (coords9 w.negW) < 0 ∧
      linComb9 w.coeffs (sysSimpleRoots w.sid) = w.negW) ∧
    (∀ rw ∈ all27RootLineWitnesses, checkRootLine rw = true) := by
  rcases InnerRefl1_counts with ⟨h1, h1c, h1n, h1a⟩
  rcases InnerRefl2_counts with ⟨h2, h2c, h2n, h2a⟩
  rcases e8_a7_all_27_root_line_exclusions with ⟨h27, h27ok⟩
  refine ⟨by omega, by omega, by omega, by omega, h27, InnerRefl1_excludes, InnerRefl2_excludes, h27ok⟩

/-- Combined outer (`δ = -1`) `E₈/A₇` exclusion certificate:
111 compact off-target + 420 non-compact off-target reflection exclusions (531 total). -/
theorem e8_a7_outer_all_531_exclusions :
    OuterReflAll.length = 531 ∧
    (OuterReflAll.filter (fun w => !w.nonzero && !w.onTarget)).length = 111 ∧
    (OuterReflAll.filter (fun w => w.nonzero && !w.onTarget)).length = 420 ∧
    (∀ w ∈ OuterReflAll,
      NonnegativeSteps9 (sysWordRoots w.sid) (param9 w.D w.domP) ∧
      weyl9 (sysWordRoots w.sid) (param9 w.D w.domP) = (fun i => -param9 w.D w.domP i) ∧
      quadForm9 (long9 (sysWordRoots w.sid) (param9 w.D w.domP)) (coords9 w.negW) < 0 ∧
      linComb9 w.coeffs (sysSimpleRoots w.sid) = w.negW) := by
  rcases OuterRefl_counts with ⟨h0, hc, hn, _⟩
  exact ⟨h0, hc, hn, OuterRefl_excludes⟩

end DleenMath.ExceptionalUnitarity
