import Collatz.ShortcutPair
import DleenCollatz.FibreEquidistribution.Witnesses

/-!
# Paper 24: balanced absorption from P07

For a natural offset `d`, the bad classes are exactly the P07 residues still
nonabsorbed at the chosen shortcut horizon. Outside these classes, both the
shortcut endpoint and the odd count agree for starts `n` and `n + d`.
-/

namespace Collatz.FibreEquidistribution

noncomputable section
open Finset FirstReturn ShortcutPair
open scoped Classical

/-- A uniform constant from P07's square-root binary survival bound. -/
def shortcutPairAbsorptionConstant : ℝ := Classical.choose square_root_binary_tail

/-- P07 supplies the balanced absorption input for every natural offset and horizon. -/
def balancedAbsorptionInput_proved : BalancedAbsorptionInput shortcutPairAbsorptionConstant where
  constant_ge_one := (Classical.choose_spec square_root_binary_tail).1
  bad t d := countNonabsorbedResidues t (d : ℤ)
  fraction t d ht := by
    apply le_min
    · apply (div_le_one (by positivity : 0 < (2 : ℝ)^t)).mpr
      exact_mod_cast countNonabsorbedResidues_card_le t (d : ℤ)
    · rw [← count_survival_eq_residue_ratio]
      simpa only [shortcutPairAbsorptionConstant, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)] using
        (Classical.choose_spec square_root_binary_tail).2 (d : ℤ) t ht
  outside t d n hn := by
    have hstate := integerStateAt_congr 0 t (d : ℤ) (n : ℤ)
      (((n : ZMod (2^t)).val : ℕ) : ℤ) (by
        simpa only [Int.cast_natCast] using (ZMod.natCast_zmod_val (n : ZMod (2^t))).symm)
    have habs : integerStateAt 0 (d : ℤ) (n : ℤ) t = absorbed := by
      by_contra h
      exact hn (mem_filter.mpr ⟨mem_univ _, hstate ▸ h⟩)
    have hcast : Function.Semiconj (fun x : ℕ => (x : ℤ)) shortcutStep shortcutZ :=
      fun x => (shortcutZ_natCast x).symm
    have hend := absorption_shortcut_eq 0 (d : ℤ) (n : ℤ) t habs
    have hcount := absorption_oddCount_eq (d : ℤ) (n : ℤ) t habs
    apply Prod.ext
    · simpa only [coordinates, pow_zero, one_mul, ← Int.natCast_add,
        ← hcast.iterate_right t n, ← hcast.iterate_right t (n+d), Int.natCast_inj] using hend
    · simpa only [coordinates, ← Int.natCast_add, oddCountZ_natCast] using hcount

/-- The progression failure bound with the P07 absorption input discharged. -/
theorem progression_failure_bound_unconditional
    {q Q t d : ℕ} (hq : Odd q) (hQ : 0 < Q) (ht : 0 < t) (hd : d < q) (J₀ v : ℕ) :
    ((((range Q).filter fun j =>
      coordinates t (q*(J₀+j)+v) ≠ coordinates t (q*(J₀+j)+v+d)).card : ℝ)) / Q ≤
      shortcutPairAbsorptionConstant * Real.sqrt ((1 + Real.log q) / t) + (2 : ℝ)^t / Q :=
  progression_failure_bound balancedAbsorptionInput_proved hq hQ ht hd J₀ v

/-- The progression event transfer with the P07 absorption input discharged. -/
theorem progression_event_difference_unconditional
    {q Q t d : ℕ} (hq : Odd q) (hQ : 0 < Q) (ht : 0 < t) (hd : d < q)
    (J₀ v : ℕ) (E : (ℕ × ℕ) → Prop) :
    |(∑ j ∈ range Q, if E (coordinates t (q*(J₀+j)+v)) then (1 : ℝ) else 0) -
      (∑ j ∈ range Q, if E (coordinates t (q*(J₀+j)+v+d)) then (1 : ℝ) else 0)| / Q ≤
      shortcutPairAbsorptionConstant * Real.sqrt ((1 + Real.log q) / t) + (2 : ℝ)^t / Q :=
  progression_event_difference balancedAbsorptionInput_proved hq hQ ht hd J₀ v E

/-- A filled-interval density margin gives a basin representative on an odd progression. -/
theorem exists_basin_of_filled_density_unconditional
    {q Q t : ℕ} (hq : Odd q) (hQ : 0 < Q) (ht : 0 < t) (v : ℕ)
    (hmargin : shortcutPairAbsorptionConstant * Real.sqrt ((1 + Real.log q) / t) +
      (2 : ℝ)^t / Q < filledVisitMass q Q v) :
    ∃ j < Q, Visits 1 (q*(Q+j)+v) :=
  exists_basin_of_filled_density balancedAbsorptionInput_proved hq hQ ht v hmargin

/-- A reduced odd-progression density margin gives a basin witness on the original progression. -/
theorem basin_witness_of_prefix_density_unconditional
    {r d A₀ b Q t : ℕ} (hr : r < 2^d) (hb : b < A₀)
    (hA₀ : Odd A₀) (hQ : 0 < Q) (ht : 0 < t)
    (hmargin : shortcutPairAbsorptionConstant *
      Real.sqrt ((1 + Real.log (3^J (parityWord r d)*A₀)) / t) + (2 : ℝ)^t / Q <
        filledVisitMass (3^J (parityWord r d)*A₀) Q
          (3^J (parityWord r d)*b + shortcutStep^[d] r)) :
    ∃ j < Q,
      Visits 1 ((2^d*A₀)*(Q+j)+(2^d*b+r)) ∧
      (2^d*A₀)*(Q+j)+(2^d*b+r) < 3*(2^d*A₀)*Q :=
  basin_witness_of_prefix_density balancedAbsorptionInput_proved hr hb hA₀ hQ ht hmargin

end
end Collatz.FibreEquidistribution
