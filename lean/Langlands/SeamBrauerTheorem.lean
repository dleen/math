import Langlands.BrauerGroupLaw
import Langlands.BrauerDelayedRank
import Langlands.MarkRatioSymbol

/-! The same-time identity and arbitrary delayed rank in the actual 3-torsion
of the Brauer group, with the real mark ratios and an actual terminating
positive source. The stronger spectral clause lives at the Fourier/CM layer. -/
noncomputable section
namespace Langlands.SeamBrauerTheorem

open BrauerGroupLaw CubicSymbolAlgebra SeamBaseField MarkRatioSymbol BrauerDelayedRank

universe u
variable (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]

/-- The vector in the full Brauer 3-torsion given by the *literal*
middle-state charges at two (possibly equal) natural observations. -/
def chargePair (x y : ℕ) : ThreeTorsion L :=
  symbolTorsion (BrauerReturn.middleA (x:L)) (BrauerReturn.middleB (y:L))
    (phase L) (charge_nonzero L x).1 (charge_nonzero L y).2 (phase_relation L)

theorem same_site_vanishes (x : ℕ) : chargePair L x x = 0 := by
  apply Subtype.ext
  exact sameSite_class L x

private theorem posMark (x : ℕ) (i : Fin 4) :
    0 < BrauerSpectrumSupport.markCube (x:ℚ) i := by
  fin_cases i <;> dsimp [BrauerSpectrumSupport.markCube] <;> positivity

omit [Algebra F₀ L] in
private theorem actualRatio_nonzero (x : ℕ) : firstRatio L (x:ℚ) ≠ 0 ∧ secondRatio L (x:ℚ) ≠ 0 := by
  constructor
  · unfold firstRatio; exact_mod_cast (div_ne_zero (posMark x 0).ne' (posMark x 2).ne')
  · unfold secondRatio; exact_mod_cast (div_ne_zero (posMark x 0).ne' (posMark x 1).ne')

/-- The symbol defined using the actual, globally labeled mark-ratio radicands
(point 1 over point 3, then point 1 over point 2), after restriction to L. -/
def markPair (x y : ℕ) : ThreeTorsion L :=
  symbolTorsion (firstRatio L x) (secondRatio L y) (phase L) (actualRatio_nonzero L x).1
    (actualRatio_nonzero L y).2 (phase_relation L)

theorem markPair_eq (x y : ℕ) : markPair L x y = chargePair L x y := by
  apply Subtype.ext
  apply MarkRatioSymbol.class_eq_of_equiv
  have e := actualRatioEquiv L (x:ℚ) (y:ℚ) (by positivity) (by positivity)
  have cx : ((x:ℚ):L) = (x:L) := Rat.cast_natCast _
  have cy : ((y:ℚ):L) = (y:L) := Rat.cast_natCast _
  rw [cx,cy] at e
  exact e

theorem same_site_marks_vanish (x : ℕ) : markPair L x x = 0 := by
  rw [markPair_eq, same_site_vanishes]

theorem independent_marks_of_panel {r : ℕ} {p : Fin r → ℕ} [∀ i, Fact (p i).Prime]
    (n : ℕ) (clocks : Fin r → ℕ)
    (P : DiagonalLocalPanel (firstCharge L n) (delayedCharges L n clocks) p) :
    LinearIndependent (ZMod 3) (fun i => markPair L (Collatz.shortcutStep n)
      ((Collatz.shortcutStep^[clocks i]) n)) := by
  simp_rw [markPair_eq]
  exact symbolClasses_linearIndependent_of_nonsplit_products _ _ (firstCharge_ne_zero L n)
    (phase_relation L) _ (delayedCharges_ne_zero L n clocks)
    (product_not_split P (firstCharge_ne_zero L n) _ (phase_relation L))

/-- No hypothesis on primes, parity frequency, Galois splitting or matrix
representations. For every finite number field over F₀ and every rank,
one positive trajectory reaches 1 and exhibits that many independent
Brauer symbols from its first seam at ordered later seam middles. -/
theorem terminating_independent_marks [Algebra ℚ L] [FiniteDimensional ℚ L] (r : ℕ) :
    ∃ (n t : ℕ) (clocks : Fin r → ℕ),
      0 < n ∧ BrauerSpectrumSupport.FirstHitOne n t ∧
      Collatz.SeamAffineWord.Admissible [true,true,false] (n:ℤ) ∧
      StrictMono clocks ∧ (∀ i, 1 < clocks i ∧ clocks i < t ∧
        Collatz.SeamAffineWord.Admissible [true,true,false]
          ((Collatz.shortcutStep^[clocks i - 1]) n : ℤ)) ∧
      LinearIndependent (ZMod 3) (fun i => markPair L (Collatz.shortcutStep n)
        ((Collatz.shortcutStep^[clocks i]) n)) := by
  classical
  obtain ⟨p,hp,_,_,hf⟩ := number_field_delayed_rank_family L (phase L) (phase_relation L) r
  let : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  obtain ⟨c,gaps,clocks,E,hord,hlate,hfamily⟩ := hf
  obtain ⟨w⟩ := hfamily (E+2) (by omega)
  refine ⟨w.source,w.clock+(E+2),clocks,w.source_pos,w.first_hit,w.head_admitted,hord,?_,
    independent_marks_of_panel L w.source clocks w.local_data⟩
  intro i
  have h := w.selected_admitted i
  have bound := (w.seam_window (clocks i-1) h).1
  exact ⟨hlate i,by omega,h⟩

end Langlands.SeamBrauerTheorem
