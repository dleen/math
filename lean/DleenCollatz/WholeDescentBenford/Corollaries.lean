import DleenCollatz.WholeDescentBenford.Discrepancy
import DleenCollatz.WholeDescentBenford.Valuation

/-! # Paper 23: the progression, cylinder, prime, and semiprime consumers -/

namespace Collatz.WholeDescentBenford

open Filter
open scoped Topology

theorem JointLaw.progression {B : ℝ} {j : ℕ} (h : JointLaw B j)
    (q r : ℕ) (hq : 0 < q) :
    Vanishes (restrictedNaturalSource {n | n ≡ r [MOD q]})
      (fun _ n => jointDiscrepancy B j n) := by
  simpa only [sub_zero] using progression_transfer
    ((jointLaw_iff_discrepancy B j).mp h) q r hq

theorem JointLaw.cylinder {B : ℝ} {j : ℕ} (h : JointLaw B j)
    (l : ℕ) (u : Fin l → Bool) :
    Vanishes (restrictedNaturalSource {n | Terras.parityPrefix l n = u})
      (fun _ n => jointDiscrepancy B j n) := by
  simpa only [sub_zero] using parity_cylinder_transfer
    ((jointLaw_iff_discrepancy B j).mp h) l u

theorem JointLaw.progression_cylinder {B : ℝ} {j : ℕ} (h : JointLaw B j)
    (q r l : ℕ) (hq : 0 < q) (u : Fin l → Bool)
    (hne : ({n | n ≡ r [MOD q]} ∩ {n | Terras.parityPrefix l n = u} : Set ℕ).Nonempty) :
    Vanishes (restrictedNaturalSource
      ({n | n ≡ r [MOD q]} ∩ {n | Terras.parityPrefix l n = u}))
      (fun _ n => jointDiscrepancy B j n) := by
  simpa only [sub_zero] using progression_cylinder_transfer
    ((jointLaw_iff_discrepancy B j).mp h) q r l hq u hne

/-- The valuation law on every positive-density restriction, conditional only on
the underlying valuation convergence proof. -/
theorem valuation_relative {j : ℕ} (f : GeometricBlockTest j)
    (h : ConvergesInDensity (valuationAverage j f.value) f.mean)
    {A : Set ℕ} {d : ℝ} (hA : Terras.HasNatDensity A d) (hd : 0 < d) :
    Vanishes (restrictedNaturalSource A) (fun _ n => valuationAverage j f.value n - f.mean) :=
  relative_density_transfer h hA hd

/-- The valuation law on primes, semiprimes with multiplicity, or squarefree
semiprimes. Integrability control at the discarded blocks belongs in `hstable`. -/
theorem valuation_thin {j : ℕ} (f : GeometricBlockTest j)
    (h : ConvergesInDensity (valuationAverage j f.value) f.mean)
    (kind : ThinKind) (hin : ThinDistributionInput kind)
    (hstable : Vanishes hin.coupling (fun X n =>
      valuationAverage j f.value (hin.original X n) -
        valuationAverage j f.value (hin.translated X n))) :
    Vanishes (thinSource kind) (fun _ n => valuationAverage j f.value n - f.mean) := by
  have hcenter : ConvergesInDensity (fun n => valuationAverage j f.value n - f.mean) 0 := by
    simpa only [ConvergesInDensity, sub_zero] using h
  apply thin_source_transfer kind hin hcenter
  convert hstable using 1
  funext X n
  ring

end Collatz.WholeDescentBenford
