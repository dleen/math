import Langlands.BrauerPacketAssembly
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-! Finite models of a terminal product give exactly the normalized Haar
coefficient on Gal(M₃/k). Translation-invariance makes the integral of
the finite orbit average equal to the original integral, while full coverage
of the specified roots makes that average constant at every group element. -/
noncomputable section
namespace Langlands.FullHaarPacket
open MeasureTheory Filter TopologicalSpace RadicalField BrauerSpectrumSupport BrauerPacketAssembly
open scoped Topology Pointwise BigOperators
abbrev Galois := M3 ≃ₐ[K] M3

local instance : MeasurableSpace Galois := borel Galois
local instance : BorelSpace Galois := ⟨rfl⟩

def haar : Measure Galois := Measure.haarMeasure (⊤ : PositiveCompacts Galois)
instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self⟩
instance : haar.IsHaarMeasure := by unfold haar; infer_instance
instance : IsFiniteMeasureOnCompacts haar := by
  unfold haar; infer_instance

private theorem evaluation_eventually (x : M3) (s : Galois) :
    ∀ᶠ y in 𝓝 s, y x = s x := by
  let U := MulAction.stabilizer Galois x
  have hU : IsOpen (U:Set Galois) := stabilizer_isOpen_of_isIntegral x
  have hs : s ∈ s • (U:Set Galois) := ⟨1,U.one_mem,by simp⟩
  filter_upwards [(hU.smul s).mem_nhds hs] with y hy
  obtain ⟨b,hb,rfl⟩ := hy
  exact congrArg s (show b x=x from hb)

def integrand (z u v : M3) (s : Galois) : ℂ :=
  (Real.log ‖(s z : ℂ)‖ : ℂ) /
    (((s u / u : M3):ℂ) / ((s v / v : M3):ℂ))

theorem integrand_continuous (z u v : M3) : Continuous (integrand z u v) := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro s
  filter_upwards [evaluation_eventually z s,evaluation_eventually u s,evaluation_eventually v s]
    with y hy hu hv
  simp only [integrand,hy,hu,hv]

variable {H : Type*} [AddCommGroup H] [Fintype H]

private theorem orbit_integral (ρ : KummerAction H) (F : Galois → ℂ) (hF : Continuous F)
    (hcover : ∀ s : Galois, ∃ a : H, ∀ i : H,
      F (ρ (Multiplicative.ofAdd i) * s) = F (ρ (Multiplicative.ofAdd (i+a)))) :
    ∫ s, F s ∂haar = (Fintype.card H : ℂ)⁻¹ * ∑ i:H, F (ρ (Multiplicative.ofAdd i)) := by
  classical
  have const (s : Galois) : ∑ i:H, F (ρ (Multiplicative.ofAdd i)*s) =
      ∑ i:H, F (ρ (Multiplicative.ofAdd i)) := by
    obtain ⟨a,ha⟩ := hcover s
    simp_rw [ha]
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
  have int (i : H) : Integrable (fun s => F (ρ (Multiplicative.ofAdd i)*s)) haar :=
    (hF.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (Fintype.card H:ℂ) * (∫ s, F s ∂haar) =
      ∑ i:H, F (ρ (Multiplicative.ofAdd i)) := by
    calc _ = ∑ _i:H, ∫ s, F s ∂haar := by simp [nsmul_eq_mul]
         _ = ∑ i:H, ∫ s, F (ρ (Multiplicative.ofAdd i)*s) ∂haar := by
           simp only [integral_mul_left_eq_self]
         _ = ∫ s, ∑ i:H, F (ρ (Multiplicative.ofAdd i)*s) ∂haar :=
           (integral_finsetSum Finset.univ (fun i _ => int i)).symm
         _ = _ := by simp only [const,integral_const,probReal_univ,one_smul]
  rw [←he,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

/-- A literal Fourier coefficient in the full group, sampled at neither
a selected panel nor a fixed finite level. -/
def coefficient (n t j : ℕ) (a b : Fin 4) : ℂ :=
  ∫ s, integrand (terminalProduct n t)
    (generator (markCube (orbitMiddle n j) a))
    (generator (markCube (orbitMiddle n j) b)) s ∂haar

theorem coefficient_eq_model (ρ : KummerAction H) (n t j : ℕ)
    (hj : j ∈ terminalSites n t) (hx : 5 ≤ orbitMiddle n j) (a b : Fin 4)
    (hfull : CoversAllEmbeddings ρ (terminalSites n t) (orbitMiddle n)) :
    coefficient n t j a b =
      Amplitude.fourierCoeff (markRatioCharacter ρ (orbitMiddle n j) hx a b)
        (terminalLogProfile ρ n t) := by
  let z := terminalProduct n t
  let u := generator (markCube (orbitMiddle n j) a)
  let v := generator (markCube (orbitMiddle n j) b)
  have cover (s : Galois) : ∃ k : H, ∀ i : H,
      integrand z u v (ρ (Multiplicative.ofAdd i)*s) =
      integrand z u v (ρ (Multiplicative.ofAdd (i+k))) := by
    obtain ⟨k,hk⟩ := hfull s
    have kz : ρ (Multiplicative.ofAdd k) z = s z := by
      dsimp [z,terminalProduct,seamProduct]
      simp only [map_prod]
      exact Finset.prod_congr rfl fun l hl => seamFactor_eq_of_root_images
        (ρ (Multiplicative.ofAdd k)).toRingEquiv s.toRingEquiv _ (hk l hl)
    have ku : ρ (Multiplicative.ofAdd k) u = s u := hk j hj a
    have kv : ρ (Multiplicative.ofAdd k) v = s v := hk j hj b
    refine ⟨k,?_⟩
    intro i
    rw [show Multiplicative.ofAdd (i+k) = Multiplicative.ofAdd i * Multiplicative.ofAdd k from rfl,
      map_mul]
    simp only [integrand,AlgEquiv.mul_apply,kz,ku,kv]
  change ∫ s, integrand z u v s ∂haar = _
  rw [orbit_integral ρ _ (integrand_continuous ..) cover]
  unfold Amplitude.fourierCoeff
  apply congrArg (((Fintype.card H : ℂ)⁻¹) * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [markRatioCharacter_apply]
  rfl

theorem selected_nonzero {L : Type*} [Field L] [CharZero L] [Algebra SeamBaseField.F₀ L]
    {n t r : ℕ} {clocks : Fin r → ℕ} {ε : ℝ}
    (P : CompleteTerminalPacket L n t clocks ε) (m : Option (Fin r)) :
    coefficient n t (modeSite clocks m) 0 (modeRight m) ≠ 0 ∧
    coefficient n t (modeSite clocks m) (modeRight m) 0 ≠ 0 := by
  have hj := P.selected_sites m
  have hx := P.middle_high _ hj
  rw [coefficient_eq_model P.action _ _ _ hj hx _ _ P.full_cover,
    coefficient_eq_model P.action _ _ _ hj hx _ _ P.full_cover]
  have he : markRatioCharacter P.action (orbitMiddle n (modeSite clocks m)) hx (modeRight m) 0 =
      -markRatioCharacter P.action (orbitMiddle n (modeSite clocks m)) hx 0 (modeRight m) := by
    simp only [markRatioCharacter,neg_sub]
  rw [he]
  exact P.modes m

end Langlands.FullHaarPacket
