import Langlands.BrauerDelayedRank
import Langlands.BrauerPrivateTrajectory
import Langlands.BrauerGroupLaw
import Langlands.MarkRatioSymbol
import Langlands.SeamNearOne
import Langlands.SeamCoefficient
import Langlands.SeamPrivateRotation

/-!
# One-source assembly of the complete terminal spectral packet

The profile always uses `terminalSites`, so it contains every original
seam factor before the first hit of one. The finite Kummer action covers
every actual conjugate of all of these marks. Selected characters are
the literal first/third and first/second mark ratios, together with their
inverses. The independent Brauer vectors use those same literal ratios
on the same trajectory.

The final existence theorem constructs every input: the private complete
trajectory, actual finite Galois action, injective relative characters,
absolute Fourier threshold, and all-conjugate product bound. No spectral,
private-prime, source-realization or approximation hypothesis remains.
-/

namespace Langlands.BrauerPacketAssembly

noncomputable section

open BrauerSpectrumSupport BrauerDelayedRank BrauerGroupLaw SeamBaseField MarkRatioSymbol
open Langlands.RadicalField Langlands.Amplitude

universe u

/-- The actual complete terminal profile, with no selected-factor truncation. -/
def terminalProfile {G : Type*} [AddCommGroup G] (ρ : KummerAction G) (n t : ℕ) : G → ℂ :=
  productProfile ρ (terminalSites n t) (orbitMiddle n)

/-- The logarithmic modulus of that complete terminal profile. -/
def terminalLogProfile {G : Type*} [AddCommGroup G] (ρ : KummerAction G) (n t : ℕ) : G → ℂ :=
  logModulus (terminalProfile ρ n t)

def modeSite {r : ℕ} (clocks : Fin r → ℕ) : Option (Fin r) → ℕ
  | none => 0
  | some i => clocks i - 1

def modeRight {r : ℕ} : Option (Fin r) → Fin 4
  | none => 2
  | some _ => 1

def modeCharge {r : ℕ} : Option (Fin r) → Fin 4
  | none => 0
  | some _ => 2

private theorem naturalMark_pos (x : ℕ) (i : Fin 4) :
    0 < markCube (x : ℚ) i := by
  fin_cases i <;> dsimp [markCube] <;> positivity

theorem actualRatios_ne_zero (L : Type u) [Field L] [CharZero L] (x : ℕ) :
    firstRatio L (x : ℚ) ≠ 0 ∧ secondRatio L (x : ℚ) ≠ 0 := by
  constructor
  · change ((markCube (x : ℚ) 0 / markCube (x : ℚ) 2 : ℚ) : L) ≠ 0
    exact_mod_cast (div_ne_zero (naturalMark_pos x 0).ne' (naturalMark_pos x 2).ne')
  · change ((markCube (x : ℚ) 0 / markCube (x : ℚ) 1 : ℚ) : L) ≠ 0
    exact_mod_cast (div_ne_zero (naturalMark_pos x 0).ne' (naturalMark_pos x 1).ne')

/-- The actual two globally labeled mark ratios, restricted to the chosen field. -/
def actualMarkPair (L : Type u) [Field L] [CharZero L] [Algebra F₀ L] (x y : ℕ) :
    ThreeTorsion L :=
  symbolTorsion (firstRatio L x) (secondRatio L y) (phase L)
    (actualRatios_ne_zero L x).1 (actualRatios_ne_zero L y).2 (phase_relation L)

theorem actualMarkPair_eq_charge (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]
    (x y : ℕ) : actualMarkPair L x y =
      symbolTorsion (BrauerReturn.middleA (x : L)) (BrauerReturn.middleB (y : L)) (phase L)
        (charge_nonzero L x).1 (charge_nonzero L y).2 (phase_relation L) := by
  apply Subtype.ext
  apply MarkRatioSymbol.class_eq_of_equiv
  have e := actualRatioEquiv L (x : ℚ) (y : ℚ) (by positivity) (by positivity)
  have cx : ((x : ℚ) : L) = (x : L) := Rat.cast_natCast _
  have cy : ((y : ℚ) : L) = (y : L) := Rat.cast_natCast _
  rw [cx, cy] at e
  exact e

theorem actualPairs_independent_of_panel (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]
    {r : ℕ} {p : Fin r → ℕ} [∀ i, Fact (p i).Prime] (n : ℕ) (clocks : Fin r → ℕ)
    (P : DiagonalLocalPanel (firstCharge L n) (delayedCharges L n clocks) p) :
    LinearIndependent (ZMod 3) (fun i => actualMarkPair L (Collatz.shortcutStep n)
      ((Collatz.shortcutStep^[clocks i]) n)) := by
  simp_rw [actualMarkPair_eq_charge]
  exact symbolClasses_linearIndependent_of_nonsplit_products _ _ (firstCharge_ne_zero L n)
    (phase_relation L) _ (delayedCharges_ne_zero L n clocks)
    (product_not_split P (firstCharge_ne_zero L n) _ (phase_relation L))

/-- The exact complete-profile consumer: its path, scalar product, finite
Galois model, actual mark characters, and Brauer vectors all share one source. -/
structure CompleteTerminalPacket (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]
    {r : ℕ} (n t : ℕ) (clocks : Fin r → ℕ) (ε : ℝ) where
  source_pos : 0 < n
  first_hit : FirstHitOne n t
  clocks_ordered : StrictMono clocks
  clocks_late : ∀ i, 1 < clocks i
  selected_sites : ∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites n t
  middle_high : ∀ j ∈ terminalSites n t, 5 ≤ orbitMiddle n j
  G : Type
  [group : AddCommGroup G]
  [finite : Fintype G]
  action : KummerAction G
  full_cover : CoversAllEmbeddings action (terminalSites n t) (orbitMiddle n)
  factors_nonzero : ∀ j ∈ terminalSites n t, seamFactor (orbitMiddle n j) ≠ 0
  nontrivial_modes : ∀ m : Option (Fin r),
    markRatioCharacter action (orbitMiddle n (modeSite clocks m))
      (middle_high _ (selected_sites m)) 0 (modeRight m) ≠ 0
  modes : ∀ m : Option (Fin r),
    let χ := markRatioCharacter action (orbitMiddle n (modeSite clocks m))
      (middle_high _ (selected_sites m)) 0 (modeRight m)
    fourierCoeff χ (terminalLogProfile action n t) ≠ 0 ∧
      fourierCoeff (-χ) (terminalLogProfile action n t) ≠ 0
  conjugates_near_one : ∀ σ : M3 ≃ₐ[K] M3, ‖(σ (terminalProduct n t) : ℂ) - 1‖ < ε
  brauer_independent : LinearIndependent (ZMod 3)
    (fun i => actualMarkPair L (Collatz.shortcutStep n) ((Collatz.shortcutStep^[clocks i]) n))

attribute [instance] CompleteTerminalPacket.group CompleteTerminalPacket.finite

/-- Every actual conjugate of the complete product is represented in the
finite profile carried by the packet. -/
theorem CompleteTerminalPacket.conjugate_coverage
    {L : Type u} [Field L] [CharZero L] [Algebra F₀ L]
    {r n t : ℕ} {clocks : Fin r → ℕ} {ε : ℝ}
    (P : CompleteTerminalPacket L n t clocks ε) (σ : M3 ≃ₐ[K] M3) :
    ∃ g : P.G, (σ (terminalProduct n t) : ℂ) = terminalProfile P.action n t g :=
  productProfile_covers_all_embeddings _ _ _ P.full_cover σ

/-- The packet logarithm is the sum of every original terminal-site log,
before applying any Fourier projector. -/
theorem CompleteTerminalPacket.log_profile_eq_sum
    {L : Type u} [Field L] [CharZero L] [Algebra F₀ L]
    {r n t : ℕ} {clocks : Fin r → ℕ} {ε : ℝ}
    (P : CompleteTerminalPacket L n t clocks ε) :
    terminalLogProfile P.action n t =
      ∑ j ∈ terminalSites n t, logModulus (factorProfile P.action (orbitMiddle n j)) := by
  change logModulus (productProfile P.action (terminalSites n t) (orbitMiddle n)) = _
  rw [show productProfile P.action (terminalSites n t) (orbitMiddle n) =
    fun g => ∏ j ∈ terminalSites n t, factorProfile P.action (orbitMiddle n j) g from
      funext (productProfile_eq_prod P.action _ _)]
  exact logModulus_prod _ _ (fun j hj => factorProfile_ne_zero P.action _ (P.factors_nonzero j hj))

theorem CompleteTerminalPacket.mode_cube
    {L : Type u} [Field L] [CharZero L] [Algebra F₀ L]
    {r n t : ℕ} {clocks : Fin r → ℕ} {ε : ℝ}
    (P : CompleteTerminalPacket L n t clocks ε) (m : Option (Fin r)) (g : P.G) :
    markRatioCharacter P.action (orbitMiddle n (modeSite clocks m))
      (P.middle_high _ (P.selected_sites m)) 0 (modeRight m) g ^ 3 = 1 := by
  rw [markRatioCharacter_eq_radicalCharacter]
  exact radicalCharacter_cube _ _ _ _

/-- A separating translation removes every other actual site, and the
remaining site coefficient supplies both the character and its inverse. -/
def assemble_terminal_packet (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]
    {r : ℕ} (n t : ℕ) (clocks : Fin r → ℕ) (ε : ℝ)
    (hn : 0 < n) (hfirst : FirstHitOne n t) (hordered : StrictMono clocks)
    (hlate : ∀ i, 1 < clocks i)
    (hsites : ∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites n t)
    (hheight : ∀ j ∈ terminalSites n t, 5 ≤ orbitMiddle n j)
    {G : Type} [AddCommGroup G] [Fintype G] (ρ : KummerAction G)
    (hfull : CoversAllEmbeddings ρ (terminalSites n t) (orbitMiddle n))
    (ha : ∀ j ∈ terminalSites n t, seamFactor (orbitMiddle n j) ≠ 0)
    (hsite : ∀ m : Option (Fin r),
      markRatioCharacter ρ (orbitMiddle n (modeSite clocks m))
        (hheight _ (hsites m)) 0 (modeRight m) ≠ 0 ∧
      fourierCoeff (markRatioCharacter ρ (orbitMiddle n (modeSite clocks m))
        (hheight _ (hsites m)) 0 (modeRight m))
        (logModulus (factorProfile ρ (orbitMiddle n (modeSite clocks m)))) ≠ 0)
    (hprivate : ∀ m : Option (Fin r), ∀ j ∈ terminalSites n t, j ≠ modeSite clocks m →
      ∃ h : G, markRatioCharacter ρ (orbitMiddle n (modeSite clocks m))
        (hheight _ (hsites m)) 0 (modeRight m) h ≠ 1 ∧
        ∀ k : Fin 4, ρ (Multiplicative.ofAdd h) (generator (markCube (orbitMiddle n j) k)) =
          generator (markCube (orbitMiddle n j) k))
    (hnear : ∀ σ : M3 ≃ₐ[K] M3, ‖(σ (terminalProduct n t) : ℂ) - 1‖ < ε)
    (hindependent : LinearIndependent (ZMod 3)
      (fun i => actualMarkPair L (Collatz.shortcutStep n) ((Collatz.shortcutStep^[clocks i]) n))) :
    CompleteTerminalPacket L n t clocks ε where
  source_pos := hn
  first_hit := hfirst
  clocks_ordered := hordered
  clocks_late := hlate
  selected_sites := hsites
  middle_high := hheight
  G := G
  action := ρ
  full_cover := hfull
  factors_nonzero := ha
  nontrivial_modes := fun m => (hsite m).1
  modes := by
    intro m
    have hχ : fourierCoeff (markRatioCharacter ρ (orbitMiddle n (modeSite clocks m))
        (hheight _ (hsites m)) 0 (modeRight m)) (terminalLogProfile ρ n t) ≠ 0 := by
      rw [terminalLogProfile, terminalProfile,
        productProfile_fourier_eq_site ρ _ _ _ (modeSite clocks m) (hsites m) ha]
      · exact (hsite m).2
      · intro j hj hji
        obtain ⟨h, hh, hroot⟩ := hprivate m j hj hji
        exact ⟨h, hh, seamFactor_fixed_of_roots_fixed
          (ρ (Multiplicative.ofAdd h)).toRingEquiv _ hroot⟩
    exact ⟨hχ, (fourierCoeff_logModulus_inverse_ne_zero_iff _ _).mpr hχ⟩
  conjugates_near_one := hnear
  brauer_independent := hindependent

/-- Uniform nearness of every actual conjugate of the original factor. -/
def UniformFactorNearOne : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ H : ℕ, 5 ≤ H ∧ ∀ x : ℕ, H ≤ x → ∀ σ : M3 ≃ₐ[K] M3,
    ‖(σ (seamFactor (x : ℚ)) : ℂ) - 1‖ < δ

/-- A bounded complete product is uniformly close to one once every
original middle is high; no `O(1/x)` premise is needed. -/
theorem bounded_product_near_one_of_uniform_factor (hfactor : UniformFactorNearOne)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 5 ≤ H ∧ ∀ (sites : Finset ℕ) (middle : ℕ → ℕ), sites.card ≤ N →
      (∀ j ∈ sites, H ≤ middle j) → ∀ σ : M3 ≃ₐ[K] M3,
        ‖(σ (seamProduct sites (fun j => (middle j : ℚ))) : ℂ) - 1‖ < ε := by
  have hdiv : Filter.Tendsto (fun k : ℕ => 1 / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h1 : Filter.Tendsto (fun _k : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hlim : Filter.Tendsto (fun k : ℕ => (1 + 1 / (k : ℝ)) ^ N - 1)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero, one_pow, sub_self] using (((h1.add hdiv).pow N).sub h1)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  let k := max B 1
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [k]; omega)
  obtain ⟨H, hH, hfactor⟩ := hfactor (1 / (k : ℝ)) (one_div_pos.mpr hk)
  refine ⟨H, hH, ?_⟩
  intro sites middle hcard hheight σ
  have hpoint (j : ℕ) (hj : j ∈ sites) :
      ‖(σ (seamFactor (middle j : ℚ)) : ℂ) - 1‖ ≤ 1 / (k : ℝ) :=
    (hfactor _ (hheight j hj) σ).le
  have hprod := norm_prod_sub_one_le sites
    (fun j => (σ (seamFactor (middle j : ℚ)) : ℂ)) (one_div_pos.mpr hk).le hpoint
  have hsmall : (1 + 1 / (k : ℝ)) ^ N - 1 < ε := hB k (le_max_left B 1)
  have hpower : (1 + 1 / (k : ℝ)) ^ sites.card - 1 ≤
      (1 + 1 / (k : ℝ)) ^ N - 1 :=
    sub_le_sub_right (pow_le_pow_right₀ (by linarith [one_div_pos.mpr hk]) hcard) 1
  change ‖(algebraMap M3 ℂ) (σ (∏ j ∈ sites, seamFactor (middle j : ℚ))) - 1‖ < ε
  have hcast (z : M3) : (algebraMap M3 ℂ) z = (z : ℂ) := rfl
  simp only [map_prod]
  simp only [hcast]
  exact (hprod.trans hpower).trans_lt hsmall

/-- The bounded-product theorem with the actual uniform factor theorem
discharging its analytic input. -/
theorem bounded_product_near_one (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 5 ≤ H ∧ ∀ (sites : Finset ℕ) (middle : ℕ → ℕ), sites.card ≤ N →
      (∀ j ∈ sites, H ≤ middle j) → ∀ σ : M3 ≃ₐ[K] M3,
        ‖(σ (seamProduct sites (fun j => (middle j : ℚ))) : ℂ) - 1‖ < ε :=
  bounded_product_near_one_of_uniform_factor
    SeamNearOne.original_factor_uniform_near_one N ε hε

theorem factors_nonzero_above :
    ∃ H : ℕ, 5 ≤ H ∧ ∀ x : ℕ, H ≤ x → seamFactor (x : ℚ) ≠ 0 := by
  obtain ⟨H, hH, hbound⟩ := SeamNearOne.original_factor_uniform_near_one (1 / 2) (by norm_num)
  refine ⟨H, hH, ?_⟩
  intro x hx hzero
  have h := hbound x hx (AlgEquiv.refl : M3 ≃ₐ[K] M3)
  norm_num [hzero] at h

/-- This preparation height depends only on the complete site-count bound
and precision, and is chosen before the source or finite Galois model. -/
def preparationHeight (N : ℕ) (ε : ℝ) (hε : 0 < ε) : ℕ :=
  max (Classical.choose (bounded_product_near_one N ε hε))
    (Classical.choose factors_nonzero_above)

theorem preparationHeight_spec (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    5 ≤ preparationHeight N ε hε ∧
      ∀ (sites : Finset ℕ) (middle : ℕ → ℕ), sites.card ≤ N →
        (∀ j ∈ sites, preparationHeight N ε hε ≤ middle j) →
        (∀ j ∈ sites, seamFactor (middle j : ℚ) ≠ 0) ∧
          ∀ σ : M3 ≃ₐ[K] M3,
            ‖(σ (seamProduct sites (fun j => (middle j : ℚ))) : ℂ) - 1‖ < ε := by
  have hnear := Classical.choose_spec (bounded_product_near_one N ε hε)
  have hnz := Classical.choose_spec factors_nonzero_above
  refine ⟨hnz.1.trans (le_max_right _ _), ?_⟩
  intro sites middle hcard hheight
  refine ⟨fun j hj => hnz.2 _ ((le_max_right _ _).trans (hheight j hj)), ?_⟩
  exact hnear.2 sites middle hcard (fun j hj => (le_max_left _ _).trans (hheight j hj))

/-- A finite collection of physical phase limits gives a uniform error
threshold before any finite Galois group or action is chosen. -/
theorem finite_phase_uniform_error {P : Type*} [Fintype P]
    (f : ℕ → P → ℂ) (q : P → ℂ)
    (hlim : ∀ p, Filter.Tendsto (fun n => f n p) Filter.atTop (nhds (q p)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p, ‖f n p - q p‖ < δ := by
  have hp (p : P) : ∀ᶠ n in Filter.atTop, ‖f n p - q p‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (hlim p).eventually (Metric.ball_mem_nhds (q p) hδ)
  exact Filter.eventually_atTop.mp (Filter.eventually_all.mpr hp)

theorem coefficient_ne_zero_of_scaled_uniform_error
    {G : Type*} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ)
    (f q : G → ℂ) (s : ℂ) {C : ℝ}
    (herror : ∀ g, ‖s * f g - q g‖ ≤ C) (hsmall : C < ‖fourierCoeff χ q‖) :
    fourierCoeff χ f ≠ 0 := by
  have hscaled := fourierCoeff_ne_zero_of_uniform_error χ (fun g => s * f g) q herror hsmall
  have hlinear : fourierCoeff χ (fun g => s * f g) = s * fourierCoeff χ f := by
    change (fourierCoeffLinear χ) (s • f) = s • (fourierCoeffLinear χ) f
    exact (fourierCoeffLinear χ).map_smul s f
  intro hz
  exact hscaled (by rw [hlinear, hz, mul_zero])

/-- Uniform physical phase limits transfer to a probability-normalized
Fourier coefficient with a fixed positive model lower bound. The threshold
is independent of the finite group, its action and its phase multiplicities. -/
theorem finite_phase_uniform_survival {P : Type*} [Fintype P]
    (f : ℕ → P → ℂ) (q : P → ℂ)
    (hlim : ∀ p, Filter.Tendsto (fun n => f n p) Filter.atTop (nhds (q p)))
    (d : ℝ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      (χ : AddChar G ℂ) (actual model : G → ℂ) (s : ℂ),
      (∀ g, ∃ p, s * actual g = f n p ∧ model g = q p) →
      d ≤ ‖fourierCoeff χ model‖ → fourierCoeff χ actual ≠ 0 := by
  obtain ⟨N, hN⟩ := finite_phase_uniform_error f q hlim (d / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn G _ _ χ actual model s hmatch hmodel
  apply coefficient_ne_zero_of_scaled_uniform_error χ actual model s
  · intro g
    obtain ⟨p, hp, hq⟩ := hmatch g
    rw [hp, hq]
    exact (hN n hn p).le
  · exact (by linarith : d / 2 < d).trans_le hmodel

theorem markRatio_eq_projective {G : Type*} [AddCommGroup G]
    (ρ : KummerAction G) (x : ℚ) (hx : 5 ≤ x)
    (ψ : SeamCoefficient.PhaseSpace →+ AddChar G ℂ)
    (hmarks : ∀ i : Fin 4, markRatioCharacter ρ x hx i 0 = ψ (SeamCoefficient.vertices i))
    (a b : Fin 4) : markRatioCharacter ρ x hx a b =
      ψ (SeamCoefficient.vertices a - SeamCoefficient.vertices b) := by
  rw [map_sub, ← hmarks a, ← hmarks b]
  unfold markRatioCharacter
  abel

/-- The exact leading coefficient, uniformly over every finite Galois
model and phase multiplicity. A single physical-phase threshold is chosen
before the group, action and actual injective projective chart. -/
theorem uniform_coefficient_asymptotic_of_phase_limits
    (hlim : ∀ p : Fin 4 → ZMod 3,
      Filter.Tendsto (fun n : ℕ => SeamCoefficient.phaseScaledLog n p) Filter.atTop
        (nhds (SeamCoefficient.phaseLeading p))) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ n ≥ N, ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      (ρ : KummerAction G) (ψ : SeamCoefficient.PhaseSpace →+ AddChar G ℂ)
      (_ : Function.Injective ψ) (hx : 5 ≤ (n : ℚ)),
      (∀ i : Fin 4, markRatioCharacter ρ (n : ℚ) hx i 0 = ψ (SeamCoefficient.vertices i)) →
      ∀ a b : Fin 4, a ≠ b →
        ‖(n : ℂ) * fourierCoeff (markRatioCharacter ρ (n : ℚ) hx b a)
          (logModulus (factorProfile ρ (n : ℚ))) - (SeamCoefficient.leadingCoefficient a b : ℂ)‖ < ε := by
  obtain ⟨B, hB⟩ := finite_phase_uniform_error SeamCoefficient.phaseScaledLog
    SeamCoefficient.phaseLeading hlim (ε / 2) (half_pos hε)
  refine ⟨max 5 B, le_max_left _ _, ?_⟩
  intro n hn G _ _ ρ ψ hψ hx hmarks a b hab
  let χ := markRatioCharacter ρ (n : ℚ) hx b a
  let f := logModulus (factorProfile ρ (n : ℚ))
  let model := SeamCoefficient.cubicModel ψ SeamCoefficient.leading
  have hcoeff : fourierCoeff χ model = (SeamCoefficient.leadingCoefficient a b : ℂ) := by
    dsimp only [χ, model]
    rw [markRatio_eq_projective ρ (n : ℚ) hx ψ hmarks b a,
      SeamCoefficient.cubicModel_ratio_coefficient ψ hψ SeamCoefficient.leading a b hab]
    simp [SeamCoefficient.leadingCoefficient]
  have herror : ∀ g, ‖(n : ℂ) * f g - model g‖ ≤ ε / 2 := by
    intro g
    obtain ⟨p, hp, hfactor⟩ := SeamCoefficient.factorProfile_phase_coverage ρ (n : ℚ) hx g
    have hleading := SeamCoefficient.phaseLeading_eq_cubicModel ρ (n : ℚ) hx ψ hmarks g p hp
    have hscaled : (n : ℂ) * f g = SeamCoefficient.phaseScaledLog n p := by
      simp only [f, logModulus, SeamCoefficient.phaseScaledLog, hfactor]
    rw [hscaled]
    dsimp only [model]
    rw [← hleading]
    exact (hB n ((le_max_right _ _).trans hn) p).le
  have hFourier := norm_fourierCoeff_sub_le χ (fun g => (n : ℂ) * f g) model herror
  have hlinear : fourierCoeff χ (fun g => (n : ℂ) * f g) = (n : ℂ) * fourierCoeff χ f := by
    change (fourierCoeffLinear χ) ((n : ℂ) • f) = (n : ℂ) • (fourierCoeffLinear χ) f
    exact (fourierCoeffLinear χ).map_smul _ _
  rw [hlinear, hcoeff] at hFourier
  exact hFourier.trans_lt (half_lt_self hε)

theorem uniform_coefficient_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ n ≥ N, ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      (ρ : KummerAction G) (ψ : SeamCoefficient.PhaseSpace →+ AddChar G ℂ)
      (_ : Function.Injective ψ) (hx : 5 ≤ (n : ℚ)),
      (∀ i : Fin 4, markRatioCharacter ρ (n : ℚ) hx i 0 = ψ (SeamCoefficient.vertices i)) →
      ∀ a b : Fin 4, a ≠ b →
        ‖(n : ℂ) * fourierCoeff (markRatioCharacter ρ (n : ℚ) hx b a)
          (logModulus (factorProfile ρ (n : ℚ))) - (SeamCoefficient.leadingCoefficient a b : ℂ)‖ < ε :=
  uniform_coefficient_asymptotic_of_phase_limits SeamCoefficient.phaseScaledLog_limit ε hε

/-- The actual 81 physical phase limits give a single absolute threshold
for every finite Kummer model with an injective actual projective chart.
The model and group are quantified after the height threshold. -/
theorem uniform_survival_of_phase_limits
    (hlim : ∀ p : Fin 4 → ZMod 3,
      Filter.Tendsto (fun n : ℕ => SeamCoefficient.phaseScaledLog n p) Filter.atTop
        (nhds (SeamCoefficient.phaseLeading p))) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ n ≥ N, ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      (ρ : KummerAction G) (ψ : SeamCoefficient.PhaseSpace →+ AddChar G ℂ)
      (_ : Function.Injective ψ) (hx : 5 ≤ (n : ℚ)),
      (∀ i : Fin 4, markRatioCharacter ρ (n : ℚ) hx i 0 = ψ (SeamCoefficient.vertices i)) →
      ∀ a b : Fin 4, a ≠ b →
        fourierCoeff (markRatioCharacter ρ (n : ℚ) hx a b)
          (logModulus (factorProfile ρ (n : ℚ))) ≠ 0 := by
  classical
  let J := {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}
  have hpos (j : J) : 0 < ‖(SeamCoefficient.leadingCoefficient j.1.2 j.1.1 : ℂ)‖ := by
    apply norm_pos_iff.mpr
    exact_mod_cast SeamCoefficient.leadingCoefficient_ne_zero j.1.2 j.1.1 j.2.symm
  choose Nj hNj using fun j : J => finite_phase_uniform_error
    SeamCoefficient.phaseScaledLog SeamCoefficient.phaseLeading hlim
      (‖(SeamCoefficient.leadingCoefficient j.1.2 j.1.1 : ℂ)‖ / 2) (half_pos (hpos j))
  let N := max 5 (Finset.univ.sup Nj)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro n hn G _ _ ρ ψ hψ hx hmarks a b hab
  let j : J := ⟨(a, b), hab⟩
  have hnj : Nj j ≤ n :=
    (Finset.le_sup (f := Nj) (Finset.mem_univ j)).trans ((le_max_right _ _).trans hn)
  have hcoeff : fourierCoeff (markRatioCharacter ρ (n : ℚ) hx a b)
      (SeamCoefficient.cubicModel ψ SeamCoefficient.leading) =
      (SeamCoefficient.leadingCoefficient b a : ℂ) := by
    rw [markRatio_eq_projective ρ (n : ℚ) hx ψ hmarks a b,
      SeamCoefficient.cubicModel_ratio_coefficient ψ hψ SeamCoefficient.leading b a hab.symm]
    simp [SeamCoefficient.leadingCoefficient]
  apply coefficient_ne_zero_of_scaled_uniform_error _ _
    (SeamCoefficient.cubicModel ψ SeamCoefficient.leading) (n : ℂ)
    (C := ‖(SeamCoefficient.leadingCoefficient b a : ℂ)‖ / 2)
  · intro g
    obtain ⟨p, hp, hfactor⟩ := SeamCoefficient.factorProfile_phase_coverage ρ (n : ℚ) hx g
    have hleading := SeamCoefficient.phaseLeading_eq_cubicModel ρ (n : ℚ) hx ψ hmarks g p hp
    have hscaled : (n : ℂ) * logModulus (factorProfile ρ (n : ℚ)) g =
        SeamCoefficient.phaseScaledLog n p := by
      simp only [logModulus, SeamCoefficient.phaseScaledLog, hfactor]
    rw [hscaled, ← hleading]
    exact (hNj j n hnj p).le
  · rw [hcoeff]
    exact half_lt_self (hpos j)

theorem relativeCharacterMap_vertices (H : Subgroup SeamPrivateRotation.FullGaloisGroup)
    (x : ℚ) (hx : 5 ≤ x) (i : Fin 4) :
    markRatioCharacter (SeamPrivateRotation.subgroupAction H) x hx i 0 =
      SeamPrivateRotation.relativeCharacterMap H x hx (SeamCoefficient.vertices i) := by
  have hv0 : SeamCoefficient.vertices 0 = (0 : SeamCoefficient.PhaseSpace) := by
    ext k
    fin_cases k <;> rfl
  have hv (j : Fin 3) : SeamCoefficient.vertices j.succ = Pi.single j (1 : ZMod 3) := by
    fin_cases j <;> ext k <;> fin_cases k <;> simp [SeamCoefficient.vertices]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [hv0, map_zero]
    simp [markRatioCharacter]
  · rw [hv j]
    exact (SeamPrivateRotation.relativeCharacterMap_single H x hx j).symm

theorem terminalCharge_eq_rationalCharge (n j : ℕ) (a : Fin 4) :
    BrauerPrivateTrajectory.terminalCharge n j a =
      SeamPrivateRotation.rationalCharge (orbitMiddle n j) a := by
  fin_cases a <;>
    simp [BrauerPrivateTrajectory.terminalCharge, SeamChargeSeparation.middleCharge,
      SeamChargeSeparation.slope, SeamChargeSeparation.offset,
      SeamPrivateRotation.rationalCharge, orbitMiddle]

theorem mode_ratio_private_valuation {r : ℕ} (m : Option (Fin r))
    (p : ℕ) [Fact p.Prime] (hp : 29 < p) (x : ℚ) (hx : 5 ≤ x)
    (hval : ∀ k : Fin 4, padicValRat p (SeamPrivateRotation.rationalCharge x k) =
      if k = modeCharge m then 1 else 0) :
    padicValRat p (markCube x 0 / markCube x (modeRight m)) = 1 := by
  rw [padicValRat.div (markCube_pos hx 0).ne' (markCube_pos hx (modeRight m)).ne',
    SeamPrivateRotation.markCube_valuation_eq_charge_sum p hp x hx 0,
    SeamPrivateRotation.markCube_valuation_eq_charge_sum p hp x hx (modeRight m)]
  cases m <;>
    simp [modeCharge, modeRight, SeamPrivateRotation.markLeftCharge,
      SeamPrivateRotation.markRightCharge, hval]

/-- The actual all-terminal-site charge valuations supply the separating
rotations. Every other factor, including the entire terminal tail, is fixed. -/
theorem private_modes_of_terminal_valuations {r : ℕ} (n t : ℕ) (clocks : Fin r → ℕ)
    (hval : BrauerPrivateTrajectory.TerminalPrivateValuations n t)
    (hsites : ∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites n t)
    (hheight : ∀ j ∈ terminalSites n t, 5 ≤ orbitMiddle n j)
    {G : Type*} [AddCommGroup G] (ρ : KummerAction G)
    (hfull : CoversAllEmbeddings ρ (terminalSites n t) (orbitMiddle n)) :
    ∀ m : Option (Fin r), ∀ j ∈ terminalSites n t, j ≠ modeSite clocks m →
      ∃ g : G, markRatioCharacter ρ (orbitMiddle n (modeSite clocks m))
        (hheight _ (hsites m)) 0 (modeRight m) g ≠ 1 ∧
        ∀ k : Fin 4, ρ (Multiplicative.ofAdd g) (generator (markCube (orbitMiddle n j) k)) =
          generator (markCube (orbitMiddle n j) k) := by
  intro m j hj hji
  obtain ⟨q, hq, hlarge, hown, hother⟩ := hval _ (hsites m) (modeCharge m)
  let : Fact q.Prime := ⟨hq⟩
  have hv : ∀ k : Fin 4,
      padicValRat q (SeamPrivateRotation.rationalCharge (orbitMiddle n (modeSite clocks m)) k) =
        if k = modeCharge m then 1 else 0 := by
    intro k
    rw [← terminalCharge_eq_rationalCharge]
    by_cases hk : k = modeCharge m
    · simpa [hk] using hown
    · rw [if_neg hk]
      exact hother _ (hsites m) k (by simpa using hk)
  have hratio : (padicValRat q (markCube (orbitMiddle n (modeSite clocks m)) 0 /
      markCube (orbitMiddle n (modeSite clocks m)) (modeRight m)) : ZMod 3) ≠ 0 := by
    rw [mode_ratio_private_valuation m q hlarge _ (hheight _ (hsites m)) hv]
    exact one_ne_zero
  have hzero : ∀ k : Fin 4,
      padicValRat q (SeamPrivateRotation.rationalCharge (orbitMiddle n j) k) = 0 := by
    intro k
    rw [← terminalCharge_eq_rationalCharge]
    exact hother j hj k (fun he => hji (congrArg Prod.fst he))
  exact SeamPrivateRotation.private_rotation_of_valuation ρ _ _ hfull
    _ _ (hsites m) hj (hheight _ (hsites m)) (hheight j hj) 0 (modeRight m) q hratio
    (SeamPrivateRotation.mark_valuations_zero_of_charge_valuations_zero
      q hlarge _ (hheight j hj) hzero)

theorem relativeChart_injective_of_terminal_valuations
    (H : Subgroup SeamPrivateRotation.FullGaloisGroup) (n t : ℕ)
    (hval : BrauerPrivateTrajectory.TerminalPrivateValuations n t)
    (hfull : CoversAllEmbeddings (SeamPrivateRotation.subgroupAction H)
      (terminalSites n t) (orbitMiddle n)) (j : ℕ) (hj : j ∈ terminalSites n t)
    (hx : 5 ≤ orbitMiddle n j) :
    Function.Injective (SeamPrivateRotation.relativeCharacterMap H (orbitMiddle n j) hx) := by
  apply SeamPrivateRotation.relativeCharacterMap_injective_of_private_charges H _ hx
  · intro σ
    obtain ⟨g, hg⟩ := hfull σ
    exact ⟨g, fun i => hg j hj i⟩
  · intro a
    obtain ⟨q, hq, hlarge, hown, hother⟩ := hval j hj a
    refine ⟨q, hq, hlarge, ?_⟩
    intro k
    rw [← terminalCharge_eq_rationalCharge]
    by_cases hk : k = a
    · simpa [hk] using hown
    · rw [if_neg hk]
      exact hother j hj k (by simpa using hk)

theorem markRatio_ne_zero_of_injective_chart {G : Type*} [AddCommGroup G]
    (ρ : KummerAction G) (x : ℚ) (hx : 5 ≤ x)
    (ψ : SeamCoefficient.PhaseSpace →+ AddChar G ℂ) (hψ : Function.Injective ψ)
    (hmarks : ∀ i : Fin 4, markRatioCharacter ρ x hx i 0 = ψ (SeamCoefficient.vertices i))
    (a b : Fin 4) (hab : a ≠ b) : markRatioCharacter ρ x hx a b ≠ 0 := by
  rw [markRatio_eq_projective ρ x hx ψ hmarks a b]
  have hinj : Function.Injective SeamCoefficient.vertices := by decide
  intro hz
  have heq : ψ (SeamCoefficient.vertices a - SeamCoefficient.vertices b) = ψ 0 := by
    rw [hz, map_zero]
  exact hab (hinj (sub_eq_zero.mp (hψ heq)))

section PrivateSources

open BrauerPrivateTrajectory BrauerSteeredTrajectory

variable {r : ℕ} {p : Fin r → ℕ} [∀ i, Fact (p i).Prime]
    {c E s H : ℕ} {gaps : List (List Bool)} {clocks : Fin r → ℕ}
    {privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ}

theorem private_middle_ge_five
    (D : PrivatePrimePanelRealization p (fun i => ({i} : Set (Fin r)))
      c gaps clocks E s H privatePrime) (hH : 5 ≤ 2 ^ H) :
    ∀ j ∈ terminalSites D.source (D.clock + s), 5 ≤ orbitMiddle D.source j := by
  intro j hj
  change (5 : ℚ) ≤ ((Collatz.shortcutStep^[j + 1]) D.source : ℚ)
  exact_mod_cast hH.trans (D.middle_high j hj)

/-- On a constructed private trajectory, every non-spectral packet field
and the actual full-Brauer linear independence are supplied by proved data.
Only the focal site coefficient and private-rotation interfaces enter here. -/
def assemble_private_packet (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]
    (D : PrivatePrimePanelRealization p (fun i => ({i} : Set (Fin r)))
      c gaps clocks E s H privatePrime)
    (hH : 5 ≤ 2 ^ H) (hordered : StrictMono clocks) (hlate : ∀ i, 1 < clocks i)
    (embedding : (i : Fin r) → L →+* ℚ_[p i])
    {G : Type} [AddCommGroup G] [Fintype G] (ρ : KummerAction G)
    (hfull : CoversAllEmbeddings ρ (terminalSites D.source (D.clock + s)) (orbitMiddle D.source))
    (ha : ∀ j ∈ terminalSites D.source (D.clock + s), seamFactor (orbitMiddle D.source j) ≠ 0)
    (hsite : ∀ (m : Option (Fin r)) (hx : 5 ≤ orbitMiddle D.source (modeSite clocks m)),
      markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m) ≠ 0 ∧
      fourierCoeff (markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m))
        (logModulus (factorProfile ρ (orbitMiddle D.source (modeSite clocks m)))) ≠ 0)
    (hprivate : ∀ (m : Option (Fin r)) (hx : 5 ≤ orbitMiddle D.source (modeSite clocks m)),
      ∀ j ∈ terminalSites D.source (D.clock + s), j ≠ modeSite clocks m →
      ∃ h : G, markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m) h ≠ 1 ∧
        ∀ k : Fin 4, ρ (Multiplicative.ofAdd h) (generator (markCube (orbitMiddle D.source j) k)) =
          generator (markCube (orbitMiddle D.source j) k))
    (ε : ℝ) (hnear : ∀ σ : M3 ≃ₐ[K] M3,
      ‖(σ (terminalProduct D.source (D.clock + s)) : ℂ) - 1‖ < ε) :
    CompleteTerminalPacket L D.source (D.clock + s) clocks ε := by
  have hsites : ∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites D.source (D.clock + s) := by
    intro m
    cases m with
    | none => exact D.head_site
    | some i => exact D.selected_sites i
  let P := primePanelLocalData L D.toPrimePanelRealization embedding
  exact assemble_terminal_packet L D.source (D.clock + s) clocks ε D.source_pos D.first_hit
    hordered hlate hsites (private_middle_ge_five D hH) ρ hfull ha
    (fun m => hsite m _) (fun m => hprivate m _) hnear
    (actualPairs_independent_of_panel L D.source clocks P)

/-- The constructed source at a prepared height supplies all non-spectral
fields automatically, including every actual conjugate of the complete
product being within the requested precision of one. -/
def assemble_private_packet_high (L : Type u) [Field L] [CharZero L] [Algebra F₀ L]
    (ε : ℝ) (hε : 0 < ε)
    (D : PrivatePrimePanelRealization p (fun i => ({i} : Set (Fin r)))
      c gaps clocks E s H privatePrime)
    (hH : preparationHeight (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε ≤ 2 ^ H)
    (hordered : StrictMono clocks) (hlate : ∀ i, 1 < clocks i)
    (embedding : (i : Fin r) → L →+* ℚ_[p i])
    {G : Type} [AddCommGroup G] [Fintype G] (ρ : KummerAction G)
    (hfull : CoversAllEmbeddings ρ (terminalSites D.source (D.clock + s)) (orbitMiddle D.source))
    (hsite : ∀ (m : Option (Fin r)) (hx : 5 ≤ orbitMiddle D.source (modeSite clocks m)),
      markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m) ≠ 0 ∧
      fourierCoeff (markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m))
        (logModulus (factorProfile ρ (orbitMiddle D.source (modeSite clocks m)))) ≠ 0)
    (hprivate : ∀ (m : Option (Fin r)) (hx : 5 ≤ orbitMiddle D.source (modeSite clocks m)),
      ∀ j ∈ terminalSites D.source (D.clock + s), j ≠ modeSite clocks m →
      ∃ h : G, markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m) h ≠ 1 ∧
        ∀ k : Fin 4, ρ (Multiplicative.ofAdd h) (generator (markCube (orbitMiddle D.source j) k)) =
          generator (markCube (orbitMiddle D.source j) k)) :
    CompleteTerminalPacket L D.source (D.clock + s) clocks ε := by
  have hprep := preparationHeight_spec (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε
  obtain ⟨ha, hnear⟩ := hprep.2 (terminalSites D.source (D.clock + s))
    (fun j => (Collatz.shortcutStep^[j + 1]) D.source) D.site_count_le
    (fun j hj => hH.trans (D.middle_high j hj))
  exact assemble_private_packet L D (hprep.1.trans hH) hordered hlate embedding
    ρ hfull ha hsite hprivate ε hnear

/-- All cross-site cancellation inputs are discharged by the actual
private charge valuations on the complete terminal seam set. Only the
literal focal-site coefficient remains as the analytic input. -/
def assemble_private_packet_from_site_coefficients (L : Type u)
    [Field L] [CharZero L] [Algebra F₀ L]
    (ε : ℝ) (hε : 0 < ε)
    (D : PrivatePrimePanelRealization p (fun i => ({i} : Set (Fin r)))
      c gaps clocks E s H privatePrime)
    (hH : preparationHeight (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε ≤ 2 ^ H)
    (hordered : StrictMono clocks) (hlate : ∀ i, 1 < clocks i)
    (embedding : (i : Fin r) → L →+* ℚ_[p i])
    {G : Type} [AddCommGroup G] [Fintype G] (ρ : KummerAction G)
    (hfull : CoversAllEmbeddings ρ (terminalSites D.source (D.clock + s)) (orbitMiddle D.source))
    (hsite : ∀ (m : Option (Fin r)) (hx : 5 ≤ orbitMiddle D.source (modeSite clocks m)),
      markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m) ≠ 0 ∧
      fourierCoeff (markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m))
        (logModulus (factorProfile ρ (orbitMiddle D.source (modeSite clocks m)))) ≠ 0) :
    CompleteTerminalPacket L D.source (D.clock + s) clocks ε := by
  have hsites : ∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites D.source (D.clock + s) := by
    intro m
    cases m with
    | none => exact D.head_site
    | some i => exact D.selected_sites i
  have hfive : 5 ≤ 2 ^ H :=
    (preparationHeight_spec (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε).1.trans hH
  have hheight := private_middle_ge_five D hfive
  have hprivate := private_modes_of_terminal_valuations D.source (D.clock + s) clocks
    D.terminal_private_valuations hsites hheight ρ hfull
  exact assemble_private_packet_high L ε hε D hH hordered hlate embedding ρ hfull hsite
    (fun m _ => hprivate m)

end PrivateSources

open BrauerPrivateTrajectory

/-- The height threshold is chosen before the private terminal trajectory
and its finite action. Additional constraints on the source can therefore
be kept when the physical coefficients are extracted. -/
theorem high_private_packet_threshold
    (hlim : ∀ p : Fin 4 → ZMod 3,
      Filter.Tendsto (fun n : ℕ => SeamCoefficient.phaseScaledLog n p) Filter.atTop
        (nhds (SeamCoefficient.phaseLeading p)))
    (L : Type u) [Field L] [CharZero L] [Algebra F₀ L] (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {p : Fin r → ℕ} [∀ i, Fact (p i).Prime]
      {c E s H : ℕ} {gaps : List (List Bool)} {clocks : Fin r → ℕ}
      {privatePrime : ChargeIndex (BrauerWordSteering.markedWord ([] :: gaps)) → ℕ},
      ∀ D : PrivatePrimePanelRealization p (fun i => ({i} : Set (Fin r)))
        c gaps clocks E s H privatePrime,
      preparationHeight (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε ≤ 2 ^ H →
      StrictMono clocks → (∀ i, 1 < clocks i) → ((i : Fin r) → L →+* ℚ_[p i]) →
      N ≤ 2^H → Nonempty (CompleteTerminalPacket L D.source (D.clock + s) clocks ε) := by
  classical
  obtain ⟨N, _, hsurvive⟩ := uniform_survival_of_phase_limits hlim
  refine ⟨N, ?_⟩
  intro p _ c E s H gaps clocks privatePrime D hprepared hordered hlate embedding hN
  have hsites : ∀ m : Option (Fin r), modeSite clocks m ∈ terminalSites D.source (D.clock + s) := by
    intro m
    cases m with
    | none => exact D.head_site
    | some i => exact D.selected_sites i
  obtain ⟨A, hfinite, hfull⟩ := SeamPrivateRotation.exists_finite_action_covering_sites
    (terminalSites D.source (D.clock + s)) (orbitMiddle D.source)
  let : Finite A := hfinite
  let : Fintype (Additive A) := Fintype.ofFinite _
  let ρ := SeamPrivateRotation.subgroupAction A
  have hsite : ∀ (m : Option (Fin r)) (hx : 5 ≤ orbitMiddle D.source (modeSite clocks m)),
      markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m) ≠ 0 ∧
      fourierCoeff (markRatioCharacter ρ (orbitMiddle D.source (modeSite clocks m)) hx 0 (modeRight m))
        (logModulus (factorProfile ρ (orbitMiddle D.source (modeSite clocks m)))) ≠ 0 := by
    intro m hx
    let x := (Collatz.shortcutStep^[modeSite clocks m + 1]) D.source
    have hxN : N ≤ x := hN.trans (D.middle_high _ (hsites m))
    let ψ := SeamPrivateRotation.relativeCharacterMap A (orbitMiddle D.source (modeSite clocks m)) hx
    have hψ : Function.Injective ψ := relativeChart_injective_of_terminal_valuations A D.source
      (D.clock + s) D.terminal_private_valuations hfull _ (hsites m) hx
    have hmarks := relativeCharacterMap_vertices A (orbitMiddle D.source (modeSite clocks m)) hx
    have hab : (0 : Fin 4) ≠ modeRight m := by cases m <;> simp [modeRight]
    exact ⟨markRatio_ne_zero_of_injective_chart ρ _ hx ψ hψ hmarks 0 (modeRight m) hab,
      hsurvive x hxN ρ ψ hψ hx hmarks 0 (modeRight m) hab⟩
  exact ⟨assemble_private_packet_from_site_coefficients L ε hε D hprepared hordered hlate
    embedding ρ hfull hsite⟩

/-- All source, field, private-prime, finite-action, complete-profile and
Brauer hypotheses are constructed here. The displayed physical phase
limits are the sole remaining analytic input to this assembly theorem. -/
theorem exists_complete_terminal_packet_of_phase_limits
    (hlim : ∀ p : Fin 4 → ZMod 3,
      Filter.Tendsto (fun n : ℕ => SeamCoefficient.phaseScaledLog n p) Filter.atTop
        (nhds (SeamCoefficient.phaseLeading p)))
    (L : Type u) [Field L] [CharZero L] [Algebra F₀ L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n t : ℕ) (clocks : Fin r → ℕ), Nonempty (CompleteTerminalPacket L n t clocks ε) := by
  classical
  obtain ⟨N, build⟩ := high_private_packet_threshold hlim L r ε hε
  obtain ⟨p, hp, _, hgood, hfamily⟩ :=
    BrauerPrivateTrajectory.number_field_private_panel_terminal_family L (phase L)
      (phase_primitive L) r r (fun i => ({i} : Set (Fin r)))
  let : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  let embedding : (i : Fin r) → L →+* ℚ_[p i] :=
    fun i => (Classical.choice ((hgood i).2.2)).toRingHom
  obtain ⟨c, gaps, clocks, privatePrime, E, hordered, hlate, _, _, hfamily⟩ := hfamily
  let H := max (preparationHeight (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε) N
  have hpow : H ≤ 2 ^ H := (show H < 2 ^ H from Nat.lt_two_pow_self).le
  obtain ⟨s, ⟨D⟩⟩ := hfamily H
  have hprepared : preparationHeight (BrauerWordSteering.markedWord ([] :: gaps)).length ε hε ≤
      2 ^ H := (le_max_left _ _).trans hpow
  exact ⟨D.source, D.clock + s, clocks, build D hprepared hordered hlate embedding
    ((le_max_right _ _).trans hpow)⟩

/-- A complete actual terminating log profile, arbitrarily close to one
in every actual conjugate, contains both inverse directions of the literal
mark-ratio modes giving the prescribed independent actual Brauer classes.
All arithmetic, spectral and analytic suppliers have been discharged. -/
theorem exists_complete_terminal_packet
    (L : Type u) [Field L] [CharZero L] [Algebra F₀ L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n t : ℕ) (clocks : Fin r → ℕ), Nonempty (CompleteTerminalPacket L n t clocks ε) :=
  exists_complete_terminal_packet_of_phase_limits SeamCoefficient.phaseScaledLog_limit L r ε hε

end

end Langlands.BrauerPacketAssembly
