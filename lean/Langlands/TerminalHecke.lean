import Langlands.TerminalWeightOne
import Langlands.CubicRootTransport
import Langlands.EisensteinPrimeTrace
import Langlands.EisensteinSplitGenerator
import Langlands.EisensteinSplitShell

/-! The local Euler data of the actual normalized cusp form, on the same
source as the surviving mark-ratio modes.  Both halves of the Hecke test
use the genuine analytic q-expansion, not an externally supplied sequence. -/
noncomputable section
namespace Langlands.TerminalHecke
open EisensteinThetaSeries EisensteinThetaCoefficients UpperHalfPlane
open EisensteinResidueDatum BrauerTameSteering
open scoped ModularForm MatrixGroups

theorem level_inclusion {n N : ℕ} (d : n ∣ N) : gamma1Real N ≤ gamma1Real n := by
  apply Subgroup.map_mono
  intro g hg
  obtain ⟨a,b,c⟩ := (CongruenceSubgroup.Gamma1_mem N g).mp hg
  let f := ZMod.castHom d (ZMod n)
  apply (CongruenceSubgroup.Gamma1_mem n g).mpr
  exact ⟨by simpa using congrArg f a, by simpa using congrArg f b, by simpa using congrArg f c⟩

theorem weight_one_hecke {q : ℚ} (hq : q≠0) (h : GoodRepresentative q) :
    ActualWeightOneModularity q hq := by
  classical
  obtain ⟨a,t,hpos,ht,h2,h3,h13,hrep⟩ := h
  let C := datum q hq a h3 t ht hrep
  have odd : Odd C.modulus := TerminalWeightOne.datum_level_odd a hpos h2
  obtain ⟨u,hu,he⟩ := EisensteinResidueEigenweight.datum_has_normOne_nontrivial
    q hq a h3 t ht hrep h13
  let level := 12*EisensteinDiscriminantModule.largeModulus C.modulus
  let bq := 3*q.num.natAbs*q.den
  let ba := 3*a.natAbs
  let bad := [level,bq,ba,t.num.natAbs,t.den]
  let N := bad.prod
  have dvdBad {x : ℕ} (hx : x ∈ bad) : x ∣ N := List.dvd_prod hx
  have ln : level ∣ N := dvdBad (by simp [bad])
  have lq : bq ∣ N := dvdBad (by simp [bad])
  have la : ba ∣ N := dvdBad (by simp [bad])
  have lt₁ : t.num.natAbs ∣ N := dvdBad (by simp [bad])
  have lt₂ : t.den ∣ N := dvdBad (by simp [bad])
  have npos : 0<N := by
    have ha := Int.natAbs_pos.mpr hpos.ne'
    have qn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)
    have tn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht)
    have dq := q.den_pos
    have dt := t.den_pos
    have hm := C.modulus_pos
    dsimp [N,bad,level,bq,ba,EisensteinDiscriminantModule.largeModulus,
      EisensteinDiscriminantModule.smallModulus]
    positivity
  have laws₀ := EisensteinThetaModularity.thetaCuspLaws C odd u hu he
  let laws : ThetaCuspLaws C N := {
    slash_invariant := fun g hg => laws₀.slash_invariant g (level_inclusion ln hg)
    zero_at_cusps := EisensteinThetaModularity.normalizedTheta_zero_at_cusps C N u hu he }
  refine ⟨N,C,cuspFormOfLaws C N laws,npos,lq,(fun _=>rfl),normalizedTheta_first C,?_⟩
  intro p hp good
  let : Fact p.Prime := ⟨hp⟩
  have avoid {v : ℕ} (hv : v ∣ N) : ¬p∣v := fun e => good (e.trans hv)
  have n3 : ¬p∣3 := avoid ((dvd_mul_right 3 a.natAbs).trans la)
  have qd : ¬p∣q.den := avoid ((dvd_mul_left q.den _).trans lq)
  have td := avoid lt₂
  have tn : ¬(p:ℤ) ∣ t.num := fun e => avoid lt₁ (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr e))
  have hcop : IsCoprime (p:ℤ) (3*a) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_mul]
    exact hp.coprime_iff_not_dvd.mpr (avoid la)
  have wp : C.liftedWeight (p,0) = 1 :=
    finiteWeight_scalar a hpos.ne' p hcop
  change (qExpansion 1 C.normalizedTheta).coeff p = _ ∧ ∀ n,
    (qExpansion 1 C.normalizedTheta).coeff (p*n) + eisensteinPrimeDeterminant p *
      (if p∣n then (qExpansion 1 C.normalizedTheta).coeff (n/p) else 0) =
        (qExpansion 1 C.normalizedTheta).coeff p * (qExpansion 1 C.normalizedTheta).coeff n
  by_cases hs : p%3=1
  · obtain ⟨v,hn,hπ,hπ',hna⟩ := EisensteinSplitGenerator.exists_split_generator hs
    let P : EisensteinSplitShell.SplitPrimeData p := ⟨v,hp,hn,hπ,hπ',hna⟩
    have normI : Ideal.absNorm (Ideal.span {integerPoint v})=p := by
      rw [EisensteinSplitGenerator.ideal_norm]
      exact_mod_cast (normIndex_cast v).trans hn
    have trace := EisensteinPrimeTrace.datum_prime_trace q hq a h3 t ht hrep v hπ p hp normI hcop
    have conjv : C.liftedWeight (EisensteinSplitShell.conjugatePoint v) =
        starRingEnd ℂ (C.liftedWeight v) := C.weight_conjugate v
    constructor
    · rw [P.split_qcoeff,show P.point=v from rfl,conjv,
        CubicRootTransport.count_transport q t a hrep qd td tn]
      exact trace
    · intro n
      simpa only [eisensteinPrimeDeterminant,hs,if_true,one_mul] using P.split_qcoeff_recurrence C wp n
  · have h₂ : p%3=2 := by
      have h0 : p%3≠0 := by
        intro e
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e) with v|v
        · omega
        · apply n3; rw [←v]
      omega
    have hc := normalizedTheta_inert C h₂
    constructor
    · rw [hc,CubicRootTransport.inert_count hp h₂ q qd]
      norm_num
    · intro n
      simp only [eisensteinPrimeDeterminant,hs,if_false,hc,zero_mul,neg_one_mul]
      simp only [normalizedTheta_qcoeff,EisensteinHecke.inert_shell_sum C h₂ n,wp,one_mul]
      by_cases hd : p∣n <;> simp [hd]

/-- The full simultaneous result, with nonvacuous cubic splitting counts
and the Hecke recurrence at every good prime for every selected weight-one
form on the actual complete terminal profile. -/
theorem terminal_hecke_packet (L : Type u) [Field L] [CharZero L] [Algebra SeamBaseField.F₀ L]
    [Algebra ℚ L] [FiniteDimensional ℚ L] (r : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ (n t : ℕ) (clocks : Fin r → ℕ)
      (_ : BrauerPacketAssembly.CompleteTerminalPacket L n t clocks ε),
      ∀ m : Option (Fin r), ∃ hq : TerminalWeightOne.labelAt n clocks m ≠ 0,
        ActualWeightOneModularity (TerminalWeightOne.labelAt n clocks m) hq := by
  obtain ⟨n,t,clocks,⟨P⟩,hfirst,hlater⟩ := TamePacket.exists_tame_complete_packet L r ε hε
  refine ⟨n,t,clocks,P,?_⟩
  intro m
  have good : GoodRepresentative (TerminalWeightOne.labelAt n clocks m) := by
    cases m with
    | none => exact hfirst
    | some i => exact hlater i
  obtain ⟨D⟩ := TerminalWeightOne.attached_of_good good
  exact ⟨D.nonzero,weight_one_hecke D.nonzero good⟩

end Langlands.TerminalHecke
