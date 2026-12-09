import Langlands.BrauerTameSteering
import Langlands.BrauerPacketAssembly

/-! A subfamily of the complete packets can be chosen to have integer
radicand representatives prime to 6. No height-dependent congruences are
imposed after the terminal path is chosen. -/
noncomputable section
namespace Langlands.TamePacket
open Collatz.SeamAffineWord BrauerPrivateTrajectory BrauerSteeredTrajectory BrauerTameSteering
open BrauerWordSteering BrauerTerminalClock
open BrauerPacketAssembly

def extraGaps (gaps : List (List Bool)) : List (List Bool) := [tameWord gaps]
def extendedWord (gaps : List (List Bool)) : Word := markedWord ([] :: extraGaps gaps)

theorem extendedWord_eq (gaps : List (List Bool)) :
    extendedWord gaps = fullWord gaps ++ [true,true,false] := by
  simp [extendedWord, extraGaps, fullWord, markedWord]

theorem tame_private_panels {r : ℕ} (p : Fin r → ℕ)
    [∀ i, Fact (p i).Prime] (hinj : Function.Injective p)
    (hlarge : ∀ i, 29 < p i) (hsplit : ∀ i, p i % 3 = 1) :
    ∃ (c : ℕ) (gs : List (List Bool)) (clocks : Fin r → ℕ)
      (pp : ChargeIndex (markedWord ([] :: extraGaps gs)) → ℕ) (E : ℕ),
      StrictMono clocks ∧ (∀ i, 1 < clocks i) ∧ ∀ H : ℕ, ∃ (s : ℕ)
      (D : PrivatePrimePanelRealization p (fun i => ({i} : Set (Fin r)))
        c (extraGaps gs) clocks E s H pp),
        GoodRepresentative (firstRatio (Collatz.shortcutStep D.source)) ∧
        ∀ i, GoodRepresentative (delayedRatio ((Collatz.shortcutStep^[clocks i]) D.source)) := by
  classical
  obtain ⟨c,gs,clocks,hs,hlate,hbound,build⟩ :=
    tame_panel_steering_plan p hinj hlarge hsplit (fun i => ({i} : Set (Fin r)))
  let W := markedWord ([] :: extraGaps gs)
  have hw : W = fullWord gs ++ [true,true,false] := extendedWord_eq gs
  obtain ⟨pp,hinjp,hpp,E,hWE,fam⟩ :=
    private_ending_false_terminal_family W (markedWord_ending_false (extraGaps gs))
      (tameModulus p) c (tameModulus_ne_zero _ fun _ => Fact.out)
      (tameModulus_coprime_two _ (fun _ => Fact.out) hlarge)
  refine ⟨c,gs,clocks,pp,E,hs,hlate,?_⟩
  intro H
  obtain ⟨D⟩ := fam H
  let orig := D.trajectory
  have extended : Admissible (fullWord gs ++ [true,true,false]) (orig.source:ℤ) := by
    rw [← hw]
    exact orig.admitted
  have hadd := ((admissible_append_iff _ _ _).mp extended).1
  let short : TerminalRealization (fullWord gs) (tameModulus p) c E D.exponent :=
    { orig with admitted := hadd }
  obtain ⟨Y,hY⟩ := build E D.exponent short
  have ysrc : Y.source=orig.source := congrArg TerminalRealization.source hY
  let weak : TerminalRealization W (primeSquareModulus p) c E D.exponent :=
    { orig with residue := orig.residue.of_dvd (squares_dvd_tame p) }
  let D' : PrivateTerminalRealization W (primeSquareModulus p) c E H pp :=
    { D with trajectory := weak }
  let X : PrimePanelRealization p (fun i => ({i} : Set (Fin r))) c (extraGaps gs) clocks E D.exponent :=
    { toTerminalRealization := weak
      head_admitted := ysrc ▸ Y.head_admitted
      selected_admitted := ysrc ▸ Y.selected_admitted
      denominator_units := ysrc ▸ Y.denominator_units
      noncube_entries := ysrc ▸ Y.noncube_entries
      cube_entries := ysrc ▸ Y.cube_entries
      local_B := ysrc ▸ Y.local_B
      initial_valuation := ysrc ▸ Y.initial_valuation }
  have bound (i : Fin r) : clocks i+1 < W.length := by
    rw [hw,List.length_append]
    have := hbound i; omega
  obtain ⟨Z,hZ⟩ := enrich_private_panel_eq D' X rfl hlate bound hWE hpp hinjp
  have ze : Z.source=orig.source := congrArg (fun v => v.source) hZ
  refine ⟨D.exponent,Z,?_,?_⟩
  · rw [ze,←ysrc]; exact Y.head_representative
  · intro i; rw [ze,←ysrc]; exact Y.later_representative i

/-- The complete-packet theorem can simultaneously avoid both exceptional
rational primes in the representatives of the selected global characters. -/
theorem exists_tame_complete_packet (L : Type u) [Field L] [CharZero L] [Algebra SeamBaseField.F₀ L]
    [Algebra ℚ L] [FiniteDimensional ℚ L] (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n t : ℕ) (clocks : Fin r → ℕ), Nonempty (CompleteTerminalPacket L n t clocks ε) ∧
      GoodRepresentative (firstRatio (Collatz.shortcutStep n)) ∧
      ∀ i, GoodRepresentative (delayedRatio ((Collatz.shortcutStep^[clocks i]) n)) := by
  classical
  obtain ⟨p,hp,hinj,hp'⟩ := BrauerPrimeSupply.exists_prime_panel L (SeamBaseField.phase L)
    (SeamBaseField.phase_primitive L) r
  let : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  obtain ⟨c,gs,clocks,pp,E,hord,hlate,hfam⟩ :=
    tame_private_panels p hinj (fun i => (hp' i).1) (fun i => (hp' i).2.1)
  obtain ⟨N,build⟩ := high_private_packet_threshold SeamCoefficient.phaseScaledLog_limit L r ε hε
  let H := max (preparationHeight (extendedWord gs).length ε hε) N
  have hH : H ≤ 2^H := (Nat.lt_two_pow_self : H < _).le
  obtain ⟨s,D,hA,hB⟩ := hfam H
  exact ⟨D.source,D.clock+s,clocks,
    build D ((le_max_left _ _).trans hH) hord hlate
      (fun i => (Classical.choice (hp' i).2.2).toRingHom) ((le_max_right _ _).trans hH),
    hA,hB⟩

end Langlands.TamePacket
