import Collatz.N04AEDepartureLawTransfer

/-!
# Actual signed departure payloads and first-return excursion clocks

The departure selector uses the literal full-process prefix cuts. The
future length is the first positive raw return to level zero from the
selected odd signed offset; the departure step is included and subsequent
coasts are excluded. The selected payload retains preceding completed
excursion lengths reconstructed from the genuine exposed prefix. Their
first return has already occurred, making the future filler irrelevant.
-/

namespace Collatz.N04DeparturePayloads

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04StoppedStateLaw Collatz.N04StoppedHoldingMoments
open Collatz.N04DepartureLawTransfer Collatz.N04AEDepartureLawTransfer
open Collatz.N04ExcursionProcess
open scoped Classical BigOperators

local instance departurePayloadMeasurableState : MeasurableSpace State := ⊤
local instance departurePayloadCountableState : Countable State :=
  Function.Injective.countable (f := fun p : State => (p.level, p.offset)) (by
    intro p q h
    rcases p with ⟨s, D⟩
    rcases q with ⟨t, E⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl)

abbrev OddOffset := {x : ℤ // x % 2 ≠ 0}
abbrev Payload := OddOffset × ℝ × (ℕ → ℝ)

def stateOddOffset (p : State) : OddOffset :=
  if h : p.offset % 2 ≠ 0 then ⟨p.offset, h⟩ else ⟨1, by decide⟩

theorem stateOddOffset_eq (p : State) (hp : p.offset % 2 ≠ 0) :
    (stateOddOffset p : ℤ) = p.offset := by simp [stateOddOffset, hp]

def hasDeparture (i : ℕ) (Z : Tape) : Prop := ∃ n, Z ∈ canonicalDepartureCut i n

theorem measurableSet_hasDeparture (i : ℕ) : MeasurableSet {Z | hasDeparture i Z} := by
  have heq : {Z | hasDeparture i Z} = ⋃ n, canonicalDepartureCut i n := by
    ext Z
    simp [hasDeparture]
  rw [heq]
  exact MeasurableSet.iUnion (fun n => measurable_canonicalDepartureCut i n)

def departureCandidate (i : ℕ) (Z : Tape) (n : ℕ) : Prop :=
  Z ∈ canonicalDepartureCut i n ∨ (n = 0 ∧ ¬ hasDeparture i Z)

theorem departureCandidate_exists (i : ℕ) (Z : Tape) : ∃ n, departureCandidate i Z n := by
  by_cases h : hasDeparture i Z
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

def departureTime (i : ℕ) (Z : Tape) : ℕ := Nat.find (departureCandidate_exists i Z)

theorem measurable_departureTime (i : ℕ) : Measurable (departureTime i) := by
  unfold departureTime
  apply measurable_find (departureCandidate_exists i)
  intro n
  by_cases hn : n = 0
  · subst n
    have hm := (measurable_canonicalDepartureCut i 0).union (measurableSet_hasDeparture i).compl
    have heq : {Z | departureCandidate i Z 0} =
        canonicalDepartureCut i 0 ∪ {Z | hasDeparture i Z}ᶜ := by
      ext Z
      simp [departureCandidate]
    rw [heq]
    exact hm
  · have heq : {Z | departureCandidate i Z n} = canonicalDepartureCut i n := by
      ext Z
      simp [departureCandidate, hn]
    rw [heq]
    exact measurable_canonicalDepartureCut i n

theorem departureTime_at_cut (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    departureTime i Z = n := by
  have hs := Nat.find_spec (departureCandidate_exists i Z)
  have hmem : Z ∈ canonicalDepartureCut i (departureTime i Z) := by
    rcases hs with hs | hs
    · exact hs
    · exact (hs.2 ⟨n, hZ⟩).elim
  by_contra h
  exact Set.disjoint_left.1 (canonicalDepartureCuts_disjoint i h) hmem hZ

theorem departure_state_properties (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    (canonicalPath n Z).level = 0 ∧ (canonicalPath n Z).offset % 2 ≠ 0 := by
  have hdep := hZ.2
  simp [canonicalDeparture] at hdep
  exact ⟨hdep.1, by omega⟩

def departureOffset (i : ℕ) (Z : Tape) : OddOffset :=
  stateOddOffset (canonicalPath (departureTime i Z) Z)

def departureDeadline (i : ℕ) (Z : Tape) : ℝ := (departureTime i Z : ℝ)

theorem measurable_selectedState (i : ℕ) :
    Measurable (fun Z => canonicalPath (departureTime i Z) Z) := by
  have hm : Measurable (fun p : Tape × ℕ => canonicalPath p.2 p.1) :=
    measurable_from_prod_countable_left (fun n =>
      (show Measurable (fun Z : Tape => canonicalPath n Z) from measurable_canonicalPath n))
  exact hm.comp (measurable_id.prodMk (measurable_departureTime i))

theorem measurable_departureOffset (i : ℕ) : Measurable (departureOffset i) :=
  (measurable_of_countable stateOddOffset).comp (measurable_selectedState i)

theorem measurable_departureDeadline (i : ℕ) : Measurable (departureDeadline i) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_departureTime i)

theorem departureOffset_at_cut (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    (departureOffset i Z : ℤ) = (canonicalPath n Z).offset := by
  rw [departureOffset, departureTime_at_cut i n Z hZ]
  exact stateOddOffset_eq _ (departure_state_properties i n Z hZ).2

def rawFutureState (x : OddOffset) (r : ℕ) (W : Tape) : State :=
  driverRun advance r (⟨0, (x : ℤ)⟩ : State) W

theorem measurable_rawFutureState (r : ℕ) :
    Measurable (fun p : OddOffset × Tape => rawFutureState p.1 r p.2) := by
  apply measurable_from_prod_countable_right
  intro x
  change Measurable (rawFutureState x r)
  have heq : rawFutureState x r =
      (fun w : Fin r → Bool => rawFutureState x r (extendPrefix r w)) ∘ tapePrefix r := by
    funext W
    apply driverRun_prefix
    intro k hk
    simp [extendPrefix, tapePrefix, hk]
  rw [heq]
  exact (measurable_of_finite _).comp (measurable_prefix r)

def returns (x : OddOffset) (W : Tape) : Prop :=
  ∃ r, 0 < r ∧ (rawFutureState x r W).level = 0

theorem measurableSet_returns :
    MeasurableSet {p : OddOffset × Tape | returns p.1 p.2} := by
  have heq : {p : OddOffset × Tape | returns p.1 p.2} =
      ⋃ r, {p | 0 < r ∧ (rawFutureState p.1 r p.2).level = 0} := by
    ext p
    simp [returns]
  rw [heq]
  apply MeasurableSet.iUnion
  intro r
  by_cases hr : 0 < r
  · simpa only [hr, true_and, Function.comp_apply] using
      measurableSet_eq_fun ((measurable_of_countable State.level).comp
        (measurable_rawFutureState r)) measurable_const
  · simp only [hr, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

def returnCandidate (p : OddOffset × Tape) (r : ℕ) : Prop :=
  (0 < r ∧ (rawFutureState p.1 r p.2).level = 0) ∨ (r = 0 ∧ ¬ returns p.1 p.2)

theorem returnCandidate_exists (p : OddOffset × Tape) : ∃ r, returnCandidate p r := by
  by_cases h : returns p.1 p.2
  · obtain ⟨r, hr⟩ := h
    exact ⟨r, Or.inl hr⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

def firstReturn (p : OddOffset × Tape) : ℕ := Nat.find (returnCandidate_exists p)

theorem measurable_firstReturn : Measurable firstReturn := by
  unfold firstReturn
  apply measurable_find returnCandidate_exists
  intro r
  by_cases hr : r = 0
  · subst r
    have heq : {p | returnCandidate p 0} = {p | returns p.1 p.2}ᶜ := by
      ext p
      simp [returnCandidate]
    rw [heq]
    exact measurableSet_returns.compl
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have heq : {p | returnCandidate p r} =
        {p | (rawFutureState p.1 r p.2).level = 0} := by
      ext p
      simp [returnCandidate, hr, hrpos]
    rw [heq]
    exact measurableSet_eq_fun ((measurable_of_countable State.level).comp
      (measurable_rawFutureState r)) measurable_const

def excursionLength (x : OddOffset) (W : Tape) : ℝ := (firstReturn (x, W) : ℝ)

theorem measurable_excursionLength :
    Measurable (fun p : OddOffset × Tape => excursionLength p.1 p.2) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_firstReturn

theorem excursionLength_nonneg (x : OddOffset) (W : Tape) : 0 ≤ excursionLength x W :=
  Nat.cast_nonneg _

theorem firstReturn_spec (x : OddOffset) (W : Tape) (h : returns x W) :
    0 < firstReturn (x, W) ∧ (rawFutureState x (firstReturn (x, W)) W).level = 0 := by
  have hs := Nat.find_spec (returnCandidate_exists (x, W))
  rcases hs with hs | hs
  · exact hs
  · exact (hs.2 h).elim

/-- The existing absorption theorem makes each signed odd departure's
first raw return finite almost surely. No return/count moment is inferred. -/
theorem returns_ae (x : OddOffset) : ∀ᵐ W ∂clockTapeLaw, returns x W := by
  have hne : (⟨0, (x : ℤ)⟩ : State) ≠ absorbed := by
    intro h
    have hx := congrArg State.offset h
    change (x : ℤ) = 0 at hx
    have hmod : (x : ℤ) % 2 = 0 := by rw [hx]; decide
    exact x.property hmod
  filter_upwards [N04CanonicalTapeLaw.tape_absorption (⟨0, (x : ℤ)⟩ : State)] with W hW
  obtain ⟨n, hn⟩ := hW
  have hnpos : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    subst n
    exact hne hn
  refine ⟨n, hnpos, ?_⟩
  change (driverRun advance n (⟨0, (x : ℤ)⟩ : State) W).level = 0
  rw [hn]
  rfl

theorem firstReturn_ge_two (x : OddOffset) (W : Tape) (h : returns x W) :
    2 ≤ firstReturn (x, W) := by
  have hs := firstReturn_spec x W h
  have hlevel : (rawFutureState x 1 W).level = 1 := by
    cases hb : W 0 <;> simp [rawFutureState, driverRun, advance, x.property, hb]
  by_contra hlt
  have heq : firstReturn (x, W) = 1 := by omega
  rw [heq, hlevel] at hs
  omega

/-- Every strict intermediate raw time lies at a positive level. Thus the
first return includes the departure and excludes every subsequent coast. -/
theorem firstReturn_intermediate_positive (x : OddOffset) (W : Tape)
    {k : ℕ} (hk : 0 < k) (hkr : k < firstReturn (x, W)) :
    0 < (rawFutureState x k W).level := by
  have hn := Nat.find_min (returnCandidate_exists (x, W)) hkr
  by_contra h
  have hz : (rawFutureState x k W).level = 0 := by omega
  exact hn (Or.inl ⟨hk, hz⟩)

theorem firstReturn_prefix {x : OddOffset} {W W' : Tape} {r : ℕ}
    (hr : firstReturn (x, W) = r) (hret : returns x W)
    (hprefix : ∀ k < r, W k = W' k) : firstReturn (x, W') = r := by
  have hspec := firstReturn_spec x W hret
  rw [hr] at hspec
  have hzero : (rawFutureState x r W').level = 0 := by
    rw [rawFutureState, ← driverRun_prefix advance r (⟨0, (x : ℤ)⟩ : State) W W' hprefix]
    exact hspec.2
  have hret' : returns x W' := ⟨r, hspec.1, hzero⟩
  have hle : firstReturn (x, W') ≤ r := Nat.find_min' _ (Or.inl ⟨hspec.1, hzero⟩)
  by_contra hne
  have hlt : firstReturn (x, W') < r := by omega
  have hs' := firstReturn_spec x W' hret'
  have hstate := driverRun_prefix advance (firstReturn (x, W'))
    (⟨0, (x : ℤ)⟩ : State) W W' (fun k hk => hprefix k (hk.trans hlt))
  have hpos := firstReturn_intermediate_positive x W hs'.1 (by simpa [hr] using hlt)
  rw [rawFutureState, hstate] at hpos
  exact (Nat.ne_of_gt hpos) hs'.2

theorem measurable_selectedFuture (i : ℕ) :
    Measurable (fun Z : Tape => shift (departureTime i Z) Z) := by
  have hm : Measurable (fun p : Tape × ℕ => shift p.2 p.1) :=
    measurable_from_prod_countable_left (fun n =>
      (show Measurable (fun Z : Tape => shift n Z) from measurable_shift n))
  exact hm.comp (measurable_id.prodMk (measurable_departureTime i))

def actualExcursionLength (i : ℕ) (Z : Tape) : ℝ :=
  excursionLength (departureOffset i Z) (shift (departureTime i Z) Z)

theorem measurable_actualExcursionLength (i : ℕ) : Measurable (actualExcursionLength i) := by
  have hs : Measurable (fun Z : Tape =>
      (departureOffset i Z, shift (departureTime i Z) Z)) :=
    (measurable_departureOffset i).prodMk (measurable_selectedFuture i)
  have hcomp : Measurable ((fun p : OddOffset × Tape => excursionLength p.1 p.2) ∘
      (fun Z : Tape => (departureOffset i Z, shift (departureTime i Z) Z))) :=
    measurable_excursionLength.comp hs
  exact hcomp

theorem actualExcursionLength_nonneg (i : ℕ) (Z : Tape) : 0 ≤ actualExcursionLength i Z :=
  excursionLength_nonneg _ _

/-- Countably many signed offsets and raw suffix times share a full-measure
return event. Its substitution at the actual random cut establishes
finiteness only; conditional tail laws still use the prefix product law. -/
theorem actualExcursion_returns_ae (i : ℕ) :
    ∀ᵐ Z ∂clockTapeLaw, returns (departureOffset i Z) (shift (departureTime i Z) Z) := by
  have hall : ∀ᵐ Z ∂clockTapeLaw, ∀ x : OddOffset, ∀ n : ℕ, returns x (shift n Z) := by
    apply ae_all_iff.2
    intro x
    apply ae_all_iff.2
    intro n
    apply ae_of_ae_map (measurable_shift n).aemeasurable
    rw [show Measure.map (shift n) clockTapeLaw = clockTapeLaw from iid_shift_law fairBitLaw n]
    exact returns_ae x
  filter_upwards [hall] with Z hZ
  exact hZ (departureOffset i Z) (departureTime i Z)

theorem actualExcursionLength_at_cut (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    actualExcursionLength i Z = excursionLength (departureOffset i Z) (shift n Z) := by
  unfold actualExcursionLength
  rw [departureTime_at_cut i n Z hZ]

theorem canonicalPath_add (m r : ℕ) (Z : Tape) :
    canonicalPath (m + r) Z = driverRun advance r (canonicalPath m Z) (shift m Z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, canonicalPath, ih, driverRun_succ_end]
    rfl

theorem canonical_state_at_cut (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    canonicalPath n Z = (⟨0, (departureOffset i Z : ℤ)⟩ : State) := by
  cases hp : canonicalPath n Z with
  | mk s o =>
    have hs : s = 0 := by
      simpa only [hp] using (departure_state_properties i n Z hZ).1
    have ho : (departureOffset i Z : ℤ) = o := by
      simpa only [hp] using departureOffset_at_cut i n Z hZ
    simp only [hs, ho]

/-- A preceding excursion has returned before the later departure.
This is a deterministic prefix fact, including on exceptional tapes. -/
theorem earlier_return_before_cut (i j n : ℕ) (Z : Tape)
    (hcut : Z ∈ canonicalDepartureCut i n) (hj : j < i) :
    ∃ m < n, Z ∈ canonicalDepartureCut j m ∧
      returns (departureOffset j Z) (shift m Z) ∧
      firstReturn (departureOffset j Z, shift m Z) ≤ n - m := by
  have hcount : canonicalDepartureCount n Z = i := hcut.1
  obtain ⟨m, hm, hmc⟩ := canonical_cut_exists_before n j Z (by omega)
  have hs : rawFutureState (departureOffset j Z) (n - m) (shift m Z) = canonicalPath n Z := by
    unfold rawFutureState
    rw [← canonical_state_at_cut j m Z hmc, ← canonicalPath_add]
    congr 1
    omega
  have hret : returns (departureOffset j Z) (shift m Z) :=
    ⟨n - m, by omega, by rw [hs]; exact (departure_state_properties i n Z hcut).1⟩
  have hle : firstReturn (departureOffset j Z, shift m Z) ≤ n - m :=
    Nat.find_min' _ (Or.inl ⟨by omega, by rw [hs]; exact (departure_state_properties i n Z hcut).1⟩)
  exact ⟨m, hm, hmc, hret, hle⟩

/-- The entire earlier length reads only the exposed prefix at a later
departure. No refresh or future survival conditioning is involved. -/
theorem earlier_length_prefix (i j n : ℕ) (Z Z' : Tape)
    (hcut : Z ∈ canonicalDepartureCut i n) (hj : j < i)
    (hprefix : ∀ k < n, Z k = Z' k) :
    actualExcursionLength j Z = actualExcursionLength j Z' := by
  obtain ⟨m, hm, hmc, hret, hle⟩ := earlier_return_before_cut i j n Z hcut hj
  have hmc' : Z' ∈ canonicalDepartureCut j m :=
    (canonicalDepartureCut_prefix j m Z Z' (fun k hk => hprefix k (hk.trans hm))).1 hmc
  have ho : departureOffset j Z = departureOffset j Z' := by
    unfold departureOffset
    rw [departureTime_at_cut j m Z hmc, departureTime_at_cut j m Z' hmc',
      canonicalPath_prefix m Z Z' (fun k hk => hprefix k (hk.trans hm))]
  have hr := firstReturn_prefix (x := departureOffset j Z) (W := shift m Z) (W' := shift m Z')
    rfl hret (fun k hk => by
      dsimp [shift]
      exact hprefix (m + k) (by omega))
  unfold actualExcursionLength excursionLength
  rw [departureTime_at_cut j m Z hmc, departureTime_at_cut j m Z' hmc', ← ho, hr]

def selectedPayload (i : ℕ) (Z : Tape) : Payload :=
  (departureOffset i Z, departureDeadline i Z,
    fun j => if j < i then actualExcursionLength j Z else 0)

def prefixPayload (i n : ℕ) (w : Fin n → Bool) : Payload :=
  (stateOddOffset (canonicalPath n (extendPrefix n w)), (n : ℝ),
    fun j => if j < i then actualExcursionLength j (extendPrefix n w) else 0)

def payloadOffset (s : Payload) : OddOffset := s.1
def payloadDeadline (s : Payload) : ℝ := s.2.1
def payloadPrevious (s : Payload) (j : ℕ) : ℝ := s.2.2 j

theorem measurable_selectedPayload (i : ℕ) : Measurable (selectedPayload i) := by
  have hm : Measurable (fun Z : Tape => fun j => if j < i then actualExcursionLength j Z else 0) := by
    apply measurable_pi_iff.2
    intro j
    by_cases hj : j < i
    · simpa only [hj, ite_true] using measurable_actualExcursionLength j
    · simpa only [hj, ite_false] using (measurable_const : Measurable (fun _ : Tape => (0 : ℝ)))
  exact (measurable_departureOffset i).prodMk ((measurable_departureDeadline i).prodMk hm)

theorem payload_signed_offset_at_cut (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    (payloadOffset (selectedPayload i Z) : ℤ) = (canonicalPath n Z).offset :=
  departureOffset_at_cut i n Z hZ

theorem payload_deadline_at_cut (i n : ℕ) (Z : Tape) (hZ : Z ∈ canonicalDepartureCut i n) :
    payloadDeadline (selectedPayload i Z) = (n : ℝ) := by
  change (departureTime i Z : ℝ) = (n : ℝ)
  rw [departureTime_at_cut i n Z hZ]

theorem selectedPayload_prefix (i n : ℕ) : ∀ᵐ Z ∂clockTapeLaw, Z ∈ canonicalDepartureCut i n →
    selectedPayload i Z = prefixState n (prefixPayload i n) Z := by
  apply ae_of_all
  intro Z hcut
  have hprefix : ∀ k < n, Z k = extendPrefix n (tapePrefix n Z) k := by
    intro k hk
    simp [extendPrefix, tapePrefix, hk]
  have hpath := canonicalPath_prefix n Z _ hprefix
  have htime := departureTime_at_cut i n Z hcut
  unfold selectedPayload prefixState prefixPayload departureOffset departureDeadline
  rw [htime, hpath]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext j
      change (if j < i then actualExcursionLength j Z else 0) =
        (if j < i then actualExcursionLength j (extendPrefix n (tapePrefix n Z)) else 0)
      by_cases hj : j < i
      · rw [ite_eq_left hj, ite_eq_left hj]
        exact earlier_length_prefix i j n Z _ hcut hj hprefix
      · simp [hj]

/-- Actual offsets, deadlines, future lengths and literal cuts instantiate
the AE source, with preceding lengths proved prefix determined. No
one-excursion budget or M moment is assumed here. -/
def canonical_payload_source :
    AEPrefixDepartureSource canonicalFiniteDepartureCount actualExcursionLength departureDeadline
      departureOffset excursionLength payloadOffset payloadDeadline payloadPrevious := by
  refine {
    cuts := canonicalCutCylinder
    selectedPrefix := prefixPayload
    selected := selectedPayload
    measurableCount := measurable_canonicalFiniteDepartureCount
    measurableSelected := measurable_selectedPayload
    measurableExcursion := measurable_actualExcursionLength
    measurableOffset := measurable_departureOffset
    measurableCuts := fun _ _ => (Set.toFinite _).measurableSet
    disjointCuts := ?_
    activeUnion := canonical_activeUnion_ae
    selectedAtCut := ?_
    excursionAtCut := ?_
    offsetSelected := fun _ => ae_of_all _ (fun _ => rfl)
    deadlineSelected := fun _ => ae_of_all _ (fun _ => rfl)
    previousSelected := ?_
  }
  · intro i n m hnm
    simp only [← canonicalDepartureCut_eq_prefixEvent]
    exact canonicalDepartureCuts_disjoint i hnm
  · intro i n
    simpa only [← canonicalDepartureCut_eq_prefixEvent] using
      selectedPayload_prefix i n
  · intro i n
    apply ae_of_all
    intro Z hZ
    rw [← canonicalDepartureCut_eq_prefixEvent] at hZ
    exact actualExcursionLength_at_cut i n Z hZ
  · intro i
    apply ae_of_all
    intro Z j hj
    simp [payloadPrevious, selectedPayload, hj]

end
end Collatz.N04DeparturePayloads
