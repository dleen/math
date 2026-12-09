import DleenCollatz.FlatCycles.AmplitudeFastCheck

/-! # Two-dimensional coverage of all periods and all admissible clock defects -/
namespace Collatz.FlatCycles.AmplitudeGroups
open OddCycle ContinuedFractionCover ContinuedFractionData

def checkGroups (last : ℕ) (dl dh : ℚ) : ℕ → List Group → Bool
  | start, [] => decide (last < start)
  | start, G :: rest => checkValidFast start dl dh G && checkGroups last dl dh (G.last+1) rest

theorem checkGroups_sound {last : ℕ} {dl dh : ℚ} (groups : List Group) :
    ∀ start, checkGroups last dl dh start groups = true → ∀ R,
      start ≤ R → R ≤ last → ∃ a G, Valid a dl dh G ∧ a ≤ R ∧ R ≤ G.last := by
  induction groups with
  | nil =>
    intro start hs R h₁ h₂
    have hh : last < start := of_decide_eq_true hs
    omega
  | cons G rest ih =>
    intro start hs R h₁ h₂
    have hh : checkValidFast start dl dh G = true ∧ checkGroups last dl dh (G.last+1) rest = true := by
      simpa only [checkGroups, Bool.and_eq_true] using hs
    by_cases he : R ≤ G.last
    · exact ⟨start, G, checkValidFast_sound hh.1, h₁, he⟩
    · exact ih (G.last+1) hh.2 R (by omega) h₂

structure Slab where
  upper : ℚ
  groups : List Group
  deriving DecidableEq

def checkSlabs (start last : ℕ) (top : ℚ) : ℚ → List Slab → Bool
  | lower, [] => decide (top ≤ lower)
  | lower, S :: rest => decide (lower < S.upper) && checkGroups last lower S.upper start S.groups &&
      checkSlabs start last top S.upper rest

theorem checkSlabs_sound {start last : ℕ} {top : ℚ} (slabs : List Slab) :
    ∀ lower, checkSlabs start last top lower slabs = true →
      ∀ R, start ≤ R → R ≤ last → ∀ δ : ℝ, (lower : ℝ) < δ → δ ≤ (top : ℝ) →
        ∃ a G dl dh, Valid a dl dh G ∧ a ≤ R ∧ R ≤ G.last ∧ (dl : ℝ) < δ ∧ δ ≤ (dh : ℝ) := by
  induction slabs with
  | nil =>
    intro lower hs R _ _ δ hlo hhi
    have hh : top ≤ lower := of_decide_eq_true hs
    have hhR : (top : ℝ) ≤ lower := Rat.cast_le.mpr hh
    linarith only [hlo, hhi, hhR]
  | cons S rest ih =>
    intro lower hs R h₁ h₂ δ hlo hhi
    have hh : (decide (lower < S.upper) = true ∧ checkGroups last lower S.upper start S.groups = true) ∧
        checkSlabs start last top S.upper rest = true := by
      simpa only [checkSlabs, Bool.and_eq_true] using hs
    by_cases he : δ ≤ (S.upper : ℝ)
    · obtain ⟨a, G, hG, ha, hb⟩ := checkGroups_sound S.groups start hh.1.2 R h₁ h₂
      exact ⟨a, G, lower, S.upper, hG, ha, hb, hlo, he⟩
    · exact ih S.upper hh.2 R h₁ h₂ δ (lt_of_not_ge he) hhi

def headUpper (start last : ℕ) : ℚ :=
  min ((143/207 : ℚ)*start/(3*(start-2 : ℚ))) ((last : ℚ)*(100/69)/(3*399327))

theorem defect_le_headUpper {R : ℕ} [NeZero R] (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) {start last : ℕ}
    (hstart : 3 ≤ start) (hlo : start ≤ R) (hhi : R ≤ last) :
    C.normalizedDefect ≤ (headUpper start last : ℝ) := by
  have hb := C.amplitude_head_bounds hR hamp
  have hsR : (3 : ℝ) ≤ start := by exact_mod_cast hstart
  have hRlo : (start : ℝ) ≤ R := by exact_mod_cast hlo
  have hRhi : (R : ℝ) ≤ last := by exact_mod_cast hhi
  have hs2 : 0 < (start : ℝ)-2 := by linarith only [hsR]
  have hR2 : 0 < (R : ℝ)-2 := by linarith only [hsR, hRlo]
  have hmono : (143/207 : ℝ)*R/(3*((R : ℝ)-2)) ≤
      (143/207 : ℝ)*start/(3*((start : ℝ)-2)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hRlo]
  have hmono₂ : (R : ℝ)*(100/69)/(3*399327) ≤ (last : ℝ)*(100/69)/(3*399327) := by
    linarith only [hRhi]
  push_cast [headUpper]
  exact le_min (hb.2.1.le.trans hmono) (hb.2.2.1.le.trans hmono₂)

structure Piece where
  last : ℕ
  p : ℕ
  q : ℕ
  p' : ℕ
  q' : ℕ
  slabs : List Slab
  deriving DecidableEq

/-- The individual/group range ends below `2^60`; its already-proved 128-bit
enclosure suffices. The 5000-bit enclosure remains in the 1386-term cover. -/
def groupSlopeLo : ℚ := (FiniteAmplitude.betaLo : ℚ)/FiniteAmplitude.scale

def groupSlopeHi : ℚ := (FiniteAmplitude.betaHi : ℚ)/FiniteAmplitude.scale

def PieceValid (start : ℕ) (P : Piece) : Prop :=
  3 ≤ start ∧ start ≤ P.last ∧ P.q ≤ start ∧ P.last < P.q' ∧
    ValidLink groupSlopeLo groupSlopeHi P.p P.q P.p' P.q'

instance (start : ℕ) (P : Piece) : Decidable (PieceValid start P) := by
  unfold PieceValid
  infer_instance

def checkPiece (start : ℕ) (P : Piece) : Bool :=
  decide (PieceValid start P) &&
    checkSlabs start P.last (headUpper start P.last) (1/(P.q+P.q' : ℚ)) P.slabs

def checkPieces : ℕ → List Piece → Bool
  | start, [] => decide (2^60 ≤ start)
  | start, P :: rest => checkPiece start P && checkPieces (P.last+1) rest

/-- A checked piece supplies its cycle contradiction, using exact continued-fraction gaps. -/
theorem piece_excludes {R : ℕ} [NeZero R] (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) {start : ℕ} {P : Piece}
    (hv : PieceValid start P)
    (hs : checkSlabs start P.last (headUpper start P.last) (1/(P.q+P.q' : ℚ)) P.slabs = true)
    (hlo : start ≤ R) (hhi : R ≤ P.last) : False := by
  have hβ : (groupSlopeLo : ℝ) ≤ Real.log 3/Real.log 2 ∧
      Real.log 3/Real.log 2 ≤ (groupSlopeHi : ℝ) := by
    simpa only [groupSlopeLo, groupSlopeHi, Rat.cast_div, Rat.cast_natCast] using FiniteAmplitude.beta_enclosed
  have hg := link_gap_exact hβ hv.2.2.2.2 (hv.2.2.1.trans hlo)
    (hhi.trans_lt hv.2.2.2.1) (C.period : ℤ)
  simp only [Int.cast_natCast] at hg
  change 1/((P.q : ℝ)+P.q') < |C.normalizedDefect| at hg
  rw [abs_of_pos C.normalizedDefect_pos] at hg
  have htop := defect_le_headUpper C hR hamp hv.1 hlo hhi
  have hlow : (((1/(P.q+P.q' : ℚ)) : ℚ) : ℝ) < C.normalizedDefect := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using hg
  obtain ⟨a, G, dl, dh, hG, ha, hb, hd₁, hd₂⟩ :=
    checkSlabs_sound P.slabs _ hs R hlo hhi C.normalizedDefect hlow htop
  exact excludes C hR hamp hG ha hb hd₁ hd₂

theorem checkPieces_sound (pieces : List Piece) :
    ∀ start, checkPieces start pieces = true →
      ∀ R : ℕ, ∀ (_ : NeZero R), start ≤ R → R < 2^60 →
        ∀ C : OddCycle R, R ≠ 1 → (243/100 : ℝ) < C.amplitude := by
  induction pieces with
  | nil =>
    intro start hs R _ hlo hhi
    have hh : 2^60 ≤ start := of_decide_eq_true hs
    omega
  | cons P rest ih =>
    intro start hs R _ hlo hhi C hR
    have hh : (decide (PieceValid start P) = true ∧
        checkSlabs start P.last (headUpper start P.last) (1/(P.q+P.q' : ℚ)) P.slabs = true) ∧
        checkPieces (P.last+1) rest = true := by
      simpa only [checkPieces, checkPiece, Bool.and_eq_true] using hs
    by_cases he : R ≤ P.last
    · by_contra hn
      exact piece_excludes C hR (le_of_not_gt hn) (of_decide_eq_true hh.1.1) hh.1.2 hlo he
    · exact ih (P.last+1) hh.2 R inferInstance (by omega) hhi C hR

end Collatz.FlatCycles.AmplitudeGroups
