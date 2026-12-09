import Mathlib

/-! # Paper 25: mixed shapes counted in their physical triplet clock -/

namespace Collatz.PrescribedContinuations

open Finset

def tileU : List Bool := [true,true,true]
def tileV : List Bool := [true,true,false,true,true,true]

def completeTilings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {tileU}
  | n+2 => (completeTilings (n+1)).image (tileU ++ ·) ∪
      (completeTilings n).image (tileV ++ ·)

private theorem tile_append_injective (u : List Bool) :
    Function.Injective (u ++ ·) := by
  intro a b h
  exact List.append_cancel_left h

private theorem tile_images_disjoint (A B : Finset (List Bool)) :
    Disjoint (A.image (tileU ++ ·)) (B.image (tileV ++ ·)) := by
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hw
  obtain ⟨b,_,hb⟩ := mem_image.mp hw'
  simp [tileU,tileV] at hb

/-- The recurrence is in duration (`U` has duration one, `V` duration two),
not in token count. -/
theorem complete_tilings_card (t : ℕ) : (completeTilings t).card = Nat.fib (t+1) := by
  induction t using Nat.twoStepInduction with
  | zero => simp [completeTilings]
  | one => simp [completeTilings]
  | more n ih ih' =>
    rw [completeTilings, card_union_of_disjoint (tile_images_disjoint _ _),
      card_image_of_injective _ (tile_append_injective _),
      card_image_of_injective _ (tile_append_injective _), ih, ih']
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.fib_add_two (n := n+1)).symm

theorem complete_tilings_length (t : ℕ) {w : List Bool} (hw : w ∈ completeTilings t) :
    w.length = 3*t := by
  induction t using Nat.twoStepInduction generalizing w with
  | zero => simpa [completeTilings] using hw
  | one => simp only [completeTilings, mem_singleton] at hw; subst w; rfl
  | more n ih ih' =>
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      simp [tileU,ih' ha]; omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
      simp [tileV,ih ha]; omega

/-- In token time, denominators vary with the number of `V` tokens. -/
theorem mixed_denominator_clock (j v : ℕ) :
    (8 : ℕ)^j * 8^v = 8^(j+v) := (pow_add _ _ _).symm

end Collatz.PrescribedContinuations
