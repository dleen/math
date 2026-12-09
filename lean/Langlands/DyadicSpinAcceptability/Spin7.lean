import Langlands.DyadicSpinAcceptability.Spin7Data

/-! Exact spin and vector models for the finite witness in §4 of Paper 27. -/

namespace DyadicSpinAcceptability.Spin7
open Spin7Data

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def cliff : Array QM := (cliffCodes.map (decode 8)).toArray
def spinGens : List ℕ := genCodes
def vectorGens : List ℕ := vgenCodes
def spins : List ℕ := elemCodes
def vectors : List ℕ := velemCodes

private def atCode (n : ℕ) (A : List ℕ) (i : ℕ) : QM :=
  decode n (A.getD i 0)

private def matrices (n : ℕ) (A : List ℕ) : List QM := A.map (decode n)

noncomputable def E (i : ℕ) : Mat 8 := ev 2 8 (cliff[i]?.getD [])

private theorem cliffWf : ∀ i < 7, wf 8 (cliff[i]?.getD []) = true := by
  have h : rangeAll 0 7 (fun i => wf 8 (cliff[i]?.getD [])) = true := by decide +kernel
  exact fun i hi => rangeAll_spec h i (Nat.zero_le _) hi

theorem clifford_square (i : ℕ) (hi : i < 7) : E i * E i = -1 := by
  have h : rangeAll 0 7 (fun i =>
      mulEq 2 8 (cliff[i]?.getD []) (cliff[i]?.getD []) (negL (mone 8))) = true := by decide +kernel
  have he := ev_mulEq (d := 2) (cliffWf i hi) (rangeAll_spec h i (Nat.zero_le _) hi)
  rw [ev_negL, ev_mone] at he
  exact he.symm

theorem clifford_anticommute (i j : ℕ) (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
    E i * E j = -(E j * E i) := by
  have h : rangeAll 0 7 (fun i => rangeAll 0 7 (fun j =>
      if i = j then true else
      let a := cliff[i]?.getD []
      let b := cliff[j]?.getD []
      let c := fmul 2 b a
      mulEq 2 8 b a c && mulEq 2 8 a b (negL c))) = true := by decide +kernel
  have hij := rangeAll_spec (rangeAll_spec h i (Nat.zero_le _) hi) j (Nat.zero_le _) hj
  simp only [ite_eq_right hne, Bool.and_eq_true] at hij
  have ha := ev_mulEq (d := 2) (cliffWf j hj) hij.1
  have hb := ev_mulEq (d := 2) (cliffWf i hi) hij.2
  rw [ev_negL, ha] at hb
  exact hb.symm

private def productCode (xs : List QM) : QM := xs.foldr (fmul 2) (mone 8)

private theorem productCode_spec (xs : List QM)
    (h : xs.all (wf 8) = true)
    (hc : (List.tails xs).all (fun
      | [] => true
      | a :: as => mulEq 2 8 a (productCode as) (productCode (a :: as))) = true) :
    ev 2 8 (productCode xs) = (xs.map (ev 2 8)).prod := by
  induction xs with
  | nil => exact ev_mone
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.tails_cons] at h hc
    simp only [List.map_cons, List.prod_cons, ← ih h.2 hc.2]
    exact ev_mulEq h.1 hc.1

theorem clifford_volume : E 0 * (E 1 * (E 2 * (E 3 * (E 4 * (E 5 * E 6))))) = -1 := by
  have h := productCode_spec cliff.toList (by decide +kernel) (by decide +kernel)
  have h1 : productCode cliff.toList = negL (mone 8) := by decide +kernel
  rw [h1, ev_negL, ev_mone] at h
  change -1 = E 0 * (E 1 * (E 2 * (E 3 * (E 4 * (E 5 * (E 6 * 1)))))) at h
  simpa only [mul_one] using h.symm

def rowAt (tbl : List (List ℕ)) (g x : ℕ) : ℕ :=
  (tbl.getD g []).getD x 0

def spinTable : List (List ℕ) := table
def vectorTable : List (List ℕ) := vtable

private def parentCheck (G : List ℕ) (P : List (ℕ × ℕ))
    (T : List (List ℕ)) (t : ℕ) : Bool :=
  let (g, p) := P.getD t (0, 0)
  decide (p ≤ t) && decide (g < G.length) &&
    rowAt T g p == t+1

private def stepCheck (n : ℕ) (G L : List ℕ) (T : List (List ℕ)) (g x : ℕ) : Bool :=
  let k := rowAt T g x
  decide (k < L.length) && mulEq 2 n (atCode n G g) (atCode n L x) (atCode n L k)

private theorem closure_from_checks {n : ℕ} (G L : List ℕ) (P : List (ℕ × ℕ))
    (T : List (List ℕ)) (gw : ∀ g < G.length, wf n (atCode n G g) = true)
    (pos : 0 < L.length) (head : atCode n L 0 = mone n)
    (pc : ∀ t, t + 1 < L.length → parentCheck G P T t = true)
    (tc : ∀ g < G.length, ∀ x < L.length, stepCheck n G L T g x = true) :
    (Submonoid.closure (ev 2 n '' {g | g ∈ matrices n G}) : Set (Mat n)) =
      ev 2 n '' {x | x ∈ matrices n L} := by
  have getA (A : List ℕ) (i : ℕ) (hi : i < A.length) :
      (matrices n A)[i]'(by simpa [matrices] using hi) = atCode n A i := by
    simp only [matrices, atCode, List.getElem_map, getD_mem_of_lt _ hi]
  apply closure_eq_of_list _ _ ((matrices n L).map (ev 2 n))
  · ext; simp
  · intro h
    simp only [List.getElem_map]
    rw [getA L 0 pos, head, ev_mone]
  · simpa [matrices] using pos
  · intro t ht
    simp only [matrices, List.length_map] at ht
    have h := pc t ht
    simp only [parentCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hle, hg⟩, hm⟩ := h
    have hp : (P.getD t (0, 0)).2 < L.length := by omega
    refine ⟨ev 2 n (atCode n G (P.getD t (0, 0)).1), ?_, _, hle, ?_⟩
    · refine ⟨_, ?_, rfl⟩
      rw [← getA G _ hg]
      exact List.getElem_mem _
    · simp only [List.getElem_map]
      rw [getA L _ ht, getA L _ hp]
      have he := tc _ hg _ hp
      simp only [stepCheck, hm, Bool.and_eq_true] at he
      exact ev_mulEq (gw _ hg) he.2
  · rintro _ ⟨_, hg, rfl⟩ _ ⟨_, hx, rfl⟩
    obtain ⟨g, hgi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨x, hxi, rfl⟩ := List.getElem_of_mem hx
    have hg' : g < G.length := by simpa only [matrices, List.length_map] using hgi
    have hx' : x < L.length := by simpa only [matrices, List.length_map] using hxi
    have h := tc g hg' x hx'
    simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, hm⟩ := h
    refine ⟨(matrices n L)[rowAt T g x]'(by simpa [matrices] using hk), List.getElem_mem _, ?_⟩
    rw [getA L _ hk, getA G _ hg', getA L _ hx']
    exact ev_mulEq (gw _ hg') hm

private theorem spin_parents (i : ℕ) (hi : i < 383) :
    parentCheck spinGens parents spinTable i = true := by
  have h : rangeAll 0 383 (parentCheck spinGens parents spinTable) = true := by decide +kernel
  exact rangeAll_spec h i (Nat.zero_le _) hi

private theorem spin_step0_h0 : rangeAll 0 24 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h24 : rangeAll 24 48 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h48 : rangeAll 48 72 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h72 : rangeAll 72 96 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h96 : rangeAll 96 120 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h120 : rangeAll 120 144 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h144 : rangeAll 144 168 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h168 : rangeAll 168 192 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h192 : rangeAll 192 216 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h216 : rangeAll 216 240 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h240 : rangeAll 240 264 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h264 : rangeAll 264 288 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h288 : rangeAll 288 312 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h312 : rangeAll 312 336 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h336 : rangeAll 336 360 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0_h360 : rangeAll 360 384 (stepCheck 8 spinGens spins spinTable 0) = true := by cbv

private theorem spin_step0 (i : ℕ) (hi : i < 384) : (stepCheck 8 spinGens spins spinTable 0) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec spin_step0_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec spin_step0_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec spin_step0_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec spin_step0_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec spin_step0_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec spin_step0_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec spin_step0_h144 i (by omega) b168
  by_cases b192 : i < 192
  · exact rangeAll_spec spin_step0_h168 i (by omega) b192
  by_cases b216 : i < 216
  · exact rangeAll_spec spin_step0_h192 i (by omega) b216
  by_cases b240 : i < 240
  · exact rangeAll_spec spin_step0_h216 i (by omega) b240
  by_cases b264 : i < 264
  · exact rangeAll_spec spin_step0_h240 i (by omega) b264
  by_cases b288 : i < 288
  · exact rangeAll_spec spin_step0_h264 i (by omega) b288
  by_cases b312 : i < 312
  · exact rangeAll_spec spin_step0_h288 i (by omega) b312
  by_cases b336 : i < 336
  · exact rangeAll_spec spin_step0_h312 i (by omega) b336
  by_cases b360 : i < 360
  · exact rangeAll_spec spin_step0_h336 i (by omega) b360
  exact rangeAll_spec spin_step0_h360 i (by omega) hi

private theorem spin_step1_h0 : rangeAll 0 24 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h24 : rangeAll 24 48 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h48 : rangeAll 48 72 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h72 : rangeAll 72 96 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h96 : rangeAll 96 120 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h120 : rangeAll 120 144 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h144 : rangeAll 144 168 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h168 : rangeAll 168 192 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h192 : rangeAll 192 216 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h216 : rangeAll 216 240 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h240 : rangeAll 240 264 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h264 : rangeAll 264 288 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h288 : rangeAll 288 312 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h312 : rangeAll 312 336 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h336 : rangeAll 336 360 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1_h360 : rangeAll 360 384 (stepCheck 8 spinGens spins spinTable 1) = true := by cbv

private theorem spin_step1 (i : ℕ) (hi : i < 384) : (stepCheck 8 spinGens spins spinTable 1) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec spin_step1_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec spin_step1_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec spin_step1_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec spin_step1_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec spin_step1_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec spin_step1_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec spin_step1_h144 i (by omega) b168
  by_cases b192 : i < 192
  · exact rangeAll_spec spin_step1_h168 i (by omega) b192
  by_cases b216 : i < 216
  · exact rangeAll_spec spin_step1_h192 i (by omega) b216
  by_cases b240 : i < 240
  · exact rangeAll_spec spin_step1_h216 i (by omega) b240
  by_cases b264 : i < 264
  · exact rangeAll_spec spin_step1_h240 i (by omega) b264
  by_cases b288 : i < 288
  · exact rangeAll_spec spin_step1_h264 i (by omega) b288
  by_cases b312 : i < 312
  · exact rangeAll_spec spin_step1_h288 i (by omega) b312
  by_cases b336 : i < 336
  · exact rangeAll_spec spin_step1_h312 i (by omega) b336
  by_cases b360 : i < 360
  · exact rangeAll_spec spin_step1_h336 i (by omega) b360
  exact rangeAll_spec spin_step1_h360 i (by omega) hi

private theorem spin_step2_h0 : rangeAll 0 24 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h24 : rangeAll 24 48 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h48 : rangeAll 48 72 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h72 : rangeAll 72 96 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h96 : rangeAll 96 120 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h120 : rangeAll 120 144 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h144 : rangeAll 144 168 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h168 : rangeAll 168 192 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h192 : rangeAll 192 216 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h216 : rangeAll 216 240 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h240 : rangeAll 240 264 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h264 : rangeAll 264 288 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h288 : rangeAll 288 312 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h312 : rangeAll 312 336 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h336 : rangeAll 336 360 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2_h360 : rangeAll 360 384 (stepCheck 8 spinGens spins spinTable 2) = true := by cbv

private theorem spin_step2 (i : ℕ) (hi : i < 384) : (stepCheck 8 spinGens spins spinTable 2) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec spin_step2_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec spin_step2_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec spin_step2_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec spin_step2_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec spin_step2_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec spin_step2_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec spin_step2_h144 i (by omega) b168
  by_cases b192 : i < 192
  · exact rangeAll_spec spin_step2_h168 i (by omega) b192
  by_cases b216 : i < 216
  · exact rangeAll_spec spin_step2_h192 i (by omega) b216
  by_cases b240 : i < 240
  · exact rangeAll_spec spin_step2_h216 i (by omega) b240
  by_cases b264 : i < 264
  · exact rangeAll_spec spin_step2_h240 i (by omega) b264
  by_cases b288 : i < 288
  · exact rangeAll_spec spin_step2_h264 i (by omega) b288
  by_cases b312 : i < 312
  · exact rangeAll_spec spin_step2_h288 i (by omega) b312
  by_cases b336 : i < 336
  · exact rangeAll_spec spin_step2_h312 i (by omega) b336
  by_cases b360 : i < 360
  · exact rangeAll_spec spin_step2_h336 i (by omega) b360
  exact rangeAll_spec spin_step2_h360 i (by omega) hi

private theorem spin_step3_h0 : rangeAll 0 24 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h24 : rangeAll 24 48 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h48 : rangeAll 48 72 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h72 : rangeAll 72 96 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h96 : rangeAll 96 120 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h120 : rangeAll 120 144 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h144 : rangeAll 144 168 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h168 : rangeAll 168 192 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h192 : rangeAll 192 216 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h216 : rangeAll 216 240 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h240 : rangeAll 240 264 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h264 : rangeAll 264 288 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h288 : rangeAll 288 312 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h312 : rangeAll 312 336 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h336 : rangeAll 336 360 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3_h360 : rangeAll 360 384 (stepCheck 8 spinGens spins spinTable 3) = true := by cbv

private theorem spin_step3 (i : ℕ) (hi : i < 384) : (stepCheck 8 spinGens spins spinTable 3) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec spin_step3_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec spin_step3_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec spin_step3_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec spin_step3_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec spin_step3_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec spin_step3_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec spin_step3_h144 i (by omega) b168
  by_cases b192 : i < 192
  · exact rangeAll_spec spin_step3_h168 i (by omega) b192
  by_cases b216 : i < 216
  · exact rangeAll_spec spin_step3_h192 i (by omega) b216
  by_cases b240 : i < 240
  · exact rangeAll_spec spin_step3_h216 i (by omega) b240
  by_cases b264 : i < 264
  · exact rangeAll_spec spin_step3_h240 i (by omega) b264
  by_cases b288 : i < 288
  · exact rangeAll_spec spin_step3_h264 i (by omega) b288
  by_cases b312 : i < 312
  · exact rangeAll_spec spin_step3_h288 i (by omega) b312
  by_cases b336 : i < 336
  · exact rangeAll_spec spin_step3_h312 i (by omega) b336
  by_cases b360 : i < 360
  · exact rangeAll_spec spin_step3_h336 i (by omega) b360
  exact rangeAll_spec spin_step3_h360 i (by omega) hi

private theorem spin_step4_h0 : rangeAll 0 24 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h24 : rangeAll 24 48 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h48 : rangeAll 48 72 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h72 : rangeAll 72 96 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h96 : rangeAll 96 120 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h120 : rangeAll 120 144 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h144 : rangeAll 144 168 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h168 : rangeAll 168 192 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h192 : rangeAll 192 216 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h216 : rangeAll 216 240 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h240 : rangeAll 240 264 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h264 : rangeAll 264 288 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h288 : rangeAll 288 312 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h312 : rangeAll 312 336 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h336 : rangeAll 336 360 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4_h360 : rangeAll 360 384 (stepCheck 8 spinGens spins spinTable 4) = true := by cbv

private theorem spin_step4 (i : ℕ) (hi : i < 384) : (stepCheck 8 spinGens spins spinTable 4) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec spin_step4_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec spin_step4_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec spin_step4_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec spin_step4_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec spin_step4_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec spin_step4_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec spin_step4_h144 i (by omega) b168
  by_cases b192 : i < 192
  · exact rangeAll_spec spin_step4_h168 i (by omega) b192
  by_cases b216 : i < 216
  · exact rangeAll_spec spin_step4_h192 i (by omega) b216
  by_cases b240 : i < 240
  · exact rangeAll_spec spin_step4_h216 i (by omega) b240
  by_cases b264 : i < 264
  · exact rangeAll_spec spin_step4_h240 i (by omega) b264
  by_cases b288 : i < 288
  · exact rangeAll_spec spin_step4_h264 i (by omega) b288
  by_cases b312 : i < 312
  · exact rangeAll_spec spin_step4_h288 i (by omega) b312
  by_cases b336 : i < 336
  · exact rangeAll_spec spin_step4_h312 i (by omega) b336
  by_cases b360 : i < 360
  · exact rangeAll_spec spin_step4_h336 i (by omega) b360
  exact rangeAll_spec spin_step4_h360 i (by omega) hi

theorem spin_closure :
    (Submonoid.closure (ev 2 8 '' {g | g ∈ (matrices 8 spinGens)}) : Set (Mat 8)) =
      ev 2 8 '' {x | x ∈ (matrices 8 spins)} := by
  apply closure_from_checks spinGens spins parents spinTable
  · have h : rangeAll 0 5 (fun i => wf 8 (atCode 8 spinGens i)) = true := by decide +kernel
    exact fun i hi => rangeAll_spec h i (Nat.zero_le _) hi
  · decide +kernel
  · decide +kernel
  · exact fun i hi => spin_parents i (by change i + 1 < 384 at hi; omega)
  · intro g hg x hx
    change g < 5 at hg
    interval_cases g
    · exact spin_step0 x hx
    · exact spin_step1 x hx
    · exact spin_step2 x hx
    · exact spin_step3 x hx
    · exact spin_step4 x hx

theorem spin_order :
    (Submonoid.closure (ev 2 8 '' {g | g ∈ (matrices 8 spinGens)}) : Set (Mat 8)).ncard = 384 := by
  rw [spin_closure]
  exact ncard_image_list (irrational_sqrt_two) (by decide +kernel)
    (nodup_decode (codes := elemCodes) (nodup_of_keysDistinct (· % 50002) (by decide +kernel)) (by decide +kernel))

private theorem vector_parents (i : ℕ) (hi : i < 191) :
    parentCheck vectorGens vparents vectorTable i = true := by
  have h : rangeAll 0 191 (parentCheck vectorGens vparents vectorTable) = true := by cbv
  exact rangeAll_spec h i (Nat.zero_le _) hi

private theorem vector_step0_h0 : rangeAll 0 24 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h24 : rangeAll 24 48 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h48 : rangeAll 48 72 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h72 : rangeAll 72 96 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h96 : rangeAll 96 120 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h120 : rangeAll 120 144 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h144 : rangeAll 144 168 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0_h168 : rangeAll 168 192 (stepCheck 7 vectorGens vectors vectorTable 0) = true := by cbv

private theorem vector_step0 (i : ℕ) (hi : i < 192) : (stepCheck 7 vectorGens vectors vectorTable 0) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec vector_step0_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec vector_step0_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec vector_step0_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec vector_step0_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec vector_step0_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec vector_step0_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec vector_step0_h144 i (by omega) b168
  exact rangeAll_spec vector_step0_h168 i (by omega) hi

private theorem vector_step1_h0 : rangeAll 0 24 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h24 : rangeAll 24 48 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h48 : rangeAll 48 72 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h72 : rangeAll 72 96 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h96 : rangeAll 96 120 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h120 : rangeAll 120 144 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h144 : rangeAll 144 168 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1_h168 : rangeAll 168 192 (stepCheck 7 vectorGens vectors vectorTable 1) = true := by cbv

private theorem vector_step1 (i : ℕ) (hi : i < 192) : (stepCheck 7 vectorGens vectors vectorTable 1) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec vector_step1_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec vector_step1_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec vector_step1_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec vector_step1_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec vector_step1_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec vector_step1_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec vector_step1_h144 i (by omega) b168
  exact rangeAll_spec vector_step1_h168 i (by omega) hi

private theorem vector_step2_h0 : rangeAll 0 24 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h24 : rangeAll 24 48 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h48 : rangeAll 48 72 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h72 : rangeAll 72 96 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h96 : rangeAll 96 120 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h120 : rangeAll 120 144 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h144 : rangeAll 144 168 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2_h168 : rangeAll 168 192 (stepCheck 7 vectorGens vectors vectorTable 2) = true := by cbv

private theorem vector_step2 (i : ℕ) (hi : i < 192) : (stepCheck 7 vectorGens vectors vectorTable 2) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec vector_step2_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec vector_step2_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec vector_step2_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec vector_step2_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec vector_step2_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec vector_step2_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec vector_step2_h144 i (by omega) b168
  exact rangeAll_spec vector_step2_h168 i (by omega) hi

private theorem vector_step3_h0 : rangeAll 0 24 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h24 : rangeAll 24 48 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h48 : rangeAll 48 72 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h72 : rangeAll 72 96 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h96 : rangeAll 96 120 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h120 : rangeAll 120 144 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h144 : rangeAll 144 168 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3_h168 : rangeAll 168 192 (stepCheck 7 vectorGens vectors vectorTable 3) = true := by cbv

private theorem vector_step3 (i : ℕ) (hi : i < 192) : (stepCheck 7 vectorGens vectors vectorTable 3) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec vector_step3_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec vector_step3_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec vector_step3_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec vector_step3_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec vector_step3_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec vector_step3_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec vector_step3_h144 i (by omega) b168
  exact rangeAll_spec vector_step3_h168 i (by omega) hi

private theorem vector_step4_h0 : rangeAll 0 24 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h24 : rangeAll 24 48 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h48 : rangeAll 48 72 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h72 : rangeAll 72 96 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h96 : rangeAll 96 120 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h120 : rangeAll 120 144 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h144 : rangeAll 144 168 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4_h168 : rangeAll 168 192 (stepCheck 7 vectorGens vectors vectorTable 4) = true := by cbv

private theorem vector_step4 (i : ℕ) (hi : i < 192) : (stepCheck 7 vectorGens vectors vectorTable 4) i = true := by
  by_cases b24 : i < 24
  · exact rangeAll_spec vector_step4_h0 i (by omega) b24
  by_cases b48 : i < 48
  · exact rangeAll_spec vector_step4_h24 i (by omega) b48
  by_cases b72 : i < 72
  · exact rangeAll_spec vector_step4_h48 i (by omega) b72
  by_cases b96 : i < 96
  · exact rangeAll_spec vector_step4_h72 i (by omega) b96
  by_cases b120 : i < 120
  · exact rangeAll_spec vector_step4_h96 i (by omega) b120
  by_cases b144 : i < 144
  · exact rangeAll_spec vector_step4_h120 i (by omega) b144
  by_cases b168 : i < 168
  · exact rangeAll_spec vector_step4_h144 i (by omega) b168
  exact rangeAll_spec vector_step4_h168 i (by omega) hi

theorem vector_closure :
    (Submonoid.closure (ev 2 7 '' {g | g ∈ (matrices 7 vectorGens)}) : Set (Mat 7)) =
      ev 2 7 '' {x | x ∈ (matrices 7 vectors)} := by
  apply closure_from_checks vectorGens vectors vparents vectorTable
  · have h : rangeAll 0 5 (fun i => wf 7 (atCode 7 vectorGens i)) = true := by decide +kernel
    exact fun i hi => rangeAll_spec h i (Nat.zero_le _) hi
  · decide +kernel
  · decide +kernel
  · exact fun i hi => vector_parents i (by change i + 1 < 192 at hi; omega)
  · intro g hg x hx
    change g < 5 at hg
    interval_cases g
    · exact vector_step0 x hx
    · exact vector_step1 x hx
    · exact vector_step2 x hx
    · exact vector_step3 x hx
    · exact vector_step4 x hx

theorem vector_order :
    (Submonoid.closure (ev 2 7 '' {g | g ∈ (matrices 7 vectorGens)}) : Set (Mat 7)).ncard = 192 := by
  rw [vector_closure]
  exact ncard_image_list (irrational_sqrt_two) (by decide +kernel)
    (nodup_decode (codes := velemCodes) (nodup_of_keysDistinct (· % 50002) (by decide +kernel)) (by decide +kernel))


noncomputable def spin (i : ℕ) : Mat 8 := ev 2 8 (atCode 8 spins i)
noncomputable def vector (i : ℕ) : Mat 7 := ev 2 7 (atCode 7 vectors i)
noncomputable def spinGen (i : ℕ) : Mat 8 := ev 2 8 (atCode 8 spinGens i)
noncomputable def vectorGen (i : ℕ) : Mat 7 := ev 2 7 (atCode 7 vectorGens i)

def project (i : ℕ) : ℕ := projectionIndices.getD i 0
def twist (i : ℕ) : Bool := eps.getD i false

theorem spin_generator_action (g x : ℕ) (hg : g < 5) (hx : x < 384) :
    rowAt spinTable g x < 384 ∧ spin (rowAt spinTable g x) = spinGen g * spin x := by
  have hw : rangeAll 0 5 (fun i => wf 8 (atCode 8 spinGens i)) = true := by decide +kernel
  have ht : stepCheck 8 spinGens spins spinTable g x = true := by
    interval_cases g
    · exact spin_step0 x hx
    · exact spin_step1 x hx
    · exact spin_step2 x hx
    · exact spin_step3 x hx
    · exact spin_step4 x hx
  simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨ht.1, ev_mulEq (rangeAll_spec hw g (Nat.zero_le _) hg) ht.2⟩

theorem vector_generator_action (g x : ℕ) (hg : g < 5) (hx : x < 192) :
    rowAt vectorTable g x < 192 ∧ vector (rowAt vectorTable g x) = vectorGen g * vector x := by
  have hw : rangeAll 0 5 (fun i => wf 7 (atCode 7 vectorGens i)) = true := by decide +kernel
  have ht : stepCheck 7 vectorGens vectors vectorTable g x = true := by
    interval_cases g
    · exact vector_step0 x hx
    · exact vector_step1 x hx
    · exact vector_step2 x hx
    · exact vector_step3 x hx
    · exact vector_step4 x hx
  simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨ht.1, ev_mulEq (rangeAll_spec hw g (Nat.zero_le _) hg) ht.2⟩

theorem projection_twist_generator_action (g x : ℕ) (hg : g < 5) (hx : x < 384) :
    project x < 192 ∧ project (rowAt spinTable g x) = rowAt vectorTable g (project x) ∧
      twist (rowAt spinTable g x) = xor (g == 4) (twist x) := by
  have hc : rangeAll 0 5 (fun g => rangeAll 0 384 (fun x =>
    decide (project x < 192) &&
    (project (rowAt spinTable g x) == rowAt vectorTable g (project x)) &&
    (twist (rowAt spinTable g x) == xor (g == 4) (twist x)))) = true := by decide +kernel
  have h := rangeAll_spec (rangeAll_spec hc g (Nat.zero_le _) hg) x (Nat.zero_le _) hx
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h

theorem projection_two_sheets :
    projectionIndices.insertionSort (· ≤ ·) = (List.range 192).flatMap (fun v => [v,v]) ∧
    (List.range 384).all (fun i =>
      let j := negIdx.getD i 0
      project i == project j && twist i == twist j && !(i == j)) = true := by
  constructor <;> decide +kernel

theorem negative_twist_count : (eps.filter id).length = 192 := by decide +kernel

/-- The parent's word is replayed with the right operand in place of the identity. -/
def multiplyIndex (x y : ℕ) : ℕ :=
  if _hx : x = 0 then y
  else
    let (g,p) := parents.getD (x-1) (0, 0)
    if _hp : p < x then rowAt spinTable g (multiplyIndex p y) else 0
termination_by x

theorem multiplication_table (x y : ℕ) (hx : x < 384) (hy : y < 384) :
    multiplyIndex x y < 384 ∧
    spin (multiplyIndex x y) = spin x * spin y ∧
    vector (project (multiplyIndex x y)) = vector (project x) * vector (project y) ∧
    twist (multiplyIndex x y) = xor (twist x) (twist y) := by
  have h0 : spin 0 = 1 := by
    have he : atCode 8 spins 0 = mone 8 := by decide +kernel
    exact (congrArg (ev 2 8) he).trans ev_mone
  have hv0 : vector (project 0) = 1 := by
    have he : atCode 7 vectors (project 0) = mone 7 := by decide +kernel
    exact (congrArg (ev 2 7) he).trans ev_mone
  have he0 : twist 0 = false := by decide +kernel
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [multiplyIndex, h0, hv0, he0, hy]
    | succ t =>
      let g := (parents.getD t (0, 0)).1
      let p := (parents.getD t (0, 0)).2
      have data := spin_parents t (by omega)
      simp only [parentCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at data
      have hg : g < 5 := data.1.2
      have hp : p < t+1 := Nat.lt_succ_of_le data.1.1
      have hprev := ih p hp (by omega)
      have hact := spin_generator_action g (multiplyIndex p y) hg hprev.1
      have hpAct := projection_twist_generator_action g p hg (by omega)
      have hAct := projection_twist_generator_action g (multiplyIndex p y) hg hprev.1
      have hti : rowAt spinTable g p = t+1 := data.2
      have hspin : spin (t+1) = spinGen g * spin p := by
        rw [← hti]
        exact (spin_generator_action g p hg (by omega)).2
      have hv := (vector_generator_action g (project p) hg hpAct.1).2
      have hv' := (vector_generator_action g (project (multiplyIndex p y)) hg hAct.1).2
      rw [← hpAct.2.1, hti] at hv
      rw [← hAct.2.1] at hv'
      have ht := hpAct.2.2
      rw [hti] at ht
      have hreplay : multiplyIndex (t+1) y = rowAt spinTable g (multiplyIndex p y) := by
        rw [multiplyIndex]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hp, g, p]
      rw [hreplay]
      refine ⟨hact.1, ?_, ?_, ?_⟩
      · rw [hact.2, hprev.2.1, hspin, mul_assoc]
      · rw [hv', hprev.2.2.1, hv, mul_assoc]
      · rw [hAct.2.2, hprev.2.2.2, ht, Bool.xor_assoc]

def traceCode (n : ℕ) (a : QM) : Entry :=
  ((List.range n).map fun i => get a i i).sum

theorem character_value (n : ℕ) (a : QM) :
    Matrix.trace (ev 2 n a) = val 2 (traceCode n a) := by
  change (∑ i : Fin n, val 2 (get a i i)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => val 2 (get a i i)), ← list_sum_range]
  unfold traceCode
  induction (List.range n) with
  | nil => exact (val_zero 2).symm
  | cons i l ih => simp [val_add, ← ih]

theorem exact_trace_distributions :
    let spinTr := (matrices 8 spins).map (traceCode 8)
    let vecTr := (matrices 7 vectors).map (traceCode 7)
    [(32,0), (-32,0), (8,0), (-8,0), (0,0)].map spinTr.count = [1,1,32,32,318] ∧
    [(28,0), (-20,0), (12,0), (4,0), (-4,0)].map vecTr.count = [1,1,15,64,111] := by
  constructor <;> decide +kernel



private def transposeCheck (n : ℕ) (a : QM) : Bool :=
  mulEq 2 n (mT n a) a (mone n)

private theorem transposeCheck_spec {n : ℕ} {a : QM} (h : transposeCheck n a = true) :
    (ev 2 n a).transpose * ev 2 n a = 1 := by
  have hw : wf n (mT n a) = true := by
    simp [wf, mT, tab, List.all_eq_true]
  simpa only [ev_mT, ev_mone] using (ev_mulEq (d := 2) hw h).symm

private theorem orthogonal_closure {n : ℕ} {s : Set (Mat n)}
    (h : ∀ a ∈ s, a.transpose * a = 1) :
    ∀ a ∈ Submonoid.closure s, a.transpose * a = 1 := by
  intro a ha
  induction ha using Submonoid.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ _ ha hb =>
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc a.transpose, ha, one_mul, hb]

theorem spin_orthogonal (a : Mat 8)
    (ha : a ∈ Submonoid.closure (ev 2 8 '' {g | g ∈ matrices 8 spinGens})) :
    a.transpose * a = 1 := by
  apply orthogonal_closure _ a ha
  rintro _ ⟨g, hg, rfl⟩
  apply transposeCheck_spec
  have h : ((matrices 8 spinGens).all (transposeCheck 8)) = true := by decide +kernel
  exact List.all_eq_true.mp h g hg

theorem vector_orthogonal (a : Mat 7)
    (ha : a ∈ Submonoid.closure (ev 2 7 '' {g | g ∈ matrices 7 vectorGens})) :
    a.transpose * a = 1 := by
  apply orthogonal_closure _ a ha
  rintro _ ⟨g, hg, rfl⟩
  apply transposeCheck_spec
  have h : ((matrices 7 vectorGens).all (transposeCheck 7)) = true := by decide +kernel
  exact List.all_eq_true.mp h g hg

private def lcCheck (u : List ℤ) : QM :=
  lcL 8 (u.zip cliff.toList)

noncomputable def cliffordVector (u : List ℤ) : Mat 8 := ev 2 8 (lcCheck u)

private def localCheck (data : ℕ × List ℤ × List ℤ) : Bool :=
  let (i,u,v) := data
  let a := lcCheck u
  let b := lcCheck v
  let c := fmul 2 a b
  let x := atCode 8 spins i
  let y := fmul 2 x c
  let norm : ℤ := (u.map (·^2)).sum * (v.map (·^2)).sum
  wf 8 a && wf 8 x && wf 8 (mT 8 c) &&
    decide (0 < norm) && mulEq 2 8 a b c &&
    mulEq 2 8 (mT 8 c) c (mscal 8 (4*norm, 0)) &&
    mulEq 2 8 x c y && mulEq 2 8 c x (negL y)

private theorem localCheck_spec (data : ℕ × List ℤ × List ℤ) (h : localCheck data = true) :
    let (i,u,v) := data
    let c := cliffordVector u * cliffordVector v
    (∃ q : ℝ, 0 < q ∧ c.transpose * c = q • (1 : Mat 8)) ∧
      c * spin i = -spin i * c := by
  rcases data with ⟨i,u,v⟩
  simp only [localCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hx⟩, hc⟩, hn⟩, hab⟩, hnorm⟩, hxc⟩, hcx⟩ := h
  let c := fmul 2 (lcCheck u) (lcCheck v)
  have he : ev 2 8 c = cliffordVector u * cliffordVector v := ev_mulEq ha hab
  have hc' : wf 8 c = true := by
    simp only [mulEq, Bool.and_eq_true] at hab
    exact hab.1.1
  have Hn := ev_mulEq (d := 2) hc hnorm
  have Hx := ev_mulEq (d := 2) hx hxc
  have Hc := ev_mulEq (d := 2) hc' hcx
  change (∃ q : ℝ, 0 < q ∧
    (cliffordVector u * cliffordVector v).transpose *
      (cliffordVector u * cliffordVector v) = q • (1 : Mat 8)) ∧
    (cliffordVector u * cliffordVector v) * spin i = -spin i * (cliffordVector u * cliffordVector v)
  rw [← he]
  constructor
  · rw [ev_mscal, ev_mT] at Hn
    refine ⟨_, ?_, Hn.symm⟩
    simp only [val, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
    have hn' : (0 : ℝ) < (((u.map (·^2)).sum * (v.map (·^2)).sum : ℤ) : ℝ) := by
      exact_mod_cast hn
    push_cast only [Int.cast_mul] at hn'
    linarith only [hn']
  · change ev 2 8 c * ev 2 8 (atCode 8 spins i) = -ev 2 8 (atCode 8 spins i) * ev 2 8 c
    rw [ev_negL, Hx, ← neg_mul] at Hc
    exact Hc.symm

private def localEntry (k : ℕ) : Bool := localCheck (conjugators.getD k (0,[],[]))

set_option cbv.maxSteps 250000 in
private theorem local_chunk0 : rangeAll 0 12 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk12 : rangeAll 12 24 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk24 : rangeAll 24 36 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk36 : rangeAll 36 48 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk48 : rangeAll 48 60 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk60 : rangeAll 60 72 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk72 : rangeAll 72 84 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk84 : rangeAll 84 96 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk96 : rangeAll 96 108 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk108 : rangeAll 108 120 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk120 : rangeAll 120 132 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk132 : rangeAll 132 144 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk144 : rangeAll 144 156 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk156 : rangeAll 156 168 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk168 : rangeAll 168 180 localEntry = true := by cbv

set_option cbv.maxSteps 250000 in
private theorem local_chunk180 : rangeAll 180 192 localEntry = true := by cbv

/-- The elementwise conjugators are even Clifford products. The scalar (q)
records the squared normalization factor of the two-vector product. -/
theorem local_twist_conjugator (i : ℕ) (hi : i < 384) (ht : twist i = true) :
    ∃ u v : List ℤ, ∃ q : ℝ, 0 < q ∧
      let c := cliffordVector u * cliffordVector v
      c.transpose * c = q • (1 : Mat 8) ∧ c * spin i = -spin i * c := by
  have cover : rangeAll 0 384 (fun i =>
      !twist i || (conjugators.map Prod.fst).contains i) = true := by decide +kernel
  have hm := rangeAll_spec cover i (Nat.zero_le _) hi
  simp only [ht, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_map] at hm
  obtain ⟨⟨j,u,v⟩, hj, rfl⟩ := hm
  obtain ⟨k, hjlt, hjdata⟩ := List.getElem_of_mem hj
  have hjlen : k < 192 := by exact hjlt
  have hall : localCheck (conjugators.getD k (0,[],[])) = true := by
    by_cases h0 : k < 12
    · exact rangeAll_spec local_chunk0 k (by omega) h0
    by_cases h12 : k < 24
    · exact rangeAll_spec local_chunk12 k (by omega) h12
    by_cases h24 : k < 36
    · exact rangeAll_spec local_chunk24 k (by omega) h24
    by_cases h36 : k < 48
    · exact rangeAll_spec local_chunk36 k (by omega) h36
    by_cases h48 : k < 60
    · exact rangeAll_spec local_chunk48 k (by omega) h48
    by_cases h60 : k < 72
    · exact rangeAll_spec local_chunk60 k (by omega) h60
    by_cases h72 : k < 84
    · exact rangeAll_spec local_chunk72 k (by omega) h72
    by_cases h84 : k < 96
    · exact rangeAll_spec local_chunk84 k (by omega) h84
    by_cases h96 : k < 108
    · exact rangeAll_spec local_chunk96 k (by omega) h96
    by_cases h108 : k < 120
    · exact rangeAll_spec local_chunk108 k (by omega) h108
    by_cases h120 : k < 132
    · exact rangeAll_spec local_chunk120 k (by omega) h120
    by_cases h132 : k < 144
    · exact rangeAll_spec local_chunk132 k (by omega) h132
    by_cases h144 : k < 156
    · exact rangeAll_spec local_chunk144 k (by omega) h144
    by_cases h156 : k < 168
    · exact rangeAll_spec local_chunk156 k (by omega) h156
    by_cases h168 : k < 180
    · exact rangeAll_spec local_chunk168 k (by omega) h168
    exact rangeAll_spec local_chunk180 k (by omega) hjlen
  rw [getD_mem_of_lt _ hjlt, hjdata] at hall
  have he := localCheck_spec (j,u,v) hall
  obtain ⟨⟨q,hq,hn⟩,hc⟩ := he
  exact ⟨u,v,q,hq,hn,hc⟩

private noncomputable def signedSwitch (i : ℕ) : Mat 8 := if twist i then -spin i else spin i

theorem local_conjugacy (i : ℕ) (hi : i < 384) :
    ∃ b : Mat 8, b.transpose * b = 1 ∧ b * spin i = signedSwitch i * b := by
  cases ht : twist i with
  | false => exact ⟨1, by simp, by simp [signedSwitch, ht]⟩
  | true =>
    obtain ⟨u,v,q,hq,hn,hc⟩ := local_twist_conjugator i hi ht
    let c := cliffordVector u * cliffordVector v
    let a := (Real.sqrt q)⁻¹
    refine ⟨a • c, ?_, ?_⟩
    · rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, hn, smul_smul, smul_smul]
      have hsq := Real.sq_sqrt hq.le
      have hnz := (Real.sqrt_pos.2 hq).ne'
      change (a * a * q) • (1 : Mat 8) = 1
      rw [← hsq]
      have he : a * a * Real.sqrt q ^ 2 = 1 := by dsimp [a]; field_simp
      rw [he, one_smul]
    · rw [show signedSwitch i = -spin i by simp [signedSwitch, ht],
        smul_mul_assoc, mul_smul_comm, hc]



/-- The four diagonal generators obtained from the first two sign changes
and their conjugates by the simultaneous three-cycle. -/
def weights (k : Fin 4) (i : Fin 7) : ℤ :=
  if (k.val = 0 ∧ (i.val = 1 ∨ i.val = 2)) ∨
     (k.val = 1 ∧ (i.val = 4 ∨ i.val = 5)) ∨
     (k.val = 2 ∧ (i.val = 2 ∨ i.val = 3)) ∨
     (k.val = 3 ∧ (i.val = 5 ∨ i.val = 6))
  then -1 else 1

noncomputable def diagonalTest (k : Fin 4) : Mat 7 :=
  Matrix.diagonal fun i => (weights k i : ℝ)

theorem joint_weights_distinct (i j : Fin 7) (h : i ≠ j) :
    ∃ k : Fin 4, weights k i ≠ weights k j := by
  have hc : ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 4, weights k i ≠ weights k j := by decide +kernel
  exact hc i j h

theorem diagonal_from_joint_weights (A : Mat 7)
    (h : ∀ k : Fin 4, A * diagonalTest k = diagonalTest k * A) :
    A = Matrix.diagonal (Matrix.diag A) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · obtain ⟨k, hk⟩ := joint_weights_distinct i j hij
    have he := congrArg (fun B : Mat 7 => B i j) (h k)
    simp only [diagonalTest, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hn : (weights k i : ℝ) ≠ (weights k j : ℝ) := by exact_mod_cast hk
    have hz : A i j = 0 := by
      have ha : A i j * ((weights k i : ℝ) - (weights k j : ℝ)) = 0 := by
        rw [mul_sub, mul_comm (A i j) (weights k i : ℝ), he, sub_self]
      exact (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hn)
    simpa [Matrix.diagonal_apply, hij] using hz

private def diagFromWeights (n : ℕ) (a : ℕ → ℤ) : QM :=
  tab n fun i j => if i = j then (4*a i, 0) else (0,0)

private theorem ev_diagFromWeights (n : ℕ) (a : ℕ → ℤ) :
    ev 2 n (diagFromWeights n a) = Matrix.diagonal (fun i : Fin n => (a i : ℝ)) := by
  ext i j
  rw [diagFromWeights, ev_tab]
  by_cases h : i = j
  · subst j
    simp [val]
  · have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h, hn, val_zero]

private def weightCode (k : Fin 4) : QM :=
  diagFromWeights 7 (fun i => weights k ⟨i % 7, Nat.mod_lt _ (by decide)⟩)

private theorem ev_weightCode (k : Fin 4) :
    ev 2 7 (weightCode k) = diagonalTest k := by
  rw [weightCode, ev_diagFromWeights]
  congr 1
  funext i
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem vector_diagonal_tests (A : Mat 7)
    (h : ∀ g < 5, A * vectorGen g = vectorGen g * A) :
    ∀ k : Fin 4, A * diagonalTest k = diagonalTest k * A := by
  have h₀ : vectorGen 0 = diagonalTest 0 := by
    rw [← ev_weightCode]; exact congrArg (ev 2 7) (by decide +kernel)
  have h₁ : vectorGen 1 = diagonalTest 1 := by
    rw [← ev_weightCode]; exact congrArg (ev 2 7) (by decide +kernel)
  have c₀ : diagonalTest 2 * vectorGen 2 = vectorGen 2 * diagonalTest 0 := by
    have e : fmul 2 (weightCode 2) (atCode 7 vectorGens 2) =
        fmul 2 (atCode 7 vectorGens 2) (weightCode 0) := by decide +kernel
    have a := ev_mulEq (d := 2) (by decide +kernel : wf 7 (weightCode 2) = true)
      (by decide +kernel : mulEq 2 7 (weightCode 2) (atCode 7 vectorGens 2)
        (fmul 2 (weightCode 2) (atCode 7 vectorGens 2)) = true)
    have b := ev_mulEq (d := 2) (by decide +kernel : wf 7 (atCode 7 vectorGens 2) = true)
      (by decide +kernel : mulEq 2 7 (atCode 7 vectorGens 2) (weightCode 0)
        (fmul 2 (atCode 7 vectorGens 2) (weightCode 0)) = true)
    rw [e, b, ev_weightCode, ev_weightCode] at a
    exact a.symm
  have c₁ : diagonalTest 3 * vectorGen 2 = vectorGen 2 * diagonalTest 1 := by
    have e : fmul 2 (weightCode 3) (atCode 7 vectorGens 2) =
        fmul 2 (atCode 7 vectorGens 2) (weightCode 1) := by decide +kernel
    have a := ev_mulEq (d := 2) (by decide +kernel : wf 7 (weightCode 3) = true)
      (by decide +kernel : mulEq 2 7 (weightCode 3) (atCode 7 vectorGens 2)
        (fmul 2 (weightCode 3) (atCode 7 vectorGens 2)) = true)
    have b := ev_mulEq (d := 2) (by decide +kernel : wf 7 (atCode 7 vectorGens 2) = true)
      (by decide +kernel : mulEq 2 7 (atCode 7 vectorGens 2) (weightCode 1)
        (fmul 2 (atCode 7 vectorGens 2) (weightCode 1)) = true)
    rw [e, b, ev_weightCode, ev_weightCode] at a
    exact a.symm
  have hc := h 2 (by decide)
  have hon : (vectorGen 2).transpose * vectorGen 2 = 1 :=
    transposeCheck_spec (by decide +kernel : transposeCheck 7 (atCode 7 vectorGens 2) = true)
  have hr : vectorGen 2 * (vectorGen 2).transpose = 1 := mul_eq_one_comm.mp hon
  have hzero := h 0 (by decide)
  have hone := h 1 (by decide)
  rw [h₀] at hzero
  rw [h₁] at hone
  have transport (D₀ D₁ : Mat 7) (hd : A * D₀ = D₀ * A)
      (ht : D₁ * vectorGen 2 = vectorGen 2 * D₀) : A * D₁ = D₁ * A := by
    have he : (A * D₁) * vectorGen 2 = (D₁ * A) * vectorGen 2 := by
      rw [mul_assoc, ht, ← mul_assoc, hc, mul_assoc, hd, ← mul_assoc, ← ht, mul_assoc, ← hc, ← mul_assoc]
    have he := congrArg (· * (vectorGen 2).transpose) he
    simpa only [mul_assoc, hr, mul_one] using he
  intro k
  fin_cases k
  · exact hzero
  · exact hone
  · exact transport _ _ hzero c₀
  · exact transport _ _ hone c₁

theorem commuting_vector_is_diagonal (A : Mat 7)
    (h : ∀ g < 5, A * vectorGen g = vectorGen g * A) :
    A = Matrix.diagonal (Matrix.diag A) :=
  diagonal_from_joint_weights A (vector_diagonal_tests A h)

/-- The vector projection's two candidates inside the special orthogonal group. -/
theorem vector_centralizer (A : Mat 7) (hor : A.transpose * A = 1) (hdet : A.det = 1)
    (h : ∀ g < 5, A * vectorGen g = vectorGen g * A) : A = 1 ∨ A = vectorGen 4 := by
  let a := Matrix.diag A
  have ha : A = Matrix.diagonal a := commuting_vector_is_diagonal A h
  have edge (g : ℕ) (hg : g < 5) (i j : Fin 7)
      (hij : get (atCode 7 vectorGens g) i j = (4,0)) : a i = a j := by
    have he := congrArg (fun B : Mat 7 => B i j) (h g hg)
    rw [ha] at he
    change (Matrix.diagonal a * vectorGen g) i j = (vectorGen g * Matrix.diagonal a) i j at he
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hw : vectorGen g i j = 1 := by
      change val 2 (get (atCode 7 vectorGens g) i j) = _
      rw [hij, val_four]
    simpa [hw] using he
  have h₂ : a 2 = a 1 := edge 2 (by decide) 2 1 (by decide +kernel)
  have h₃ : a 3 = a 2 := edge 2 (by decide) 3 2 (by decide +kernel)
  have h₄ : a 4 = a 1 := edge 3 (by decide) 4 1 (by decide +kernel)
  have h₅ : a 5 = a 4 := edge 2 (by decide) 5 4 (by decide +kernel)
  have h₆ : a 6 = a 5 := edge 2 (by decide) 6 5 (by decide +kernel)
  have hs : a 1 * a 1 = 1 := by
    have he := congrArg (fun B : Mat 7 => B 1 1) hor
    simpa [ha, Matrix.diagonal_mul] using he
  have hd : a 0 = 1 := by
    rw [ha, Matrix.det_diagonal, Fin.prod_univ_succ] at hdet
    simp [Fin.prod_univ_succ, h₂, h₃, h₄, h₅, h₆] at hdet
    linear_combination hdet - a 0 * ((a 1)^4+(a 1)^2+1) * hs
  have hb : a 1 = 1 ∨ a 1 = -1 := by
    have he : (a 1 - 1) * (a 1 + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp he with he | he
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hb with hb | hb
  · left
    rw [ha, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hd, hb, h₂, h₃, h₄, h₅, h₆]
  · right
    have hc : vectorGen 4 = Matrix.diagonal (fun i : Fin 7 => if i = 0 then 1 else -1) := by
      have he : (atCode 7 vectorGens 4) = diagFromWeights 7 (fun i => if i = 0 then 1 else -1) :=
        by decide +kernel
      rw [vectorGen, he, ev_diagFromWeights]
      congr 1
      funext i
      by_cases hz : i = 0
      · subst i; simp
      · have hi : i.val ≠ 0 := fun e => hz (Fin.ext e)
        simp [hz, hi]
    rw [ha, hc]
    congr 1
    funext i
    fin_cases i <;> simp [hd, hb, h₂, h₃, h₄, h₅, h₆]

/-- Matrix realization of an ambient Spin cover. The cover kernel and the
generator lifts are explicit inputs. -/
structure SpinCover (G : Type*) [Group G] where
  spinor : G →* Mat 8
  faithful : Function.Injective spinor
  vectorRep : G →* Mat 7
  orthogonal : ∀ g, (vectorRep g).transpose * vectorRep g = 1
  oriented : ∀ g, (vectorRep g).det = 1
  negOne : G
  spinorNeg : spinor negOne = -1
  kernel : ∀ g, vectorRep g = 1 ↔ g = 1 ∨ g = negOne
  generator : Fin 5 → G
  spinorGen : ∀ i, spinor (generator i) = spinGen i.val
  vectorRepGen : ∀ i, vectorRep (generator i) = vectorGen i.val

private theorem swap_scalar_sign :
    spinGen 4 * spinGen 3 = -(spinGen 3 * spinGen 4) := by
  let c := fmul 2 (atCode 8 spinGens 3) (atCode 8 spinGens 4)
  have h₁ : mulEq 2 8 (atCode 8 spinGens 3) (atCode 8 spinGens 4) c = true := by decide +kernel
  have h₂ : mulEq 2 8 (atCode 8 spinGens 4) (atCode 8 spinGens 3) (negL c) = true := by decide +kernel
  unfold spinGen
  rw [← ev_mulEq (by decide +kernel) h₁, ← ev_negL, ev_mulEq (by decide +kernel) h₂]

private theorem spin_gen_ne_zero (i : ℕ) (hi : i < 5) : spinGen i ≠ 0 := by
  have h : rangeAll 0 5 (fun i => transposeCheck 8 (atCode 8 spinGens i)) = true := by decide +kernel
  have he := transposeCheck_spec (rangeAll_spec h i (Nat.zero_le _) hi)
  change (spinGen i).transpose * spinGen i = 1 at he
  intro hz
  rw [hz, mul_zero] at he
  exact zero_ne_one he

variable {G : Type*} [Group G]

private theorem self_neg_zero (a : Mat 8) (h : a = -a) : a = 0 := by
  ext i j
  have he := congrArg (fun m : Mat 8 => m i j) h
  simp only [Matrix.neg_apply, Matrix.zero_apply] at he ⊢
  linarith

theorem ambient_centralizer (S : SpinCover G) (g : G) :
    (∀ i, g * S.generator i = S.generator i * g) ↔ g = 1 ∨ g = S.negOne := by
  constructor
  · intro h
    have hv : ∀ i < 5, S.vectorRep g * vectorGen i = vectorGen i * S.vectorRep g := by
      intro i hi
      simpa only [map_mul, S.vectorRepGen] using congrArg S.vectorRep (h ⟨i,hi⟩)
    rcases vector_centralizer _ (S.orthogonal g) (S.oriented g) hv with h1 | hs
    · exact (S.kernel g).mp h1
    · have hk : S.vectorRep (g * (S.generator 4)⁻¹) = 1 := by
        rw [map_mul, hs, ← (show S.vectorRep (S.generator 4) = vectorGen 4 from S.vectorRepGen 4),
          ← map_mul, mul_inv_cancel, map_one]
      have hcases := (S.kernel _).mp hk
      have hspin : S.spinor g = spinGen 4 ∨ S.spinor g = -spinGen 4 := by
        rcases hcases with h' | h'
        · left
          have he := congrArg (· * S.generator 4) h'
          have hh : g = S.generator 4 := by simpa [mul_assoc] using he
          exact (congrArg S.spinor hh).trans (S.spinorGen 4)
        · right
          have he := congrArg (· * S.generator 4) h'
          have hh : g = S.negOne * S.generator 4 := by simpa [mul_assoc] using he
          rw [hh, map_mul, S.spinorNeg, S.spinorGen, neg_mul, one_mul]
          rfl
      have he := congrArg S.spinor (h 3)
      simp only [map_mul, S.spinorGen] at he
      change S.spinor g * spinGen 3 = spinGen 3 * S.spinor g at he
      have hz : spinGen 3 * spinGen 4 = -(spinGen 3 * spinGen 4) := by
        rcases hspin with hp | hp
        · rw [hp, swap_scalar_sign] at he; exact he.symm
        · rw [hp, neg_mul, mul_neg, swap_scalar_sign, neg_neg] at he; exact he
      have hzero : spinGen 3 * spinGen 4 = 0 := self_neg_zero _ hz
      have horth : (spinGen 3).transpose * spinGen 3 = 1 :=
        transposeCheck_spec (by decide +kernel : transposeCheck 8 (atCode 8 spinGens 3) = true)
      have he := congrArg ((spinGen 3).transpose * ·) hzero
      rw [← mul_assoc, horth, one_mul, mul_zero] at he
      exact (spin_gen_ne_zero 4 (by decide) he).elim
  · rintro (rfl | rfl) i
    · simp
    · apply S.faithful
      simp [S.spinorNeg]

theorem no_global_twist (S : SpinCover G) :
    ¬ ∃ g : G, ∀ i : Fin 5, g * S.generator i =
      (if i = 4 then S.negOne * S.generator i else S.generator i) * g := by
  rintro ⟨g, h⟩
  have hv : ∀ i < 5, S.vectorRep g * vectorGen i = vectorGen i * S.vectorRep g := by
    intro i hi
    have he := congrArg S.vectorRep (h ⟨i,hi⟩)
    have hz := (S.kernel S.negOne).mpr (Or.inr rfl)
    by_cases hk : (⟨i,hi⟩ : Fin 5) = 4
    · have hi4 : i = 4 := congrArg Fin.val hk
      subst i
      simpa [map_mul, S.vectorRepGen, hz] using he
    · simpa [hk, map_mul, S.vectorRepGen] using he
  have hs4 := congrArg S.spinor (h 4)
  simp only [ite_true, map_mul, S.spinorNeg, S.spinorGen, neg_mul, one_mul] at hs4
  change S.spinor g * spinGen 4 = -(spinGen 4 * S.spinor g) at hs4
  rw [← neg_mul] at hs4
  rcases vector_centralizer _ (S.orthogonal g) (S.oriented g) hv with hv | hv
  · obtain (rfl | rfl) := (S.kernel _).mp hv <;>
      simp [S.spinorNeg] at hs4
    · exact spin_gen_ne_zero 4 (by decide) (self_neg_zero _ hs4)
    · exact spin_gen_ne_zero 4 (by decide) (self_neg_zero _ hs4.symm)
  · have he : S.vectorRep (g * (S.generator 4)⁻¹) = 1 := by
      rw [map_mul, hv, ← (show S.vectorRep (S.generator 4) = vectorGen 4 from S.vectorRepGen 4),
        ← map_mul, mul_inv_cancel, map_one]
    have ht := (S.kernel _).mp he
    have hp : S.spinor g = spinGen 4 ∨ S.spinor g = -spinGen 4 := by
      rcases ht with ht | ht
      · left
        have ht := congrArg (· * S.generator 4) ht
        have ht : g = S.generator 4 := by simpa [mul_assoc] using ht
        rw [ht, S.spinorGen]; rfl
      · right
        have ht := congrArg (· * S.generator 4) ht
        have ht : g = S.negOne * S.generator 4 := by simpa [mul_assoc] using ht
        rw [ht, map_mul, S.spinorNeg, S.spinorGen, neg_mul, one_mul]; rfl
    have horth : (spinGen 4).transpose * spinGen 4 = 1 :=
      transposeCheck_spec (by decide +kernel : transposeCheck 8 (atCode 8 spinGens 4) = true)
    have hz : spinGen 4 * spinGen 4 = 0 := by
      apply self_neg_zero
      rcases hp with hp | hp
      · simpa only [hp, neg_mul] using hs4
      · simpa only [hp, neg_mul, mul_neg, neg_neg, mul_comm] using hs4.symm
    have ht := congrArg ((spinGen 4).transpose * ·) hz
    rw [← mul_assoc, horth, one_mul, mul_zero] at ht
    exact spin_gen_ne_zero 4 (by decide) ht



/-- Zero-based coordinate destinations and their signs for the five projections. -/
def signedAxes : List (List (ℕ × Bool)) :=
  [[(0,false),(1,true),(2,true),(3,false),(4,false),(5,false),(6,false)],
   [(0,false),(1,false),(2,false),(3,false),(4,true),(5,true),(6,false)],
   [(0,false),(2,false),(3,false),(1,false),(5,false),(6,false),(4,false)],
   [(0,true),(4,false),(5,false),(6,false),(1,false),(2,false),(3,false)],
   [(0,false),(1,true),(2,true),(3,true),(4,true),(5,true),(6,true)]]

def axisDestination (g i : ℕ) : ℕ × Bool := (signedAxes.getD g []).getD i (0,false)

private def projectionCheck (g i : ℕ) : Bool :=
  let (j,neg) := axisDestination g i
  let v := atCode 7 vectorGens g
  let a := atCode 8 spinGens g
  let e := cliff[i]?.getD []
  let f := cliff[j]?.getD []
  let c := fmul 2 f a
  decide (j < 7) &&
    rangeAll 0 7 (fun k => get v k i == (if k = j then (if neg then -4 else 4,0) else (0,0))) &&
    wf 8 a && wf 8 f && mulEq 2 8 f a c && mulEq 2 8 a e (if neg then negL c else c)

theorem generator_clifford_projection (g i : ℕ) (hg : g < 5) (hi : i < 7) :
    let (j,neg) := axisDestination g i
    j < 7 ∧ (∀ k : Fin 7, vectorGen g k ⟨i,hi⟩ =
      if k.val = j then (if neg then -1 else 1) else 0) ∧
    spinGen g * E i = if neg then -(E j * spinGen g) else E j * spinGen g := by
  have h : rangeAll 0 5 (fun g => rangeAll 0 7 (projectionCheck g)) = true := by decide +kernel
  have he := rangeAll_spec (rangeAll_spec h g (Nat.zero_le _) hg) i (Nat.zero_le _) hi
  unfold projectionCheck at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hj, hv⟩, ha⟩, hf⟩, hc⟩, hprod⟩ := he
  refine ⟨hj, ?_, ?_⟩
  · intro k
    have hk := beq_iff_eq.mp (rangeAll_spec hv k.val (Nat.zero_le _) k.isLt)
    change val 2 (get (atCode 7 vectorGens g) k i) =
      if k.val = (axisDestination g i).1 then
        (if (axisDestination g i).2 then -1 else 1) else 0
    rw [hk]
    by_cases h : k.val = (axisDestination g i).1
    · rw [ite_eq_left h, ite_eq_left h]
      cases (axisDestination g i).2 <;> norm_num [val]
    · rw [ite_eq_right h, ite_eq_right h, val_zero]
  · have H := ev_mulEq (d := 2) ha hprod
    have C := ev_mulEq (d := 2) hf hc
    change spinGen g * E i =
      if (axisDestination g i).2 then -(E (axisDestination g i).1 * spinGen g)
      else E (axisDestination g i).1 * spinGen g
    cases hn : (axisDestination g i).2 <;>
      simpa [hn, ev_negL, C, spinGen, E] using H.symm

theorem negative_scalar_in_spin_image :
    spinGen 0 * spinGen 0 = -1 := by
  have h := ev_mulEq (d := 2) (by decide +kernel : wf 8 (atCode 8 spinGens 0) = true)
    (by decide +kernel : mulEq 2 8 (atCode 8 spinGens 0) (atCode 8 spinGens 0)
      (negL (mone 8)) = true)
  rw [ev_negL, ev_mone] at h
  exact h.symm

theorem volume_commutes (A : Mat 8) :
    (E 0 * (E 1 * (E 2 * (E 3 * (E 4 * (E 5 * E 6)))))) * A =
      A * (E 0 * (E 1 * (E 2 * (E 3 * (E 4 * (E 5 * E 6)))))) := by
  rw [clifford_volume]
  simp



private def coordinatePermutation (g : Fin 5) : Equiv.Perm (Fin 7) :=
  if g = 2 then
    Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 5 6 * Equiv.swap 4 5
  else if g = 3 then Equiv.swap 1 4 * Equiv.swap 2 5 * Equiv.swap 3 6
  else 1

private def coordinateSign (g : Fin 5) (j : Fin 7) : ℤ :=
  if (axisDestination g.val j.val).2 then -1 else 1

theorem vector_generator_det (g : Fin 5) : (vectorGen g.val).det = 1 := by
  have hcode : ∀ g : Fin 5, ∀ i j : Fin 7,
      get (atCode 7 vectorGens g.val) i.val j.val =
        (if coordinatePermutation g i = j then 4*coordinateSign g j else 0, 0) := by
    decide +kernel
  have hmat : vectorGen g.val = (coordinatePermutation g).permMatrix ℝ *
      Matrix.diagonal (fun j => (coordinateSign g j : ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change val 2 (get (atCode 7 vectorGens g.val) i.val j.val) = _
    rw [hcode]
    by_cases h : coordinatePermutation g i = j
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply, h, val]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply, h, val]
  rw [hmat, Matrix.det_mul, Matrix.det_permutation, Matrix.det_diagonal]
  fin_cases g <;>
    norm_num [coordinatePermutation, coordinateSign, axisDestination, signedAxes,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap', Fin.prod_univ_succ]

theorem vector_image_SO (A : Mat 7)
    (hA : A ∈ Submonoid.closure (ev 2 7 '' {g | g ∈ matrices 7 vectorGens})) :
    A.transpose * A = 1 ∧ A.det = 1 := by
  refine ⟨vector_orthogonal A hA, ?_⟩
  induction hA using Submonoid.closure_induction with
  | one => simp
  | mul a b _ _ ha hb => simp [Matrix.det_mul, ha, hb]
  | mem a ha =>
    obtain ⟨c,hc,rfl⟩ := ha
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
    have hil : i < vectorGens.length := by simpa only [matrices, List.length_map] using hi
    have hfi : i < 5 := hil
    have hraw : (matrices 7 vectorGens)[i]'hi = atCode 7 vectorGens i := by
      simp only [matrices, atCode, List.getElem_map, getD_mem_of_lt _ hil]
    exact (congrArg (fun d => (ev 2 7 d).det) hraw).trans (vector_generator_det ⟨i,hfi⟩)


theorem opposite_sheet (i : ℕ) (hi : i < 384) :
    spin (negIdx.getD i 0) = -spin i := by
  have hc : rangeAll 0 384 (fun i =>
      rowAt spinTable 0 (rowAt spinTable 0 i) == negIdx.getD i 0) = true := by decide +kernel
  have he := beq_iff_eq.mp (rangeAll_spec hc i (Nat.zero_le _) hi)
  have h₁ := spin_generator_action 0 i (by decide) hi
  have h₂ := spin_generator_action 0 _ (by decide) h₁.1
  rw [← he, h₂.2, h₁.2, ← mul_assoc, negative_scalar_in_spin_image, neg_mul, one_mul]

end DyadicSpinAcceptability.Spin7
