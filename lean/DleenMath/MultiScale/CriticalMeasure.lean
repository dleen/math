import DleenMath.MultiScale.FrostmanAndCapacity
import DleenMath.MultiScale.ThinAndForcedLoops
import DleenMath.MultiScale.CriticalMeasureAndCertificates
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.MeasureTheory.Function.Egorov

/-!
# Infinite critical Hausdorff measure and exact survivor geometry for Paper 02

This module proves `thm:infinite` unconditionally: general compact-group
survivors have arbitrarily small critical Frostman caps, have infinite
critical Hausdorff measure, and have divergent normalized finite-cover counts
at the stated exponential scale. It also proves the stationary atomless
marginals in both models of `thm:thin` and the shared circle-core identities.

The critical-measure proof constructs a stationary uniform law on compact
past histories. A bounded pointwise ergodic theorem supplies exactly invariant
frequency cells; conditioning on such a cell preserves uniform raw branches.
A positive-mass frequency window then yields the discrete critical cap. The
last step compares adjacent geometric scales with the actual critical gauge.
The large finite-certificate module is imported unchanged.
-/

namespace DleenMath.MultiScale.CriticalMeasure

open Set Metric MeasureTheory Filter
open DleenMath.MultiScale.ForwardCoreAndThin
open DleenMath.MultiScale.ThinAndForcedLoops
open DleenMath.MultiScale.TwoScaleCovering
open DleenMath.MultiScale.MultiScaleRigidityBook
open DleenMath.MultiScale.CriticalMeasureAndCertificates.CircleCertificates
open scoped ENNReal NNReal Topology

namespace SharedCircleCore

abbrev Arcs := List (ℕ × ℕ)
abbrev SignedArcs := List (ℤ × ℤ)

def realHit (L : SignedArcs) (t : ℝ) : Prop :=
  ∃ p ∈ L, (p.1 : ℝ) ≤ t ∧ t ≤ p.2

def sampleHit (L : SignedArcs) (s : ℤ) : Bool :=
  L.any fun p => decide (2*p.1 ≤ s ∧ s ≤ 2*p.2)

/-- Integer endpoints make membership constant throughout every open unit cell. -/
theorem sampleHit_sound (L : SignedArcs) {t : ℝ} {k : ℤ}
    (hlo : (k : ℝ) ≤ t) (hhi : t < (k : ℝ)+1) :
    realHit L t ↔ sampleHit L (if t = (k : ℝ) then 2*k else 2*k+1) = true := by
  unfold realHit sampleHit
  rw [List.any_eq_true]
  apply exists_congr
  intro p
  apply and_congr_right'
  rw [decide_eq_true_eq]
  by_cases he : t = (k : ℝ)
  · rw [ite_eq_left he, he]
    constructor
    · rintro ⟨h1,h2⟩
      have h1' : p.1 ≤ k := by exact_mod_cast h1
      have h2' : k ≤ p.2 := by exact_mod_cast h2
      omega
    · rintro ⟨h1,h2⟩
      constructor
      · exact_mod_cast (by omega : p.1 ≤ k)
      · exact_mod_cast (by omega : k ≤ p.2)
  · rw [ite_eq_right he]
    have hk : (k : ℝ) < t := lt_of_le_of_ne hlo (Ne.symm he)
    have hatom : (p.1 : ℝ) ≤ t ∧ t ≤ p.2 ↔ p.1 ≤ k ∧ k+1 ≤ p.2 := by
      constructor
      · rintro ⟨h1,h2⟩
        have ha : p.1 < k+1 := by exact_mod_cast (h1.trans_lt hhi)
        have hb : k < p.2 := by exact_mod_cast (hk.trans_le h2)
        omega
      · rintro ⟨h1,h2⟩
        exact ⟨(show (p.1 : ℝ) ≤ k by exact_mod_cast h1).trans hlo,
          hhi.le.trans (by exact_mod_cast h2)⟩
    rw [hatom]
    omega

/-- Finite endpoint and midpoint comparison for a core membership formula. -/
def checkRelation (q : ℕ) (A B C R : SignedArcs) : Bool :=
  (List.range (4*q)).all fun s =>
    sampleHit R s == (sampleHit A s && (sampleHit B s || sampleHit C s))

theorem checkRelation_sound {q : ℕ} {A B C R : SignedArcs}
    (hc : checkRelation q A B C R = true) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 2*q) :
    realHit R t ↔ realHit A t ∧ (realHit B t ∨ realHit C t) := by
  let k : ℤ := ⌊t⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr ht0
  have hklo : (k : ℝ) ≤ t := Int.floor_le t
  have hkhi : t < (k : ℝ)+1 := Int.lt_floor_add_one t
  have hkq : k < 2*(q : ℤ) := by exact_mod_cast (hklo.trans_lt ht1)
  let s : ℤ := if t = (k : ℝ) then 2*k else 2*k+1
  have hs0 : 0 ≤ s := by dsimp [s]; split_ifs <;> omega
  have hsq : s.toNat < 4*q := by
    have : s < 4*(q : ℤ) := by dsimp [s]; split_ifs <;> omega
    omega
  have he := List.all_eq_true.mp hc s.toNat (List.mem_range.mpr hsq)
  have hs : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs0
  change (sampleHit R (s.toNat : ℤ) == _) = true at he
  rw [hs, beq_iff_eq] at he
  rw [sampleHit_sound R hklo hkhi, sampleHit_sound A hklo hkhi,
    sampleHit_sound B hklo hkhi, sampleHit_sound C hklo hkhi]
  change sampleHit R s = true ↔ _
  rw [he, Bool.and_eq_true, Bool.or_eq_true]

private theorem coe_sub_int (t : ℝ) (j : ℤ) :
    ((t - (j : ℝ) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  apply QuotientAddGroup.eq.mpr
  exact ⟨j, by simp [zsmul_eq_mul]⟩

private theorem nsmul_coe (n : ℕ) (t : ℝ) :
    n • (t : UnitAddCircle) = (((n : ℝ)*t : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- Membership in a rational arc union, with its integer lift made explicit. -/
theorem mem_arcUnion_iff_lift {q : ℕ} (hq : 0 < q) (arcs : Arcs) (t : ℝ) :
    (t : UnitAddCircle) ∈ arcUnion q arcs ↔
      ∃ p ∈ arcs, ∃ j : ℤ, (p.1 : ℝ) ≤ q*(t-j) ∧ q*(t-j) ≤ p.2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨p,hp,hup⟩ := mem_iUnion₂.mp hu
    obtain ⟨j,hj⟩ := QuotientAddGroup.eq.mp he
    have hj' : (j : ℝ) = t-u := by
      norm_num [zsmul_eq_mul] at hj
      linarith
    refine ⟨p,List.mem_toFinset.mp hp,j,?_,?_⟩
    · have := (div_le_iff₀ hqR).mp hup.1; nlinarith
    · have := (le_div_iff₀ hqR).mp hup.2; nlinarith
  · rintro ⟨p,hp,j,h1,h2⟩
    refine ⟨t-j,mem_iUnion₂.mpr ⟨p,List.mem_toFinset.mpr hp,?_,?_⟩,coe_sub_int t j⟩
    · exact (div_le_iff₀ hqR).mpr (by nlinarith)
    · exact (le_div_iff₀ hqR).mpr (by nlinarith)

def signed (arcs : Arcs) : SignedArcs := arcs.map fun p => (p.1,p.2)

theorem realHit_signed_iff (arcs : Arcs) (t : ℝ) :
    realHit (signed arcs) t ↔ ∃ p ∈ arcs, (p.1 : ℝ) ≤ t ∧ t ≤ p.2 := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ⟨p,hp,h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨(p.1,p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,h⟩

def scaleSigned (m : ℤ) (arcs : SignedArcs) : SignedArcs :=
  arcs.map fun p => (m*p.1,m*p.2)

def scaleArcs (m : ℕ) (arcs : Arcs) : Arcs :=
  arcs.map fun p => (m*p.1,m*p.2)

def Interior (q : ℕ) (arcs : Arcs) : Prop :=
  ∀ p ∈ arcs, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < q

instance interiorDecidable (q : ℕ) (arcs : Arcs) : Decidable (Interior q arcs) := by
  unfold Interior
  infer_instance

/-- The representative in `[0,1)` needs no nonzero period for interior arcs. -/
theorem mem_arcUnion_normalized {q : ℕ} (hq : 0 < q) {arcs : Arcs}
    (hi : Interior q arcs) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (t : UnitAddCircle) ∈ arcUnion q arcs ↔ realHit (signed arcs) (q*t) := by
  rw [mem_arcUnion_iff_lift hq]
  rw [realHit_signed_iff]
  constructor
  · rintro ⟨p,hp,j,h1,h2⟩
    have hpI := hi p hp
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have ha : (0 : ℝ) < p.1 := by exact_mod_cast hpI.1
    have hb : (p.2 : ℝ) < q := by exact_mod_cast hpI.2.2
    have hjlo : (-1 : ℤ) < j := by
      exact_mod_cast (show (-1 : ℝ) < j by nlinarith [ht.1])
    have hjhi : j < (1 : ℤ) := by
      exact_mod_cast (show (j : ℝ) < 1 by nlinarith [ht.2])
    have hj : j = 0 := by omega
    exact ⟨p,hp,by simpa [hj] using h1,by simpa [hj] using h2⟩
  · rintro ⟨p,hp,h1,h2⟩
    exact ⟨p,hp,0,by simpa using h1,by simpa using h2⟩

/-- Multiplication of a circle arc union multiplies its endpoint numerators. -/
theorem nsmul_image_arcUnion {m : ℕ} (hm : 0 < m) (q : ℕ) (arcs : Arcs) :
    (fun x : UnitAddCircle => m • x) '' arcUnion q arcs = arcUnion q (scaleArcs m arcs) := by
  classical
  ext x
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨p,hp,hpt⟩ := mem_iUnion₂.mp ht
    change m • (t : UnitAddCircle) ∈ _
    rw [nsmul_coe]
    refine ⟨m*t,mem_iUnion₂.mpr ⟨(m*p.1,m*p.2),?_,?_,?_⟩,rfl⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,List.mem_toFinset.mp hp,rfl⟩)
    · simpa only [Nat.cast_mul, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hpt.1 (Nat.cast_nonneg m)
    · simpa only [Nat.cast_mul, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hpt.2 (Nat.cast_nonneg m)
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨p,hp,hpt⟩ := mem_iUnion₂.mp ht
    obtain ⟨p,hpin,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine ⟨((t/(m:ℝ) : ℝ) : UnitAddCircle),?_,?_⟩
    · refine ⟨t/m,mem_iUnion₂.mpr ⟨p,List.mem_toFinset.mpr hpin,?_,?_⟩,rfl⟩
      · apply (le_div_iff₀ hmR).mpr
        convert hpt.1 using 1; push_cast; ring
      · apply (div_le_iff₀ hmR).mpr
        convert hpt.2 using 1; push_cast; ring
    · change m • ((t/(m:ℝ) : ℝ) : UnitAddCircle) = (t : UnitAddCircle)
      rw [nsmul_coe, mul_div_cancel₀ _ hmR.ne']

def periodicArcs (q m n : ℕ) (arcs : Arcs) : SignedArcs :=
  (List.range (m+n)).flatMap fun (k : ℕ) => arcs.map fun p =>
    ((m : ℤ)*p.1 + (q : ℤ)*((k : ℤ)-m),
     (m : ℤ)*p.2 + (q : ℤ)*((k : ℤ)-m))

theorem realHit_periodic_iff (q m n : ℕ) (arcs : Arcs) (t : ℝ) :
    realHit (periodicArcs q m n arcs) t ↔
      ∃ k : ℕ, k < m+n ∧ ∃ p ∈ arcs,
        (m : ℝ)*p.1 + q*((k : ℝ)-m) ≤ t ∧ t ≤ (m : ℝ)*p.2 + q*((k : ℝ)-m) := by
  constructor
  · rintro ⟨r,hr,h1,h2⟩
    obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ⟨k,List.mem_range.mp hk,p,hp,by exact_mod_cast h1,by exact_mod_cast h2⟩
  · rintro ⟨k,hk,p,hp,h1,h2⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,List.mem_map.mpr ⟨p,hp,rfl⟩⟩,?_,?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2

/-- A bounded list of periods represents each multiplied arc exactly. -/
theorem nsmul_mem_periodic {q m n : ℕ} (hq : 0 < q) (hm : 0 < m) (hn : 0 < n)
    {arcs : Arcs} (hi : Interior q arcs) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    n • (t : UnitAddCircle) ∈ arcUnion q (scaleArcs m arcs) ↔
      realHit (periodicArcs q m n arcs) (n*q*t) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [nsmul_coe, mem_arcUnion_iff_lift hq, realHit_periodic_iff]
  constructor
  · rintro ⟨r,hr,j,h1,h2⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have hpI := hi p hp
    have ha : (0 : ℝ) < p.1 := by exact_mod_cast hpI.1
    have hb : (p.2 : ℝ) < q := by exact_mod_cast hpI.2.2
    push_cast at h1 h2
    have hu0 : 0 < (n : ℝ)*t-j := by nlinarith
    have hu1 : (n : ℝ)*t-j < m := by nlinarith
    have hnt0 : (0 : ℝ) ≤ n*t := mul_nonneg hnR.le ht.1
    have hnt1 : (n : ℝ)*t < n := by nlinarith [ht.2]
    have hj0 : -(m : ℤ) < j := by exact_mod_cast (show -(m : ℝ) < j by linarith)
    have hj1 : j < (n : ℤ) := by exact_mod_cast (show (j : ℝ) < n by linarith)
    let k := (j+(m : ℤ)).toNat
    have hkj : (k : ℤ) = j+m := Int.toNat_of_nonneg (by omega)
    have hk : k < m+n := by omega
    have hkr : (k : ℝ) = (j : ℝ)+m := by exact_mod_cast hkj
    refine ⟨k,hk,p,hp,?_,?_⟩
    · rw [hkr]; nlinarith
    · rw [hkr]; nlinarith
  · rintro ⟨k,hk,p,hp,h1,h2⟩
    refine ⟨(m*p.1,m*p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,(k : ℤ)-m,?_,?_⟩
    · push_cast; nlinarith
    · push_cast; nlinarith

theorem realHit_scale_two (L : SignedArcs) (t : ℝ) :
    realHit (scaleSigned 2 L) (2*t) ↔ realHit L t := by
  constructor
  · rintro ⟨r,hr,h1,h2⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    push_cast at h1 h2
    exact ⟨p,hp,by linarith,by linarith⟩
  · rintro ⟨p,hp,h1,h2⟩
    refine ⟨(2*p.1,2*p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,?_,?_⟩ <;> push_cast <;> linarith

def checkCore (q : ℕ) (arcs result : Arcs) : Bool :=
  checkRelation q (scaleSigned 2 (signed arcs)) (periodicArcs q 1 2 arcs)
    (periodicArcs q 3 2 arcs) (signed result)

/-- Soundness of the circle forward-core certificate as an identity of closed sets. -/
theorem checkCore_sound {q : ℕ} (hq : 0 < q) {arcs result : Arcs}
    (hi : Interior q arcs) (hr : Interior (2*q) result)
    (hc : checkCore q arcs result = true) :
    forwardCore (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) (arcUnion q arcs) =
      arcUnion (2*q) result := by
  ext x
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico x
  change ((t : UnitAddCircle) ∈ arcUnion q arcs ∧
    (2 • (t : UnitAddCircle) ∈ arcUnion q arcs ∨
      2 • (t : UnitAddCircle) ∈ (fun x : UnitAddCircle => 3 • x) '' arcUnion q arcs)) ↔ _
  have h1 : scaleArcs 1 arcs = arcs := by simp [scaleArcs]
  rw [nsmul_image_arcUnion (by decide : 0 < 3)]
  have hd := nsmul_mem_periodic hq (by decide : 0 < 1) (by decide : 0 < 2) hi ht
  rw [h1] at hd
  rw [mem_arcUnion_normalized hq hi ht, hd,
    nsmul_mem_periodic hq (by decide : 0 < 3) (by decide : 0 < 2) hi ht,
    mem_arcUnion_normalized (by omega : 0 < 2*q) hr ht]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ht0 := ht.1
  have hrel := checkRelation_sound hc (t := 2*q*t) (by positivity)
    (by nlinarith [ht.2])
  have hscale : realHit (scaleSigned 2 (signed arcs)) (2*q*t) ↔ realHit (signed arcs) (q*t) := by
    rw [mul_assoc]
    exact realHit_scale_two _ _
  rw [hscale] at hrel
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at *
  exact hrel.symm

def cells144 : List ℕ := [4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 26, 27, 37, 39, 40, 41, 42, 43, 52, 53, 54, 55, 56, 57, 58, 59, 68, 69, 74, 75, 84, 85, 86, 87, 88, 89, 90, 91, 100, 101, 102, 103, 104, 106, 116, 117, 122, 123, 132, 133, 134, 135, 136, 137, 138, 139]

def cells288 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 40, 41, 42, 43, 52, 53, 54, 55, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 136, 137, 138, 139, 148, 149, 150, 151, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 181, 183, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 212, 213, 232, 233, 234, 235, 244, 245, 246, 247, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279]

def coreArcs : List (ℕ × ℕ) := [(16,48), (80,88), (104,105), (106,107), (108,112), (148,152), (156,176), (208,210), (212,214), (216,240), (272,280), (296,304), (336,360), (362,364), (366,368), (400,420), (424,428), (464,468), (469,470), (471,472), (488,496), (528,560)]

def unitArcs (cells : List ℕ) : Arcs := cells.map fun i => (i,i+1)

private theorem real_unitArcs (q : ℕ) (cells : List ℕ) :
    (⋃ p ∈ (unitArcs cells).toFinset, Icc ((p.1 : ℝ)/q) ((p.2 : ℝ)/q)) =
      ⋃ i ∈ cells.toFinset, Icc ((i : ℝ)/q) (((i : ℝ)+1)/q) := by
  ext t
  simp only [mem_iUnion, exists_prop, List.mem_toFinset]
  constructor
  · rintro ⟨p,hp,ht⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨i,hi,by simpa using ht⟩
  · rintro ⟨i,hi,ht⟩
    exact ⟨(i,i+1),List.mem_map.mpr ⟨i,hi,rfl⟩,by simpa using ht⟩

private theorem b144_eq : B144 = arcUnion 144 (unitArcs cells144) := by
  unfold arcUnion
  rw [real_unitArcs]
  rfl

private theorem b288_eq : B288 = arcUnion 288 (unitArcs cells288) := by
  unfold arcUnion
  rw [real_unitArcs]
  rfl

theorem arcUnion_scale {m : ℕ} (hm : 0 < m) (q : ℕ) (arcs : Arcs) :
    arcUnion (m*q) (scaleArcs m arcs) = arcUnion q arcs := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold arcUnion
  congr 1
  ext t
  simp only [mem_iUnion, exists_prop, List.mem_toFinset]
  have hval (a : ℕ) : ((m*a : ℕ) : ℝ)/(m*q : ℕ) = (a : ℝ)/q := by
    push_cast
    rw [mul_div_mul_left _ _ hmR]
  constructor
  · rintro ⟨r,hr,ht⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ⟨p,hp,by simpa only [hval] using ht⟩
  · rintro ⟨p,hp,ht⟩
    exact ⟨(m*p.1,m*p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,by simpa only [hval] using ht⟩

/-- Section 4.1's common fixed forward core, expressed at denominator 576. -/
noncomputable def sharedCore : Set UnitAddCircle := arcUnion 576 coreArcs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check144 : checkCore 144 (unitArcs cells144) (unitArcs cells288) = true := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem check288 : checkCore 288 (unitArcs cells288) coreArcs = true := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checkStable : checkCore 576 coreArcs (scaleArcs 2 coreArcs) = true := by
  decide

/-- Paper 02, Section 4.1: the first exact circle pruning identity. -/
theorem forwardCore_B144 :
    forwardCore (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) B144 = B288 := by
  rw [b144_eq,b288_eq]
  exact checkCore_sound (by decide) (by decide) (by decide) check144

/-- Paper 02, Section 4.1: pruning the 288-grid witness yields the common core. -/
theorem forwardCore_B288 :
    forwardCore (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) B288 = sharedCore := by
  rw [b288_eq]
  exact checkCore_sound (by decide) (by decide) (by decide) check288

/-- Paper 02, Section 4.1: the common core is fixed by further pruning. -/
theorem sharedCore_fixed :
    forwardCore (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) sharedCore = sharedCore := by
  change forwardCore _ _ (arcUnion 576 coreArcs) = _
  rw [checkCore_sound (by decide : 0 < 576) (by decide) (by decide) checkStable]
  exact arcUnion_scale (by decide : 0 < 2) 576 coreArcs

/-- Paper 02, Section 4.1: stabilization after the second pruning step. -/
theorem forwardCore_B288_eq_second :
    forwardCore (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) B288 =
      (forwardCore (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x))^[2] B288 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, forwardCore_B288, sharedCore_fixed]

/-- Paper 02, Section 4.1: the exact measure of the shared fixed core. -/
theorem volume_sharedCore : volume sharedCore = (53/144 : ℝ≥0∞) := by
  rw [sharedCore,volume_arcUnion_eq_length (by decide)
    (show Interior 576 coreArcs by decide)
    (show ∀ p ∈ coreArcs, ∀ r ∈ coreArcs, p ≠ r → p.2 ≤ r.1 ∨ r.2 ≤ p.1 by decide),
    show (∑ p ∈ coreArcs.toFinset, (p.2-p.1) : ℕ) = 212 by decide]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

/-- The common core is a nonempty closed survivor of the stated measure. -/
theorem sharedCore_closed_survivor : sharedCore.Nonempty ∧ IsClosed sharedCore ∧
    IsSurvivor (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) sharedCore ∧
    volume sharedCore = (53/144 : ℝ≥0∞) := by
  have hs := forwardCore_survivor (D := fun x : UnitAddCircle => 2 • x)
    (E := fun x => 3 • x) (fun x => by simp [smul_smul, Nat.mul_comm])
    (show IsSurvivor (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) B288 from
      b288_twoScale_survivor.2.2)
  rw [forwardCore_B288] at hs
  refine ⟨?_,arcUnion_isClosed _ _,hs,volume_sharedCore⟩
  by_contra h
  have he : sharedCore = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hz := congrArg ENNReal.toReal volume_sharedCore
  rw [he,measure_empty] at hz
  norm_num [ENNReal.toReal_div] at hz

end SharedCircleCore
end DleenMath.MultiScale.CriticalMeasure

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace DleenMath.MultiScale.CriticalMeasure.Stationary

open DleenMath.MultiScale.TwoScaleCovering

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]

/-- The fair two-child transition on probability measures. -/
noncomputable def fairStep (f g : X → X) (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨(1/2 : ℝ≥0∞) • (μ.map f : Measure X) + (1/2 : ℝ≥0∞) • (μ.map g : Measure X), by
    constructor
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    simpa only [one_div] using ENNReal.inv_two_add_inv_two⟩

/-- Cesàro averages of an arbitrary probability transition. -/
noncomputable def averageLaw (P : ProbabilityMeasure X → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨birkhoffAverage ℝ≥0 P (fun ν => (ν : Measure X)) (n+1) μ, by
    constructor
    simp [birkhoffAverage, birkhoffSum, ENNReal.smul_def, ENNReal.inv_mul_cancel]⟩

theorem integral_averageLaw (P : ProbabilityMeasure X → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (n : ℕ) (h : X →ᵇ ℝ) :
    ∫ x, h x ∂(averageLaw P μ n : Measure X) =
      birkhoffAverage ℝ≥0 P (fun ν => ∫ x, h x ∂(ν : Measure X)) (n+1) μ := by
  change ∫ x, h x ∂(birkhoffAverage ℝ≥0 P (fun ν => (ν : Measure X)) (n+1) μ) = _
  simp only [birkhoffAverage, integral_smul_nnreal_measure]
  congr 1
  exact integral_finsetSum_measure fun _ _ => h.integrable _

theorem integral_fairStep (f g : X → X) (hf : Continuous f) (hg : Continuous g)
    (μ : ProbabilityMeasure X) (h : X →ᵇ ℝ) :
    ∫ x, h x ∂(fairStep f g μ : Measure X) =
      (1/2 : ℝ) * (∫ x, h (f x) ∂(μ : Measure X)) +
      (1/2 : ℝ) * (∫ x, h (g x) ∂(μ : Measure X)) := by
  change ∫ x, h x ∂((1/2 : ℝ≥0∞) • (μ.map f : Measure X) +
    (1/2 : ℝ≥0∞) • (μ.map g : Measure X)) = _
  rw [integral_add_measure ((h.integrable _).smul_measure (by norm_num))
    ((h.integrable _).smul_measure (by norm_num))]
  rw [integral_smul_measure, integral_smul_measure]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hf.aemeasurable h.continuous.aestronglyMeasurable,
    integral_map hg.aemeasurable h.continuous.aestronglyMeasurable]

/-- Every fair continuous two-child transition on a compact metric space has a
stationary probability measure. This does not require selecting a continuous
repair on the original survivor. -/
theorem exists_fair_stationary [CompactSpace X] [Nonempty X]
    (f g : X → X) (hf : Continuous f) (hg : Continuous g) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) =
      (1/2 : ℝ≥0∞) • (μ.map f : Measure X) + (1/2 : ℝ≥0∞) • (μ.map g : Measure X) := by
  classical
  let μ0 : ProbabilityMeasure X := ⟨Measure.dirac (Classical.choice ‹Nonempty X›), inferInstance⟩
  let P := fairStep f g
  let ν : ℕ → ProbabilityMeasure X := averageLaw P μ0
  obtain ⟨μ,hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map ν atTop)
  let L : Filter (ProbabilityMeasure X) := 𝓝 μ ⊓ Filter.map ν atTop
  have : L.NeBot := hμ
  have ht : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) L (𝓝 μ) :=
    tendsto_inf_left tendsto_id
  refine ⟨μ, ?_⟩
  change (μ : Measure X) = (P μ : Measure X)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  let hbar : X →ᵇ ℝ := (1/2 : ℝ) • h.compContinuous ⟨f,hf⟩ +
    (1/2 : ℝ) • h.compContinuous ⟨g,hg⟩
  have hbar_int (ξ : ProbabilityMeasure X) :
      ∫ x, hbar x ∂(ξ : Measure X) = ∫ x, h x ∂(P ξ : Measure X) := by
    rw [integral_fairStep f g hf hg]
    change (∫ x, (1/2 : ℝ)*h (f x) + (1/2 : ℝ)*h (g x) ∂(ξ : Measure X)) = _
    have hfi : Integrable (fun x => h (f x)) (ξ : Measure X) :=
      (h.compContinuous ⟨f,hf⟩).integrable _
    have hgi : Integrable (fun x => h (g x)) (ξ : Measure X) :=
      (h.compContinuous ⟨g,hg⟩).integrable _
    rw [integral_add (hfi.const_mul (1/2)) (hgi.const_mul (1/2)),
      integral_const_mul, integral_const_mul]
  have hbounded : Bornology.IsBounded (Set.range (fun ξ : ProbabilityMeasure X =>
      ∫ x, h x ∂(ξ : Measure X))) := h.isBounded_range_integral _
  have havg : Tendsto (fun n => (∫ x, hbar x ∂(ν n : Measure X)) -
      ∫ x, h x ∂(ν n : Measure X)) atTop (𝓝 0) := by
    have hbase := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbounded P μ0)
    convert hbase using 1
    funext n
    simp only [ν, integral_averageLaw]
    simp_rw [hbar_int, birkhoffAverage_apply_congr_ring (R := ℝ≥0) (S := ℝ)]
    change birkhoffAverage ℝ P ((fun (ξ : ProbabilityMeasure X) => ∫ x, h x ∂(ξ : Measure X)) ∘ P) (n+1) μ0 - _ = _
    rw [birkhoffAverage_comp_apply]
  have hzero : Tendsto (fun ξ : ProbabilityMeasure X =>
      (∫ x, hbar x ∂(ξ : Measure X)) - ∫ x, h x ∂(ξ : Measure X)) L (𝓝 0) :=
    (show Tendsto (fun ξ : ProbabilityMeasure X =>
      (∫ x, hbar x ∂(ξ : Measure X)) - ∫ x, h x ∂(ξ : Measure X))
      (Filter.map ν atTop) (𝓝 0) from tendsto_map'_iff.mpr havg).mono_left inf_le_right
  have hlimit := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) hbar).sub
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) h)
  have heq := tendsto_nhds_unique hlimit hzero
  rw [sub_eq_zero, hbar_int] at heq
  exact heq.symm


section GoodFork
variable {G : Type*} [AddCommGroup G]

/-- Remove a countable exceptional orbit set so that each remaining state has
one direct child and the repaired child of the other raw lift. -/
theorem exists_good_fork_subset
    (D E : AddMonoid.End G) (hD_surj : Function.Surjective D)
    (hcomm : ∀ x, D (E x) = E (D x))
    {κ : G} (hκ_ne : κ ≠ 0) (hκ_ker : D κ = 0)
    (hker2 : ∀ z, D z = 0 → z = 0 ∨ z = κ) (hEκ : E κ = κ)
    (hE_fin : ∀ y : G, (E ⁻¹' {y}).Finite)
    {B : Set G} (hB_unc : ¬ B.Countable)
    (hB_surv : ∀ x, D x ∈ B → x ∈ B ∨ E x ∈ B)
    (hB_thin : (B ∩ ((· + κ) '' B)).Countable) :
    ∃ R : Set G, R ⊆ B ∧ R.Nonempty ∧
      ∀ y ∈ R, ∃ x : G, D x = y ∧ x ∈ R ∧ E (x+κ) ∈ R := by
  classical
  have hcomm_iter (m : ℕ) (x : G) : (D^[m]) (E x) = E ((D^[m]) x) :=
    (show Function.Commute D E from hcomm).iterate_left m x
  have hcomm_iter2 (m k : ℕ) (x : G) : (D^[m]) ((E^[k]) x) = (E^[k]) ((D^[m]) x) :=
    (show Function.Commute (D^[m]) E from hcomm_iter m).iterate_right k x
  have hE_iter_fin (k : ℕ) (y : G) : ((E^[k]) ⁻¹' {y}).Finite := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      have heq : (E^[k + 1]) ⁻¹' {y} = ⋃ z ∈ (E ⁻¹' {y}), (E^[k]) ⁻¹' {z} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop, Function.iterate_succ_apply']
        exact ⟨fun hx => ⟨(E^[k]) x, hx, rfl⟩, fun ⟨z, hz, hxz⟩ => hxz ▸ hz⟩
      rw [heq]
      exact (hE_fin y).biUnion fun z _ => ih z
  have hE_iter_preimage_countable (k : ℕ) {S : Set G} (hS : S.Countable) :
      ((E^[k]) ⁻¹' S).Countable := by
    have heq : (E^[k]) ⁻¹' S = ⋃ y ∈ S, (E^[k]) ⁻¹' {y} := by ext x; simp
    rw [heq]
    exact hS.biUnion fun y _ => (hE_iter_fin k y).countable
  let A0 : Set G := D '' (B ∩ ((· + κ) '' B))
  let Z : Set G := A0 ∪ E ⁻¹' A0
  have hA0_cnt : A0.Countable := hB_thin.image D
  have hZ_cnt : Z.Countable := hA0_cnt.union (by simpa using hE_iter_preimage_countable 1 hA0_cnt)
  let Bad : Set G := ⋃ (i : ℕ) (k : ℕ), (E^[k]) ⁻¹' ((D^[i]) '' Z)
  have hBad_cnt : Bad.Countable :=
    countable_iUnion fun i => countable_iUnion fun k =>
      hE_iter_preimage_countable k (hZ_cnt.image (D^[i]))
  have hdiff_ne : (B \ Bad).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hB_unc (hBad_cnt.mono hemp)
  obtain ⟨y0, hy0B, hy0Bad⟩ := hdiff_ne
  have hnotZ_step : ∀ y ∈ B, y ∉ Z → ∃! x : G, D x = y ∧ x ∈ B := by
    intro y hyB hyZ
    obtain ⟨x, rfl⟩ := hD_surj y
    have hD_xκ : D (x + κ) = D x := by rw [map_add, hκ_ker, add_zero]
    have hnot_both_B : ¬ (x ∈ B ∧ x + κ ∈ B) := by
      rintro ⟨hxB, hxκB⟩
      have hmemA0 : D x ∈ A0 := ⟨x + κ, ⟨hxκB, ⟨x, hxB, rfl⟩⟩, hD_xκ⟩
      exact hyZ (Or.inl hmemA0)
    have hnot_both_EB : ¬ (E x ∈ B ∧ E (x + κ) ∈ B) := by
      rintro ⟨hExB, hExκB⟩
      have hExκ : E (x + κ) = E x + κ := by rw [map_add, hEκ]
      rw [hExκ] at hExκB
      have hmemA0 : E (D x) ∈ A0 := ⟨E x + κ, ⟨hExκB, ⟨E x, hExB, rfl⟩⟩, by
        rw [map_add, hκ_ker, add_zero, hcomm]⟩
      exact hyZ (Or.inr hmemA0)
    have h1 := hB_surv x hyB
    have h2 := hB_surv (x + κ) (hD_xκ ▸ hyB)
    have huniq : ∀ x' : G, D x' = D x → x' = x ∨ x' = x + κ := by
      intro x' hx'
      have hker : D (x' - x) = 0 := by rw [map_sub, hx', sub_self]
      rcases hker2 _ hker with h0 | hκ'
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (by rw [← hκ']; abel)
    by_cases hxB : x ∈ B
    · refine ⟨x, ⟨rfl, hxB⟩, fun x' ⟨hx'D, hx'B⟩ => ?_⟩
      rcases huniq x' hx'D with rfl | rfl
      · rfl
      · exact absurd ⟨hxB, hx'B⟩ hnot_both_B
    · have hxκB : x + κ ∈ B := by
        have hExB : E x ∈ B := h1.resolve_left hxB
        by_contra hnot
        exact hnot_both_EB ⟨hExB, h2.resolve_left hnot⟩
      refine ⟨x + κ, ⟨hD_xκ, hxκB⟩, fun x' ⟨hx'D, hx'B⟩ => ?_⟩
      rcases huniq x' hx'D with rfl | rfl
      · exact absurd hx'B hxB
      · rfl
  have havoid {y x : G} (hy : y ∉ Bad) (hx : D x = y ∨ D x = E y) : x ∉ Bad := by
    intro hbad
    obtain ⟨i,hbad⟩ := mem_iUnion.mp hbad
    obtain ⟨k,hbad⟩ := mem_iUnion.mp hbad
    obtain ⟨z,hz,he⟩ := hbad
    apply hy
    rcases hx with hx | hx
    · refine mem_iUnion.mpr ⟨i+1,mem_iUnion.mpr ⟨k,⟨z,hz,?_⟩⟩⟩
      rw [Function.iterate_succ_apply',he]
      exact ((show Function.Commute D E from hcomm).iterate_right k x).trans (congrArg (E^[k]) hx)
    · refine mem_iUnion.mpr ⟨i+1,mem_iUnion.mpr ⟨k+1,⟨z,hz,?_⟩⟩⟩
      rw [Function.iterate_succ_apply',he,
        (show Function.Commute D E from hcomm).iterate_right k x,hx,
        Function.iterate_succ_apply]
  refine ⟨B \ Bad,sdiff_subset,⟨y0,hy0B,hy0Bad⟩,?_⟩
  intro y hy
  have hyZ : y ∉ Z := by
    intro hz
    exact hy.2 (mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨0,⟨y,hz,rfl⟩⟩⟩)
  obtain ⟨x,⟨hxD,hxB⟩,huniq⟩ := hnotZ_step y hy.1 hyZ
  have hxκD : D (x+κ) = y := by rw [map_add,hκ_ker,add_zero,hxD]
  have hxκnotB : x+κ ∉ B := by
    intro hxκB
    have he := huniq (x+κ) ⟨hxκD,hxκB⟩
    apply hκ_ne
    have : κ = (x+κ)-x := by abel
    rw [this,he,sub_self]
  have hrB : E (x+κ) ∈ B := (hB_surv (x+κ) (hxκD ▸ hy.1)).resolve_left hxκnotB
  exact ⟨x,hxD,⟨hxB,havoid hy.2 (Or.inl hxD)⟩,
    ⟨hrB,havoid hy.2 (Or.inr ((hcomm (x+κ)).trans (congrArg E hxκD)))⟩⟩
end GoodFork

section ForkTrees
variable {G : Type*} [AddCommGroup G]

def forkSpace (D E : AddMonoid.End G) (κ : G) (B : Set G) : Set (List Bool → G) :=
  {t | ∀ w, t w ∈ B ∧ D (t (w++[false])) = t w ∧ t (w++[true]) = E (t (w++[false])+κ)}

abbrev ForkTree (D E : AddMonoid.End G) (κ : G) (B : Set G) :=
  {t : List Bool → G // t ∈ forkSpace D E κ B}

def forkShift {D E : AddMonoid.End G} {κ : G} {B : Set G} (a : Bool)
    (t : ForkTree D E κ B) : ForkTree D E κ B :=
  ⟨fun w => t.val (a::w),fun w => by simpa only [List.cons_append] using t.property (a::w)⟩

def root {D E : AddMonoid.End G} {κ : G} {B : Set G} (t : ForkTree D E κ B) : G := t.val []

theorem forkSpace_closed [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    {D E : AddMonoid.End G} (hD : Continuous D) (hE : Continuous E) {κ : G} {B : Set G}
    (hB : IsClosed B) : IsClosed (forkSpace D E κ B) := by
  have he : forkSpace D E κ B = ⋂ w : List Bool,
      {t : List Bool → G | t w ∈ B} ∩
      {t | D (t (w++[false])) = t w} ∩
      {t | t (w++[true]) = E (t (w++[false])+κ)} := by
    ext t
    simp only [forkSpace,mem_ofPred_eq,mem_iInter,mem_inter_iff]
    aesop
  rw [he]
  exact isClosed_iInter fun w =>
    ((hB.preimage (continuous_apply w)).inter
      (isClosed_eq (hD.comp (continuous_apply _)) (continuous_apply _))).inter
      (isClosed_eq (continuous_apply _) (hE.comp ((continuous_apply _).add continuous_const)))

theorem continuous_forkShift [TopologicalSpace G] {D E : AddMonoid.End G} {κ : G} {B : Set G}
    (a : Bool) : Continuous (@forkShift G _ D E κ B a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun w => (continuous_apply (a::w)).comp continuous_subtype_val

theorem continuous_root [TopologicalSpace G] {D E : AddMonoid.End G} {κ : G} {B : Set G} :
    Continuous (@root G _ D E κ B) := (continuous_apply []).comp continuous_subtype_val

theorem forkTree_nonempty {D E : AddMonoid.End G} {κ : G} {B : Set G}
    {R : Set G} (hRB : R ⊆ B) (hRne : R.Nonempty)
    (hf : ∀ y ∈ R, ∃ x : G, D x = y ∧ x ∈ R ∧ E (x+κ) ∈ R) :
    Nonempty (ForkTree D E κ B) := by
  classical
  obtain ⟨y0,hy0⟩ := hRne
  choose v hvD hvR hvE using fun y : R => hf y.val y.property
  let step (y : R) (a : Bool) : R :=
    if a then ⟨E (v y+κ),hvE y⟩ else ⟨v y,hvR y⟩
  let t (w : List Bool) : G := (w.foldl step ⟨y0,hy0⟩).val
  refine ⟨⟨t,fun w => ⟨hRB (w.foldl step ⟨y0,hy0⟩).property,?_,?_⟩⟩⟩
  · simpa only [t,List.foldl_append,List.foldl_cons,List.foldl_nil,step,Bool.false_eq_true,
      ↓reduceIte] using hvD (w.foldl step ⟨y0,hy0⟩)
  · simp only [t,List.foldl_append,List.foldl_cons,List.foldl_nil,step,↓reduceIte,Bool.false_eq_true]

theorem root_shift_false {D E : AddMonoid.End G} {κ : G} {B : Set G}
    (t : ForkTree D E κ B) : D (root (forkShift false t)) = root t :=
  (t.property []).2.1

theorem root_shift_true {D E : AddMonoid.End G} (hc : Function.Commute D E) {κ : G}
    (hκ : D κ = 0) {B : Set G} (t : ForkTree D E κ B) :
    D (root (forkShift true t)) = E (root t) := by
  change D (t.val [true]) = E (t.val [])
  have ht0 : D (t.val [false]) = t.val [] := (t.property []).2.1
  have ht1 : t.val [true] = E (t.val [false]+κ) := (t.property []).2.2
  rw [ht1,hc,map_add,hκ,add_zero,ht0]

/-- Stationarity on the compact tree space gives the required marginal identity. -/
theorem stationary_fork_marginal [MetricSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {D E : AddMonoid.End G} (hD : Continuous D) (hE : Continuous E)
    (hc : Function.Commute D E) {κ : G} (hκ : D κ = 0)
    {B : Set G} (hB : IsClosed B) (hT : Nonempty (ForkTree D E κ B)) :
    ∃ (ν : ProbabilityMeasure (ForkTree D E κ B)) (μ : ProbabilityMeasure G),
      (ν : Measure (ForkTree D E κ B)) =
        (1/2 : ℝ≥0∞) • (ν.map (forkShift false) : Measure _) +
        (1/2 : ℝ≥0∞) • (ν.map (forkShift true) : Measure _) ∧
      μ = ν.map root ∧ (μ : Measure G) Bᶜ = 0 ∧
      (μ.map D : Measure G) = (1/2 : ℝ≥0∞) • (μ : Measure G) +
        (1/2 : ℝ≥0∞) • (μ.map E : Measure G) := by
  classical
  let T := ForkTree D E κ B
  have : CompactSpace T := isCompact_iff_compactSpace.mp (forkSpace_closed hD hE hB).isCompact
  have : Nonempty T := hT
  let : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  obtain ⟨ν,hν⟩ := exists_fair_stationary (forkShift false : T → T) (forkShift true : T → T)
    (continuous_forkShift false) (continuous_forkShift true)
  let μ : ProbabilityMeasure G := ν.map root
  have hπ : Continuous (@root G _ D E κ B) := continuous_root
  refine ⟨ν,μ,hν,rfl,?_,?_⟩
  · rw [ProbabilityMeasure.map_apply' ν hπ.measurable.aemeasurable hB.measurableSet.compl]
    have he : (@root G _ D E κ B) ⁻¹' Bᶜ = ∅ := by
      ext t
      simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false]
      exact fun h => h (t.property []).1
    rw [he,measure_empty]
  · change ((ν : Measure T).map root).map D = _
    rw [Measure.map_map hD.measurable hπ.measurable]
    rw [hν,Measure.map_add,Measure.map_smul,Measure.map_smul,
      ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hD.comp hπ).measurable (continuous_forkShift false).measurable,
      Measure.map_map (hD.comp hπ).measurable (continuous_forkShift true).measurable]
    · have h0 : (D ∘ root) ∘ forkShift false = @root G _ D E κ B := funext root_shift_false
      have h1 : (D ∘ root) ∘ forkShift true = E ∘ @root G _ D E κ B :=
        funext (root_shift_true hc hκ)
      rw [h0,h1]
      change (1/2 : ℝ≥0∞) • (ν : Measure T).map root +
        (1/2 : ℝ≥0∞) • (ν : Measure T).map (E ∘ root) = _
      rw [← Measure.map_map hE.measurable hπ.measurable]
      rfl
    all_goals fun_prop

theorem iterate_E_add_kernel {E : AddMonoid.End G} {κ : G} (hEκ : E κ = κ)
    (n : ℕ) (x : G) : (E^[n]) (x+κ) = (E^[n]) x + κ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_add,hEκ,Function.iterate_succ_apply']

theorem iterate_D_leaf {D E : AddMonoid.End G} (hc : Function.Commute D E)
    {κ : G} (hκ : D κ = 0) {B : Set G} (t : ForkTree D E κ B) (w : List Bool) :
    (D^[w.length]) (t.val w) = (E^[w.count true]) (root t) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    have hi := ih (forkShift a t)
    have hcomm : Function.Commute D (E^[w.count true]) := hc.iterate_right _
    change (D^[w.length+1]) ((forkShift a t).val w) = _
    rw [Function.iterate_succ_apply',hi,hcomm]
    cases a with
    | false => simpa [List.count_cons] using
        congrArg (E^[w.count true]) (root_shift_false t)
    | true =>
      rw [root_shift_true hc hκ]
      simp [Function.iterate_succ_apply]

theorem false_true_leaves_ne {D E : AddMonoid.End G} (hc : Function.Commute D E)
    {κ : G} (hκ : D κ = 0) (hκne : κ ≠ 0) (hEκ : E κ = κ) {B : Set G}
    (t : ForkTree D E κ B) {u v : List Bool} (hlen : u.length = v.length)
    (hcount : u.count true = v.count true+1) : t.val (false::u) ≠ t.val (true::v) := by
  intro he
  have heD := congrArg (D^[u.length]) he
  change (D^[u.length]) ((forkShift false t).val u) =
    (D^[u.length]) ((forkShift true t).val v) at heD
  rw [iterate_D_leaf hc hκ,hlen,iterate_D_leaf hc hκ] at heD
  have ht : root (forkShift true t) = E (root (forkShift false t)+κ) := (t.property []).2.2
  rw [ht,hcount,← Function.iterate_succ_apply,iterate_E_add_kernel hEκ] at heD
  exact hκne (by
    have hx : κ = ((E^[v.count true+1]) (root (forkShift false t))+κ) -
        (E^[v.count true+1]) (root (forkShift false t)) := by abel
    rw [hx,← heD,sub_self])

/-- A fixed endpoint and repair count identify at most one chronological word. -/
theorem leaf_injective_at_count {D E : AddMonoid.End G} (hc : Function.Commute D E)
    {κ : G} (hκ : D κ = 0) (hκne : κ ≠ 0) (hEκ : E κ = κ) {B : Set G}
    (t : ForkTree D E κ B) {u v : List Bool} (hlen : u.length = v.length)
    (hcount : u.count true = v.count true) (he : t.val u = t.val v) : u = v := by
  induction u generalizing t v with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : u.length = v.length := by simpa using hlen
      by_cases hab : a = b
      · subst b
        have hcount' : u.count true = v.count true := by simpa only [List.count_cons, Nat.add_right_cancel_iff] using hcount
        exact congrArg (List.cons a) (ih (forkShift a t) hlen' hcount' he)
      · cases a <;> cases b
        · exact (hab rfl).elim
        · exact (false_true_leaves_ne hc hκ hκne hEκ t hlen'
            (by simpa [List.count_cons] using hcount) he).elim
        · exact (false_true_leaves_ne hc hκ hκne hEκ t hlen'.symm
            (by simpa [List.count_cons] using hcount.symm) he.symm).elim
        · exact (hab rfl).elim

end ForkTrees

section Atomless
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
variable {D E : AddMonoid.End G} {κ : G} {B : Set G}

private theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n+1) → Bool) → M) :
    (∑ w, F w) = ∑ w : Fin n → Bool, (F (Fin.cons false w) + F (Fin.cons true w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide,
    Finset.sum_insert (by decide),Finset.sum_singleton,← Finset.sum_add_distrib]

def leafEvent {n : ℕ} (w : Fin n → Bool) (p : G) : Set (ForkTree D E κ B) :=
  {t | t.val (List.ofFn w) = p}

private theorem leafEvent_measurable [T1Space G] {n : ℕ} (w : Fin n → Bool) (p : G) :
    MeasurableSet (leafEvent (D := D) (E := E) (κ := κ) (B := B) w p) := by
  have hf : Measurable (fun t : ForkTree D E κ B => t.val (List.ofFn w)) :=
    (measurable_pi_apply _).comp measurable_subtype_coe
  exact hf (measurableSet_singleton p)

/-- The probability of all depth-`n` words ending at one point is at most `n+1`. -/
theorem sum_leafEvent_le [T1Space G] (hc : Function.Commute D E) (hκ : D κ = 0)
    (hκne : κ ≠ 0) (hEκ : E κ = κ) (ν : ProbabilityMeasure (ForkTree D E κ B))
    (n : ℕ) (p : G) :
    (∑ w : Fin n → Bool, (ν : Measure (ForkTree D E κ B)) (leafEvent w p)) ≤ n+1 := by
  classical
  let count (w : Fin n → Bool) := (List.ofFn w).count true
  have hcount (w : Fin n → Bool) : count w ≤ n := by
    have h : (List.ofFn w).count true ≤ (List.ofFn w).length := List.count_le_length
    simpa [count] using h
  have hsplit := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Bool))) (t := Finset.range (n+1))
    (g := count) (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcount w)))
    (fun w => (ν : Measure (ForkTree D E κ B)) (leafEvent w p))
  rw [← hsplit]
  calc (∑ j ∈ Finset.range (n+1), ∑ w ∈ Finset.univ.filter (fun w => count w = j),
        (ν : Measure (ForkTree D E κ B)) (leafEvent w p)) ≤ ∑ _j ∈ Finset.range (n+1), (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro j _
        have hd : Set.PairwiseDisjoint
            (↑(Finset.univ.filter (fun w : Fin n → Bool => count w = j)) : Set (Fin n → Bool))
            (fun w => leafEvent (D := D) (E := E) (κ := κ) (B := B) w p) := by
          intro u hu v hv huv
          apply Set.disjoint_left.mpr
          intro t htu htv
          apply huv
          apply List.ofFn_injective
          apply leaf_injective_at_count hc hκ hκne hEκ t (by simp)
          · exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
          · exact htu.trans htv.symm
        rw [← measure_biUnion_finset hd (fun w _ => leafEvent_measurable w p)]
        exact prob_le_one
    _ = _ := by simp

private theorem leaf_balance [T1Space G]
    (ν : ProbabilityMeasure (ForkTree D E κ B))
    (hν : (ν : Measure (ForkTree D E κ B)) =
      (1/2 : ℝ≥0∞) • (ν.map (forkShift false) : Measure (ForkTree D E κ B)) +
      (1/2 : ℝ≥0∞) • (ν.map (forkShift true) : Measure (ForkTree D E κ B)))
    (w : List Bool) (p : G) :
    (ν : Measure (ForkTree D E κ B)) {t | t.val (false::w) = p} +
      (ν : Measure (ForkTree D E κ B)) {t | t.val (true::w) = p} =
      2 * (ν : Measure (ForkTree D E κ B)) {t | t.val w = p} := by
  have hA : MeasurableSet {t : ForkTree D E κ B | t.val w = p} := by
    have hf : Measurable (fun t : ForkTree D E κ B => t.val w) :=
      (measurable_pi_apply _).comp measurable_subtype_coe
    exact hf (measurableSet_singleton p)
  have hshift (a : Bool) : Measurable (@forkShift G _ D E κ B a) := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro z
    exact (measurable_pi_apply _).comp measurable_subtype_coe
  have he := congrArg (fun m : Measure (ForkTree D E κ B) => m {t | t.val w = p}) hν
  simp only [add_apply,smul_apply,smul_eq_mul,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hshift false) hA,Measure.map_apply (hshift true) hA] at he
  have hpre (a : Bool) : forkShift a ⁻¹' {t : ForkTree D E κ B | t.val w = p} =
      {t | t.val (a::w) = p} := rfl
  rw [hpre false,hpre true] at he
  have htwo : (2 : ℝ≥0∞)*(1/2) = 1 := by
    norm_num [one_div, ENNReal.mul_inv_cancel]
  rw [he,mul_add,← mul_assoc,← mul_assoc,htwo,one_mul,one_mul]

/-- Iterating stationarity expresses a point mass as a uniform average of leaf events. -/
theorem sum_leafEvent_eq [T1Space G]
    (ν : ProbabilityMeasure (ForkTree D E κ B))
    (hν : (ν : Measure (ForkTree D E κ B)) =
      (1/2 : ℝ≥0∞) • (ν.map (forkShift false) : Measure (ForkTree D E κ B)) +
      (1/2 : ℝ≥0∞) • (ν.map (forkShift true) : Measure (ForkTree D E κ B))) (n : ℕ) (p : G) :
    (∑ w : Fin n → Bool, (ν : Measure (ForkTree D E κ B)) (leafEvent w p)) =
      (2 : ℝ≥0∞)^n * (ν : Measure (ForkTree D E κ B)) {t | root t = p} := by
  classical
  induction n with
  | zero => simp [leafEvent,root]
  | succ n ih =>
    rw [sum_words_succ]
    simp only [leafEvent,List.ofFn_cons]
    simp_rw [leaf_balance ν hν]
    rw [← Finset.mul_sum]
    change (2 : ℝ≥0∞) * (∑ w : Fin n → Bool, (ν : Measure (ForkTree D E κ B)) (leafEvent w p)) = _
    rw [ih,pow_succ]
    ring

/-- Uniform raw branching makes every stationary state marginal atomless. -/
theorem stationary_root_singleton_zero [T1Space G]
    (hc : Function.Commute D E) (hκ : D κ = 0) (hκne : κ ≠ 0) (hEκ : E κ = κ)
    (ν : ProbabilityMeasure (ForkTree D E κ B))
    (hν : (ν : Measure (ForkTree D E κ B)) =
      (1/2 : ℝ≥0∞) • (ν.map (forkShift false) : Measure (ForkTree D E κ B)) +
      (1/2 : ℝ≥0∞) • (ν.map (forkShift true) : Measure (ForkTree D E κ B))) (p : G) :
    (ν : Measure (ForkTree D E κ B)) {t | root t = p} = 0 := by
  have hcap (n : ℕ) : (ν : Measure (ForkTree D E κ B)) {t | root t = p} ≤
      ((n+1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹ := by
    have h := sum_leafEvent_le hc hκ hκne hEκ ν n p
    rw [sum_leafEvent_eq ν hν] at h
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
      (by simpa [mul_comm,div_eq_mul_inv] using h)
  have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹)
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ => ((n : ℝ)+1) * ((2 : ℝ)⁻¹)^n) atTop (𝓝 0) := by
      have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 1
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa [pow_one,add_mul] using h0.add h1
    have he (n : ℕ) : ENNReal.ofReal (((n : ℝ)+1) * ((2 : ℝ)⁻¹)^n) =
        ((n+1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹ := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num [ENNReal.inv_pow]
    simpa only [he,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hcap)) bot_le
end Atomless

/-- Paper 02, `thm:thin`: a compact thin survivor supports an atomless stationary
state marginal. The underlying stationary law is constructed on legal branching trees. -/
theorem exists_stationary_atomless_of_thin
    {G : Type*} [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (D E : AddMonoid.End G) (hDc : Continuous D) (hEc : Continuous E)
    (hD_surj : Function.Surjective D) (hcomm : Function.Commute D E)
    {κ : G} (hκne : κ ≠ 0) (hκ : D κ = 0)
    (hker2 : ∀ z, D z = 0 → z = 0 ∨ z = κ) (hEκ : E κ = κ)
    (hEfin : ∀ y : G, (E ⁻¹' {y}).Finite)
    {B : Set G} (hBclosed : IsClosed B) (hBunc : ¬ B.Countable)
    (hBsurv : ∀ x, D x ∈ B → x ∈ B ∨ E x ∈ B)
    (hBthin : (B ∩ ((· + κ) '' B)).Countable) :
    ∃ μ : ProbabilityMeasure G, (μ : Measure G) Bᶜ = 0 ∧
      (∀ p : G, (μ : Measure G) {p} = 0) ∧
      (μ.map D : Measure G) = (1/2 : ℝ≥0∞) • (μ : Measure G) +
        (1/2 : ℝ≥0∞) • (μ.map E : Measure G) := by
  obtain ⟨R,hRB,hRne,hR⟩ := exists_good_fork_subset D E hD_surj hcomm
    hκne hκ hker2 hEκ hEfin hBunc hBsurv hBthin
  have hT := forkTree_nonempty hRB hRne hR
  obtain ⟨ν,μ,hν,hμ,hμB,hstat⟩ := stationary_fork_marginal hDc hEc hcomm hκ hBclosed hT
  refine ⟨μ,hμB,?_,hstat⟩
  intro p
  rw [hμ,ProbabilityMeasure.map_apply' ν continuous_root.measurable.aemeasurable
    (measurableSet_singleton p)]
  exact stationary_root_singleton_zero hcomm hκ hκne hEκ ν hν p


open DleenMath.MultiScale.TwoScaleCovering DleenMath.MultiScale.TwoScaleLogGauge
open DleenMath.MultiScale.MultiScaleRigidityBook DleenMath.MultiScale.MultiScaleDeepBook
open DleenMath.MultiScale.ThinAndForcedLoops

private theorem circle_nsmul_coe (n : ℕ) (t : ℝ) :
    n • (t : CircleT) = (((n : ℝ)*t : ℝ) : CircleT) := by
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]

/-- Paper 02, `thm:thin`, circle model: the supported probability is atomless
and satisfies `D_* μ = (μ + E_* μ)/2`. -/
theorem circle_stationary_atomless_thin_survivor {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, 2 • x ∈ B → x ∈ B ∨ 3 • x ∈ B)
    (hB_thin : (B ∩ ((· + (((1/2 : ℝ) : CircleT))) '' B)).Countable) :
    ∃ μ : ProbabilityMeasure CircleT, (μ : Measure CircleT) Bᶜ = 0 ∧
      (∀ p : CircleT, (μ : Measure CircleT) {p} = 0) ∧
      (μ.map (fun x => 2 • x) : Measure CircleT) =
        (1/2 : ℝ≥0∞) • (μ : Measure CircleT) +
        (1/2 : ℝ≥0∞) • (μ.map (fun x => 3 • x) : Measure CircleT) := by
  classical
  let D : AddMonoid.End CircleT := 2
  let E : AddMonoid.End CircleT := 3
  let κ : CircleT := ((1 / 2 : ℝ) : CircleT)
  have hB_unc : ¬ B.Countable := by
    intro hcnt
    have hnot : ¬ IsPolyLogGaugeNull 1 B := by
      have h := not_isPolyLogGaugeNull_of_multiScale (d := 2) le_rfl (A := {1, 3})
        (by simp) (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide)
        hBclosed hBne (by
          intro x hx
          rcases hB x hx with h1 | h3
          · exact ⟨1, by simp, by simpa using h1⟩
          · exact ⟨3, by simp, h3⟩)
      simpa using h
    exact hnot (isPolyLogGaugeNull_countable 1 hcnt)
  have hD_surj : Function.Surjective D := by
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((t / 2 : ℝ) : CircleT), ?_⟩
    change 2 • ((t / 2 : ℝ) : CircleT) = (t : CircleT)
    rw [circle_nsmul_coe]; congr 1; ring
  have hκ_ne : κ ≠ 0 := by
    intro h0
    have h0' : ((1 / 2 : ℝ) : CircleT) = ((0 : ℝ) : CircleT) := h0
    obtain ⟨z, hz⟩ := QuotientAddGroup.eq.mp h0'
    have hz' : (z : ℝ) = -(1 / 2 : ℝ) := by simpa [zsmul_eq_mul] using hz
    have h1 : (-1 : ℝ) < (z : ℝ) := by linarith
    have h2 : (z : ℝ) < 0 := by linarith
    have hz1 : (-1 : ℤ) < z := by exact_mod_cast h1
    have hz2 : z < 0 := by exact_mod_cast h2
    omega
  have hκ_ker : D κ = 0 := by
    change 2 • ((1 / 2 : ℝ) : CircleT) = ((0 : ℝ) : CircleT)
    rw [circle_nsmul_coe, QuotientAddGroup.eq]
    exact ⟨-1, by norm_num⟩
  have hker2 : ∀ z : CircleT, D z = 0 → z = 0 ∨ z = κ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico z
    have hz' : (((2 : ℝ) * t : ℝ) : CircleT) = ((0 : ℝ) : CircleT) := by
      have := circle_nsmul_coe 2 t
      norm_num at this
      rw [← this]; exact hz
    obtain ⟨k0, hk0⟩ := QuotientAddGroup.eq.mp hz'
    set k : ℤ := -k0
    have hk' : (k : ℝ) = 2 * t := by
      have : (k0 : ℝ) = -(2 * t) := by simpa [zsmul_eq_mul] using hk0
      dsimp [k]; push_cast; linarith
    have hk0_le : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith [ht.1])
    have hk2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith [ht.2])
    rcases (show k = 0 ∨ k = 1 by omega) with hkeq | hkeq
    · left
      rw [hkeq] at hk'
      have ht0 : t = 0 := by norm_num at hk'; linarith
      rw [ht0]; rfl
    · right
      rw [hkeq] at hk'
      have hth : t = 1 / 2 := by norm_num at hk'; linarith
      rw [hth]
  have hEκ : E κ = κ := by
    change 3 • ((1 / 2 : ℝ) : CircleT) = ((1 / 2 : ℝ) : CircleT)
    rw [circle_nsmul_coe, QuotientAddGroup.eq]
    exact ⟨-1, by norm_num⟩
  have hE_fin : ∀ y : CircleT, (E ⁻¹' {y}).Finite := by
    intro y
    obtain ⟨y0, hy0, rfl⟩ := AddCircle.eq_coe_Ico y
    have hsub : E ⁻¹' {(y0 : CircleT)} ⊆
        (fun k : Fin 3 => (((y0 + (k.val : ℝ)) / 3 : ℝ) : CircleT)) '' univ := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
      change 3 • (t : CircleT) = (y0 : CircleT) at hx
      rw [circle_nsmul_coe, QuotientAddGroup.eq] at hx
      obtain ⟨k, hk⟩ := hx
      have hk' : (k : ℝ) = y0 - 3 * t := by
        have : (k : ℝ) = -(3 * t) + y0 := by simpa [zsmul_eq_mul] using hk
        linarith
      have hlo : (-1 : ℝ) < ((-k : ℤ) : ℝ) := by push_cast; linarith [ht.1, hy0.2]
      have hhi : ((-k : ℤ) : ℝ) < 3 := by push_cast; linarith [ht.2, hy0.1]
      have hloZ : (-1 : ℤ) < -k := by exact_mod_cast hlo
      have hhiZ : -k < 3 := by exact_mod_cast hhi
      have hnat : (-k).toNat < 3 := by omega
      refine ⟨⟨(-k).toNat, hnat⟩, trivial, congrArg ((↑) : ℝ → CircleT) ?_⟩
      have hcast : (((-k).toNat : ℕ) : ℝ) = (-k : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast at hcast
      linarith
    exact (Set.finite_univ.image _).subset hsub
  exact exists_stationary_atomless_of_thin D E (continuous_id.nsmul 2) (continuous_id.nsmul 3)
    hD_surj (fun x => smul_comm 2 3 x) hκ_ne hκ_ker hker2 hEκ hE_fin
    hBclosed hB_unc hB hB_thin

/-- Paper 02, `thm:thin`, function-field model: an atomless stationary marginal
supported on every nonempty closed thin survivor. -/
theorem ff_stationary_atomless_thin_survivor {B : Set FFSeries}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : FFSeries, D_ff x ∈ B → x ∈ B ∨ E_ff x ∈ B)
    (hB_thin : (B ∩ ((· + κ_ff) '' B)).Countable) :
    ∃ μ : ProbabilityMeasure FFSeries, (μ : Measure FFSeries) Bᶜ = 0 ∧
      (∀ p : FFSeries, (μ : Measure FFSeries) {p} = 0) ∧
      (μ.map D_ff : Measure FFSeries) = (1/2 : ℝ≥0∞) • (μ : Measure FFSeries) +
        (1/2 : ℝ≥0∞) • (μ.map E_ff : Measure FFSeries) := by
  have : ContinuousAdd (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have : ContinuousNeg (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have : IsTopologicalAddGroup (ZMod 2) := ⟨⟩
  let : MetricSpace FFSeries := TopologicalSpace.metrizableSpaceMetric FFSeries
  have hDc : Continuous D_ff := continuous_pi fun i => continuous_apply (i+1)
  have hEc : Continuous E_ff := by
    change Continuous (fun f : FFSeries => fun i => f i + f (i+1))
    apply continuous_pi
    intro i
    have hp : Continuous (fun f : FFSeries => (f i,f (i+1))) :=
      (continuous_apply i).prodMk (continuous_apply (i+1))
    have ha : Continuous (fun p : ZMod 2 × ZMod 2 => p.1+p.2) := continuous_of_discreteTopology
    exact ha.comp hp
  exact exists_stationary_atomless_of_thin D_ff E_ff hDc hEc D_ff_surj D_ff_comm_E_ff
    κ_ff_ne_zero D_ff_κ_ff D_ff_ker_eq E_ff_κ_ff E_ff_fibre_finite
    hBclosed (ff_survivor_uncountable hBclosed hBne hB) hB hB_thin

end DleenMath.MultiScale.CriticalMeasure.Stationary

namespace DleenMath.MultiScale.CriticalMeasure
open Set Metric MeasureTheory Filter
open DleenMath.MultiScale.MultiScaleRigidityBook
open scoped ENNReal NNReal Topology

/-- Paper 02's critical gauge, as an extended-nonnegative function for `mkMetric`. -/
noncomputable def criticalGauge (α : ℝ) (k : ℕ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (if r.toReal ≤ 0 then 0 else
    r.toReal ^ α * (1 + max 0 (Real.log (1/r.toReal)))^k)

/-- The genuine Hausdorff measure associated with the critical gauge. -/
noncomputable def criticalHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (α : ℝ) (k : ℕ) : Measure X :=
  Measure.mkMetric (criticalGauge α k)

theorem criticalGauge_one (k : ℕ) (r : ℝ≥0∞) :
    criticalGauge 1 k r = ENNReal.ofReal (polyLogGauge k r.toReal) := by
  simp only [criticalGauge,polyLogGauge,Real.rpow_one]

/-- The mass-distribution step of `thm:infinite`: arbitrarily small critical
Frostman constants force infinite Hausdorff measure. -/
theorem criticalHausdorffMeasure_eq_top_of_caps
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (α : ℝ) (k : ℕ) (B : Set X)
    (hcap : ∀ M : ℕ, ∃ (ν : ProbabilityMeasure X) (r : ℝ≥0∞),
      0 < r ∧ (ν : Measure X) B = 1 ∧
      ∀ U : Set X, ediam U ≤ r →
        (ν : Measure X) U ≤ (((M+1 : ℕ) : ℝ≥0∞))⁻¹ * criticalGauge α k (ediam U)) :
    criticalHausdorffMeasure α k B = ∞ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro M
  obtain ⟨ν,r,hr,hνB,hνcap⟩ := hcap M
  let a : ℝ≥0∞ := (M+1 : ℕ)
  have ha0 : a ≠ 0 := by simp [a]
  have hatop : a ≠ ∞ := by simp [a]
  have hle : a • (ν : Measure X) ≤ Measure.mkMetric (criticalGauge α k) := by
    apply Measure.le_mkMetric _ _ r hr
    intro U hU
    change a * (ν : Measure X) U ≤ _
    calc a * (ν : Measure X) U ≤ a * (a⁻¹ * criticalGauge α k (ediam U)) :=
          by have hb := hνcap U hU; gcongr
      _ = criticalGauge α k (ediam U) := by
          rw [← mul_assoc,ENNReal.mul_inv_cancel ha0 hatop,one_mul]
  have hb := hle B
  change a * (ν : Measure X) B ≤ criticalHausdorffMeasure α k B at hb
  rw [hνB,mul_one] at hb
  exact (show (M : ℝ≥0∞) ≤ a by dsimp [a]; exact_mod_cast Nat.le_succ M).trans hb

/-- The covering consequence of infinite gauge measure. Cover costs must diverge,
not merely have an unbounded subsequence. -/
theorem critical_cover_cost_tendsto_top
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (α : ℝ) (k : ℕ) (B : Set X) (hH : criticalHausdorffMeasure α k B = ∞)
    (count : ℕ → ℕ) (U : ∀ n, Fin (count n) → Set X) (r : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝[>] 0))
    (hcover : ∀ n, B ⊆ ⋃ i, U n i) (hdiam : ∀ n i, ediam (U n i) ≤ r n) :
    Tendsto (fun n => ∑ i, criticalGauge α k (ediam (U n i))) atTop (𝓝 ∞) := by
  let m (s : Set X) := criticalGauge α k (ediam s)
  have hH' : OuterMeasure.mkMetric' m B = ∞ := by
    change (OuterMeasure.mkMetric (criticalGauge α k)) B = ∞
    have hh : (Measure.mkMetric (criticalGauge α k) : Measure X).toOuterMeasure B = ∞ := hH
    rwa [Measure.mkMetric_toOuterMeasure] at hh
  have ht : Tendsto (fun n => OuterMeasure.mkMetric'.pre m (r n) B) atTop (𝓝 ∞) := by
    simpa only [Function.comp_def,hH'] using (OuterMeasure.mkMetric'.tendsto_pre m B).comp hr
  apply tendsto_nhds_top_mono' ht
  intro n
  calc OuterMeasure.mkMetric'.pre m (r n) B
      ≤ OuterMeasure.mkMetric'.pre m (r n) (⋃ i, U n i) := measure_mono (hcover n)
    _ ≤ ∑ i, OuterMeasure.mkMetric'.pre m (r n) (U n i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, criticalGauge α k (ediam (U n i)) :=
      Finset.sum_le_sum fun i _ => OuterMeasure.mkMetric'.pre_le (hdiam n i)

/-- The last comparison in `thm:infinite`: any real normalized occupancy that
bounds the costs of shrinking grid covers tends to infinity. -/
theorem normalized_occupancy_tendsto_atTop_of_criticalMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (α : ℝ) (k : ℕ) (B : Set X) (hH : criticalHausdorffMeasure α k B = ∞)
    (count : ℕ → ℕ) (U : ∀ n, Fin (count n) → Set X) (r : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝[>] 0))
    (hcover : ∀ n, B ⊆ ⋃ i, U n i) (hdiam : ∀ n i, ediam (U n i) ≤ r n)
    (occupancy : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (hcost : ∀ n, (∑ i, criticalGauge α k (ediam (U n i))) ≤ ENNReal.ofReal (C*occupancy n)) :
    Tendsto occupancy atTop atTop := by
  have ht := critical_cover_cost_tendsto_top α k B hH count U r hr hcover hdiam
  have hprod : Tendsto (fun n => C*occupancy n) atTop atTop :=
    ENNReal.tendsto_ofReal_nhds_top.mp (tendsto_nhds_top_mono' ht hcost)
  have hdiv := hprod.atTop_div_const hC
  simpa [mul_div_cancel_left₀ _ hC.ne'] using hdiv
end DleenMath.MultiScale.CriticalMeasure

namespace DleenMath.MultiScale.CriticalMeasure.Stationary

open DleenMath.MultiScale.TwoScaleCovering

theorem noAtoms_of_singletons_zero {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [T1Space X]
    (μ : Measure X) [μ.OuterRegular] (hzero : ∀ p, μ {p} = 0) : NoAtoms μ := by
  apply NoAtoms.mk'
  intro S hS hpos
  let ν := μ.restrict S
  have hνne : ν ≠ 0 := by
    intro hz
    have hu : ν Set.univ = μ S := by simp [ν]
    rw [hz] at hu
    exact hpos.ne' hu.symm
  obtain ⟨x,hx⟩ := ν.nonempty_support hνne
  obtain ⟨U,hxU,hU,hμU⟩ := ({x} : Set X).exists_isOpen_lt_of_lt (μ S) (by
    rw [hzero]; exact hpos)
  have hposU : 0 < ν U := (Measure.mem_support_iff_forall x).mp hx U
    (hU.mem_nhds (hxU (by simp)))
  rw [Measure.restrict_apply hU.measurableSet] at hposU
  exact ⟨U ∩ S,inter_subset_right,hposU,(measure_mono inter_subset_left).trans_lt hμU⟩

open DleenMath.MultiScale.ThinAndForcedLoops

/-- The circle thin-survivor marginal, with atomlessness expressed by Mathlib's
`NoAtoms` class. -/
theorem circle_stationary_thin_noAtoms {B : Set CircleT}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, 2 • x ∈ B → x ∈ B ∨ 3 • x ∈ B)
    (hBthin : (B ∩ ((· + (((1/2 : ℝ) : CircleT))) '' B)).Countable) :
    ∃ μ : ProbabilityMeasure CircleT, (μ : Measure CircleT) Bᶜ = 0 ∧
      NoAtoms (μ : Measure CircleT) ∧
      (μ.map (fun x => 2 • x) : Measure CircleT) =
        (1/2 : ℝ≥0∞) • (μ : Measure CircleT) +
        (1/2 : ℝ≥0∞) • (μ.map (fun x => 3 • x) : Measure CircleT) := by
  obtain ⟨μ,hμB,hzero,hstat⟩ := circle_stationary_atomless_thin_survivor hBclosed hBne hB hBthin
  exact ⟨μ,hμB,noAtoms_of_singletons_zero (μ : Measure CircleT) hzero,hstat⟩

/-- The function-field thin-survivor marginal, with `NoAtoms` and full mass on
its closed survivor. -/
theorem ff_stationary_thin_noAtoms {B : Set FFSeries}
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : FFSeries, D_ff x ∈ B → x ∈ B ∨ E_ff x ∈ B)
    (hBthin : (B ∩ ((· + κ_ff) '' B)).Countable) :
    ∃ μ : ProbabilityMeasure FFSeries, (μ : Measure FFSeries) Bᶜ = 0 ∧
      NoAtoms (μ : Measure FFSeries) ∧
      (μ.map D_ff : Measure FFSeries) = (1/2 : ℝ≥0∞) • (μ : Measure FFSeries) +
        (1/2 : ℝ≥0∞) • (μ.map E_ff : Measure FFSeries) := by
  obtain ⟨μ,hμB,hzero,hstat⟩ := ff_stationary_atomless_thin_survivor hBclosed hBne hB hBthin
  exact ⟨μ,hμB,noAtoms_of_singletons_zero (μ : Measure FFSeries) hzero,hstat⟩

end DleenMath.MultiScale.CriticalMeasure.Stationary

namespace DleenMath.MultiScale.CriticalMeasure.General

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction IsMulCommutative

variable {X ι : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [Fintype ι] [Nonempty ι]

/-- The uniform finite-branch transition. -/
noncomputable def uniformStep (f : ι → X → X) (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨((Fintype.card ι : ℝ≥0∞)⁻¹) • ∑ a, (μ.map (f a) : Measure X), by
    constructor
    simp [smul_apply,ENNReal.inv_mul_cancel]⟩

theorem integral_uniformStep (f : ι → X → X) (hf : ∀ a, Continuous (f a))
    (μ : ProbabilityMeasure X) (h : X →ᵇ ℝ) :
    ∫ x, h x ∂(uniformStep f μ : Measure X) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ a, ∫ x, h (f a x) ∂(μ : Measure X) := by
  change ∫ x, h x ∂(((Fintype.card ι : ℝ≥0∞)⁻¹) • ∑ a, (μ.map (f a) : Measure X)) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun _ _ => h.integrable _)]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact integral_map (hf a).aemeasurable h.continuous.aestronglyMeasurable

/-- Uniform finite-branch stationarity on a compact metric space. -/
theorem exists_uniform_stationary [CompactSpace X] [Nonempty X]
    (f : ι → X → X) (hf : ∀ a, Continuous (f a)) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) =
      ((Fintype.card ι : ℝ≥0∞)⁻¹) • ∑ a, (μ.map (f a) : Measure X) := by
  classical
  let μ0 : ProbabilityMeasure X := ⟨Measure.dirac (Classical.choice ‹Nonempty X›),inferInstance⟩
  let P := uniformStep f
  let ν : ℕ → ProbabilityMeasure X := Stationary.averageLaw P μ0
  obtain ⟨μ,hμ⟩ := exists_clusterPt_of_compactSpace (Filter.map ν atTop)
  let L : Filter (ProbabilityMeasure X) := 𝓝 μ ⊓ Filter.map ν atTop
  have : L.NeBot := hμ
  have ht : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) L (𝓝 μ) :=
    tendsto_inf_left tendsto_id
  refine ⟨μ,?_⟩
  change (μ : Measure X) = (P μ : Measure X)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  let hbar : X →ᵇ ℝ := ((Fintype.card ι : ℝ)⁻¹) • ∑ a, h.compContinuous ⟨f a,hf a⟩
  have hbar_int (ξ : ProbabilityMeasure X) :
      ∫ x, hbar x ∂(ξ : Measure X) = ∫ x, h x ∂(P ξ : Measure X) := by
    rw [integral_uniformStep f hf]
    have hbar_apply (x : X) : hbar x = (Fintype.card ι : ℝ)⁻¹ * ∑ a, h (f a x) := by
      simp [hbar,smul_apply,sum_apply]
    simp_rw [hbar_apply]
    rw [integral_const_mul,integral_finsetSum]
    intro a _
    exact (h.compContinuous ⟨f a,hf a⟩).integrable _
  have hbounded : Bornology.IsBounded (Set.range (fun ξ : ProbabilityMeasure X =>
      ∫ x, h x ∂(ξ : Measure X))) := h.isBounded_range_integral _
  have havg : Tendsto (fun n => (∫ x, hbar x ∂(ν n : Measure X)) -
      ∫ x, h x ∂(ν n : Measure X)) atTop (𝓝 0) := by
    have hbase := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbounded P μ0)
    convert hbase using 1
    funext n
    simp only [ν,Stationary.integral_averageLaw]
    simp_rw [hbar_int,birkhoffAverage_apply_congr_ring (R := ℝ≥0) (S := ℝ)]
    change birkhoffAverage ℝ P ((fun (ξ : ProbabilityMeasure X) => ∫ x, h x ∂(ξ : Measure X)) ∘ P)
      (n+1) μ0 - _ = _
    rw [birkhoffAverage_comp_apply]
  have hzero : Tendsto (fun ξ : ProbabilityMeasure X =>
      (∫ x, hbar x ∂(ξ : Measure X)) - ∫ x, h x ∂(ξ : Measure X)) L (𝓝 0) :=
    (show Tendsto (fun ξ : ProbabilityMeasure X =>
      (∫ x, hbar x ∂(ξ : Measure X)) - ∫ x, h x ∂(ξ : Measure X))
      (Filter.map ν atTop) (𝓝 0) from tendsto_map'_iff.mpr havg).mono_left inf_le_right
  have hlimit := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) hbar).sub
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) h)
  have heq := tendsto_nhds_unique hlimit hzero
  rw [sub_eq_zero,hbar_int] at heq
  exact heq.symm

section Past
variable {Y K : Type*}

def isPast (f : K → Y → Y) (p : ℕ → Y × K) : Prop :=
  ∀ n, (p n).1 = f (p n).2 (p (n+1)).1

abbrev Past (f : K → Y → Y) := {p : ℕ → Y × K // isPast f p}

instance pastMeasurable [TopologicalSpace Y] [TopologicalSpace K] (f : K → Y → Y) :
    MeasurableSpace (Past f) := borel _

instance pastBorel [TopologicalSpace Y] [TopologicalSpace K] (f : K → Y → Y) :
    BorelSpace (Past f) := ⟨rfl⟩

def pastDrop {f : K → Y → Y} (p : Past f) : Past f :=
  ⟨fun n => p.val (n+1),fun n => p.property (n+1)⟩

def pastPrepend {f : K → Y → Y} (a : K) (p : Past f) : Past f :=
  ⟨fun n => match n with | 0 => (f a (p.val 0).1,a) | n+1 => p.val n,by
    intro n
    cases n with
    | zero => rfl
    | succ n => exact p.property n⟩

theorem pastDrop_prepend {f : K → Y → Y} (a : K) (p : Past f) :
    pastDrop (pastPrepend a p) = p := rfl

theorem past_closed [TopologicalSpace Y] [T2Space Y] [TopologicalSpace K] [DiscreteTopology K]
    (f : K → Y → Y) (hf : ∀ a, Continuous (f a)) :
    IsClosed {p : ℕ → Y × K | isPast f p} := by
  have hjoint : Continuous (fun p : K × Y => f p.1 p.2) := continuous_prod_of_discrete_left.mpr hf
  have he : {p : ℕ → Y × K | isPast f p} =
      ⋂ n, {p | (p n).1 = f (p n).2 (p (n+1)).1} := by ext p; simp [isPast]
  rw [he]
  exact isClosed_iInter fun n => isClosed_eq ((continuous_apply n).fst)
    (hjoint.comp (((continuous_apply n).snd).prodMk ((continuous_apply (n+1)).fst)))

theorem past_nonempty [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace K] [DiscreteTopology K] [Fintype K] [Nonempty K] [Nonempty Y]
    (f : K → Y → Y) (hf : ∀ a, Continuous (f a)) : Nonempty (Past f) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty K›
  obtain ⟨y⟩ := ‹Nonempty Y›
  let C (m : ℕ) : Set (ℕ → Y × K) :=
    ⋂ n ∈ Finset.range m, {p | (p n).1 = f (p n).2 (p (n+1)).1}
  have hj : Continuous (fun p : K × Y => f p.1 p.2) := continuous_prod_of_discrete_left.mpr hf
  have hcl (m : ℕ) : IsClosed (C m) := by
    apply isClosed_biInter
    intro n _
    exact isClosed_eq ((continuous_apply n).fst)
      (hj.comp (((continuous_apply n).snd).prodMk ((continuous_apply (n+1)).fst)))
  have hne (m : ℕ) : (C m).Nonempty := by
    refine ⟨fun n => ((f a)^[m-n] y,a),?_⟩
    apply mem_iInter₂.mpr
    intro n hn
    have hnm : n < m := Finset.mem_range.mp hn
    change (f a)^[m-n] y = f a ((f a)^[m-(n+1)] y)
    rw [show m-n = (m-(n+1))+1 by omega,Function.iterate_succ_apply']
  have hm : Antitone C := by
    intro m n hmn p hp
    exact mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hp i
      (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hmn))
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => hm (Nat.le_succ n)) hne (hcl 0).isCompact hcl
  exact ⟨⟨p,fun n => mem_iInter₂.mp (mem_iInter.mp hp (n+1)) n (Finset.mem_range.mpr (Nat.lt_succ_self n))⟩⟩

theorem continuous_pastDrop [TopologicalSpace Y] [TopologicalSpace K] (f : K → Y → Y) :
    Continuous (@pastDrop Y K f) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (n+1)).comp continuous_subtype_val

theorem continuous_pastPrepend [TopologicalSpace Y] [TopologicalSpace K]
    (f : K → Y → Y) (hf : ∀ a, Continuous (f a)) (a : K) :
    Continuous (@pastPrepend Y K f a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  cases n with
  | zero =>
    have hr : Continuous (fun p : Past f => (p.val 0).1) :=
      ((continuous_apply 0).comp continuous_subtype_val).fst
    exact ((hf a).comp hr).prodMk continuous_const
  | succ n => exact (continuous_apply n).comp continuous_subtype_val

/-- Past histories carry a stationary uniform inverse-branch law. -/
theorem exists_uniform_past [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype K] [Nonempty K]
    [MetricSpace K] [DiscreteTopology K] [MeasurableSpace K] [BorelSpace K]
    (f : K → Y → Y) (hf : ∀ a, Continuous (f a)) :
    ∃ μ : ProbabilityMeasure (Past f),
      (μ : Measure (Past f)) = (Fintype.card K : ℝ≥0∞)⁻¹ •
        ∑ a, (μ.map (pastPrepend a) : Measure (Past f)) ∧
      MeasurePreserving pastDrop (μ : Measure (Past f)) (μ : Measure (Past f)) := by
  classical
  let T := Past f
  have : CompactSpace T := isCompact_iff_compactSpace.mp (past_closed f hf).isCompact
  have : Nonempty T := past_nonempty f hf
  have hmetY : TopologicalSpace.MetrizableSpace Y := inferInstance
  have hmetK : TopologicalSpace.MetrizableSpace K := inferInstance
  have hmetPair : TopologicalSpace.MetrizableSpace (Y × K) := inferInstance
  have hmetPi : TopologicalSpace.MetrizableSpace (ℕ → Y × K) := inferInstance
  have hmet : TopologicalSpace.MetrizableSpace T := by
    change TopologicalSpace.MetrizableSpace {p : ℕ → Y × K // isPast f p}
    exact @TopologicalSpace.MetrizableSpace.subtype (ℕ → Y × K) _ hmetPi {p | isPast f p}
  have hbor : BorelSpace T := inferInstance
  let : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  obtain ⟨μ,hμ⟩ := exists_uniform_stationary (pastPrepend : K → T → T)
    (continuous_pastPrepend f hf)
  have hd : Measurable (@pastDrop Y K f) := (continuous_pastDrop f).measurable
  refine ⟨μ,hμ,⟨hd,?_⟩⟩
  ext A hA
  rw [Measure.map_apply hd hA]
  calc (μ : Measure T) (pastDrop ⁻¹' A)
      = (Fintype.card K : ℝ≥0∞)⁻¹ * ∑ a, (μ.map (pastPrepend a) : Measure T) (pastDrop ⁻¹' A) := by
        have he := congrArg (fun m : Measure T => m (pastDrop ⁻¹' A)) hμ
        simpa [smul_apply] using he
    _ = (Fintype.card K : ℝ≥0∞)⁻¹ * ∑ _a : K, (μ : Measure T) A := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [ProbabilityMeasure.map_apply' μ (continuous_pastPrepend f hf a).measurable.aemeasurable
          (hA.preimage hd)]
        rfl
    _ = (μ : Measure T) A := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by finiteness),one_mul]

end Past

section InvariantConditioning
variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] [Nonempty K]

omit [Nonempty K] in
/-- Conditioning on an exactly invariant past event preserves uniform raw branches. -/
theorem uniform_condition_on_invariant
    (μ : ProbabilityMeasure Ω) (R : Ω → Ω) (b : K → Ω → Ω)
    (hb : ∀ a, Measurable (b a)) (hRb : ∀ a x, R (b a x) = x)
    (hμ : (μ : Measure Ω) = (Fintype.card K : ℝ≥0∞)⁻¹ • ∑ a, (μ.map (b a) : Measure Ω))
    (C : Set Ω) (hCm : MeasurableSet C) (hC : R ⁻¹' C = C) (hCpos : 0 < (μ : Measure Ω) C) :
    ∃ ν : ProbabilityMeasure Ω,
      (ν : Measure Ω) ≪ (μ : Measure Ω) ∧ (ν : Measure Ω) C = 1 ∧
      (ν : Measure Ω) = (Fintype.card K : ℝ≥0∞)⁻¹ • ∑ a, (ν.map (b a) : Measure Ω) := by
  classical
  let ν : ProbabilityMeasure Ω := ⟨ProbabilityTheory.cond (μ : Measure Ω) C,
    ProbabilityTheory.cond_isProbabilityMeasure hCpos.ne'⟩
  have hpre (a : K) : b a ⁻¹' C = C := by
    ext x
    have he : R (b a x) ∈ C ↔ b a x ∈ C := Set.ext_iff.mp hC (b a x)
    simpa only [mem_preimage,hRb] using he.symm
  have hrest : (μ : Measure Ω).restrict C = (Fintype.card K : ℝ≥0∞)⁻¹ •
      ∑ a, (μ.map (b a) : Measure Ω).restrict C := by
    have h := congrArg (fun m : Measure Ω => m.restrict C) hμ
    have hs : (∑ a, (μ.map (b a) : Measure Ω)).restrict C =
        ∑ a, (μ.map (b a) : Measure Ω).restrict C := by
      ext A hA
      simp [Measure.restrict_apply hA]
    simpa only [Measure.restrict_smul,hs] using h
  have hmap (a : K) : (ν.map (b a) : Measure Ω) =
      ((μ : Measure Ω) C)⁻¹ • (μ.map (b a) : Measure Ω).restrict C := by
    change (ProbabilityTheory.cond (μ : Measure Ω) C).map (b a) = _
    rw [ProbabilityTheory.cond,Measure.map_smul]
    change _ = ((μ : Measure Ω) C)⁻¹ • ((μ : Measure Ω).map (b a)).restrict C
    rw [Measure.restrict_map (hb a) hCm,hpre]
    exact (hb a).aemeasurable
  refine ⟨ν,ProbabilityTheory.cond_absolutelyContinuous,?_,?_⟩
  · change ((μ : Measure Ω) C)⁻¹ * (μ : Measure Ω).restrict C C = 1
    rw [Measure.restrict_apply hCm,inter_self,ENNReal.inv_mul_cancel hCpos.ne' (measure_ne_top _ _)]
  · change ((μ : Measure Ω) C)⁻¹ • (μ : Measure Ω).restrict C = _
    rw [hrest]
    simp_rw [hmap]
    simp only [Finset.smul_sum,smul_smul,mul_comm]
end InvariantConditioning


private theorem bounded_limsup_eq_of_sub_zero (u v : ℕ → ℝ) (C : ℝ)
    (hu : ∀ n, |u n| ≤ C) (hv : ∀ n, |v n| ≤ C)
    (ht : Tendsto (fun n => u n-v n) atTop (𝓝 0)) :
    limsup u atTop = limsup v atTop := by
  have huU : IsBoundedUnder (· ≤ ·) atTop u := ⟨C,Filter.eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hu n)).2)⟩
  have huL : IsBoundedUnder (· ≥ ·) atTop u := ⟨-C,Filter.eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hu n)).1)⟩
  have hvU : IsBoundedUnder (· ≤ ·) atTop v := ⟨C,Filter.eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hv n)).2)⟩
  have hvL : IsBoundedUnder (· ≥ ·) atTop v := ⟨-C,Filter.eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hv n)).1)⟩
  have hdU : IsBoundedUnder (· ≤ ·) atTop (fun n => u n-v n) :=
    ⟨2*C,Filter.eventually_map.mpr (Eventually.of_forall fun n => by have := abs_le.mp (hu n); have := abs_le.mp (hv n); linarith)⟩
  have hdL : IsBoundedUnder (· ≥ ·) atTop (fun n => u n-v n) :=
    ⟨-(2*C),Filter.eventually_map.mpr (Eventually.of_forall fun n => by have := abs_le.mp (hu n); have := abs_le.mp (hv n); linarith)⟩
  have he : (v + fun n => u n-v n) = u := by funext n; simp
  apply le_antisymm
  · have h := limsup_add_le (u := v) (v := fun n => u n-v n)
      hvL hvU hdL.isCobounded_flip hdU
    simpa only [he,ht.limsup_eq,add_zero] using h
  · have h := le_limsup_add (u := v) (v := fun n => u n-v n)
      hvU hvL.isCobounded_flip hdU hdL
    simpa only [he,ht.liminf_eq,add_zero] using h

/-- Positive-length time averages. -/
noncomputable def timeAverage {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  birkhoffAverage ℝ R f (n+1) x

private theorem timeAverage_bound {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (n : ℕ) (x : Ω) : |timeAverage R f n x| ≤ C := by
  have hn : (0 : ℝ) < n+1 := by positivity
  change |((n+1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n+1), f ((R^[i]) x)| ≤ C
  rw [abs_mul,abs_inv,abs_of_pos (by exact_mod_cast hn),inv_mul_eq_div,div_le_iff₀ (by exact_mod_cast hn)]
  calc |∑ i ∈ Finset.range (n+1), f ((R^[i]) x)|
      ≤ ∑ i ∈ Finset.range (n+1), |f ((R^[i]) x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n+1), C := Finset.sum_le_sum fun i _ => hC _
    _ = C * ((n+1 : ℕ) : ℝ) := by simp [mul_comm]

/-- The upper ergodic limit is defined at every point. -/
noncomputable def timeUpper {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  limsup (fun n => timeAverage R f n x) atTop

private theorem timeAverage_upper_bdd {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => timeAverage R f n x) :=
  ⟨C,Filter.eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (timeAverage_bound R f hC n x)).2)⟩

private theorem timeAverage_lower_bdd {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : Ω) :
    IsBoundedUnder (· ≥ ·) atTop (fun n => timeAverage R f n x) :=
  ⟨-C,Filter.eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (timeAverage_bound R f hC n x)).1)⟩

theorem timeUpper_bound {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : Ω) : |timeUpper R f x| ≤ C := by
  apply abs_le.mpr
  refine ⟨?_,limsup_le_of_le (timeAverage_lower_bdd R f hC x).isCobounded_flip
    (Eventually.of_forall fun n => (abs_le.mp (timeAverage_bound R f hC n x)).2)⟩
  calc -C = limsup (fun _ : ℕ => -C) atTop := (limsup_const (-C)).symm
    _ ≤ timeUpper R f x := limsup_le_limsup
      (Eventually.of_forall fun n => (abs_le.mp (timeAverage_bound R f hC n x)).1)
      (show IsCoboundedUnder (· ≤ ·) atTop (fun _ : ℕ => -C) from
        (show IsBoundedUnder (· ≥ ·) atTop (fun _ : ℕ => -C) from
          ⟨-C,Filter.eventually_map.mpr (Eventually.of_forall fun _ => le_rfl)⟩).isCobounded_flip)
      (timeAverage_upper_bdd R f hC x)

/-- Boundedness makes the upper time average exactly invariant, pointwise. -/
theorem timeUpper_invariant {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : Ω) : timeUpper R f (R x) = timeUpper R f x := by
  apply bounded_limsup_eq_of_sub_zero _ _ C
    (fun n => timeAverage_bound R f hC n (R x)) (fun n => timeAverage_bound R f hC n x)
  have hb : Bornology.IsBounded (Set.range f) :=
    isBounded_iff_forall_norm_le.mpr ⟨C,fun y ⟨x,hx⟩ => hx ▸ hC x⟩
  exact (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb R x)

theorem measurable_timeUpper {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ω} {f : Ω → ℝ}
    (hR : Measurable R) (hf : Measurable f) : Measurable (timeUpper R f) :=
  Measurable.limsup fun _ => measurable_birkhoffAverage hR hf

set_option maxHeartbeats 2000000 in
/-- The bounded upper ergodic limit has no larger integral than the observable. -/
theorem integral_timeUpper_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : Ω → Ω) (hR : MeasurePreserving R μ μ)
    (f : Ω → ℝ) (hfm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, timeUpper R f x ∂μ ≤ ∫ x, f x ∂μ := by
  let p := timeUpper R f
  have hpm : Measurable p := measurable_timeUpper hR.measurable hfm
  have hpb (x) : |p x| ≤ C := timeUpper_bound R f hC x
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable C (ae_of_all μ hC)
  have hpi : Integrable p μ := Integrable.of_bound hpm.aestronglyMeasurable C (ae_of_all μ hpb)
  apply le_of_forall_pos_le_add
  intro ε hε
  let g (x : Ω) := f x-p x+ε
  have hgi : Integrable g μ := (hfi.sub hpi).add (integrable_const ε)
  have hgb (x) : |g x| ≤ 2*C+|ε| := by
    calc |g x| ≤ |f x-p x|+|ε| := by simpa only [Real.norm_eq_abs] using norm_add_le (f x-p x) ε
      _ ≤ |f x|+|p x|+|ε| := by
        have hsub : |f x-p x| ≤ |f x|+|p x| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f x) (p x)
        linarith
      _ ≤ _ := by linarith [hC x,hpb x]
  have hpinv (x : Ω) : p (R x) = p x := timeUpper_invariant R f hC x
  have hpiter (m : ℕ) (x : Ω) : p ((R^[m]) x) = p x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',hpinv,ih]
  have hga (n : ℕ) (x : Ω) : timeAverage R g n x = timeAverage R f n x-p x+ε := by
    simp only [timeAverage,birkhoffAverage,birkhoffSum,g,hpiter,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,smul_eq_mul]
    have hn : (((n+1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  have hgup (x : Ω) : limsup (fun n => timeAverage R g n x) atTop = ε := by
    have he : (fun n => timeAverage R g n x) =
        (fun n => timeAverage R f n x + (-p x+ε)) := by funext n; rw [hga]; ring
    rw [he,limsup_add_const atTop _ _ (timeAverage_upper_bdd R f hC x)
      (timeAverage_lower_bdd R f hC x).isCobounded_flip]
    change p x + (-p x+ε) = ε
    ring
  have hall : {x | 0 < birkhoffSumSup R g x} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := (frequently_lt_of_lt_limsup
      (timeAverage_lower_bdd R g hgb x).isCobounded_flip
      (show 0 < limsup (fun n => timeAverage R g n x) atTop by rw [hgup]; exact hε)).exists
    have hsum : 0 < birkhoffSum R g (n+1) x := by
      change 0 < (((n+1 : ℕ) : ℝ))⁻¹ * birkhoffSum R g (n+1) x at hn
      exact pos_of_mul_pos_right hn (by positivity)
    change (0 : EReal) < birkhoffSumSup R g x
    unfold birkhoffSumSup
    exact lt_iSup_iff.mpr ⟨n+1,by exact_mod_cast hsum⟩
  have hnonneg := setIntegral_birkhoffSumSup_nonneg μ hR hgi
  rw [hall,Measure.restrict_univ] at hnonneg
  have hint : (∫ x, g x ∂μ) = (∫ x, f x ∂μ) - (∫ x, p x ∂μ) + ε := by
    change (∫ x, f x-p x+ε ∂μ) = _
    have hsub : Integrable (fun x => f x-p x) μ := hfi.sub hpi
    have he : (∫ x, f x-p x ∂μ) = (∫ x, f x ∂μ)-(∫ x, p x ∂μ) := integral_sub hfi hpi
    rw [integral_add hsub (integrable_const ε),he]
    simp
  rw [hint] at hnonneg
  change (∫ x, p x ∂μ) ≤ _
  linarith

private theorem timeUpper_neg {Ω : Type*} (R : Ω → Ω) (f : Ω → ℝ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (x : Ω) :
    timeUpper R (fun y => -f y) x = -liminf (fun n => timeAverage R f n x) atTop := by
  have he (n) : timeAverage R (fun y => -f y) n x = 0-timeAverage R f n x := by
    simp [timeAverage,birkhoffAverage,birkhoffSum,Finset.sum_neg_distrib]
  unfold timeUpper
  simp_rw [he]
  rw [limsup_const_sub atTop _ _ (timeAverage_upper_bdd R f hC x).isCobounded_flip
    (timeAverage_lower_bdd R f hC x),zero_sub]

/-- Bounded pointwise ergodic convergence, proved from the maximal ergodic theorem.
The limit is pointwise invariant, which permits exact frequency conditioning. -/
theorem ae_timeAverage_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : Ω → Ω) (hR : MeasurePreserving R μ μ)
    (f : Ω → ℝ) (hfm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n => timeAverage R f n x) atTop (𝓝 (timeUpper R f x)) := by
  let p := timeUpper R f
  let q := timeUpper R (fun x => -f x)
  have hnC (x) : |-f x| ≤ C := by simpa only [abs_neg] using hC x
  have hpm : Measurable p := measurable_timeUpper hR.measurable hfm
  have hqm : Measurable q := measurable_timeUpper hR.measurable hfm.neg
  have hpi : Integrable p μ := Integrable.of_bound hpm.aestronglyMeasurable C
    (ae_of_all μ (timeUpper_bound R f hC))
  have hqi : Integrable q μ := Integrable.of_bound hqm.aestronglyMeasurable C
    (ae_of_all μ (timeUpper_bound R _ hnC))
  have hnonneg (x) : 0 ≤ p x+q x := by
    have h := liminf_le_limsup (timeAverage_upper_bdd R f hC x) (timeAverage_lower_bdd R f hC x)
    have hn := timeUpper_neg R f hC x
    change timeUpper R _ x = _ at hn
    dsimp [p,q]
    rw [hn]
    exact sub_nonneg.mpr h
  have hI1 := integral_timeUpper_le μ R hR f hfm hC
  have hI2 := integral_timeUpper_le μ R hR (fun x => -f x) hfm.neg hnC
  have hzero : (∫ x, p x+q x ∂μ) = 0 := by
    apply le_antisymm
    · rw [integral_add hpi hqi]
      have hi2 : (∫ x, q x ∂μ) ≤ -(∫ x, f x ∂μ) := by simpa [q,integral_neg] using hI2
      change (∫ x, p x ∂μ) ≤ _ at hI1
      linarith
    · exact integral_nonneg hnonneg
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ hnonneg) (hpi.add hqi)).mp hzero
  filter_upwards [hAE] with x hx
  have hneg := timeUpper_neg R f hC x
  apply tendsto_of_liminf_eq_limsup _ rfl (timeAverage_upper_bdd R f hC x)
    (timeAverage_lower_bdd R f hC x)
  change p x+q x = 0 at hx
  change q x = _ at hneg
  change _ = p x
  linarith


section FrequencyWindow
variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] [Nonempty K]

omit [Nonempty K] in
/-- On a positive invariant frequency cell, all sufficiently long past averages
lie in one deterministic narrow box on an event of probability at least one half.
The conditioned law still chooses all raw branches uniformly. -/
theorem exists_fair_frequency_window (μ : ProbabilityMeasure Ω) (R : Ω → Ω)
    (hR : MeasurePreserving R (μ : Measure Ω) (μ : Measure Ω))
    (b : K → Ω → Ω) (hb : ∀ a, Measurable (b a)) (hRb : ∀ a x, R (b a x) = x)
    (hμ : (μ : Measure Ω) = (Fintype.card K : ℝ≥0∞)⁻¹ • ∑ a, (μ.map (b a) : Measure Ω))
    (k : ℕ) (f : Fin k → Ω → ℝ) (hfm : ∀ i, Measurable (f i))
    (hfb : ∀ i x, |f i x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν : ProbabilityMeasure Ω) (G : Set Ω) (c : Fin k → ℝ) (n0 : ℕ),
      MeasurableSet G ∧ (1/2 : ℝ≥0∞) ≤ (ν : Measure Ω) G ∧
      (ν : Measure Ω) = (Fintype.card K : ℝ≥0∞)⁻¹ • ∑ a, (ν.map (b a) : Measure Ω) ∧
      ∀ x ∈ G, ∀ n ≥ n0, ∀ i, |timeAverage R (f i) n x-c i| ≤ 2*ε := by
  classical
  let p (x : Ω) (i : Fin k) := timeUpper R (f i) x
  have hpm (i : Fin k) : Measurable (fun x => p x i) := measurable_timeUpper hR.measurable (hfm i)
  let cell (x : Ω) : Fin k → ℤ := fun i => ⌊p x i/ε⌋
  have hcellm : Measurable cell := by
    apply Measurable.of_eval
    intro i
    exact Int.measurable_floor.comp ((hpm i).div_const ε)
  let C (z : Fin k → ℤ) : Set Ω := cell ⁻¹' {z}
  have hCm (z) : MeasurableSet (C z) := hcellm (measurableSet_singleton z)
  have hcover : (⋃ z, C z) = Set.univ := by ext x; simp [C]
  obtain ⟨z,hz⟩ : ∃ z, 0 < (μ : Measure Ω) (C z) := by
    by_contra hn
    have hzero (z) : (μ : Measure Ω) (C z) = 0 :=
      le_antisymm (not_lt.mp (fun h => hn ⟨z,h⟩)) bot_le
    have hu : (μ : Measure Ω) Set.univ = 0 := by
      rw [← hcover]
      exact measure_iUnion_null hzero
    simp at hu
  have hpinv (x : Ω) (i : Fin k) : p (R x) i = p x i := timeUpper_invariant R (f i) (hfb i) x
  have hCinv : R ⁻¹' C z = C z := by
    have hc (x) : cell (R x) = cell x := by funext i; dsimp [cell]; rw [hpinv]
    ext x
    change cell (R x) = z ↔ cell x = z
    rw [hc]
  obtain ⟨ν,hνac,hνC,hν⟩ := uniform_condition_on_invariant μ R b hb hRb hμ (C z) (hCm z) hCinv hz
  let F (n : ℕ) (x : Ω) (i : Fin k) := timeAverage R (f i) n x
  have hFm (n) : Measurable (F n) := by
    apply Measurable.of_eval
    intro i
    exact measurable_birkhoffAverage hR.measurable (hfm i)
  have hconvμ : ∀ᵐ x ∂(μ : Measure Ω), Tendsto (fun n => F n x) atTop (𝓝 (p x)) := by
    have hcoord := ae_all_iff.mpr (fun i => ae_timeAverage_tendsto (μ : Measure Ω) R hR (f i) (hfm i) (hfb i))
    filter_upwards [hcoord] with x hx
    exact tendsto_pi_nhds.mpr hx
  have hconvν : ∀ᵐ x ∂(ν : Measure Ω), Tendsto (fun n => F n x) atTop (𝓝 (p x)) := by
    apply ae_iff.mpr
    apply hνac
    exact ae_iff.mp hconvμ
  obtain ⟨T,hTm,hT,hunif⟩ := tendstoUniformlyOn_of_ae_tendsto' (μ := (ν : Measure Ω))
    (fun n => (hFm n).aestronglyMeasurable) hconvν (by norm_num : 0 < (1/4 : ℝ≥0∞))
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε)
  let G := C z ∩ Tᶜ
  have hGm : MeasurableSet G := (hCm z).inter hTm.compl
  have hG : (1/2 : ℝ≥0∞) ≤ (ν : Measure Ω) G := by
    have hc : C z ⊆ G ∪ T := by intro x hx; by_cases ht : x ∈ T; exact Or.inr ht; exact Or.inl ⟨hx,ht⟩
    have h1 : (1 : ℝ≥0∞) ≤ (ν : Measure Ω) G + (ν : Measure Ω) T :=
      hνC ▸ (measure_mono hc).trans (measure_union_le _ _)
    apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
    have h1r := ENNReal.toReal_mono (by finiteness) h1
    have hTr := ENNReal.toReal_mono (by finiteness) hT
    simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one] at h1r
    norm_num [ENNReal.toReal_div] at hTr ⊢
    linarith
  refine ⟨ν,G,fun i => ε*(z i : ℝ),n0,hGm,hG,hν,?_⟩
  intro x hx n hn i
  have hd := hn0 n hn x hx.2
  rw [dist_comm] at hd
  have hdcoord : |F n x i-p x i| < ε := by
    have hc : dist (F n x i) (p x i) ≤ dist (F n x) (p x) := dist_le_pi_dist _ _ i
    have hc' : |F n x i-p x i| ≤ dist (F n x) (p x) := by simpa only [Real.dist_eq] using hc
    exact hc'.trans_lt hd
  have hci : (cell x) i = z i := congrFun hx.1 i
  have hlow := Int.floor_le (p x i/ε)
  have hhigh := Int.lt_floor_add_one (p x i/ε)
  change ⌊p x i/ε⌋ = z i at hci
  rw [hci] at hlow hhigh
  have hp0 : ε*(z i : ℝ) ≤ p x i := by nlinarith [(le_div_iff₀ hε).mp hlow]
  have hp1 : p x i < ε*(z i : ℝ)+ε := by nlinarith [(div_lt_iff₀ hε).mp hhigh]
  have hd2 : |p x i-ε*(z i : ℝ)| ≤ ε := by rw [abs_of_nonneg (sub_nonneg.mpr hp0)]; linarith
  calc |timeAverage R (f i) n x-ε*(z i : ℝ)|
      ≤ |F n x i-p x i|+|p x i-ε*(z i : ℝ)| := abs_sub_le _ _ _
    _ ≤ 2*ε := by linarith
end FrequencyWindow

section RawTrees
variable {G : Type*} [AddCommGroup G] (D : G →+ G) {m : ℕ}

abbrev RawNode := G × G × (D.ker → Fin m)

def isRawTree (a : Fin m → AddMonoid.End G) (B : Set G) (t : List D.ker → RawNode D (m := m)) : Prop :=
  ∀ w, (t w).1 ∈ B ∧ D (t w).2.1 = (t w).1 ∧
    ∀ c : D.ker, (t (w++[c])).1 = a ((t w).2.2 c) ((t w).2.1+c.val)

abbrev RawTree (a : Fin m → AddMonoid.End G) (B : Set G) :=
  {t : List D.ker → RawNode D (m := m) // isRawTree D a B t}

instance rawTreeMeasurable [TopologicalSpace G] (a : Fin m → AddMonoid.End G) (B : Set G) :
    MeasurableSpace (RawTree D a B) := borel _

instance rawTreeBorel [TopologicalSpace G] (a : Fin m → AddMonoid.End G) (B : Set G) :
    BorelSpace (RawTree D a B) := ⟨rfl⟩

def treeShift {a : Fin m → AddMonoid.End G} {B : Set G} (c : D.ker) (t : RawTree D a B) : RawTree D a B :=
  ⟨fun w => t.val (c::w),fun w => by simpa only [List.cons_append] using t.property (c::w)⟩

def treeState {a : Fin m → AddMonoid.End G} {B : Set G} (t : RawTree D a B) : G := (t.val []).1

def treeRaw {a : Fin m → AddMonoid.End G} {B : Set G} (t : RawTree D a B) : G := (t.val []).2.1

def treeRepair {a : Fin m → AddMonoid.End G} {B : Set G} (t : RawTree D a B) (c : D.ker) : Fin m :=
  (t.val []).2.2 c

theorem rawTree_closed [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    (hD : Continuous D) (a : Fin m → AddMonoid.End G) (ha : ∀ j, Continuous (a j))
    {B : Set G} (hB : IsClosed B) : IsClosed {t | isRawTree D a B t} := by
  have hev : Continuous (fun p : Fin m × G => a p.1 p.2) := continuous_prod_of_discrete_left.mpr ha
  have he : {t | isRawTree D a B t} = ⋂ w : List D.ker,
      {t : List D.ker → RawNode D (m := m) | (t w).1 ∈ B} ∩
      {t | D (t w).2.1 = (t w).1} ∩
      ⋂ c : D.ker, {t | (t (w++[c])).1 = a ((t w).2.2 c) ((t w).2.1+c.val)} := by
    ext t
    simp only [isRawTree,mem_ofPred_eq,mem_iInter,mem_inter_iff]
    aesop
  rw [he]
  apply isClosed_iInter
  intro w
  apply IsClosed.inter
  · exact (hB.preimage (continuous_apply w).fst).inter
      (isClosed_eq (hD.comp (continuous_apply w).snd.fst) (continuous_apply w).fst)
  · apply isClosed_iInter
    intro c
    apply isClosed_eq (continuous_apply (w++[c])).fst
    have h1 : Continuous (fun t : List D.ker → RawNode D (m := m) => (t w).2.2 c) :=
      (continuous_apply c).comp (continuous_apply w).snd.snd
    have h2 : Continuous (fun t : List D.ker → RawNode D (m := m) => (t w).2.1+c.val) :=
      (continuous_apply w).snd.fst.add continuous_const
    exact hev.comp (h1.prodMk h2)

theorem continuous_treeShift [TopologicalSpace G]
    (a : Fin m → AddMonoid.End G) (B : Set G) (c : D.ker) :
    Continuous (@treeShift G _ D m a B c) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun w => (continuous_apply (c::w)).comp continuous_subtype_val

theorem rawTree_nonempty (hD : Function.Surjective D) (a : Fin m → AddMonoid.End G)
    {B : Set G} (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ j, a j x ∈ B) : Nonempty (RawTree D a B) := by
  classical
  obtain ⟨y0,hy0⟩ := hBne
  choose lift hlift using hD
  have hnext (y : B) (c : D.ker) : ∃ j, a j (lift y.val+c.val) ∈ B := by
    apply hB
    rw [map_add,hlift,AddMonoidHom.mem_ker.mp c.property,add_zero]
    exact y.property
  choose repair hrepair using hnext
  let step (y : B) (c : D.ker) : B := ⟨a (repair y c) (lift y.val+c.val),hrepair y c⟩
  let state (w : List D.ker) : B := w.foldl step ⟨y0,hy0⟩
  let t (w : List D.ker) : RawNode D (m := m) :=
    ((state w).val,lift (state w).val,fun c => repair (state w) c)
  refine ⟨⟨t,fun w => ⟨(state w).property,hlift _,?_⟩⟩⟩
  intro c
  simp only [t,state,List.foldl_append,List.foldl_cons,List.foldl_nil,step]

abbrev SurvivorPast (a : Fin m → AddMonoid.End G) (B : Set G) :=
  Past (@treeShift G _ D m a B)

def pastState {a : Fin m → AddMonoid.End G} {B : Set G} (p : SurvivorPast D a B) : G :=
  treeState D (p.val 0).1

def pastRaw {a : Fin m → AddMonoid.End G} {B : Set G} (p : SurvivorPast D a B) : G :=
  treeRaw D (p.val 0).1

/-- The repair recorded at the most recent chronological transition. -/
def pastRepair {a : Fin m → AddMonoid.End G} {B : Set G} (p : SurvivorPast D a B) : Fin m :=
  treeRepair D (p.val 1).1 (p.val 0).2

theorem pastState_mem {a : Fin m → AddMonoid.End G} {B : Set G} (p : SurvivorPast D a B) :
    pastState D p ∈ B := ((p.val 0).1.property []).1

theorem pastRaw_parent {a : Fin m → AddMonoid.End G} {B : Set G} (p : SurvivorPast D a B) :
    D (pastRaw D p) = pastState D p := ((p.val 0).1.property []).2.1

theorem pastState_prepend {a : Fin m → AddMonoid.End G} {B : Set G}
    (c : D.ker) (p : SurvivorPast D a B) :
    pastState D (pastPrepend c p) = a (pastRepair D (pastPrepend c p)) (pastRaw D p+c.val) :=
  ((p.val 0).1.property []).2.2 c

/-- A general closed survivor supplies a stationary fair law on complete past histories. -/
theorem exists_survivor_past [MetricSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [Fintype D.ker]
    (hD : Function.Surjective D) (hDc : Continuous D)
    (a : Fin m → AddMonoid.End G) (ha : ∀ j, Continuous (a j))
    {B : Set G} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ j, a j x ∈ B) :
    ∃ μ : ProbabilityMeasure (SurvivorPast D a B),
      (μ : Measure (SurvivorPast D a B)) = (Fintype.card D.ker : ℝ≥0∞)⁻¹ •
        ∑ c : D.ker, (μ.map (pastPrepend c) : Measure (SurvivorPast D a B)) ∧
      MeasurePreserving pastDrop (μ : Measure (SurvivorPast D a B)) (μ : Measure (SurvivorPast D a B)) := by
  classical
  have : DiscreteTopology D.ker := inferInstance
  let T := RawTree D a B
  have : CompactSpace T := isCompact_iff_compactSpace.mp (rawTree_closed D hDc a ha hBclosed).isCompact
  have : Nonempty T := rawTree_nonempty D hD a hBne hB
  have hmetPi : TopologicalSpace.MetrizableSpace (List D.ker → RawNode D (m := m)) := inferInstance
  have hmetT : TopologicalSpace.MetrizableSpace T := by
    exact @TopologicalSpace.MetrizableSpace.subtype _ _ hmetPi {t | isRawTree D a B t}
  have hborT : BorelSpace T := inferInstance
  let : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  exact exists_uniform_past (Y := T) (K := D.ker) (@treeShift G _ D m a B) (continuous_treeShift D a B)
end RawTrees

section RepairPaths
variable {G Ω C : Type*} [AddCommGroup G] [CommMonoid C]
  (D : G →+ G) {m : ℕ} (ev : C →* AddMonoid.End G) (gen : Fin m → C)
  (b : D.ker → Ω → Ω) (state raw : Ω → G) (color : Ω → Fin m)

def followPath (x : Ω) : List D.ker → Ω
  | [] => x
  | c::w => followPath (b c x) w

def repairLabels (x : Ω) : List D.ker → List (Fin m)
  | [] => []
  | c::w => color (b c x) :: repairLabels (b c x) w

private theorem repairLabels_length (x : Ω) (w : List D.ker) :
    (repairLabels D b color x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => simp only [repairLabels,List.length_cons,ih]

private theorem repairProduct_comm_D
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (L : List (Fin m)) (n : ℕ) (x : G) :
    (D^[n]) (ev ((L.map gen).prod) x) = ev ((L.map gen).prod) ((D^[n]) x) := by
  have h0 : ∀ (L : List (Fin m)) x, D (ev ((L.map gen).prod) x) = ev ((L.map gen).prod) (D x) := by
    intro L
    induction L with
    | nil => intro x; simp
    | cons j L ih => intro x; simpa [map_mul] using (hc j _).trans (congrArg (ev (gen j)) (ih x))
  exact (show Function.Commute D (ev ((L.map gen).prod)) from h0 L).iterate_left n x

private theorem repairProduct_inj_ker
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (hi : ∀ j n z, (D^[n]) z = 0 → ev (gen j) z = 0 → z = 0)
    (L : List (Fin m)) (n : ℕ) (z : G) (hz : (D^[n]) z = 0)
    (he : ev ((L.map gen).prod) z = 0) : z = 0 := by
  induction L with
  | nil => simpa using he
  | cons j L ih =>
    apply ih
    apply hi j n (ev ((L.map gen).prod) z)
    · rw [repairProduct_comm_D D ev gen hc,hz,map_zero]
    · simpa [map_mul] using he

/-- The `D`-image of an endpoint depends only on the repair multiset. -/
theorem path_state_relation
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (hraw : ∀ x, D (raw x) = state x)
    (hchild : ∀ c x, state (b c x) = ev (gen (color (b c x))) (raw x+c.val))
    (x : Ω) (w : List D.ker) :
    (D^[w.length]) (state (followPath D b x w)) =
      ev (((repairLabels D b color x w).map gen).prod) (state x) := by
  induction w generalizing x with
  | nil => simp [followPath,repairLabels]
  | cons c w ih =>
    simp only [followPath,List.length_cons,repairLabels,List.map_cons,List.prod_cons]
    rw [Function.iterate_succ_apply',ih]
    have hDp (L : List (Fin m)) (z : G) : D (ev ((L.map gen).prod) z) = ev ((L.map gen).prod) (D z) :=
      repairProduct_comm_D D ev gen hc L 1 z
    rw [hDp]
    change ev (((repairLabels D b color (b c x) w).map gen).prod) (D (state (b c x))) = _
    rw [hchild,hc,map_add,hraw,AddMonoidHom.mem_ker.mp c.property,add_zero]
    change ((ev (((repairLabels D b color (b c x) w).map gen).prod)) *
      ev (gen (color (b c x)))) (state x) = _
    rw [← map_mul,mul_comm]


private theorem path_first_expansion
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (hraw : ∀ x, D (raw x) = state x)
    (hchild : ∀ c x, state (b c x) = ev (gen (color (b c x))) (raw x+c.val))
    (x : Ω) (c : D.ker) (w : List D.ker) :
    (D^[w.length]) (state (followPath D b x (c::w))) =
      ev (((repairLabels D b color x (c::w)).map gen).prod) (raw x+c.val) := by
  rw [followPath,path_state_relation D ev gen b state raw color hc hraw hchild,hchild]
  simp only [repairLabels,List.map_cons,List.prod_cons]
  change ((ev (((repairLabels D b color (b c x) w).map gen).prod)) *
    ev (gen (color (b c x)))) (raw x+c.val) = _
  rw [← map_mul,mul_comm]


/-- Distinct raw words with the same repair multiset have distinct endpoints. -/
theorem path_injective_at_repair_multiset
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (hi : ∀ j n z, (D^[n]) z = 0 → ev (gen j) z = 0 → z = 0)
    (hraw : ∀ x, D (raw x) = state x)
    (hchild : ∀ c x, state (b c x) = ev (gen (color (b c x))) (raw x+c.val))
    (x : Ω) {u v : List D.ker} (hlen : u.length = v.length)
    (hp : (repairLabels D b color x u).Perm (repairLabels D b color x v))
    (he : state (followPath D b x u) = state (followPath D b x v)) : u = v := by
  induction u generalizing x v with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons c u ih =>
    cases v with
    | nil => simp at hlen
    | cons d v =>
      have hlen' : u.length = v.length := by simpa using hlen
      by_cases hcd : c = d
      · subst d
        exact congrArg (List.cons c) (ih (b c x) hlen' ((List.perm_cons (color (b c x))).mp hp) he)
      · have heD := congrArg (D^[u.length]) he
        rw [path_first_expansion D ev gen b state raw color hc hraw hchild,hlen',
          path_first_expansion D ev gen b state raw color hc hraw hchild] at heD
        have hprod := (hp.map gen).prod_eq
        rw [hprod] at heD
        let L := repairLabels D b color x (d::v)
        have hzD : (D^[1]) (c.val-d.val) = 0 := by
          change D (c.val-d.val) = 0
          rw [map_sub,AddMonoidHom.mem_ker.mp c.property,AddMonoidHom.mem_ker.mp d.property,sub_self]
        have hz : ev ((L.map gen).prod) (c.val-d.val) = 0 := by
          have hsub : c.val-d.val = (raw x+c.val)-(raw x+d.val) := by abel
          rw [hsub,map_sub,heD,sub_self]
        have hval := repairProduct_inj_ker D ev gen hc hi L 1 (c.val-d.val) hzD hz
        exact (hcd (Subtype.ext (sub_eq_zero.mp hval))).elim
end RepairPaths

section Counting

private theorem fin_counts_sum {k : ℕ} (L : List (Fin (k+1))) :
    (∑ i : Fin (k+1), L.count i) = L.length := by
  simpa using (Multiset.sum_count_eq_card (s := Finset.univ)
    (m := (L : Multiset (Fin (k+1)))) (fun _ _ => Finset.mem_univ _))

private theorem perm_of_initial_counts {k : ℕ} {L M : List (Fin (k+1))}
    (hlen : L.length = M.length)
    (hc : ∀ i : Fin k, L.count i.castSucc = M.count i.castSucc) : L.Perm M := by
  apply List.perm_iff_count.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => hc j) i
  have hL := fin_counts_sum L
  have hM := fin_counts_sum M
  rw [Fin.sum_univ_castSucc] at hL hM
  have hs : (∑ j : Fin k, L.count j.castSucc) = ∑ j : Fin k, M.count j.castSucc :=
    Finset.sum_congr rfl fun j _ => hc j
  omega

/-- Integer count vectors in a real box of side `4 ε n` have at most
`(4 ε n + 1)^k` values. -/
theorem card_count_box {k : ℕ} (center : Fin k → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Fintype.piFinset (fun i => Finset.Icc (⌈n*center i-2*ε*n⌉ : ℤ)
      ⌊n*center i+2*ε*n⌋)).card : ℝ) ≤ (4*ε*n+1)^k := by
  classical
  rw [Fintype.card_piFinset,Nat.cast_prod]
  calc (∏ i : Fin k, ((Finset.Icc (⌈n*center i-2*ε*n⌉ : ℤ) ⌊n*center i+2*ε*n⌋).card : ℝ))
      ≤ ∏ _i : Fin k, (4*ε*n+1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro i _
        let l : ℤ := ⌈n*center i-2*ε*n⌉
        let u : ℤ := ⌊n*center i+2*ε*n⌋
        change ((Finset.Icc l u).card : ℝ) ≤ _
        by_cases hlu : l ≤ u
        · have hcard : ((Finset.Icc l u).card : ℝ) = (u : ℝ)-l+1 := by
            rw [Int.card_Icc]
            have hh := Int.toNat_of_nonneg (by omega : 0 ≤ u+1-l)
            have hhr : (((u+1-l).toNat : ℕ) : ℝ) = (u : ℝ)+1-l := by exact_mod_cast hh
            linarith
          rw [hcard]
          have hl : n*center i-2*ε*n ≤ (l : ℝ) := Int.le_ceil _
          have hu : (u : ℝ) ≤ n*center i+2*ε*n := Int.floor_le _
          linarith
        · rw [Finset.Icc_eq_empty (not_le.mpr (by omega : u < l)),Finset.card_empty,Nat.cast_zero]
          positivity
    _ = _ := by simp

variable {Ω G C : Type*} [AddCommGroup G] [CommMonoid C]
    (D : G →+ G) {k : ℕ} (ev : C →* AddMonoid.End G) (gen : Fin (k+1) → C)
    (b : D.ker → Ω → Ω) (state raw : Ω → G) (color : Ω → Fin (k+1))

/-- Separation upgrades repair-count injectivity to a packing bound at the kernel scale. -/
theorem path_word_packing [MetricSpace G] [Fintype D.ker]
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (hi : ∀ j n z, (D^[n]) z = 0 → ev (gen j) z = 0 → z = 0)
    (hraw : ∀ x, D (raw x) = state x)
    (hchild : ∀ c x, state (b c x) = ev (gen (color (b c x))) (raw x+c.val))
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    (n : ℕ) {δ : ℝ} (hsep : ∀ z, (D^[n]) z = 0 → z ≠ 0 → δ ≤ dist (0 : G) z)
    (x : Ω) (U : Set G) (hU : ∀ y ∈ U, ∀ z ∈ U, dist y z < δ)
    (center : Fin k → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset (Fin n → D.ker))
    (hS : ∀ w ∈ S, state (followPath D b x (List.ofFn w)) ∈ U ∧
      ∀ i : Fin k, |((repairLabels D b color x (List.ofFn w)).count i.castSucc : ℝ)-n*center i| ≤ 2*ε*n) :
    (S.card : ℝ) ≤ (4*ε*n+1)^k := by
  classical
  let box := Fintype.piFinset fun i : Fin k =>
    Finset.Icc (⌈n*center i-2*ε*n⌉ : ℤ) ⌊n*center i+2*ε*n⌋
  let cnt (w : Fin n → D.ker) (i : Fin k) : ℤ :=
    (repairLabels D b color x (List.ofFn w)).count i.castSucc
  have hmaps (w) (hw : w ∈ S) : cnt w ∈ box := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have h := abs_le.mp ((hS w hw).2 i)
    constructor
    · exact Int.ceil_le.mpr (by dsimp [cnt]; exact_mod_cast (show n*center i-2*ε*n ≤
          ((repairLabels D b color x (List.ofFn w)).count i.castSucc : ℝ) by linarith))
    · exact Int.le_floor.mpr (by dsimp [cnt]; exact_mod_cast (show
          ((repairLabels D b color x (List.ofFn w)).count i.castSucc : ℝ) ≤ n*center i+2*ε*n by linarith))
  have hinj : Set.InjOn cnt (S : Set (Fin n → D.ker)) := by
    intro u hu v hv huv
    have hp : (repairLabels D b color x (List.ofFn u)).Perm (repairLabels D b color x (List.ofFn v)) :=
      perm_of_initial_counts (by simp [repairLabels_length]) (fun i => by
        have heq : ((repairLabels D b color x (List.ofFn u)).count i.castSucc : ℤ) =
            ((repairLabels D b color x (List.ofFn v)).count i.castSucc : ℤ) := congrFun huv i
        exact_mod_cast heq)
    have hprod := (hp.map gen).prod_eq
    let y := state (followPath D b x (List.ofFn u))
    let z := state (followPath D b x (List.ofFn v))
    have hDz : (D^[n]) (z-y) = 0 := by
      have hsub : ∀ l a b, (D^[l]) (a-b) = (D^[l]) a-(D^[l]) b := by
        intro l; induction l with
        | zero => intros; rfl
        | succ l ih => intros; simp [Function.iterate_succ_apply',map_sub,ih]
      have huD := path_state_relation D ev gen b state raw color hc hraw hchild x (List.ofFn u)
      have hvD := path_state_relation D ev gen b state raw color hc hraw hchild x (List.ofFn v)
      simp only [List.length_ofFn] at huD hvD
      rw [hsub]
      dsimp [y,z]
      rw [hvD,huD,hprod,sub_self]
    have hxy : y = z := by
      by_contra hne
      have hne' : z-y ≠ 0 := by simpa only [sub_ne_zero] using Ne.symm hne
      have hδ := hsep (z-y) hDz hne'
      have he : dist (0 : G) (z-y) = dist y z := by
        rw [← hdist 0 (z-y) y,zero_add,sub_add_cancel]
      rw [he] at hδ
      exact (hU y (hS u hu).1 z (hS v hv).1).not_ge hδ
    exact List.ofFn_injective (path_injective_at_repair_multiset D ev gen b state raw color hc hi
      hraw hchild x (by simp) hp hxy)
  have hcard : S.card ≤ box.card := Finset.card_le_card_of_injOn cnt hmaps hinj
  have hcardR : (S.card : ℝ) ≤ (box.card : ℝ) := by exact_mod_cast hcard
  exact hcardR.trans (card_count_box center n hε)
end Counting

section Unroll
variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] [Nonempty K]

omit [Nonempty K] in
private theorem sum_K_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n+1) → K) → M) :
    (∑ w, F w) = ∑ w : Fin n → K, ∑ a : K, F (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => K)).sum_comp F,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

def branchPath (b : K → Ω → Ω) (w : List K) (x : Ω) : Ω := w.foldl (fun y a => b a y) x

omit [Fintype K] [Nonempty K] in
private theorem measurable_branchPath (b : K → Ω → Ω) (hb : ∀ a, Measurable (b a)) (w : List K) :
    Measurable (branchPath b w) := by
  induction w with
  | nil => exact measurable_id
  | cons a w ih => exact ih.comp (hb a)

/-- A stationary uniform branch law assigns `N⁻ⁿ` to each depth-`n` raw word. -/
theorem uniform_word_sum
    (μ : ProbabilityMeasure Ω) (b : K → Ω → Ω) (hb : ∀ a, Measurable (b a))
    (hμ : (μ : Measure Ω) = (Fintype.card K : ℝ≥0∞)⁻¹ • ∑ a, (μ.map (b a) : Measure Ω))
    (A : Set Ω) (hA : MeasurableSet A) (n : ℕ) :
    (∑ w : Fin n → K, (μ : Measure Ω) (branchPath b (List.ofFn w) ⁻¹' A)) =
      (Fintype.card K : ℝ≥0∞)^n * (μ : Measure Ω) A := by
  classical
  have hbalance (S : Set Ω) (hS : MeasurableSet S) :
      (∑ a, (μ : Measure Ω) (b a ⁻¹' S)) = (Fintype.card K : ℝ≥0∞)*(μ : Measure Ω) S := by
    have he := congrArg (fun m : Measure Ω => m S) hμ
    simp only [smul_apply,sum_apply,smul_eq_mul,ProbabilityMeasure.toMeasure_map] at he
    simp_rw [Measure.map_apply (hb _) hS] at he
    rw [he,← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by finiteness),one_mul]
  induction n with
  | zero =>
    simp only [pow_zero,one_mul]
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    rw [sum_K_words_succ]
    simp only [List.ofFn_cons]
    have he (w : Fin n → K) :
        (∑ a, (μ : Measure Ω) (branchPath b (a::List.ofFn w) ⁻¹' A)) =
        (Fintype.card K : ℝ≥0∞)*(μ : Measure Ω) (branchPath b (List.ofFn w) ⁻¹' A) :=
      hbalance _ (hA.preimage (measurable_branchPath b hb _))
    simp_rw [he]
    rw [← Finset.mul_sum,ih,pow_succ]
    ring

attribute [local instance] Classical.propDecidable

/-- Finite multiplicity bounds total mass, with no measurability assumption on
an auxiliary assignment used to prove the multiplicity bound. -/
theorem sum_measure_le_of_multiplicity {W : Type*} [Fintype W]
    (μ : ProbabilityMeasure Ω) (A : W → Set Ω) (hA : ∀ w, MeasurableSet (A w))
    {L : ℝ} (hcount : ∀ x, ((Finset.univ.filter (fun w => x ∈ A w)).card : ℝ) ≤ L) :
    (∑ w, (μ : Measure Ω) (A w)) ≤ ENNReal.ofReal L := by
  classical
  calc (∑ w, (μ : Measure Ω) (A w))
      = ∫⁻ x, ∑ w, (A w).indicator (1 : Ω → ℝ≥0∞) x ∂(μ : Measure Ω) := by
        rw [lintegral_finsetSum]
        · exact Finset.sum_congr rfl fun w _ => (lintegral_indicator_one (hA w)).symm
        · intro w _; exact measurable_const.indicator (hA w)
    _ ≤ ∫⁻ _x, ENNReal.ofReal L ∂(μ : Measure Ω) := by
        apply lintegral_mono
        intro x
        simp only [Set.indicator_apply,Pi.one_apply]
        rw [Finset.sum_boole]
        simpa using ENNReal.ofReal_le_ofReal (hcount x)
    _ = ENNReal.ofReal L := by simp
end Unroll

section HistoryCounts
variable {Ω G : Type*} [AddCommGroup G] (D : G →+ G)
    (R : Ω → Ω) (b : D.ker → Ω → Ω) (hRb : ∀ a x, R (b a x) = x)
    {m : ℕ} (color : Ω → Fin m)

def historyCount (n : ℕ) (j : Fin m) (x : Ω) : ℕ :=
  ∑ i ∈ Finset.range n, if color ((R^[i]) x) = j then 1 else 0

include hRb in
private theorem drop_followPath (x : Ω) (w : List D.ker) :
    (R^[w.length]) (followPath D b x w) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [List.length_cons,followPath,Function.iterate_succ_apply',ih,hRb]

include hRb in
/-- Past-time counts agree with the chronological repair multiset. -/
theorem historyCount_followPath (x : Ω) (w : List D.ker) (j : Fin m) :
    historyCount R color w.length j (followPath D b x w) =
      (repairLabels D b color x w).count j := by
  induction w generalizing x with
  | nil => simp [historyCount,repairLabels]
  | cons a w ih =>
    change (∑ i ∈ Finset.range (w.length+1),
      if color ((R^[i]) (followPath D b (b a x) w)) = j then 1 else 0) = _
    rw [Finset.sum_range_succ,drop_followPath D R b hRb]
    change historyCount R color w.length j (followPath D b (b a x) w) + _ = _
    rw [ih]
    simp only [repairLabels,List.count_cons,beq_iff_eq]

theorem historyCount_timeAverage (n : ℕ) (j : Fin m) (x : Ω) :
    (historyCount R color (n+1) j x : ℝ) =
      ((n+1 : ℕ) : ℝ)*timeAverage R (fun y => if color y = j then 1 else 0) n x := by
  simp only [historyCount,timeAverage,birkhoffAverage,birkhoffSum,smul_eq_mul,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
end HistoryCounts

section DiscreteCaps
variable {Ω G C : Type*} [MeasurableSpace Ω] [AddCommGroup G] [MetricSpace G]
    [MeasurableSpace G] [BorelSpace G] [CommMonoid C]
    (D : G →+ G) [Fintype D.ker] {k : ℕ}
    (ev : C →* AddMonoid.End G) (gen : Fin (k+1) → C)
    (R : Ω → Ω) (b : D.ker → Ω → Ω) (state raw : Ω → G) (color : Ω → Fin (k+1))

omit [MeasurableSpace Ω] [MetricSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype D.ker] in
private theorem branchPath_eq_followPath (x : Ω) (w : List D.ker) :
    branchPath b w x = followPath D b x w := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => exact ih (b c x)

/-- The general fair-law-to-discrete-cap step, after conditioning on frequencies. -/
theorem exists_discrete_critical_caps
    (_hN : 2 ≤ Fintype.card D.ker)
    (μ : ProbabilityMeasure Ω) (hR : MeasurePreserving R (μ : Measure Ω) (μ : Measure Ω))
    (hb : ∀ c, Measurable (b c)) (hRb : ∀ c x, R (b c x) = x)
    (hμ : (μ : Measure Ω) = (Fintype.card D.ker : ℝ≥0∞)⁻¹ •
      ∑ c, (μ.map (b c) : Measure Ω))
    (hs : Measurable state) (hcolor : Measurable color)
    (hc : ∀ j x, D (ev (gen j) x) = ev (gen j) (D x))
    (hi : ∀ j n z, (D^[n]) z = 0 → ev (gen j) z = 0 → z = 0)
    (hraw : ∀ x, D (raw x) = state x)
    (hchild : ∀ c x, state (b c x) = ev (gen (color (b c x))) (raw x+c.val))
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    (δ : ℕ → ℝ) (hsep : ∀ n z, (D^[n]) z = 0 → z ≠ 0 → δ n ≤ dist (0 : G) z)
    (B : Set G) (hB : MeasurableSet B) (hsB : ∀ x, state x ∈ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ProbabilityMeasure G) (n0 : ℕ), (ρ : Measure G) B = 1 ∧
      ∀ n ≥ n0, ∀ U : Set G, ediam U < ENNReal.ofReal (δ n) →
        (ρ : Measure G) U ≤ (2 : ℝ≥0∞) * ENNReal.ofReal ((4*ε*n+1)^k) *
          ((Fintype.card D.ker : ℝ≥0∞)^n)⁻¹ := by
  classical
  let f (i : Fin k) (x : Ω) : ℝ := if color x = i.castSucc then 1 else 0
  have hfm (i) : Measurable (f i) := measurable_const.ite
    (hcolor (measurableSet_singleton i.castSucc)) measurable_const
  have hfb (i x) : |f i x| ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
  obtain ⟨ν,E,center,n0,hEm,hE,hν,hwindow⟩ := exists_fair_frequency_window μ R hR b hb hRb hμ k f hfm hfb hε
  have hEpos : (ν : Measure Ω) E ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1/2) hE).ne'
  let νgood : ProbabilityMeasure Ω := ⟨ProbabilityTheory.cond (ν : Measure Ω) E,
    ProbabilityTheory.cond_isProbabilityMeasure hEpos⟩
  let ρ : ProbabilityMeasure G := νgood.map state
  have hInv : ((ν : Measure Ω) E)⁻¹ ≤ (2 : ℝ≥0∞) := by
    simpa only [one_div,inv_inv] using ENNReal.inv_le_inv.mpr hE
  refine ⟨ρ,n0+1,?_,?_⟩
  · rw [ProbabilityMeasure.map_apply' νgood hs.aemeasurable hB]
    have he : state ⁻¹' B = Set.univ := by ext x; simp [hsB]
    rw [he,measure_univ]
  · intro n hn U hU
    have hUc : ediam (closure U) < ENNReal.ofReal (δ n) := by simpa only [ediam_closure] using hU
    have hdiam : ∀ y ∈ closure U, ∀ z ∈ closure U, dist y z < δ n := by
      intro y hy z hz
      have he : ENNReal.ofReal (dist y z) ≤ ediam (closure U) := by
        simpa only [edist_dist] using edist_le_ediam_of_mem hy hz
      have hd := he.trans_lt hUc
      by_contra hh
      exact hd.not_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hh))
    let A := E ∩ state ⁻¹' closure U
    have hAm : MeasurableSet A := hEm.inter (isClosed_closure.measurableSet.preimage hs)
    let Aw (w : Fin n → D.ker) := branchPath b (List.ofFn w) ⁻¹' A
    have hAwm (w) : MeasurableSet (Aw w) := hAm.preimage (measurable_branchPath b hb _)
    have hmult (x : Ω) : ((Finset.univ.filter (fun w => x ∈ Aw w)).card : ℝ) ≤ (4*ε*n+1)^k := by
      let S := Finset.univ.filter (fun w : Fin n → D.ker => x ∈ Aw w)
      apply path_word_packing D ev gen b state raw color hc hi hraw hchild hdist n
        (hsep n) x (closure U) hdiam center hε.le S
      intro w hw
      have hx : followPath D b x (List.ofFn w) ∈ E ∧
          state (followPath D b x (List.ofFn w)) ∈ closure U := by
        simpa only [Aw,A,mem_preimage,mem_inter_iff,branchPath_eq_followPath] using (Finset.mem_filter.mp hw).2
      refine ⟨hx.2,?_⟩
      intro i
      cases n with
      | zero => omega
      | succ l =>
        have hl : n0 ≤ l := by omega
        have hfq := hwindow _ hx.1 l hl i
        have hcnt := historyCount_followPath D R b hRb color x (List.ofFn w) i.castSucc
        simp only [List.length_ofFn] at hcnt
        change |((repairLabels D b color x (List.ofFn w)).count i.castSucc : ℝ) -
          ((l+1 : ℕ) : ℝ)*center i| ≤ _
        rw [← hcnt,historyCount_timeAverage]
        change |((l+1 : ℕ) : ℝ)*timeAverage R (f i) l _ - ((l+1 : ℕ) : ℝ)*center i| ≤ _
        rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        calc ((l+1 : ℕ) : ℝ)*|timeAverage R (f i) l _-center i|
            ≤ ((l+1 : ℕ) : ℝ)*(2*ε) := mul_le_mul_of_nonneg_left hfq (Nat.cast_nonneg _)
          _ = _ := by ring
    have hsum := sum_measure_le_of_multiplicity ν Aw hAwm hmult
    rw [uniform_word_sum ν b hb hν A hAm n] at hsum
    have hAprob : (ν : Measure Ω) A ≤ ENNReal.ofReal ((4*ε*n+1)^k) *
        ((Fintype.card D.ker : ℝ≥0∞)^n)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
      simpa only [mul_comm] using hsum
    calc (ρ : Measure G) U ≤ (ρ : Measure G) (closure U) := measure_mono subset_closure
      _ = ((ν : Measure Ω) E)⁻¹ * (ν : Measure Ω) A := by
        rw [ProbabilityMeasure.map_apply' νgood hs.aemeasurable isClosed_closure.measurableSet]
        change ((ν : Measure Ω) E)⁻¹ * (ν : Measure Ω).restrict E (state ⁻¹' closure U) = _
        rw [Measure.restrict_apply (isClosed_closure.measurableSet.preimage hs),inter_comm]
      _ ≤ 2 * (ENNReal.ofReal ((4*ε*n+1)^k) * ((Fintype.card D.ker : ℝ≥0∞)^n)⁻¹) := by gcongr
      _ = _ := by ring
end DiscreteCaps

section SurvivorCaps
variable {G : Type*} [AddCommGroup G] [MetricSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (D : G →+ G) [Fintype D.ker] {k : ℕ}
    (a : Fin (k+1) → AddMonoid.End G) (B : Set G)

omit [IsTopologicalAddGroup G] [CompactSpace G] [Fintype D.ker] in
private theorem measurable_pastState : Measurable (@pastState G _ D (k+1) a B) := by
  have ht : Continuous (fun t : RawTree D a B => (t.val []).1) :=
    ((continuous_apply []).comp continuous_subtype_val).fst
  have hp : Continuous (fun p : SurvivorPast D a B => (p.val 0).1) :=
    ((continuous_apply 0).comp continuous_subtype_val).fst
  exact (ht.comp hp).measurable

omit [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem measurable_pastRepair : Measurable (@pastRepair G _ D (k+1) a B) := by
  have hev : Continuous (fun p : D.ker × (D.ker → Fin (k+1)) => p.2 p.1) :=
    continuous_prod_of_discrete_left.mpr (fun c => continuous_apply c)
  have hflags : Continuous (fun p : SurvivorPast D a B => ((p.val 1).1.val []).2.2) := by
    have ht : Continuous (fun t : RawTree D a B => (t.val []).2.2) :=
      ((continuous_apply []).comp continuous_subtype_val).snd.snd
    have hp : Continuous (fun p : SurvivorPast D a B => (p.val 1).1) :=
      ((continuous_apply 1).comp continuous_subtype_val).fst
    exact ht.comp hp
  have hlabel : Continuous (fun p : SurvivorPast D a B => (p.val 0).2) :=
    ((continuous_apply 0).comp continuous_subtype_val).snd
  exact (hev.comp (hlabel.prodMk hflags)).measurable

/-- The general survivor produces arbitrarily narrow discrete critical caps.
No thinness, atomlessness, or pre-existing Frostman cap is assumed. -/
theorem survivor_discrete_critical_caps
    (hN : 2 ≤ Fintype.card D.ker) (hD : Function.Surjective D) (hDc : Continuous D)
    (ha : ∀ j, Continuous (a j))
    (hc : ∀ j x, D (a j x) = a j (D x))
    (hpair : ∀ i j x, a i (a j x) = a j (a i x))
    (hi : ∀ j n z, (D^[n]) z = 0 → a j z = 0 → z = 0)
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    (δ : ℕ → ℝ) (hsep : ∀ n z, (D^[n]) z = 0 → z ≠ 0 → δ n ≤ dist (0 : G) z)
    (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ j, a j x ∈ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ProbabilityMeasure G) (n0 : ℕ), (ρ : Measure G) B = 1 ∧
      ∀ n ≥ n0, ∀ U : Set G, ediam U < ENNReal.ofReal (δ n) →
        (ρ : Measure G) U ≤ (2 : ℝ≥0∞) * ENNReal.ofReal ((4*ε*n+1)^k) *
          ((Fintype.card D.ker : ℝ≥0∞)^n)⁻¹ := by
  classical
  have : DiscreteTopology D.ker := inferInstance
  obtain ⟨μ,hμ,hR⟩ := exists_survivor_past D hD hDc a ha hBclosed hBne hB
  let C := Submonoid.closure (Set.range a)
  let : IsMulCommutative C := Submonoid.isMulCommutative_closure _ fun x ⟨i,hi'⟩ y ⟨j,hj'⟩ _ => by
    subst x; subst y
    exact AddMonoidHom.ext (hpair i j)
  let gen (j : Fin (k+1)) : C := ⟨a j,Submonoid.subset_closure ⟨j,rfl⟩⟩
  exact exists_discrete_critical_caps D C.subtype gen pastDrop pastPrepend (pastState D) (pastRaw D)
    (pastRepair D) hN μ hR
    (fun c => (continuous_pastPrepend _ (continuous_treeShift D a B) c).measurable)
    pastDrop_prepend hμ (measurable_pastState D a B) (measurable_pastRepair D a B)
    hc hi (pastRaw_parent D) (pastState_prepend D) hdist δ hsep B hBclosed.measurableSet
    (pastState_mem D) hε
end SurvivorCaps


noncomputable def realCritical (α : ℝ) (k : ℕ) (t : ℝ) :=
  t^α * (1+max 0 (Real.log (1/t)))^k

/-- On two adjacent kernel scales the critical gauge dominates its discrete cost. -/
theorem critical_scale_lower {N : ℕ} (_hN : 2 ≤ N) {α c q : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hc1 : c ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    (hqα : q^α = (N : ℝ)⁻¹) (k n : ℕ) {t : ℝ}
    (ht0 : c*q^(n+1) ≤ t) (ht1 : t ≤ c*q^n) :
    (c^α*q^α*(-Real.log q)^k) * ((n : ℝ)^k * ((N : ℝ)^n)⁻¹) ≤ realCritical α k t := by
  have ht : 0 < t := (mul_pos hc (pow_pos hq _)).trans_le ht0
  have hpq (l : ℕ) : (q^l)^α = (q^α)^l := by
    rw [← Real.rpow_natCast_mul hq.le,mul_comm (l : ℝ) α,Real.rpow_mul_natCast hq.le]
  have hpower : (c^α*q^α) * ((N : ℝ)^n)⁻¹ ≤ t^α := by
    calc (c^α*q^α) * ((N : ℝ)^n)⁻¹ = (c*q^(n+1))^α := by
          rw [Real.mul_rpow hc.le (pow_nonneg hq.le _),hpq,pow_succ,hqα,inv_pow]
          ring
      _ ≤ t^α := Real.rpow_le_rpow (by positivity) ht0 hα.le
  have htq : t ≤ q^n := ht1.trans (by nlinarith [pow_nonneg hq.le n])
  have hlog := Real.log_le_log ht htq
  rw [Real.log_pow] at hlog
  have hloglower : (n : ℝ)*(-Real.log q) ≤ 1+max 0 (Real.log (1/t)) := by
    rw [one_div,Real.log_inv]
    have := le_max_right (0 : ℝ) (-Real.log t)
    linarith
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  have hlogs : ((n : ℝ)*(-Real.log q))^k ≤ (1+max 0 (Real.log (1/t)))^k := by gcongr
  have hm := mul_le_mul hpower hlogs (by positivity) (by positivity)
  rw [mul_pow] at hm
  dsimp [realCritical]
  nlinarith [hm]

/-- Choose the depth immediately before a shrinking geometric scale crosses `t`. -/
theorem exists_geometric_depth {c q t : ℝ} (hc : 0 < c) (hq : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (n0 : ℕ) (ht0 : t < c*q^n0) :
    ∃ n ≥ n0, c*q^(n+1) ≤ t ∧ t < c*q^n := by
  have hm : Antitone (fun n : ℕ => c*q^n) := by
    have hp : Antitone (fun n : ℕ => q^n) := by
      apply antitone_nat_of_succ_le
      intro n
      rw [pow_succ]
      nlinarith [pow_nonneg hq.le n]
    intro i j hij
    exact mul_le_mul_of_nonneg_left (hp hij) hc.le
  have hlim : Tendsto (fun n : ℕ => c*q^(n+1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1))
  have hex : ∃ n : ℕ, c*q^(n+1) ≤ t := by
    obtain ⟨n,hn⟩ := ((tendsto_order.mp hlim).2 t ht).exists
    exact ⟨n,hn.le⟩
  let n := Nat.find hex
  have hn : c*q^(n+1) ≤ t := Nat.find_spec hex
  have hn0 : n0 ≤ n := by
    by_contra h
    exact (ht0.trans_le ((hm (by omega : n+1 ≤ n0)).trans hn)).false
  have hlt : t < c*q^n := by
    cases hnz : n with
    | zero =>
      have h := hm (Nat.zero_le n0)
      simp only [pow_zero,mul_one] at h
      simpa [hnz] using ht0.trans_le h
    | succ j =>
      have hh := Nat.find_min hex (show j < Nat.find hex by change j < n; omega)
      simpa only [hnz] using (lt_of_not_ge hh)
  exact ⟨n,hn0,hn,hlt⟩

/-- Polynomial times a decaying geometric sequence tends to zero. -/
theorem discrete_cost_tendsto_zero {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Tendsto (fun n : ℕ => (2 : ℝ≥0∞) * ENNReal.ofReal ((4*ε*n+1)^k) * ((N : ℝ≥0∞)^n)⁻¹)
      atTop (𝓝 0) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hq1 : (N : ℝ)⁻¹ < 1 := (inv_lt_one₀ hN0).mpr (by exact_mod_cast hN)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^k * ((N : ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k hq0 hq1
  have hdom : Tendsto (fun n : ℕ => (2*(4*ε+1)^k) * ((n : ℝ)^k * ((N : ℝ)⁻¹)^n))
      atTop (𝓝 0) := by simpa only [mul_zero] using ht.const_mul (2*(4*ε+1)^k)
  have hreal : Tendsto (fun n : ℕ => 2*(4*ε*n+1)^k * ((N : ℝ)^n)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hdom
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbn : 4*ε*n+1 ≤ (4*ε+1)*n := by nlinarith
    calc 2*(4*ε*n+1)^k * ((N : ℝ)^n)⁻¹
        ≤ 2*((4*ε+1)*n)^k * ((N : ℝ)^n)⁻¹ := by gcongr
      _ = (2*(4*ε+1)^k) * ((n : ℝ)^k * ((N : ℝ)⁻¹)^n) := by rw [mul_pow,inv_pow]; ring
  have he (n : ℕ) : ENNReal.ofReal (2*(4*ε*n+1)^k * ((N : ℝ)^n)⁻¹) =
      (2 : ℝ≥0∞) * ENNReal.ofReal ((4*ε*n+1)^k) * ((N : ℝ≥0∞)^n)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow hN0.le]
    norm_num
  simpa only [he,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
/-- Geometric discrete critical caps yield arbitrary constants for the genuine
Hausdorff gauge, uniformly over every sufficiently small set. -/
theorem critical_caps_of_discrete
    {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) {α c q : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hc1 : c ≤ 1) (hq : 0 < q) (hq1 : q < 1)
    (hqα : q^α = (N : ℝ)⁻¹) (B : Set G)
    (hdisc : ∀ ε : ℝ, 0 < ε → ∃ (ρ : ProbabilityMeasure G) (n0 : ℕ),
      (ρ : Measure G) B = 1 ∧ ∀ n ≥ n0, ∀ U : Set G,
        ediam U < ENNReal.ofReal (c*q^n) →
        (ρ : Measure G) U ≤ (2 : ℝ≥0∞)*ENNReal.ofReal ((4*ε*n+1)^k)*((N : ℝ≥0∞)^n)⁻¹) :
    ∀ M : ℕ, ∃ (ρ : ProbabilityMeasure G) (r : ℝ≥0∞), 0 < r ∧ (ρ : Measure G) B = 1 ∧
      ∀ U : Set G, ediam U ≤ r →
        (ρ : Measure G) U ≤ (((M+1 : ℕ) : ℝ≥0∞))⁻¹ * criticalGauge α k (ediam U) := by
  intro M
  let K0 := c^α*q^α*(-Real.log q)^k
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
  have hK0 : 0 < K0 := by
    dsimp [K0]
    positivity
  let A := 2*(5 : ℝ)^k/K0
  have hA : 0 < A := by dsimp [A]; positivity
  let ε := min 1 (1/((A+1)*((M+1 : ℕ) : ℝ)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεpow : ε^k ≤ ε := by
    calc ε^k = ε^(k-1)*ε := by rw [← pow_succ]; congr 1; omega
      _ ≤ 1*ε := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε1) hε.le
      _ = ε := one_mul _
  have hsmall : A*ε^k ≤ (((M+1 : ℕ) : ℝ))⁻¹ := by
    have hden : 0 < (A+1)*((M+1 : ℕ) : ℝ) := by positivity
    have he := (le_div_iff₀ hden).mp (show ε ≤ 1/((A+1)*((M+1 : ℕ) : ℝ)) from min_le_right _ _)
    have hp : A*ε^k*((M+1 : ℕ) : ℝ) ≤ A*ε*((M+1 : ℕ) : ℝ) := by gcongr
    rw [inv_eq_one_div,le_div_iff₀ (by positivity : (0 : ℝ) < (M+1 : ℕ))]
    nlinarith
  obtain ⟨ρ,n0,hρB,hρcap⟩ := hdisc ε hε
  let n1 := max n0 (⌈1/ε⌉₊+1)
  have hnε (n : ℕ) (hn : n1 ≤ n) : 1 ≤ ε*n := by
    have hceil : (1/ε : ℝ) ≤ (⌈1/ε⌉₊ : ℕ) := Nat.le_ceil _
    have hnceil : (⌈1/ε⌉₊ : ℕ) ≤ n := by dsimp [n1] at hn; omega
    have hreal : (1/ε : ℝ) ≤ n := hceil.trans (by exact_mod_cast hnceil)
    nlinarith [(div_le_iff₀ hε).mp hreal]
  let r : ℝ≥0∞ := ENNReal.ofReal (c*q^n1/2)
  have hr : 0 < r := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨ρ,r,hr,hρB,?_⟩
  intro U hU
  have hfinite : ediam U ≠ ∞ := ne_of_lt (hU.trans_lt (ENNReal.ofReal_lt_top))
  let t := (ediam U).toReal
  have hrep : ENNReal.ofReal t = ediam U := ENNReal.ofReal_toReal hfinite
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  by_cases ht : t = 0
  · have he0 : ediam U = 0 := by rw [← hrep,ht,ENNReal.ofReal_zero]
    have hlim := discrete_cost_tendsto_zero hN k hε.le
    have hρ0 : (ρ : Measure G) U = 0 := by
      apply le_antisymm _ bot_le
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop n0] with n hn
      exact hρcap n hn U (by rw [he0]; exact ENNReal.ofReal_pos.mpr (by positivity))
    rw [hρ0]
    exact bot_le
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have htr : t ≤ c*q^n1/2 := by
      have h := ENNReal.toReal_mono (by dsimp [r]; finiteness) hU
      change (ediam U).toReal ≤ (ENNReal.ofReal (c*q^n1/2)).toReal at h
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    obtain ⟨n,hn,hlow,hup⟩ := exists_geometric_depth hc hq hq1 htpos n1 (by nlinarith [pow_pos hq n1])
    have hnn0 : n0 ≤ n := (le_max_left _ _).trans hn
    have hUsmall : ediam U < ENNReal.ofReal (c*q^n) := by
      apply (ENNReal.toReal_lt_toReal hfinite (by finiteness)).mp
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact hup
    have hcap := hρcap n hnn0 U hUsmall
    have hlowGauge := critical_scale_lower hN hα hc hc1 hq hq1 hqα k n hlow hup.le
    change K0*((n : ℝ)^k*((N : ℝ)^n)⁻¹) ≤ realCritical α k t at hlowGauge
    have hbn : 4*ε*n+1 ≤ 5*ε*n := by nlinarith [hnε n hn]
    have hreal : 2*(4*ε*n+1)^k*((N : ℝ)^n)⁻¹ ≤
        (((M+1 : ℕ) : ℝ))⁻¹ * realCritical α k t := by
      calc 2*(4*ε*n+1)^k*((N : ℝ)^n)⁻¹
          ≤ 2*(5*ε*n)^k*((N : ℝ)^n)⁻¹ := by gcongr
        _ = (A*ε^k)*(K0*((n : ℝ)^k*((N : ℝ)^n)⁻¹)) := by
          dsimp [A]
          rw [mul_pow,mul_pow]
          field_simp
        _ ≤ (A*ε^k)*realCritical α k t := mul_le_mul_of_nonneg_left hlowGauge (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by dsimp [realCritical]; positivity)
    have hcostEq : ENNReal.ofReal (2*(4*ε*n+1)^k*((N : ℝ)^n)⁻¹) =
        (2 : ℝ≥0∞)*ENNReal.ofReal ((4*ε*n+1)^k)*((N : ℝ≥0∞)^n)⁻¹ := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (pow_pos hN0 n),
        ENNReal.ofReal_pow (by positivity)]
      norm_num
    have hgEq : criticalGauge α k (ediam U) = ENNReal.ofReal (realCritical α k t) := by
      change ENNReal.ofReal (if t ≤ 0 then 0 else _) = _
      rw [ite_eq_right htpos.not_ge]
      rfl
    calc (ρ : Measure G) U ≤ ENNReal.ofReal (2*(4*ε*n+1)^k*((N : ℝ)^n)⁻¹) := by rw [hcostEq]; exact hcap
      _ ≤ ENNReal.ofReal ((((M+1 : ℕ) : ℝ))⁻¹ * realCritical α k t) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
        rw [hgEq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (by positivity)]
        simp only [Nat.cast_add,Nat.cast_one,ENNReal.ofReal_add (Nat.cast_nonneg M) (show (0 : ℝ) ≤ 1 by norm_num),
          ENNReal.ofReal_natCast,ENNReal.ofReal_one]


private theorem polynomial_geometric_tail {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, n ≤ j →
      (j : ℝ)^k*((N : ℝ)^j)⁻¹ ≤ P*((n : ℝ)^k*((N : ℝ)^n)⁻¹) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k (inv_nonneg.mpr hN0.le)
    (inv_lt_one_of_one_lt₀ hN1)
  obtain ⟨Q,hQ⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n : ℕ => (n : ℝ)^k*((N : ℝ)⁻¹)^n) ht)
  let P := (N : ℝ)*max 1 Q
  have hP : 0 < P := mul_pos hN0 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hshift (l : ℕ) : ((l+1 : ℕ) : ℝ)^k*((N : ℝ)^l)⁻¹ ≤ P := by
    have h := (hQ _ ⟨l+1,rfl⟩).trans (le_max_right 1 Q)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
    calc ((l+1 : ℕ) : ℝ)^k*((N : ℝ)^l)⁻¹
        = (N : ℝ)*(((l+1 : ℕ) : ℝ)^k*((N : ℝ)⁻¹)^(l+1)) := by
            rw [pow_succ,inv_pow]
            field_simp
      _ ≤ P := mul_le_mul_of_nonneg_left h hN0.le
  refine ⟨P,hP,?_⟩
  intro n hn j hnj
  let l := j-n
  have hj : j = n+l := (Nat.add_sub_of_le hnj).symm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hjR : (j : ℝ) ≤ (n : ℝ)*(l+1) := by rw [hj]; push_cast; nlinarith [show (0 : ℝ) ≤ l from Nat.cast_nonneg l]
  calc (j : ℝ)^k*((N : ℝ)^j)⁻¹
      ≤ ((n : ℝ)*(l+1))^k*((N : ℝ)^(n+l))⁻¹ := by rw [← hj]; gcongr
    _ = ((n : ℝ)^k*((N : ℝ)^n)⁻¹) * (((l+1 : ℕ) : ℝ)^k*((N : ℝ)^l)⁻¹) := by
        rw [mul_pow,pow_add,mul_inv_rev]
        push_cast
        ring
    _ ≤ ((n : ℝ)^k*((N : ℝ)^n)⁻¹)*P := mul_le_mul_of_nonneg_left (hshift l) (by positivity)
    _ = _ := mul_comm _ _

/-- Uniform upper bound on a critical gauge over every cell of an exponential grid. -/
theorem critical_scale_upper {N : ℕ} (hN : 2 ≤ N) {α q : ℝ}
    (hα : 0 < α) (hq : 0 < q) (hq1 : q < 1) (hqα : q^α = (N : ℝ)⁻¹)
    (k : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t → t ≤ C*q^n →
      realCritical α k t ≤ K*((n : ℝ)^k*((N : ℝ)^n)⁻¹) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let L := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq hq1)
  let C0 := max C 1
  have hC0 : 0 < C0 := lt_of_lt_of_le hC (le_max_left _ _)
  have hC01 : 1 ≤ C0 := le_max_right _ _
  obtain ⟨P,hP,hPbound⟩ := polynomial_geometric_tail hN k
  let K := C0^α*(1+L)^k*(N : ℝ)*P
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n hn t ht htupper
  have hpre : t < C0*q^(n-1) := by
    have h0 : t ≤ C0*q^n := htupper.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq.le _))
    have hpow : q^n < q^(n-1) := by
      calc q^n = q^(n-1)*q := by rw [← pow_succ]; congr 1; omega
        _ < q^(n-1) := by nlinarith [pow_pos hq (n-1)]
    exact h0.trans_lt (mul_lt_mul_of_pos_left hpow hC0)
  obtain ⟨m,hm,hlow,hup⟩ := exists_geometric_depth hC0 hq hq1 ht (n-1) hpre
  have hm1 : n ≤ m+1 := by omega
  have hpq : (q^m)^α = ((N : ℝ)^m)⁻¹ := by
    rw [← Real.rpow_natCast_mul hq.le,mul_comm (m : ℝ) α,Real.rpow_mul_natCast hq.le,hqα,inv_pow]
  have htα : t^α ≤ C0^α*((N : ℝ)^m)⁻¹ := by
    have h := Real.rpow_le_rpow ht.le hup.le hα.le
    rwa [Real.mul_rpow hC0.le (pow_nonneg hq.le _),hpq] at h
  have hlog := Real.log_le_log (mul_pos hC0 (pow_pos hq _)) hlow
  rw [Real.log_mul hC0.ne' (pow_pos hq _).ne',Real.log_pow] at hlog
  have hcLog : 0 ≤ Real.log C0 := Real.log_nonneg hC01
  have hlogmax : max 0 (Real.log (1/t)) ≤ ((m+1 : ℕ) : ℝ)*L := by
    rw [one_div,Real.log_inv]
    apply max_le
    · positivity
    · dsimp [L]; linarith
  have hlogfactor : 1+max 0 (Real.log (1/t)) ≤ ((m+1 : ℕ) : ℝ)*(1+L) := by
    have hmpos : (1 : ℝ) ≤ (m+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith
  have hinvstep : ((N : ℝ)^m)⁻¹ = (N : ℝ)*((N : ℝ)^(m+1))⁻¹ := by
    rw [pow_succ,mul_inv_rev]
    field_simp
  calc realCritical α k t
      ≤ (C0^α*((N : ℝ)^m)⁻¹) * ((((m+1 : ℕ) : ℝ)*(1+L))^k) := by
        apply mul_le_mul htα _ (by positivity) (by positivity)
        gcongr
    _ = (C0^α*(1+L)^k*(N : ℝ)) * (((m+1 : ℕ) : ℝ)^k*((N : ℝ)^(m+1))⁻¹) := by
        rw [mul_pow,hinvstep];ring
    _ ≤ (C0^α*(1+L)^k*(N : ℝ)) * (P*((n : ℝ)^k*((N : ℝ)^n)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hPbound n hn (m+1) hm1) (by positivity)
    _ = K*((n : ℝ)^k*((N : ℝ)^n)⁻¹) := by dsimp [K]; ring


/-- Finite exponential-grid covers of a set with infinite critical measure
have divergent normalized occupancy, for the full sequence of depths. -/
theorem critical_grid_count_diverges
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {N k : ℕ} (hN : 2 ≤ N) {α q C : ℝ} (hα : 0 < α) (hq : 0 < q) (hq1 : q < 1)
    (hqα : q^α = (N : ℝ)⁻¹) (hC : 0 < C)
    (B : Set X) (hH : criticalHausdorffMeasure α k B = ∞)
    (count : ℕ → ℕ) (U : ∀ n, Fin (count n) → Set X)
    (hcover : ∀ n, B ⊆ ⋃ i, U n i)
    (hdiam : ∀ n i, ediam (U n i) ≤ ENNReal.ofReal (C*q^n)) :
    Tendsto (fun (n : ℕ) => (n : ℝ)^k * ((N : ℝ)^n)⁻¹ * (count n : ℝ)) atTop atTop := by
  obtain ⟨K,hK,hbound⟩ := critical_scale_upper hN hα hq hq1 hqα k hC
  have hcell (n : ℕ) (hn : 1 ≤ n) (i : Fin (count n)) :
      criticalGauge α k (ediam (U n i)) ≤ ENNReal.ofReal (K*((n : ℝ)^k*((N : ℝ)^n)⁻¹)) := by
    have hfin : ediam (U n i) ≠ ∞ := ne_of_lt ((hdiam n i).trans_lt ENNReal.ofReal_lt_top)
    let t := (ediam (U n i)).toReal
    have htnonneg : 0 ≤ t := ENNReal.toReal_nonneg
    by_cases ht : t = 0
    · change ENNReal.ofReal (if t ≤ 0 then 0 else _) ≤ _
      rw [ite_eq_left (by simp [ht]),ENNReal.ofReal_zero]
      exact bot_le
    · have htpos : 0 < t := lt_of_le_of_ne htnonneg (Ne.symm ht)
      have hupper : t ≤ C*q^n := by
        have h := ENNReal.toReal_mono (by finiteness) (hdiam n i)
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        exact h
      change ENNReal.ofReal (if t ≤ 0 then 0 else _) ≤ _
      rw [ite_eq_right htpos.not_ge]
      exact ENNReal.ofReal_le_ofReal (hbound n hn t htpos hupper)
  have hcost (n : ℕ) : (∑ i, criticalGauge α k (ediam (U (n+1) i))) ≤
      ENNReal.ofReal (K*(((n+1 : ℕ) : ℝ)^k*((N : ℝ)^(n+1))⁻¹*(count (n+1) : ℝ))) := by
    calc (∑ i, criticalGauge α k (ediam (U (n+1) i)))
        ≤ ∑ _i : Fin (count (n+1)), ENNReal.ofReal (K*(((n+1 : ℕ) : ℝ)^k*((N : ℝ)^(n+1))⁻¹)) :=
          Finset.sum_le_sum fun i _ => hcell (n+1) (by omega) i
      _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast (count (n+1)),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
  have hlim : Tendsto (fun n : ℕ => C*q^(n+1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1))
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (C*q^(n+1))) atTop (𝓝[>] 0) := by
    apply tendsto_inf.mpr
    constructor
    · simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
    · exact tendsto_principal.mpr (Eventually.of_forall fun n => ENNReal.ofReal_pos.mpr (by positivity))
  have hdiv := normalized_occupancy_tendsto_atTop_of_criticalMeasure α k B hH
    (fun n => count (n+1)) (fun n => U (n+1))
    (fun n => ENNReal.ofReal (C*q^(n+1))) hr (fun n => hcover (n+1)) (fun n => hdiam (n+1))
    (fun n => ((n+1 : ℕ) : ℝ)^k*((N : ℝ)^(n+1))⁻¹*(count (n+1) : ℝ)) hK hcost
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact hdiv

/-- The finite-cover formulation of the normalized-count consequence, with the
manuscript's original `N^{-n/α}` diameter hypothesis. -/
theorem critical_cover_count_diverges
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {N k : ℕ} (hN : 2 ≤ N) {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (B : Set X) (hH : criticalHausdorffMeasure α k B = ∞)
    (count : ℕ → ℕ) (U : ∀ n, Fin (count n) → Set X)
    (hcover : ∀ n, B ⊆ ⋃ i, U n i)
    (hdiam : ∀ n i, ediam (U n i) ≤ ENNReal.ofReal (C*(N : ℝ)^(-(n : ℝ)/α))) :
    Tendsto (fun (n : ℕ) => (n : ℝ)^k*((N : ℝ)^n)⁻¹*(count n : ℝ)) atTop atTop := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let L := Real.log N/α
  let q := Real.exp (-L)
  have hL : 0 < L := div_pos (Real.log_pos hN1) hα
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)
  have hqα : q^α = (N : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hq]
    have he : Real.log q*α = -Real.log N := by
      simp only [q,Real.log_exp]
      dsimp [L]
      field_simp
    rw [he,Real.exp_neg,Real.exp_log hN0]
  have hqn (n : ℕ) : q^n = (N : ℝ)^(-(n : ℝ)/α) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hq,Real.rpow_def_of_pos hN0]
    simp only [q,Real.log_exp]
    congr 1
    dsimp [L]
    ring
  apply critical_grid_count_diverges hN hα hq hq1 hqα hC B hH count U hcover
  intro n i
  rw [hqn]
  exact hdiam n i



/-- Translation invariance of the metric supplies the compatible topological
abelian-group structure; it is not an extra assumption in the final theorem. -/
theorem topologicalAddGroup_of_translationInvariant
    {G : Type*} [AddCommGroup G] [MetricSpace G]
    (h : ∀ x y z : G, dist (x+z) (y+z) = dist x y) : IsTopologicalAddGroup G := by
  have hl (x y z : G) : dist (z+x) (z+y) = dist x y := by simpa only [add_comm] using h x y z
  have ha : LipschitzWith 2 (fun p : G × G => p.1+p.2) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    calc dist (p.1+p.2) (q.1+q.2)
        ≤ dist (p.1+p.2) (q.1+p.2) + dist (q.1+p.2) (q.1+q.2) := dist_triangle _ _ _
      _ = dist p.1 q.1 + dist p.2 q.2 := by rw [h,hl]
      _ ≤ 2*dist p q := by
        rw [Prod.dist_eq]
        nlinarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  have hn (x y : G) : dist (-x) (-y) = dist x y := by
    calc dist (-x) (-y) = dist ((-x)+(x+y)) ((-y)+(x+y)) := (h _ _ _).symm
      _ = dist y x := by congr 1 <;> abel
      _ = dist x y := dist_comm _ _
  have : ContinuousAdd G := ⟨ha.continuous⟩
  have : ContinuousNeg G := ⟨(Isometry.of_dist_eq hn).continuous⟩
  exact ⟨⟩

section MainCritical
variable {G : Type*} [AddCommGroup G] [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]

/-- The survivor-to-arbitrarily-small-Frostman-caps assertion of Paper 02,
for a finite indexed family of commuting repairs. -/
theorem survivor_arbitrarily_small_critical_caps
    (D : G →+ G) [Fintype D.ker] (hN : 2 ≤ Fintype.card D.ker) {k : ℕ} (hk : 1 ≤ k)
    (hD : Function.Surjective D) (hDc : Continuous D)
    (a : Fin (k+1) → AddMonoid.End G) (ha : ∀ j, Continuous (a j))
    (hc : ∀ j x, D (a j x) = a j (D x))
    (hpair : ∀ i j x, a i (a j x) = a j (a i x))
    (hi : ∀ j n z, (D^[n]) z = 0 → a j z = 0 → z = 0)
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hsep : ∀ n z, (D^[n]) z = 0 → z ≠ 0 →
      c*(Fintype.card D.ker : ℝ)^(-(n : ℝ)/α) ≤ dist (0 : G) z)
    {B : Set G} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ j, a j x ∈ B) :
    ∀ M : ℕ, ∃ (ρ : ProbabilityMeasure G) (r : ℝ≥0∞), 0 < r ∧ (ρ : Measure G) B = 1 ∧
      ∀ U : Set G, ediam U ≤ r →
        (ρ : Measure G) U ≤ (((M+1 : ℕ) : ℝ≥0∞))⁻¹ * criticalGauge α k (ediam U) := by
  have : IsTopologicalAddGroup G := topologicalAddGroup_of_translationInvariant hdist
  let N := Fintype.card D.ker
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by dsimp [N]; omega)
  let L := Real.log N/α
  let q := Real.exp (-L)
  let c0 := min c 1
  have hL : 0 < L := div_pos (Real.log_pos hN1) hα
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)
  have hqα : q^α = (N : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos hq]
    have he : Real.log q * α = -Real.log N := by
      simp only [q,Real.log_exp]
      dsimp [L]
      field_simp
    rw [he,Real.exp_neg,Real.exp_log hN0]
  have hqn (n : ℕ) : q^n = (N : ℝ)^(-(n : ℝ)/α) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hq,Real.rpow_def_of_pos hN0]
    simp only [q,Real.log_exp]
    congr 1
    dsimp [L]
    ring
  have hc0' : 0 < c0 := lt_min hc0 zero_lt_one
  apply critical_caps_of_discrete hN hk hα hc0' (min_le_right _ _) hq hq1 hqα B
  intro ε hε
  apply survivor_discrete_critical_caps D a B hN hD hDc ha hc hpair hi hdist
    (fun n => c0*q^n) _ hBclosed hBne hB hε
  intro n z hz hne
  calc c0*q^n ≤ c*q^n := mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hq.le _)
    _ = c*(N : ℝ)^(-(n : ℝ)/α) := by rw [hqn]
    _ ≤ dist (0 : G) z := hsep n z hz hne

/-- Paper 02, `thm:infinite`: unconditional infinite critical Hausdorff measure. -/
theorem survivor_infinite_criticalHausdorffMeasure
    (D : G →+ G) [Fintype D.ker] (hN : 2 ≤ Fintype.card D.ker) {k : ℕ} (hk : 1 ≤ k)
    (hD : Function.Surjective D) (hDc : Continuous D)
    (a : Fin (k+1) → AddMonoid.End G) (ha : ∀ j, Continuous (a j))
    (hc : ∀ j x, D (a j x) = a j (D x))
    (hpair : ∀ i j x, a i (a j x) = a j (a i x))
    (hi : ∀ j n z, (D^[n]) z = 0 → a j z = 0 → z = 0)
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c)
    (hsep : ∀ n z, (D^[n]) z = 0 → z ≠ 0 →
      c*(Fintype.card D.ker : ℝ)^(-(n : ℝ)/α) ≤ dist (0 : G) z)
    {B : Set G} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ j, a j x ∈ B) : criticalHausdorffMeasure α k B = ∞ :=
  criticalHausdorffMeasure_eq_top_of_caps α k B
    (survivor_arbitrarily_small_critical_caps D hN hk hD hDc a ha hc hpair hi hdist hα hc0 hsep hBclosed hBne hB)

/-- The finite-set formulation, with precisely the `|A|-1` gauge of the manuscript. -/
theorem multiScale_infinite_criticalHausdorffMeasure
    (D : G →+ G) [Fintype D.ker] (hN : 2 ≤ Fintype.card D.ker)
    (hD : Function.Surjective D) (hDc : Continuous D)
    (A : Finset (AddMonoid.End G)) (hA : 2 ≤ A.card)
    (ha : ∀ a ∈ A, Continuous a)
    (hc : ∀ a ∈ A, ∀ x, a (D x) = D (a x))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, ∀ x, a (b x) = b (a x))
    (hi : ∀ a ∈ A, ∀ n z, (D^[n]) z = 0 → a z = 0 → z = 0)
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    {α c : ℝ} (hα : 0 < α) (hc0 : 0 < c) (δ : ℕ → ℝ)
    (hsep : ∀ n z, (D^[n]) z = 0 → z ≠ 0 → δ n ≤ dist (0 : G) z)
    (hδ : ∀ n : ℕ, c*(Fintype.card D.ker : ℝ)^(-(n : ℝ)/α) ≤ δ n)
    {B : Set G} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ a ∈ A, a x ∈ B) :
    criticalHausdorffMeasure α (A.card-1) B = ∞ := by
  classical
  let k := A.card-1
  have hcard : k+1 = Fintype.card A := by simp only [Fintype.card_coe]; dsimp [k]; omega
  let e : Fin (k+1) ≃ A := (finCongr hcard).trans (Fintype.equivFin A).symm
  let a (j : Fin (k+1)) : AddMonoid.End G := (e j).val
  have hB' : ∀ x, D x ∈ B → ∃ j, a j x ∈ B := by
    intro x hx
    obtain ⟨f,hf,hfx⟩ := hB x hx
    refine ⟨e.symm ⟨f,hf⟩,?_⟩
    simpa only [a,e.apply_symm_apply] using hfx
  exact survivor_infinite_criticalHausdorffMeasure D hN (by dsimp [k]; omega) hD hDc a
    (fun j => ha _ (e j).property) (fun j x => (hc _ (e j).property x).symm)
    (fun i j => hpair _ (e i).property _ (e j).property)
    (fun j => hi _ (e j).property) hdist hα hc0
    (fun n z hz hne => (hδ n).trans (hsep n z hz hne)) hBclosed hBne hB'
end MainCritical

/-- Paper 02 `thm:infinite`, including the unconditional normalized-occupancy
consequence for every family of finite covers at the stated exponential scale. -/
theorem multiScale_infinite_critical_measure_and_divergence
    {G : Type*} [AddCommGroup G] [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (D : G →+ G) [Fintype D.ker] (hN : 2 ≤ Fintype.card D.ker)
    (hD : Function.Surjective D) (hDc : Continuous D)
    (A : Finset (AddMonoid.End G)) (hA : 2 ≤ A.card)
    (ha : ∀ a ∈ A, Continuous a)
    (hc : ∀ a ∈ A, ∀ x, a (D x) = D (a x))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, ∀ x, a (b x) = b (a x))
    (hi : ∀ a ∈ A, ∀ n z, (D^[n]) z = 0 → a z = 0 → z = 0)
    (hdist : ∀ x y z : G, dist (x+z) (y+z) = dist x y)
    {α c C : ℝ} (hα : 0 < α) (hc0 : 0 < c) (hC : 0 < C) (δ : ℕ → ℝ)
    (hsep : ∀ n z, (D^[n]) z = 0 → z ≠ 0 → δ n ≤ dist (0 : G) z)
    (hδ : ∀ n : ℕ, c*(Fintype.card D.ker : ℝ)^(-(n : ℝ)/α) ≤ δ n)
    {B : Set G} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x, D x ∈ B → ∃ a ∈ A, a x ∈ B)
    (count : ℕ → ℕ) (U : ∀ n, Fin (count n) → Set G)
    (hcover : ∀ n, B ⊆ ⋃ i, U n i)
    (hdiam : ∀ n i, ediam (U n i) ≤ ENNReal.ofReal
      (C*(Fintype.card D.ker : ℝ)^(-(n : ℝ)/α))) :
    criticalHausdorffMeasure α (A.card-1) B = ∞ ∧
      Tendsto (fun n : ℕ => (n : ℝ)^(A.card-1) *
        ((Fintype.card D.ker : ℝ)^n)⁻¹ * (count n : ℝ)) atTop atTop := by
  have hH := multiScale_infinite_criticalHausdorffMeasure D hN hD hDc A hA ha hc hpair hi hdist
    hα hc0 δ hsep hδ hBclosed hBne hB
  exact ⟨hH,critical_cover_count_diverges hN hα hC B hH count U hcover hdiam⟩

end DleenMath.MultiScale.CriticalMeasure.General
