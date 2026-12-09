import DleenMath.MultiScale.FrostmanAndCapacity
import DleenMath.MultiScale.ThinAndForcedLoops

/-!
# Forward-core limits and exact survivor certificates for Paper 02

Finite checks in this module are reduced by the Lean kernel. The interval
certificates include closed endpoints, rather than just sampled interiors.

The results cover Proposition `prop:core` (monotonicity), the smaller circle
witness in Section 4.1 / Appendix A.1, the prefix-hull and minimum-measure
statements in Section 4.2, and the full function-field certificate in Appendix A.2.
The stationary path-law construction, Theorem `thm:infinite`, and the shared
circle-core identities are not formalized here.
-/

namespace DleenMath.MultiScale.CriticalMeasureAndCertificates

open Set Metric MeasureTheory Filter
open DleenMath.MultiScale.ForwardCoreAndThin
open DleenMath.MultiScale.ThinAndForcedLoops
open DleenMath.MultiScale.MultiScaleRigidityBook
open DleenMath.MultiScale.MultiScaleDeepBook
open DleenMath.MultiScale.TwoScaleCovering
open scoped ENNReal NNReal Topology

/-- Paper 02, Proposition `prop:core`: the forward-core operator is monotone. -/
theorem forwardCore_mono {X : Type*} (D E : X → X) : Monotone (forwardCore D E) := by
  intro K L hKL x hx
  exact ⟨hKL hx.1, hx.2.elim (fun h => Or.inl (hKL h))
    (fun ⟨y, hy, he⟩ => Or.inr ⟨y, hKL hy, he⟩)⟩

namespace CircleCertificates

/-- A union of closed circle arcs with endpoint numerators at denominator `q`. -/
noncomputable def arcUnion (q : ℕ) (arcs : List (ℕ × ℕ)) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' ⋃ p ∈ arcs.toFinset,
    Icc ((p.1 : ℝ) / q) ((p.2 : ℝ) / q)

theorem arcUnion_isClosed (q : ℕ) (arcs : List (ℕ × ℕ)) :
    IsClosed (arcUnion q arcs) := by
  exact ((arcs.toFinset.isCompact_biUnion fun _ _ => isCompact_Icc).image
    (AddCircle.continuous_mk' (1 : ℝ))).isClosed

/-- A chain of integer intervals covers the closed interval `[a,b]`. -/
def covers : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], a, b => decide (b ≤ a)
  | (u,v) :: rest, a, b =>
    decide (u ≤ a ∧ a ≤ v) && (decide (b ≤ v) || covers rest v b)

theorem covers_sound {L : List (ℕ × ℕ)} {a b : ℕ} (hab : a < b)
    (hc : covers L a b = true) {t : ℝ} (ht : (a : ℝ) ≤ t ∧ t ≤ b) :
    ∃ p ∈ L, (p.1 : ℝ) ≤ t ∧ t ≤ p.2 := by
  induction L generalizing a b with
  | nil => simp [covers, Nat.not_le.mpr hab] at hc
  | cons p L ih =>
    rcases p with ⟨u,v⟩
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
    by_cases htv : t ≤ (v : ℝ)
    · exact ⟨(u,v), by simp, (show (u : ℝ) ≤ a by exact_mod_cast hc.1.1).trans ht.1, htv⟩
    · have hvb : v < b := by exact_mod_cast ((lt_of_not_ge htv).trans_le ht.2)
      have hc' : covers L v b = true := hc.2.resolve_left (by simp [Nat.not_le.mpr hvb])
      obtain ⟨p, hp, hpt⟩ := ih hvb hc' ⟨(lt_of_not_ge htv).le, ht.2⟩
      exact ⟨p, by simp [hp], hpt⟩

/-- Repair flag, arc index, and period of the tripled lift. -/
abbrev Tag := Bool × ℕ × ℕ

def tagBounds (q : ℕ) (arcs : List (ℕ × ℕ)) (s : Tag) : ℕ × ℕ :=
  let p := arcs[s.2.1]?.getD (0,0)
  if s.1 then (2*p.1 + 2*q*s.2.2, 2*p.2 + 2*q*s.2.2)
  else (6*p.1, 6*p.2)

def legalTag (arcs : List (ℕ × ℕ)) (s : Tag) : Bool :=
  decide (s.2.1 < arcs.length)

def checkArcSurvivor (q : ℕ) (arcs : List (ℕ × ℕ))
    (cert : List (List Tag × List Tag)) : Bool :=
  decide (arcs.length = cert.length) &&
  (arcs.zip cert).all fun pc =>
    let p := pc.1
    decide (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < q) &&
    ((pc.2.1 ++ pc.2.2).all (legalTag arcs)) &&
    covers (pc.2.1.map (tagBounds q arcs)) (3*p.1) (3*p.2) &&
    covers (pc.2.2.map (tagBounds q arcs)) (3*(p.1+q)) (3*(p.2+q))

private theorem circle_nsmul_mk (n : ℕ) (t : ℝ) :
    n • (t : UnitAddCircle) = ((n : ℝ) * t : ℝ) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

private theorem coe_sub_nat (t : ℝ) (j : ℕ) :
    ((t - (j : ℝ) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  apply QuotientAddGroup.eq.mpr
  exact ⟨(j : ℤ), by simp [zsmul_eq_mul]⟩

private theorem tagBounds_sound {q : ℕ} (hq : 0 < q) {arcs : List (ℕ × ℕ)}
    {s : Tag} (hs : legalTag arcs s = true) {t : ℝ}
    (ht : ((tagBounds q arcs s).1 : ℝ) ≤ 6 * q * t ∧
      6 * q * t ≤ (tagBounds q arcs s).2) :
    (t : UnitAddCircle) ∈ arcUnion q arcs ∨ 3 • (t : UnitAddCircle) ∈ arcUnion q arcs := by
  have hi : s.2.1 < arcs.length := of_decide_eq_true hs
  let p := arcs[s.2.1]
  have hp : p ∈ arcs.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hget : arcs[s.2.1]?.getD (0,0) = p := by simp [p, hi]
  by_cases hr : s.1 = true
  · right
    rw [circle_nsmul_mk]
    norm_num only [Nat.cast_ofNat]
    rw [← coe_sub_nat (3*t) s.2.2]
    refine ⟨3*t - s.2.2, mem_iUnion₂.mpr ⟨p, hp, ?_⟩, rfl⟩
    simp only [tagBounds, hget, hr, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat] at ht
    constructor
    · apply (div_le_iff₀ hqR).mpr; nlinarith [ht.1]
    · apply (le_div_iff₀ hqR).mpr; nlinarith [ht.2]
  · left
    refine ⟨t, mem_iUnion₂.mpr ⟨p, hp, ?_⟩, rfl⟩
    have hr' : s.1 = false := Bool.eq_false_iff.mpr hr
    simp only [tagBounds, hget, hr', Bool.false_eq_true, ↓reduceIte,
      Nat.cast_mul, Nat.cast_ofNat] at ht
    constructor
    · apply (div_le_iff₀ hqR).mpr; nlinarith [ht.1]
    · apply (le_div_iff₀ hqR).mpr; nlinarith [ht.2]

/-- Soundness of the closed-interval certificate, including every endpoint. -/
theorem checkArcSurvivor_sound {q : ℕ} (hq : 0 < q) {arcs : List (ℕ × ℕ)}
    {cert : List (List Tag × List Tag)} (hc : checkArcSurvivor q arcs cert = true) :
    IsSurvivor (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) (arcUnion q arcs) := by
  classical
  simp only [checkArcSurvivor, Bool.and_eq_true, decide_eq_true_eq] at hc
  intro x hx
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  change 2 • (t : UnitAddCircle) ∈ arcUnion q arcs at hx
  rw [circle_nsmul_mk] at hx
  obtain ⟨u, hu, heq⟩ := hx
  obtain ⟨p, hp, hu⟩ := mem_iUnion₂.mp hu
  obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
  obtain ⟨c, hpc⟩ : ∃ c, (p,c) ∈ arcs.zip cert := by
    refine ⟨cert[i]'(by omega), ?_⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip, hip]⟩
  have hpc := List.all_eq_true.mp hc.2 (p,c) hpc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
  obtain ⟨⟨⟨hpI, hlegal⟩, hcover0⟩, hcover1⟩ := hpc
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hu0 : 0 < u := (div_pos (by exact_mod_cast hpI.1) hqR).trans_le hu.1
  have hu1 : u < 1 := hu.2.trans_lt ((div_lt_one hqR).mpr (by exact_mod_cast hpI.2.2))
  obtain ⟨j, hj⟩ := QuotientAddGroup.eq.mp heq
  have hj' : (j : ℝ) = 2*t-u := by
    norm_num [zsmul_eq_mul] at hj
    linarith
  have hjlo : (-1 : ℤ) < j := by
    exact_mod_cast (show (-1 : ℝ) < j by linarith [ht.1])
  have hj2 : j < (2 : ℤ) := by
    exact_mod_cast (show (j : ℝ) < 2 by linarith [ht.2])
  have hraw : 2 * ((q : ℝ) * t) = q*u + q*(j : ℝ) := by rw [hj']; ring
  have hulo := (div_le_iff₀ hqR).mp hu.1
  have huhi := (le_div_iff₀ hqR).mp hu.2
  have hchoose (L : List Tag) (a b : ℕ) (hab : a < b)
      (hcov : covers (L.map (tagBounds q arcs)) a b = true)
      (hleg : ∀ s ∈ L, legalTag arcs s = true)
      (hlo : (a : ℝ) ≤ 6*q*t) (hhi : 6*q*t ≤ (b : ℝ)) :
      (t : UnitAddCircle) ∈ arcUnion q arcs ∨ 3 • (t : UnitAddCircle) ∈ arcUnion q arcs := by
    obtain ⟨p, hp, hpt⟩ := covers_sound hab hcov ⟨hlo,hhi⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    exact tagBounds_sound hq (hleg s hs) hpt
  rcases (show j = 0 ∨ j = 1 by omega) with hjz | hjo
  · refine hchoose c.1 (3*p.1) (3*p.2) (by omega) hcover0
      (fun s hs => List.all_eq_true.mp hlegal s (List.mem_append_left _ hs)) ?_ ?_
    all_goals push_cast; rw [hjz] at hraw; norm_num at hraw; nlinarith
  · refine hchoose c.2 (3*(p.1+q)) (3*(p.2+q)) (by omega) hcover1
      (fun s hs => List.all_eq_true.mp hlegal s (List.mem_append_right _ hs)) ?_ ?_
    all_goals push_cast; rw [hjo] at hraw; norm_num at hraw; nlinarith

/-- Appendix A.1: all 117 closed arcs, at denominator 73728. -/
def smallArcs : List (ℕ × ℕ) := [
  (960,992), (1248,1600), (1632,1792), (1856,2880), (2976,3744), (4736,4896),
  (4928,4992), (5376,5632), (6496,6528), (6656,6912), (9024,9056), (9472,9632),
  (9680,9984), (10848,11200), (11232,11264), (11584,11624), (11636,11648), (12960,13056),
  (13312,13408), (13440,13512), (13520,13688), (13692,13696), (14656,14784), (15008,15028),
  (15034,15088), (15096,15104), (17216,17472), (17600,17856), (18048,18112), (18944,19264),
  (19360,19488), (19584,19648), (19680,19968), (20896,20928), (20960,21216), (21760,21856),
  (21984,23040), (23168,23248), (23272,23296), (25536,25568), (25824,26816), (26880,27024),
  (27040,27072), (27232,27376), (27384,27392), (27904,28064), (28112,28192), (29312,29376),
  (29504,29536), (30016,30056), (30068,30176), (30192,30208), (31104,31904), (33600,33696),
  (33792,34560), (35200,35776), (35808,35840), (36096,36224), (37536,37632), (37888,38528),
  (38720,38880), (39168,39936), (41792,42432), (42656,42676), (42682,42688), (43520,43712),
  (44192,44224), (44368,44378), (44381,44408), (44412,44416), (45472,45504), (45536,45600),
  (45664,45792), (46336,46496), (46544,47872), (50112,50144), (50400,50552), (50556,50560),
  (50688,51648), (51872,51892), (51898,51952), (51960,51968), (52480,52768), (53568,53664),
  (53696,54048), (54080,54144), (54464,54752), (54768,54784), (55648,55680), (55808,56128),
  (56224,56480), (58176,58208), (58624,58720), (58944,59072), (60032,60112), (60136,60352),
  (60384,60416), (60672,60800), (62112,62140), (62142,62144), (62464,62688), (62784,62880),
  (63648,63680), (63712,63888), (63904,64032), (64096,64240), (64248,64256), (66368,66400),
  (66880,66920), (66932,67008), (67200,67264), (68096,68224), (68256,68320), (68672,68800),
  (68832,68992), (69888,72096), (72128,72448)
]

private def smallArcCertificate : List (List Tag × List Tag) := [
  ([(true, 1, 0)], [(true, 59, 1)]),
  ([(true, 3, 0)], [(true, 60, 1), (false, 58, 0), (true, 61, 1)]),
  ([(true, 3, 0)], [(true, 61, 1)]),
  ([(true, 3, 0), (false, 0, 0), (true, 4, 0), (false, 1, 0)], [(true, 61, 1), (false, 59, 0)]),
  ([(false, 1, 0), (true, 5, 0), (false, 2, 0), (true, 7, 0)], [(false, 59, 0), (true, 62, 1), (false, 60, 0)]),
  ([(false, 3, 0)], [(false, 61, 0)]),
  ([(false, 3, 0)], [(false, 61, 0)]),
  ([(false, 3, 0)], [(false, 61, 0)]),
  ([(false, 4, 0)], [(true, 74, 1)]),
  ([(false, 4, 0)], [(true, 74, 1)]),
  ([(true, 20, 0)], [(true, 76, 1)]),
  ([(false, 5, 0)], [(true, 78, 1)]),
  ([(false, 5, 0), (true, 22, 0), (false, 6, 0)], [(true, 78, 1), (false, 62, 0)]),
  ([(false, 7, 0)], [(false, 62, 0), (true, 83, 1)]),
  ([(false, 7, 0)], [(true, 84, 1)]),
  ([(true, 26, 0)], [(false, 63, 0)]),
  ([(true, 26, 0)], [(false, 64, 0)]),
  ([(true, 30, 0), (false, 8, 0)], [(true, 90, 1)]),
  ([(false, 9, 0)], [(false, 65, 0)]),
  ([(false, 9, 0)], [(false, 65, 0)]),
  ([(false, 9, 0)], [(false, 65, 0)]),
  ([(false, 9, 0)], [(false, 65, 0)]),
  ([(true, 36, 0)], [(false, 66, 0), (true, 93, 1)]),
  ([(true, 36, 0)], [(false, 67, 0)]),
  ([(true, 36, 0)], [(false, 68, 0)]),
  ([(true, 36, 0)], [(false, 69, 0)]),
  ([(true, 40, 0)], [(false, 70, 0), (true, 101, 1), (false, 71, 0)]),
  ([(true, 40, 0)], [(false, 72, 0)]),
  ([(false, 10, 0)], [(true, 104, 1)]),
  ([(false, 11, 0)], [(false, 73, 0)]),
  ([(false, 12, 0)], [(false, 74, 0)]),
  ([(false, 12, 0)], [(false, 74, 0)]),
  ([(false, 12, 0)], [(false, 74, 0)]),
  ([(true, 52, 0)], [(false, 74, 0)]),
  ([(true, 52, 0)], [(false, 74, 0)]),
  ([(false, 13, 0)], [(false, 74, 0)]),
  ([(false, 13, 0), (true, 53, 0), (false, 14, 0), (true, 54, 0)], [(false, 74, 0), (true, 115, 1)]),
  ([(false, 15, 0)], [(true, 115, 1)]),
  ([(false, 16, 0)], [(true, 115, 1)]),
  ([(true, 59, 0)], [(true, 1, 2)]),
  ([(true, 60, 0), (false, 17, 0), (true, 61, 0), (false, 18, 0)], [(true, 3, 2), (false, 75, 0), (true, 4, 2)]),
  ([(false, 19, 0)], [(true, 4, 2)]),
  ([(false, 20, 0)], [(true, 4, 2)]),
  ([(false, 20, 0)], [(false, 76, 0)]),
  ([(false, 21, 0)], [(false, 77, 0)]),
  ([(true, 62, 0)], [(false, 78, 0)]),
  ([(true, 62, 0)], [(false, 78, 0)]),
  ([(false, 22, 0)], [(false, 78, 0)]),
  ([(false, 22, 0)], [(false, 78, 0)]),
  ([(false, 23, 0)], [(false, 79, 0)]),
  ([(false, 24, 0)], [(false, 80, 0)]),
  ([(false, 25, 0)], [(false, 81, 0)]),
  ([(true, 74, 0)], [(true, 12, 2), (false, 82, 0), (true, 13, 2)]),
  ([(true, 76, 0)], [(true, 20, 2)]),
  ([(true, 78, 0), (false, 26, 0)], [(false, 84, 0), (true, 22, 2), (false, 85, 0)]),
  ([(false, 27, 0), (true, 83, 0)], [(false, 86, 0)]),
  ([(true, 84, 0)], [(false, 87, 0)]),
  ([(false, 28, 0)], [(true, 26, 2)]),
  ([(true, 90, 0)], [(true, 30, 2), (false, 88, 0)]),
  ([(false, 29, 0)], [(false, 89, 0)]),
  ([(false, 30, 0)], [(false, 90, 0)]),
  ([(false, 31, 0), (true, 93, 0), (false, 32, 0)], [(false, 90, 0), (true, 36, 2)]),
  ([(false, 33, 0), (true, 101, 0), (false, 34, 0)], [(true, 40, 2)]),
  ([(true, 104, 0)], [(false, 91, 0)]),
  ([(true, 104, 0)], [(false, 91, 0)]),
  ([(false, 35, 0)], [(false, 92, 0)]),
  ([(false, 36, 0)], [(false, 93, 0)]),
  ([(false, 36, 0)], [(false, 93, 0)]),
  ([(false, 36, 0)], [(false, 93, 0)]),
  ([(false, 36, 0)], [(false, 93, 0)]),
  ([(false, 36, 0)], [(true, 52, 2)]),
  ([(false, 36, 0)], [(true, 52, 2)]),
  ([(false, 36, 0)], [(true, 52, 2)]),
  ([(false, 37, 0)], [(false, 94, 0)]),
  ([(false, 38, 0), (true, 115, 0)], [(false, 95, 0), (true, 53, 2), (false, 96, 0), (true, 54, 2), (false, 97, 0)]),
  ([(true, 1, 1)], [(true, 59, 2)]),
  ([(true, 3, 1)], [(true, 60, 2), (false, 98, 0)]),
  ([(true, 3, 1)], [(false, 99, 0)]),
  ([(true, 3, 1), (false, 39, 0), (true, 4, 1)], [(true, 61, 2), (false, 100, 0)]),
  ([(false, 40, 0)], [(false, 101, 0)]),
  ([(false, 40, 0)], [(false, 101, 0)]),
  ([(false, 40, 0)], [(false, 101, 0)]),
  ([(false, 40, 0)], [(true, 62, 2)]),
  ([(false, 40, 0), (true, 9, 1)], [(false, 102, 0), (true, 65, 2)]),
  ([(true, 9, 1), (false, 41, 0)], [(false, 103, 0)]),
  ([(false, 42, 0)], [(false, 104, 0)]),
  ([(false, 43, 0)], [(false, 105, 0)]),
  ([(false, 44, 0)], [(false, 106, 0)]),
  ([(true, 12, 1)], [(true, 74, 2)]),
  ([(false, 45, 0)], [(true, 74, 2)]),
  ([(false, 46, 0), (true, 13, 1)], [(true, 74, 2)]),
  ([(true, 20, 1)], [(true, 76, 2)]),
  ([(false, 47, 0)], [(true, 78, 2)]),
  ([(true, 22, 1), (false, 48, 0)], [(true, 78, 2), (false, 107, 0)]),
  ([(false, 49, 0)], [(false, 108, 0)]),
  ([(false, 50, 0)], [(false, 109, 0), (true, 83, 2)]),
  ([(false, 51, 0)], [(true, 84, 2)]),
  ([(true, 26, 1)], [(false, 110, 0)]),
  ([(true, 30, 1)], [(true, 90, 2)]),
  ([(true, 30, 1)], [(true, 90, 2)]),
  ([(false, 52, 0)], [(false, 111, 0)]),
  ([(false, 52, 0)], [(false, 112, 0)]),
  ([(false, 52, 0)], [(false, 113, 0)]),
  ([(false, 52, 0), (true, 36, 1)], [(false, 113, 0), (true, 93, 2)]),
  ([(true, 36, 1)], [(true, 93, 2), (false, 114, 0)]),
  ([(true, 36, 1)], [(false, 114, 0)]),
  ([(true, 36, 1)], [(false, 114, 0)]),
  ([(true, 40, 1)], [(false, 115, 0)]),
  ([(true, 40, 1)], [(false, 115, 0)]),
  ([(true, 40, 1)], [(false, 115, 0)]),
  ([(false, 53, 0)], [(false, 115, 0)]),
  ([(false, 54, 0)], [(false, 115, 0)]),
  ([(false, 54, 0)], [(false, 115, 0)]),
  ([(false, 54, 0)], [(false, 115, 0)]),
  ([(false, 54, 0)], [(false, 115, 0)]),
  ([(true, 52, 1), (false, 55, 0), (true, 53, 1), (false, 56, 0), (true, 54, 1)], [(false, 115, 0), (true, 114, 2), (false, 116, 0), (true, 115, 2)]),
  ([(true, 54, 1), (false, 57, 0)], [(true, 115, 2)])
]

private theorem smallArcCertificate_valid :
    checkArcSurvivor 73728 smallArcs smallArcCertificate = true := by decide

/-- The smaller circle survivor from Section 4.1 and Appendix A.1. -/
noncomputable def smallCircle : Set UnitAddCircle := arcUnion 73728 smallArcs

/-- Appendix A.1: the 117-interval witness is a closed survivor. -/
theorem smallCircle_closed_survivor : IsClosed smallCircle ∧
    IsSurvivor (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) smallCircle :=
  ⟨arcUnion_isClosed _ _, checkArcSurvivor_sound (by decide) smallArcCertificate_valid⟩
/-- Exact Haar measure of a finite union of nonoverlapping closed arcs. -/
theorem volume_arcUnion {q : ℕ} {arcs : List (ℕ × ℕ)} (hq : 0 < q)
    (hinterior : ∀ p ∈ arcs, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < q)
    (hdisjoint : ∀ p ∈ arcs, ∀ r ∈ arcs, p ≠ r → p.2 ≤ r.1 ∨ r.2 ≤ p.1) :
    volume (arcUnion q arcs) =
      ∑ p ∈ arcs.toFinset, ENNReal.ofReal (((p.2 : ℝ) - p.1) / q) := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let K : Set ℝ := ⋃ p ∈ arcs.toFinset, Icc ((p.1 : ℝ) / q) ((p.2 : ℝ) / q)
  have hsub : K ⊆ Ioc (0 : ℝ) (0+1) := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := mem_iUnion₂.mp hu
    obtain ⟨ha, _, hb⟩ := hinterior p (List.mem_toFinset.mp hp)
    exact ⟨(div_pos (by exact_mod_cast ha) hqR).trans_le hu.1,
      by simpa using hu.2.trans ((div_lt_one hqR).mpr (by exact_mod_cast hb)).le⟩
  rw [AddCircle.add_projection_respects_measure 1 0 (arcUnion_isClosed q arcs).measurableSet]
  have hpre : QuotientAddGroup.mk ⁻¹' arcUnion q arcs ∩ Ioc (0 : ℝ) (0+1) = K := by
    ext u
    constructor
    · rintro ⟨⟨v, hv, he⟩, hu⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hsub hv) hu).mp he ▸ hv
    · intro hu
      exact ⟨⟨u, hu, rfl⟩, hsub hu⟩
  rw [hpre]
  let halfOpen (p : ℕ × ℕ) : Set ℝ := Ico ((p.1 : ℝ) / q) ((p.2 : ℝ) / q)
  have hae : (⋃ p ∈ arcs.toFinset, halfOpen p) =ᵐ[(volume : Measure ℝ)] K := by
    exact Filter.EventuallyEqSet.countable_iUnion (fun p =>
      Filter.EventuallyEqSet.countable_iUnion (fun _ : p ∈ arcs.toFinset => Ico_ae_eq_Icc))
  rw [← measure_congr hae, measure_biUnion_finset (f := halfOpen) _
    (fun _ _ => measurableSet_Ico)]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.volume_Ico]
    congr 1
    ring
  · intro p hp r hr hpr
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rcases hdisjoint p (List.mem_toFinset.mp hp) r (List.mem_toFinset.mp hr) hpr with h | h
    · have h' : (p.2 : ℝ) / q ≤ r.1 / q :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hqR.le
      exact (not_lt_of_ge (h'.trans ht'.1)) ht.2
    · have h' : (r.2 : ℝ) / q ≤ p.1 / q :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) hqR.le
      exact (not_lt_of_ge (h'.trans ht.1)) ht'.2

/-- Integer-length form of the exact arc-union measure formula. -/
theorem volume_arcUnion_eq_length {q : ℕ} {arcs : List (ℕ × ℕ)} (hq : 0 < q)
    (hi : ∀ p ∈ arcs, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < q)
    (hd : ∀ p ∈ arcs, ∀ r ∈ arcs, p ≠ r → p.2 ≤ r.1 ∨ r.2 ≤ p.1) :
    volume (arcUnion q arcs) =
      ENNReal.ofReal ((∑ p ∈ arcs.toFinset, (p.2 - p.1) : ℕ) / (q : ℝ)) := by
  rw [volume_arcUnion hq hi hd, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    rw [← Finset.sum_div]
    congr 1
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (hi p (List.mem_toFinset.mp hp)).2.1]
  · intro p hp
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast
      (hi p (List.mem_toFinset.mp hp)).2.1)) (Nat.cast_nonneg q)

set_option maxRecDepth 4096 in
/-- Appendix A.1: the exact measure, strictly below one third. -/
theorem smallCircle_measure : volume smallCircle = (23873 / 73728 : ℝ≥0∞) := by
  rw [smallCircle, volume_arcUnion_eq_length (by decide)
    (show ∀ p ∈ smallArcs, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 73728 by decide)
    (show ∀ p ∈ smallArcs, ∀ r ∈ smallArcs, p ≠ r → p.2 ≤ r.1 ∨ r.2 ≤ p.1 by decide),
    show (∑ p ∈ smallArcs.toFinset, (p.2 - p.1) : ℕ) = 23873 by decide]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div]

/-- Section 4.1: a nonempty closed circle survivor of measure less than one third. -/
theorem exists_circle_survivor_measure_lt_third :
    ∃ B : Set UnitAddCircle, B.Nonempty ∧ IsClosed B ∧
      IsSurvivor (fun x : UnitAddCircle => 2 • x) (fun x => 3 • x) B ∧
      volume B = (23873 / 73728 : ℝ≥0∞) ∧ volume B < 1/3 := by
  refine ⟨smallCircle, ?_, smallCircle_closed_survivor.1,
    smallCircle_closed_survivor.2, smallCircle_measure, ?_⟩
  · by_contra h
    have he : smallCircle = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have := smallCircle_measure
    rw [he, measure_empty] at this
    have := congrArg ENNReal.toReal this
    norm_num [ENNReal.toReal_div] at this
  · rw [smallCircle_measure]
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]

end CircleCertificates
namespace FunctionFieldCertificates

attribute [local instance] Classical.propDecidable

instance ffHaar_probability : IsProbabilityMeasure ffHaar := by
  have he : ffCyl 0 0 = Set.univ := by ext f; simp [ffCyl, ffPrefix]
  refine ⟨?_⟩
  rw [← he, ffHaar_ffCyl (by decide)]
  norm_num

/-- The union of all depth-`n` cylinders meeting `B` (Section 4.2). -/
def prefixHull (B : Set FFSeries) (n : ℕ) : Set FFSeries :=
  {f | ∃ g ∈ B, ffPrefix n f = ffPrefix n g}

theorem subset_prefixHull (B : Set FFSeries) (n : ℕ) : B ⊆ prefixHull B n :=
  fun f hf => ⟨f, hf, rfl⟩

theorem continuous_ffPrefix (n : ℕ) : Continuous (ffPrefix n) := by
  unfold ffPrefix
  apply continuous_finsetSum
  intro i _
  exact ((continuous_of_discreteTopology : Continuous (fun z : ZMod 2 => z.val)).comp
    (continuous_apply i)).mul continuous_const

theorem ffCyl_isClopen (n v : ℕ) : IsClopen (ffCyl n v) :=
  (isClopen_discrete {v}).preimage (continuous_ffPrefix n)

theorem prefixHull_eq_union (B : Set FFSeries) (n : ℕ) :
    prefixHull B n = ⋃ v ∈ (Finset.range (2^n)).filter
      (fun v => (B ∩ ffCyl n v).Nonempty), ffCyl n v := by
  classical
  ext f
  constructor
  · rintro ⟨g, hg, hfg⟩
    exact mem_iUnion₂.mpr ⟨ffPrefix n g, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ffPrefix_lt n g), ⟨g, hg, rfl⟩⟩, hfg⟩
  · intro h
    obtain ⟨v, hv, hfv⟩ := mem_iUnion₂.mp h
    obtain ⟨g, hgB, hgv⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨g, hgB, hfv.trans hgv.symm⟩

/-- Section 4.2: every prefix hull is clopen. -/
theorem prefixHull_isClopen (B : Set FFSeries) (n : ℕ) : IsClopen (prefixHull B n) := by
  classical
  rw [prefixHull_eq_union]
  exact isClopen_biUnion_finset fun v _ => ffCyl_isClopen n v

/-- Section 4.2: prefix hulls decrease with depth. -/
theorem prefixHull_antitone (B : Set FFSeries) : Antitone (prefixHull B) := by
  intro n m hnm f hf
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg, (ffPrefix_eq_iff n f g).mpr fun i hi =>
    (ffPrefix_eq_iff m f g).mp hfg i (hi.trans_le hnm)⟩

/-- Section 4.2: truncation to a prefix hull preserves the survivor rule. -/
theorem prefixHull_survivor {B : Set FFSeries} (hB : IsSurvivor D_ff E_ff B) (n : ℕ) :
    IsSurvivor D_ff E_ff (prefixHull B n) := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := hf
  have hfg' := (ffPrefix_eq_iff n (D_ff f) g).mp hfg
  let x := ffLift (f 0) g
  have hxD : D_ff x = g := D_ff_ffLift _ _
  have hxx (i : ℕ) (hi : i ≤ n) : f i = x i := by
    cases i with
    | zero => rfl
    | succ i => exact hfg' i (by omega)
  rcases hB (show D_ff x ∈ B by rw [hxD]; exact hg) with hx | hx
  · left
    exact ⟨x, hx, (ffPrefix_eq_iff n f x).mpr fun i hi => hxx i hi.le⟩
  · right
    refine ⟨E_ff x, hx, (ffPrefix_eq_iff n (E_ff f) (E_ff x)).mpr ?_⟩
    intro i hi
    change f i + f (i+1) = x i + x (i+1)
    rw [hxx i hi.le, hxx (i+1) (by omega)]

/-- Section 4.2: the prefix hulls of a closed set intersect to precisely that set. -/
theorem iInter_prefixHull {B : Set FFSeries} (hB : IsClosed B) :
    (⋂ n, prefixHull B n) = B := by
  apply subset_antisymm
  · intro f hf
    rw [← hB.closure_eq, _root_.mem_closure_iff]
    intro U hU hfU
    obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hU f hfU
    let n := I.sup id + 1
    obtain ⟨g, hg, hfg⟩ := mem_iInter.mp hf n
    refine ⟨g, hsub ?_, hg⟩
    intro i hi
    have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [← (ffPrefix_eq_iff n f g).mp hfg i hin]
    exact (hV i hi).2
  · exact subset_iInter fun n => subset_prefixHull B n

/-- Section 4.2: a prefix hull has measure `2⁻ⁿ Nₙ(B)`. -/
theorem prefixHull_measure (B : Set FFSeries) (n : ℕ) :
    ffHaar (prefixHull B n) = (ffCellCount B n : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹ := by
  classical
  let V := (Finset.range (2^n)).filter (fun v => (B ∩ ffCyl n v).Nonempty)
  have hdisj : Set.PairwiseDisjoint (V : Set ℕ) (ffCyl n) := by
    intro v _ w _ hvw
    exact Set.disjoint_left.mpr fun _ hf hg => hvw (hf.symm.trans hg)
  have hcard : V.card = ffCellCount B n := by
    unfold ffCellCount
    apply Finset.card_bij (fun v hv => (⟨v, Finset.mem_range.mp
      (Finset.mem_filter.mp hv).1⟩ : Fin (2^n)))
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v hv w hw he
      exact congrArg Fin.val he
    · intro v hv
      exact ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt,
        (Finset.mem_filter.mp hv).2⟩, rfl⟩
  rw [prefixHull_eq_union, measure_biUnion_finset hdisj (fun v _ => ffCyl_measurable n v)]
  calc (∑ v ∈ V, ffHaar (ffCyl n v)) = ∑ _v ∈ V, ((2 : ℝ≥0∞)^n)⁻¹ := by
        apply Finset.sum_congr rfl
        intro v hv
        exact ffHaar_ffCyl (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Section 4.2: the measures of the decreasing prefix hulls converge to `ffHaar B`. -/
theorem prefixHull_measure_tendsto {B : Set FFSeries} (hB : IsClosed B) :
    Tendsto (fun n => ffHaar (prefixHull B n)) atTop (𝓝 (ffHaar B)) := by
  simpa only [Function.comp_def, iInter_prefixHull hB] using tendsto_measure_iInter_atTop (μ := ffHaar)
    (fun n => (prefixHull_isClopen B n).isClosed.measurableSet.nullMeasurableSet)
    (prefixHull_antitone B) ⟨0, measure_ne_top _ _⟩

/-- The finite-choice intersection step also works for any nested compact survivors. -/
theorem nested_survivor_intersection {K : ℕ → Set FFSeries}
    (hK : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty)
    (hmono : Antitone K) (hs : ∀ n, IsSurvivor D_ff E_ff (K n)) :
    (⋂ n, K n).Nonempty ∧ IsCompact (⋂ n, K n) ∧
      IsSurvivor D_ff E_ff (⋂ n, K n) := by
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => hmono (Nat.le_succ n)) hne (hK 0) (fun n => (hK n).isClosed),
    (hK 0).of_isClosed_subset (isClosed_iInter fun n => (hK n).isClosed)
      (iInter_subset K 0), ?_⟩
  intro x hx
  by_cases h : x ∈ ⋂ n, K n
  · exact Or.inl h
  · right
    obtain ⟨n, hn⟩ : ∃ n, x ∉ K n := by simpa only [mem_iInter, not_forall] using h
    exact mem_iInter.mpr fun m => hmono (le_max_left m n)
      ((hs (max m n) (mem_iInter.mp hx _)).resolve_left
        fun h => hn (hmono (le_max_right m n) h))

/-- Section 4.2: null closed survivors are equivalent to nested clopen survivors
whose measures tend to zero. -/
theorem null_survivor_iff_nested_clopen :
    (∃ B : Set FFSeries, B.Nonempty ∧ IsClosed B ∧ IsSurvivor D_ff E_ff B ∧ ffHaar B = 0) ↔
    ∃ K : ℕ → Set FFSeries, (∀ n, (K n).Nonempty ∧ IsClopen (K n) ∧
      IsSurvivor D_ff E_ff (K n)) ∧ Antitone K ∧
      Tendsto (fun n => ffHaar (K n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨B, hne, hc, hs, hz⟩
    exact ⟨prefixHull B, fun n => ⟨hne.mono (subset_prefixHull B n),
      prefixHull_isClopen B n, prefixHull_survivor hs n⟩, prefixHull_antitone B,
      hz ▸ prefixHull_measure_tendsto hc⟩
  · rintro ⟨K, hK, hm, ht⟩
    obtain ⟨hne, hc, hs⟩ := nested_survivor_intersection
      (fun n => (hK n).2.1.isClosed.isCompact) (fun n => (hK n).1) hm (fun n => (hK n).2.2)
    refine ⟨⋂ n, K n, hne, hc.isClosed, hs, ?_⟩
    exact tendsto_nhds_unique
      (tendsto_measure_iInter_atTop (μ := ffHaar) (fun n => (hK n).2.1.isClosed.measurableSet.nullMeasurableSet)
        hm ⟨0, measure_ne_top _ _⟩) ht

/-- The smallest number of occupied depth-`n` prefixes among survivors. -/
noncomputable def minimumPrefixCount (n : ℕ) : ℕ :=
  sInf ({k : ℕ | ∃ B : Set FFSeries, B.Nonempty ∧ IsSurvivor D_ff E_ff B ∧ ffCellCount B n = k})

/-- The depth-`n` minimum probability from Section 4.2. -/
noncomputable def depthMinimum (n : ℕ) : ℝ≥0∞ :=
  (minimumPrefixCount n : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹

/-- The infimum over all nonempty closed survivors. -/
noncomputable def closedSurvivorInfimum : ℝ≥0∞ :=
  sInf {r | ∃ B : Set FFSeries, B.Nonempty ∧ IsClosed B ∧
    IsSurvivor D_ff E_ff B ∧ ffHaar B = r}

private theorem prefixCountValues_nonempty (n : ℕ) :
    {k | ∃ B : Set FFSeries, B.Nonempty ∧ IsSurvivor D_ff E_ff B ∧
      ffCellCount B n = k}.Nonempty :=
  ⟨ffCellCount Set.univ n, Set.univ, Set.univ_nonempty, fun _ _ => Or.inl trivial, rfl⟩

/-- Section 4.2: each finite-depth minimum is attained by a clopen survivor. -/
theorem depthMinimum_attained (n : ℕ) :
    ∃ K : Set FFSeries, K.Nonempty ∧ IsClopen K ∧ IsSurvivor D_ff E_ff K ∧
      (∃ B : Set FFSeries, K = prefixHull B n) ∧ ffHaar K = depthMinimum n := by
  obtain ⟨B, hne, hs, he⟩ := Nat.sInf_mem (prefixCountValues_nonempty n)
  refine ⟨prefixHull B n, hne.mono (subset_prefixHull B n), prefixHull_isClopen B n,
    prefixHull_survivor hs n, ⟨B,rfl⟩, ?_⟩
  rw [prefixHull_measure, he]
  rfl

private theorem depthMinimum_le_hull {B : Set FFSeries} (hne : B.Nonempty)
    (hs : IsSurvivor D_ff E_ff B) (n : ℕ) : depthMinimum n ≤ ffHaar (prefixHull B n) := by
  have hc : minimumPrefixCount n ≤ ffCellCount B n :=
    Nat.sInf_le (show ∃ C : Set FFSeries, C.Nonempty ∧ IsSurvivor D_ff E_ff C ∧
      ffCellCount C n = ffCellCount B n from ⟨B,hne,hs,rfl⟩)
  rw [prefixHull_measure]
  unfold depthMinimum
  gcongr

/-- Prefix hulls have the same occupied prefixes as the original set. -/
theorem prefixHull_idem (B : Set FFSeries) (n : ℕ) :
    prefixHull (prefixHull B n) n = prefixHull B n := by
  apply subset_antisymm
  · rintro f ⟨g, ⟨h, hh, hgh⟩, hfg⟩
    exact ⟨h,hh,hfg.trans hgh⟩
  · exact subset_prefixHull _ _

/-- Section 4.2: the finite-depth minimum measures are decreasing. -/
theorem depthMinimum_antitone : Antitone depthMinimum := by
  intro n m hnm
  obtain ⟨K,hne,hc,hs,⟨B,rfl⟩,he⟩ := depthMinimum_attained n
  calc depthMinimum m ≤ ffHaar (prefixHull (prefixHull B n) m) :=
        depthMinimum_le_hull hne hs m
    _ ≤ ffHaar (prefixHull (prefixHull B n) n) :=
        measure_mono (prefixHull_antitone _ hnm)
    _ = depthMinimum n := by rw [prefixHull_idem]; exact he

/-- Section 4.2: the limit of the finite problems equals the closed-survivor infimum. -/
theorem iInf_depthMinimum : (⨅ n, depthMinimum n) = closedSurvivorInfimum := by
  apply le_antisymm
  · apply le_sInf
    rintro r ⟨B,hne,hc,hs,rfl⟩
    have hle : ∀ n, (⨅ m, depthMinimum m) ≤ ffHaar (prefixHull B n) :=
      fun n => (iInf_le _ n).trans (depthMinimum_le_hull hne hs n)
    exact ge_of_tendsto (prefixHull_measure_tendsto hc) (Eventually.of_forall hle)
  · apply le_iInf
    intro n
    obtain ⟨K,hne,hc,hs,_,he⟩ := depthMinimum_attained n
    exact sInf_le ⟨K,hne,hc.isClosed,hs,he⟩

/-- Section 4.2: convergence of the minimum clopen survivor measures. -/
theorem depthMinimum_tendsto :
    Tendsto depthMinimum atTop (𝓝 closedSurvivorInfimum) := by
  rw [← iInf_depthMinimum]
  exact tendsto_atTop_iInf depthMinimum_antitone

/-- Balanced Boolean check over a dyadic block, so large certificates do not
require recursion proportional to the number of prefixes. -/
def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | n+1, a => checkBlock f n a && checkBlock f n (a + 2^n)

theorem checkBlock_sound {f : ℕ → Bool} {n a : ℕ} (h : checkBlock f n a = true) :
    ∀ v, a ≤ v → v < a + 2^n → f v = true := by
  induction n generalizing a with
  | zero =>
    intro v h1 h2
    have : v = a := by simpa only [pow_zero] using (show v = a by omega)
    subst v
    exact h
  | succ n ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    intro v hlo hhi
    by_cases hv : v < a + 2^n
    · exact ih h.1 v hlo hv
    · apply ih h.2 v (by omega)
      rw [pow_succ] at hhi
      omega

/-- The Boolean feasibility predicate in Appendix A.2, using a bit mask. -/
def feasibleMask (n mask : ℕ) : Bool :=
  checkBlock (fun y => !(mask.testBit y) ||
    ((mask.testBit (ffChoiceNat n y false false) || mask.testBit (ffChoiceNat n y false true)) &&
     (mask.testBit (ffChoiceNat n y true false) || mask.testBit (ffChoiceNat n y true true)))) n 0

/-- A cylinder union specified by a bit mask. -/
def maskSet (n mask : ℕ) : Set FFSeries := {f | mask.testBit (ffPrefix n f) = true}

/-- Soundness of finite feasibility for actual infinite power series. -/
theorem feasibleMask_survivor {n mask : ℕ} (hn : 1 ≤ n) (hc : feasibleMask n mask = true) :
    IsSurvivor D_ff E_ff (maskSet n mask) := by
  intro f hf
  have h := checkBlock_sound hc (ffPrefix n (D_ff f)) (Nat.zero_le _) (by
    simpa using ffPrefix_lt n (D_ff f))
  have hf' : mask.testBit (ffPrefix n (D_ff f)) = true := hf
  simp only [hf', Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h
  have hstep (a r : Bool) : ffStep a r (D_ff f) = if r then E_ff (ffLift (if a then 1 else 0) (D_ff f))
      else ffLift (if a then 1 else 0) (D_ff f) := rfl
  have hraw : ffLift (f 0) (D_ff f) = f := by ext i; cases i <;> rfl
  have huse (a : Bool) (ha : (if a then 1 else 0 : ZMod 2) = f 0)
      (h : mask.testBit (ffChoiceNat n (ffPrefix n (D_ff f)) a false) = true ∨
        mask.testBit (ffChoiceNat n (ffPrefix n (D_ff f)) a true) = true) :
      f ∈ maskSet n mask ∨ E_ff f ∈ maskSet n mask := by
    have hd : ffStep a false (D_ff f) = f := by simp only [hstep, Bool.false_eq_true, ↓reduceIte, ha, hraw]
    have he : ffStep a true (D_ff f) = E_ff f := by simp only [hstep, ↓reduceIte, ha, hraw]
    change mask.testBit (ffPrefix n f) = true ∨ mask.testBit (ffPrefix n (E_ff f)) = true
    simpa only [← ffPrefix_ffStep hn, hd, he] using h
  have hf01 : f 0 = 0 ∨ f 0 = 1 := by
    have hv := (f 0).val_lt
    rcases (show (f 0).val = 0 ∨ (f 0).val = 1 by omega) with h | h
    · left; exact ZMod.val_injective 2 (by simpa using h)
    · right; exact ZMod.val_injective 2 (by change (f 0).val = 1; exact h)
  rcases hf01 with hf0 | hf0
  · exact huse false (by simpa using hf0.symm) h.1
  · exact huse true (by simpa using hf0.symm) h.2

theorem maskSet_isClopen (n mask : ℕ) : IsClopen (maskSet n mask) :=
  (isClopen_discrete {true}).preimage
    ((continuous_of_discreteTopology : Continuous (fun v : ℕ => mask.testBit v)).comp
      (continuous_ffPrefix n))

/-- Count the occupied prefixes in a dyadic block. -/
def countBlock (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if mask.testBit a then 1 else 0
  | n+1, a => countBlock mask n a + countBlock mask n (a + 2^n)

/-- Balanced bit counting agrees with the cardinality of the finite prefix set. -/
theorem countBlock_eq_card (mask n a : ℕ) :
    countBlock mask n a = ((Finset.Ico a (a+2^n)).filter
      (fun v => mask.testBit v = true)).card := by
  induction n generalizing a with
  | zero =>
    simp only [countBlock, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    split_ifs <;> simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + 2^(n+1)) =
        Finset.Ico a (a + 2^n) ∪ Finset.Ico (a+2^n) (a+2^n+2^n) := by
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      congr 1
      rw [pow_succ]
      omega
    rw [countBlock, ih, ih, hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive ..)

/-- Exact measure of a cylinder union represented by a mask. -/
theorem maskSet_measure (n mask : ℕ) :
    ffHaar (maskSet n mask) = (countBlock mask n 0 : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹ := by
  let V := (Finset.range (2^n)).filter (fun v => mask.testBit v = true)
  have heq : maskSet n mask = ⋃ v ∈ V, ffCyl n v := by
    ext f
    constructor
    · intro hf
      exact mem_iUnion₂.mpr ⟨ffPrefix n f,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ffPrefix_lt n f), hf⟩, rfl⟩
    · intro hf
      obtain ⟨v, hv, hfv⟩ := mem_iUnion₂.mp hf
      change mask.testBit (ffPrefix n f) = true
      rw [hfv]
      exact (Finset.mem_filter.mp hv).2
  have hd : Set.PairwiseDisjoint (V : Set ℕ) (ffCyl n) := by
    intro v _ w _ hne
    exact Set.disjoint_left.mpr fun _ hv hw => hne (hv.symm.trans hw)
  rw [heq, measure_biUnion_finset hd (fun v _ => ffCyl_measurable n v)]
  calc (∑ v ∈ V, ffHaar (ffCyl n v)) = ∑ _v ∈ V, ((2 : ℝ≥0∞)^n)⁻¹ := by
        apply Finset.sum_congr rfl
        intro v hv
        exact ffHaar_ffCyl (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, countBlock_eq_card]
      simp only [Nat.zero_add, Nat.Ico_zero_eq_range, V]

/-- Balanced bitwise union. -/
def orBlock (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | n+1, a => orBlock f n a ||| orBlock f n (a+2^n)

/-- The exact finite forward-core operation in Appendix A.2. -/
def finiteCoreMask (n mask : ℕ) : ℕ :=
  orBlock (fun y => if mask.testBit y then
    let branch (a : Bool) :=
      let x := ffChoiceNat n y a false
      let e := ffChoiceNat n y a true
      (if mask.testBit x then 1 <<< ((if a then 2^n else 0) + y) else 0) |||
      (if mask.testBit e then (1 <<< (2*e)) ||| (1 <<< (2*e+1)) else 0)
    branch false ||| branch true
  else 0) n 0

theorem orBlock_testBit (f : ℕ → ℕ) (n a v : ℕ) :
    (orBlock f n a).testBit v = true ↔
      ∃ y, a ≤ y ∧ y < a+2^n ∧ (f y).testBit v = true := by
  induction n generalizing a with
  | zero =>
    simp only [orBlock, pow_zero]
    constructor
    · intro h; exact ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨y,h1,h2,h⟩
      have he : y = a := by omega
      exact he ▸ h
  | succ n ih =>
    simp only [orBlock, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨y,h1,h2,h⟩ | ⟨y,h1,h2,h⟩)
      · exact ⟨y,h1,by rw [pow_succ]; omega,h⟩
      · exact ⟨y,by omega,by rw [pow_succ]; omega,h⟩
    · rintro ⟨y,h1,h2,h⟩
      by_cases hy : y < a+2^n
      · exact Or.inl ⟨y,h1,hy,h⟩
      · exact Or.inr ⟨y,by omega,by rw [pow_succ] at h2; omega,h⟩

private theorem one_shift_testBit (a v : ℕ) :
    (1 <<< a).testBit v = true ↔ v = a := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

/-- The mask operation enumerates precisely the legal direct and repaired prefixes. -/
theorem finiteCoreMask_testBit (n mask v : ℕ) :
    (finiteCoreMask n mask).testBit v = true ↔
    ∃ y, y < 2^n ∧ mask.testBit y = true ∧ ∃ a : Bool,
      (mask.testBit (ffChoiceNat n y a false) = true ∧
        v = (if a then 2^n else 0)+y) ∨
      (mask.testBit (ffChoiceNat n y a true) = true ∧
        (v = 2*(ffChoiceNat n y a true) ∨ v = 2*(ffChoiceNat n y a true)+1)) := by
  rw [finiteCoreMask, orBlock_testBit]
  simp only [Nat.zero_le, zero_add, true_and]
  apply exists_congr
  intro y
  by_cases hy : mask.testBit y = true
  · simp only [hy, ↓reduceIte, true_and]
    have hbranch (a : Bool) :
        ((if mask.testBit (ffChoiceNat n y a false) then
            1 <<< ((if a then 2^n else 0)+y) else 0) |||
         (if mask.testBit (ffChoiceNat n y a true) then
            (1 <<< (2*ffChoiceNat n y a true)) |||
              (1 <<< (2*ffChoiceNat n y a true+1)) else 0)).testBit v = true ↔
        (mask.testBit (ffChoiceNat n y a false) = true ∧ v = (if a then 2^n else 0)+y) ∨
        (mask.testBit (ffChoiceNat n y a true) = true ∧
          (v = 2*ffChoiceNat n y a true ∨ v = 2*ffChoiceNat n y a true+1)) := by
      cases h1 : mask.testBit (ffChoiceNat n y a false) <;>
        cases h2 : mask.testBit (ffChoiceNat n y a true) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or,
          Bool.or_eq_true, one_shift_testBit, Nat.zero_testBit,
          false_and, true_and, false_or, or_false]
    simp only [Bool.exists_bool]
    simpa only [Nat.testBit_or, Bool.or_eq_true, ↓reduceIte] using
      and_congr_right' (or_congr (hbranch false) (hbranch true))
  · simp [hy]

/-- Invert a repaired step, coefficient by coefficient. -/
def repairInverse (a : ZMod 2) (f : FFSeries) : FFSeries
  | 0 => f 0 - a
  | i+1 => f (i+1) - repairInverse a f i

theorem ffStep_repair_surjective (a : Bool) : Function.Surjective (ffStep a true) := by
  intro f
  refine ⟨repairInverse (if a then 1 else 0) f, ?_⟩
  ext i
  cases i with
  | zero => change (if a then 1 else 0) + (f 0 - (if a then 1 else 0)) = f 0; abel
  | succ i =>
    change repairInverse _ f i + (f (i+1) - repairInverse _ f i) = f (i+1)
    abel

theorem ffStep_repair_prefix_injective (n : ℕ) (a : Bool) {f g : FFSeries}
    (h : ffPrefix n (ffStep a true f) = ffPrefix n (ffStep a true g)) :
    ffPrefix n f = ffPrefix n g := by
  apply (ffPrefix_eq_iff n f g).mpr
  have h' := (ffPrefix_eq_iff n _ _).mp h
  intro i hi
  induction i with
  | zero =>
    have he := h' 0 hi
    change (if a then 1 else 0 : ZMod 2) + f 0 = (if a then 1 else 0) + g 0 at he
    exact add_left_cancel he
  | succ i ih =>
    have he := h' (i+1) hi
    change f i + f (i+1) = g i + g (i+1) at he
    rw [ih (by omega)] at he
    exact add_left_cancel he

/-- A repaired prefix represents the entire corresponding cylinder. -/
theorem repaired_cylinder_onto {n y : ℕ} (hn : 1 ≤ n) (hy : y < 2^n) (a : Bool)
    {f : FFSeries} (hf : ffPrefix n f = ffChoiceNat n y a true) :
    ∃ g : FFSeries, ffPrefix n g = y ∧ ffStep a true g = f := by
  obtain ⟨g,hg⟩ := ffStep_repair_surjective a f
  refine ⟨g, ?_, hg⟩
  have he : ffPrefix n (ffStep a true g) = ffPrefix n (ffStep a true (ffJoin n y 0)) := by
    rw [hg, ffPrefix_ffStep hn, ffPrefix_ffJoin hy, hf]
  exact (ffStep_repair_prefix_injective n a he).trans (ffPrefix_ffJoin hy 0)

private theorem ffStep_mem_core {n mask : ℕ} (a r : Bool) {g : FFSeries}
    (hg : g ∈ maskSet n mask) (hf : ffStep a r g ∈ maskSet n mask) :
    ffStep a r g ∈ forwardCore D_ff E_ff (maskSet n mask) := by
  refine ⟨hf, ?_⟩
  cases r with
  | false => exact Or.inl (by simpa only [ffStep, Bool.false_eq_true, ↓reduceIte, D_ff_ffLift] using hg)
  | true =>
    exact Or.inr ⟨g,hg,by simp only [ffStep, ↓reduceIte, D_ff_comm_E_ff, D_ff_ffLift]⟩

/-- Every prefix emitted by the finite core check represents genuine legal children. -/
theorem finiteCoreMask_subset_forwardCore {n mask : ℕ} (hn : 1 ≤ n) :
    maskSet (n+1) (finiteCoreMask n mask) ⊆ forwardCore D_ff E_ff (maskSet n mask) := by
  intro f hf
  obtain ⟨y,hy,hyM,a,h | h⟩ := (finiteCoreMask_testBit n mask (ffPrefix (n+1) f)).mp hf
  · have hbits : ffPrefix n (D_ff f) = y ∧
        (f 0).val = if a then 1 else 0 := by
      rw [ffPrefix_succ] at h
      have ht := ffPrefix_lt n (D_ff f)
      have hv := (f 0).val_lt
      rcases (show (f 0).val = 0 ∨ (f 0).val = 1 by omega) with hv0 | hv0 <;>
        cases a <;> simp only [hv0, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add] at h ⊢ <;> constructor <;> first | trivial | omega
    have ha : (if a then 1 else 0 : ZMod 2) = f 0 := by
      apply ZMod.val_injective 2
      cases a
      · change 0 = (f 0).val; exact hbits.2.symm
      · change 1 = (f 0).val; exact hbits.2.symm
    have he : ffStep a false (D_ff f) = f := by
      ext i
      cases i with
      | zero => exact ha
      | succ i => rfl
    have hfm : f ∈ maskSet n mask := by
      change mask.testBit (ffPrefix n f) = true
      rw [← he, ffPrefix_ffStep hn, hbits.1]
      exact h.1
    rw [← he] at hfm ⊢
    exact ffStep_mem_core a false (by change mask.testBit (ffPrefix n (D_ff f)) = true; rw [hbits.1]; exact hyM) hfm
  · have hfpre : ffPrefix n f = ffChoiceNat n y a true := by
      have he := ffPrefix_shiftRight n 1 f
      rw [Nat.shiftRight_eq_div_pow] at he
      norm_num only [pow_one] at he
      rcases h.2 with h2 | h2 <;> rw [h2] at he <;> omega
    obtain ⟨g,hgy,hgf⟩ := repaired_cylinder_onto hn hy a hfpre
    have hgm : g ∈ maskSet n mask := by change mask.testBit (ffPrefix n g) = true; rw [hgy]; exact hyM
    have hfm : f ∈ maskSet n mask := by change mask.testBit (ffPrefix n f) = true; rw [hfpre]; exact h.1
    rw [← hgf] at hfm ⊢
    exact ffStep_mem_core a true hgm hfm

private theorem exists_bool_bit (z : ZMod 2) : ∃ a : Bool, (if a then 1 else 0 : ZMod 2) = z := by
  fin_cases z
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

/-- Every genuine legal child is emitted by the finite prefix operation. -/
theorem forwardCore_subset_finiteCoreMask {n mask : ℕ} (hn : 1 ≤ n) :
    forwardCore D_ff E_ff (maskSet n mask) ⊆ maskSet (n+1) (finiteCoreMask n mask) := by
  intro f hf
  apply (finiteCoreMask_testBit n mask (ffPrefix (n+1) f)).mpr
  rcases hf.2 with hd | ⟨g,hg,he⟩
  · obtain ⟨a,ha⟩ := exists_bool_bit (f 0)
    have hstep : ffStep a false (D_ff f) = f := by
      ext i
      cases i with
      | zero => exact ha
      | succ i => rfl
    refine ⟨ffPrefix n (D_ff f), ffPrefix_lt _ _, hd, a, Or.inl ⟨?_, ?_⟩⟩
    · rw [← ffPrefix_ffStep hn, hstep]; exact hf.1
    · rw [ffPrefix_succ]
      have hva : (f 0).val = if a then 1 else 0 := by rw [← ha]; cases a <;> rfl
      rw [hva]
      cases a <;> simp
  · obtain ⟨a,ha⟩ := exists_bool_bit (f 0 - g 0)
    have hstep : ffStep a true g = f := by
      ext i
      cases i with
      | zero => change (if a then 1 else 0 : ZMod 2) + g 0 = f 0; rw [ha]; abel
      | succ i => exact congrFun he i
    refine ⟨ffPrefix n g, ffPrefix_lt _ _, hg, a, Or.inr ⟨?_, ?_⟩⟩
    · rw [← ffPrefix_ffStep hn, hstep]; exact hf.1
    · rw [← ffPrefix_ffStep hn, hstep]
      have hdiv := ffPrefix_shiftRight n 1 f
      rw [Nat.shiftRight_eq_div_pow] at hdiv
      norm_num only [pow_one] at hdiv
      omega

/-- Appendix A.2's finite operation agrees with the actual forward core. -/
theorem finiteCoreMask_eq_forwardCore {n mask : ℕ} (hn : 1 ≤ n) :
    maskSet (n+1) (finiteCoreMask n mask) = forwardCore D_ff E_ff (maskSet n mask) :=
  subset_antisymm (finiteCoreMask_subset_forwardCore hn) (forwardCore_subset_finiteCoreMask hn)

/-- Check that a mask at the next depth represents the identical cylinder union. -/
def checkRefinement (n mask next : ℕ) : Bool :=
  checkBlock (fun v => next.testBit v == mask.testBit (v/2)) (n+1) 0

theorem checkRefinement_sound {n mask next : ℕ} (h : checkRefinement n mask next = true) :
    maskSet (n+1) next = maskSet n mask := by
  ext f
  have he := checkBlock_sound h (ffPrefix (n+1) f) (Nat.zero_le _)
    (by simpa using ffPrefix_lt (n+1) f)
  have hd := ffPrefix_shiftRight n 1 f
  rw [Nat.shiftRight_eq_div_pow] at hd
  norm_num only [pow_one] at hd
  change (next.testBit (ffPrefix (n+1) f) = true) ↔ _
  rw [beq_iff_eq] at he
  rw [he, hd]
  rfl


/-- Appendix A.2: the literal depth-12 input mask, in the manuscript bit order. -/
def inputMask : ℕ := 0x00000000f0f0f00000ff00ff00ff97000000030000003f300000306c803f800000000000000e00000428000000cf0f00000000000f00cff0f00000fc813100000000c0000000000000f000fc0000170000f003f0000000000c00f0fc87fe80000000f0c0000000000ef2000000f7ff0000ffff00ff008ff0f6ff038c800000000000004000f0f0100000000000030700000003000000ff7000000040833f8000008000e0ff0e0020000000000ff00f0000ff0000ff00fff0383cf0fc83030000000084c0000000000f0000f000000000000cf30400000c000000f07c17fe000000200000000c000000f000000003ff0000cfff00ff00fff0300f1f0f0020000000000400f0f8f00000ff00ff00f317000000000000000f300000304c833e8400000000000c0e00000030000020cf3f00000000000f00f0f0f0000ffc832100000000c0c000000010003000fc0000170000f00ff000000000f400f07f87ff0100000000000000000002f2000000c3ff0000fffc000000b3f0fc0f0f0c820000000000000031c03d40000000f400f317000000ff000000ff7000000000030f0000000000e00c0e0030000000000ff00f0000ff0000ff00fff0033cfcfc8003000000008c800000000000b000f00000000000003300000014200000f00cd7fe000000000000040c00000050000000c2ff0000ffff00ff00fff0f00f0f0f00000000

/-- Occupied prefixes after pruning to depth 13. -/
def mask13 : ℕ := 0xff00ff00ff0000000000ffff0000ffff0000ff6f833f000000000000000f0000000000000fff0f00000000000f003cf0c0000fff800000000000000000000000000000fc0000000000300cc0000000000000f0ff00ff0000000000000000000000ff0000f0ffff00ff0000000000fff0c0030f030000000000000000f000000000000000000000000000ff000000ff7000000000033f00000000ff00000fff00000000000000000000f00000ff00fff0c03ffffc8000000000000000ff00f000000000000000000000fcff04000000000000ff3fd7ff00000000ffffffff0000ffff0000c0ffff00ff3cffff000fc0f0c00000000000000000000000000030000000ff00ff00030000000000000000000000000f003f000000000000000f000000000000ffff3f000000000000003000c00f0fff800000000000c0000000fc00ffff00fc00000400000000000000000000ffff0000ff00000000ffff00000000ffff0000ffffff000fc00ff0ff00fff0c00f000f0000000000000000c030f000000000000000000000ff00000000ff000000000000000000000000e0ff0f00300000000000f0000000000000ff003ff0033ffffc0000000000000c0000000000000000f0000000000000ff00000000000000000fd7ff00000000f0ffffff0000ffff0000ffffff000f0000ff03ff00ff00000c00000000000000000000300000ff00ffc0ff0000000000ffff0000ffff0000ff0f033f000000000000000000000000000000ff0f00000000000f0030f0c00f0ffc80300000000000000000000000f000fc0000000000000f00000000000c00f0ff07ff0000000000000000000000ff0000ff00ff00ff00000000fffff0c00f0c030000000000000000f000f000000000000000030000000f000000ff7000000000033f00000000ff0000ffff000000000000000000ff300000ff003fffc03fffff0003000000000000000000000000000000000000000cff04000000000000f00fd7ff00000000fffffff0000000000000cf0fff00fff000ff00ff00f0c00c00000000000000000000000000000f03f0000ff31000000000000000ff300000ff0f033f000000000000ffff000000000000ffff3f000000000000000000000f00ff00000000000000000000fc0000f000fc00000700000000000000000000ffff0000ff00000000ffff00000000ffff0000ffffff00000f0ff0fff0fff0c000000f0000000000000000c0f0c00000000000000000000000cf000000ff000000000000000000000000000f0f00000000000003300c0000000000ff0000f0f33ffffc000000000000000000000000003000f00000000000003300000000000000f00cd7ff00000000ffffffff0000ffff0000ffffff00ff0000ff00ff00ff0000000000000000

/-- Occupied prefixes after pruning to depth 14. -/
def mask14 : ℕ := 0xffff0000ffff0000ffff00000000000000000000ffffffff00000000ffffffff00000000ffff3cffc00f0fff000000000000000000000000000000ff00000000000000000000000000ffffff00ff0000000000000000000000ff00000ff0ff00f000000000ffffffc00000000000000000000000000000000000000000000000000000000000ff70000000000000000000000f0000f0f000000000000000000000000000ff00ffff0000ffff00000000000000000000000000000000000000000000ffff00000000ff00ffffd7ff0000ffff00000000000000000000ffffff00f000000f00ff000f00000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000ffff000000000000ffff3f000000000000000000000f0fff0000000000000000ffff0000000000ffffff0000000000000000000000000000000000000000ff0000000000ffff0000ffffff00f0000ffffffffff0c0000000000000000000000000000000ffff0000ff000000000000000000000000000000000000000000ffe0ffff0030000000000000000000000000ffff0ffff33fffff0000000000000000ffffffffffffffff00000000ffffffff00000000f000ffffd7ff0000ffff0ff0ffffffff000000fff000ff00f00000000000000000000000000000000000000000000000000000000f00000000000000ffff0000ffff0000000f00000000000000000000000000000000000000000000000000ff00000fff000000000000000000000000000000ff000000000000000000000000ffffffff07ff00000000000000000000000000000f000000f00000ff00ffffffc00000000000000000000000f000000000000000fff00000ffffffff0000ff700000000000300000000000000000000000000000000000000000ffffffff00000000ffff0000000000000000ffffffff0000000000000000ffffffff00000000ffffffffd7ff000000fff00000ffff00ffff0000ffffff00f00000ff000000ff00000000000000000000000000000000f0000f00ff000000000000000000000000000000000000000000ffff0000000000000000ffff000000000000000000000000000000000000000000000000fc00ffff00ff0000070000000000000000000000ff00000000000000000000000000ffff00000fffff00000f0ffffffffff000000000000000000000000000f000000000000000000000000000000000ff00000000000000000000000000ffff0000000000000000000000000000000000fff33fffff0000000000000000ff00ffffffffffff00000000ffffffff00000000ffffffffd7ff000000ff00000000ffff000fffff0000ffff0000000000f000000000000000000000000000000000000000000f0000000000ffff0000fffff000ffff00000000000000000000ffffffff00000000ffffffff00000000ffff00ff000f0fff000000000000000000000000000000000000000000000000000000000000ffff00ff0000000000000000000000ff00000f00ff00f00000ff00fffff0c0000f0000000000000000000000000000000000000000000000ff000000ff7000000000000000000000000000ff0000000000000000000000f00000ff00ffff003fffff00000000000000000000000000000000000000000000ffff00000000ffff0000d7ff0000ffff0000000000000000ffffffffff00f00000ff00f0000f00000000000000000000000000000000ff000000ff000000000000000000000000000000000f00000000000000ff000000000000ffff3f000000000000000000000f0fff0000000000000000ffff00000000ffffffff000000000000000000000000000000000000ffff0f0000000000ffff00000ffffffff0000fffffffffff0000000f000000000000000000000000000000000000000000000000000000000000000000000000000000e0ffff0030000000000000000000000000ff0000fff33fffff0000000000000000ffffffffffffff00000000000000000000000000f0ff00ffd7ff0000ffffff000000ffff0000ffff0000ff00f00000f00000000000000000000000000000000000000000000000000000000000ff000fff00000000ffff0f03000000000000000000000000000000ffff0f0000000000ffff00ff000f0fff000000000000000000000000ffffffff000000000000000000000000ffffffff07ff000000000000000000000000000000000000000000ff0000ffff0000000000000000000000000000000000000000fff000000000ff000000ff7000000000003f0000000000000000000000000000000000000000ffffffff00000000ffff0000000000000000ffffffff0000000000000000ffffffff00000000ffffffffd7ff0000000000ff00ffff00ffffff00ffffff00f0000000000000ff00000000000000000000000000000000f000ff00f00000000000000000000000000000000000000000000000f0ff000000000000ffff000000000000000000000000000000000000000000000000000000ff00ff000000000000000000000000000f0f0000f000000000000000000000ffff00000000ff00ff0f0ffffffffff000000000000000000000000000000000000000000000000000000f000000ff000000000000000000000000000f0f0000000000000000000000000000ff0000f0f33fffff0000000000000000ffffffffffffffff00000000ffffffff00000000ffffffffd7ff0000ffff00000000ffff0000ffff0000ffff00000000000000000000000000000000

/-- Occupied prefixes after pruning to depth 15. -/
def mask15 : ℕ := 0xffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff0ff0fffff00000ff00ffffff000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffffffffffff0000ffff00000000000000000000000000000000000000000000ffff0000000000ffff00ffff0000ff000000000000000000fffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff3f00000000000000000000000000000000000000000000ff00000000ff00ff000000000000000000000000000000000000000000000000000000ffff0000ffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000ffff0000fffffffff33fffff00000000ffffffff0000000000000000000000000000000000000000ffffffffffff0000ff000000000000ff0000ffff000000ff0000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000ffffffff07ff000000000000000000000000000000000000000000ff00ffffff00000000000000000000000000000000ffffffff00000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000ffffffff00000000ffffffffffff0000ff00000000ffffffffffffffffffff00f000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffc00ffffffff00000700000000000000000000000000000000000000000000000000ffffffff00ffffffff0f0fffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ff000000fffffffff33fffff00000000ffffffff00ffff00ffffffffffffffff000000000000ffffff000000ffff0000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000ffffffff00000000ffffffff00000000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000ffffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000ffffffffffffffff003fffff0000000000000000000000000000000000000000000000000000000000ff000000000000ff0000000000ffff0000fffffffffffff00000000000000000000000000000000000000000000000ff000000000000000000000000000000ffffcf0000000000ffffffffffffffff00000000ffff3f00000000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff00000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000fffffffffffffffff33fffff000000000000ffffff0000000000ffffffff0000ffffffff00000000ffffffffffff0000ff0000000000ffff000000000000ffff0000000000000000000000000000000000000000000000000000000000000000ff00000000ff0000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff00000ffffffff0000ffff00000000003f00000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffffffff0000000000ffffffffff0000000000ff00ffffffffffffffffffff000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000ffffff0f0fffffffffff00000000000000000000000000000000ffff0000ffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000fffffffffffffffff33fffff000000000000ffff0000000000000000ffffffff000000ffffffffff00000000ffffffff00000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000ffffffff00000000ffffffffff000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff0000ffff000000ff00ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000ffff00000000000000000000000000000000000000000000ffff0000000000ff0000ffff0000ff0000000000ffff0000ffffffffff00f000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffff3f000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000ff0000000000ffff0000ffffffff00000fffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000ffffffff00000000f33fffff00000000ffffffff00000000000000000000000000000000ffffffffffffffffffff0000ff0000000000ffff0000ff00000000ff0000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffff000000000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000ffff000000000000000000000000ffffffff07ff000000000000000000000000000000000000000000ff00ffffff00000000000000000000000000000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00ff00000000000000000000ffffffff0000000000ffffffffffffffff00000000ffffffffffffffffffffff00000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc00ffffffff00000700000000000000000000000000000000000000000000000000ffff00000000ffffff0f0fffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000ff00ffff0000fffff33fffff00000000ffffffffffff000000000000ffffffff00000000ffffffff00000000ffff0000ff0000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000ffffff0000000000000000ffffffff00ff000f000000000000000000000000000000000000000000000000000000000000ffffffff00ff00000000000000000000ffffffff0000ffff000000ff00ffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff003fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffcf000000000000000000ffff000000000000ffff3f00000000000000000000000fff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff00000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000fffffffffffffffff33fffff00000000000000000000ffff0000ffffffff0000ffffffffffff0000ffffffffffff0000ff00000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000ff000000ffff0000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ffff000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff000000000000000000000000000000000000000000000000000000ff00ff00000000ff000000000000000000000000000000000000000000ffffffff0000000000000000ffff0000ffff00ff00ffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000ffff000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000000000000000000000000000000000ffff00000000ff00ff0f0fffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000fffffffffffffffff33fffff00000000ffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000

/-- Occupied prefixes after pruning to depth 16. -/
def mask16 : ℕ := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff00ffff00ffffffffff0000000000ffff0000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000ffffffff0000ffffffff00000000ffff000000000000000000000000000000000000ffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff07ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000ffff0000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffff00000000ffffffffffffffffff0f0fffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000ffff000000000000000000000000ffff00000000ffffffff000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff003fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffff00000000ffff0000000000000000ffffffffffffffffffffffffffffffffffffffff0000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffff00000ffffffffffffffff00000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000ffffffffffffffff00ff00ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff000000000000ffffffffffffffffff0f0fffffffffff0000000000000000ffffffffffffffff0000ffffffff0000ffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffff000000000000ffffffff00000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000fffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000ffff00000000000000000000ffffffff00000000ffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000fffffffff0ff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffff07ff0000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffff0f0fffffffffff000000000000000000000000ffffffffffff00000000000000000000ffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffffffffffff00000000ffff00000000000000000000ffffffff000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000ffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffcf0000000000ffffffffffffffff00000000ffffffff000000000000000000000fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffff0000ffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00ff00ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffff0f0fffffffffff000000000000000000000000ffffffff00000000000000000000000000000000ffffffffffffffff000000000000ffffffffffffffffffff0000000000000000ffffffffffffffff0000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffff000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff00000000ffffffff000000000000ffff0000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000ffff00000000ffffffff00000000ffff00000000000000000000ffffffff00000000ffffffffffffffffffff0000ff000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000ffffffff07ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000ffffffff00000000ffffffffffffffff0000000000ffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ff0f0fffffffffff0000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff00000000ffff00000000000000000000ffffffff00000000ffff0000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffffffffffffffff003fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000ffff0000000000000000000000000000000000000000ffffffffffffffff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff00000ffffffffffffffff00000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000ffffffffffff00ff00ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffffffff00000000ffffffffff0f0fffffffffff0000000000000000ffffffffffffffffffffffff000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff00000000ffff00000000000000000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000ffffffffffff00000000000000000000000000000000ffffffffffffffff0000ffff000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000ffff0000000000000000000000000000000000000000ffffffffffffffff00000000ffffffff000000000000ffff0000ffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000fffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffff0ff000000000000000000000000000000000000ffffffff000000000000000000000000ffffffff07ff0000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffff0f0fffffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000ffff0000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffffffff00000000ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffff00000000ffffffff0000ffff0000ffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000ffff0000ffff00ff00ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffff0f0fffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Occupied prefixes after pruning to depth 17. -/
def mask17 : ℕ := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000ffffffff0000ffffffffffffffffffff00000000000000000000ffffffff00000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffff000000000000000000000000000000000000000000000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000fffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffcf0000000000ffffffffffffffffffffffffffffffff000000000000000000000fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000ffffffffffffffffffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000ffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000ffffffffffffffff00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffff00ffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000ffffffff0000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffff0ff00000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff000000000000000000000000000000000000000000ffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffff00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff000000000000000000000000ffffffff00000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000ffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffff00000000ffff000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff003fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff00000000000000000000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffff00ff00ffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff00000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000fffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffcf0000000000ffffffffffffffffffffffffffffffff000000000000000000000fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffffffff00ff00ffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000ffffffff000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff000000000000000000000000ffffffff00000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000ffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffff00ffff000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000ffffffffffffffff0000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff00000000ffffffff00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffff00000000ffffffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem inputMask_feasible : feasibleMask 12 inputMask = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem core12 : finiteCoreMask 12 inputMask = mask13 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem core13 : finiteCoreMask 13 mask13 = mask14 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem core14 : finiteCoreMask 14 mask14 = mask15 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem core15 : finiteCoreMask 15 mask15 = mask16 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem core16 : finiteCoreMask 16 mask16 = mask17 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem core17_refines : checkRefinement 17 mask17 (finiteCoreMask 17 mask17) = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Appendix A.2: the exact occupied cylinder counts at depths 12 through 17. -/
theorem functionField_cylinder_counts :
    countBlock inputMask 12 0 = 925 ∧ countBlock mask13 13 0 = 1826 ∧
    countBlock mask14 14 0 = 3627 ∧ countBlock mask15 15 0 = 7246 ∧
    countBlock mask16 16 0 = 14486 ∧ countBlock mask17 17 0 = 28968 := by decide

/-- Section 4.2 and Appendix A.2: all five strict forward-core steps and stabilization,
now identities of sets of infinite power series. -/
theorem functionField_core_steps :
    forwardCore D_ff E_ff (maskSet 12 inputMask) = maskSet 13 mask13 ∧
    forwardCore D_ff E_ff (maskSet 13 mask13) = maskSet 14 mask14 ∧
    forwardCore D_ff E_ff (maskSet 14 mask14) = maskSet 15 mask15 ∧
    forwardCore D_ff E_ff (maskSet 15 mask15) = maskSet 16 mask16 ∧
    forwardCore D_ff E_ff (maskSet 16 mask16) = maskSet 17 mask17 ∧
    forwardCore D_ff E_ff (maskSet 17 mask17) = maskSet 17 mask17 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← finiteCoreMask_eq_forwardCore (by decide : 1 ≤ 12), core12]
  · rw [← finiteCoreMask_eq_forwardCore (by decide : 1 ≤ 13), core13]
  · rw [← finiteCoreMask_eq_forwardCore (by decide : 1 ≤ 14), core14]
  · rw [← finiteCoreMask_eq_forwardCore (by decide : 1 ≤ 15), core15]
  · rw [← finiteCoreMask_eq_forwardCore (by decide : 1 ≤ 16), core16]
  · rw [← finiteCoreMask_eq_forwardCore (by decide : 1 ≤ 17)]
    exact checkRefinement_sound core17_refines

/-- The smaller function-field survivor of Section 4.2. -/
def smallFunctionField : Set FFSeries := maskSet 17 mask17

/-- Section 4.2: the final core is clopen, is a survivor, and is fixed by pruning. -/
theorem smallFunctionField_closed_survivor : IsClopen smallFunctionField ∧
    IsSurvivor D_ff E_ff smallFunctionField ∧
    forwardCore D_ff E_ff smallFunctionField = smallFunctionField := by
  have hs : IsSurvivor D_ff E_ff (maskSet 12 inputMask) :=
    feasibleMask_survivor (by decide) inputMask_feasible
  obtain ⟨h12,h13,h14,h15,h16,h17⟩ := functionField_core_steps
  have hstep {K L : Set FFSeries} (he : forwardCore D_ff E_ff K = L)
      (hs : IsSurvivor D_ff E_ff K) : IsSurvivor D_ff E_ff L :=
    he ▸ forwardCore_survivor D_ff_comm_E_ff hs
  exact ⟨maskSet_isClopen _ _, hstep h16 (hstep h15 (hstep h14 (hstep h13 (hstep h12 hs)))), h17⟩

/-- Section 4.2: the stabilized core has measure `3621/16384`. -/
theorem smallFunctionField_measure : ffHaar smallFunctionField = (3621/16384 : ℝ≥0∞) := by
  rw [smallFunctionField, maskSet_measure, functionField_cylinder_counts.2.2.2.2.2]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div]

/-- Section 4.2: existence of the certified small nonempty clopen survivor. -/
theorem exists_functionField_survivor_measure :
    ∃ B : Set FFSeries, B.Nonempty ∧ IsClopen B ∧ IsSurvivor D_ff E_ff B ∧
      ffHaar B = (3621/16384 : ℝ≥0∞) ∧ forwardCore D_ff E_ff B = B := by
  refine ⟨smallFunctionField, ?_, smallFunctionField_closed_survivor.1,
    smallFunctionField_closed_survivor.2.1, smallFunctionField_measure,
    smallFunctionField_closed_survivor.2.2⟩
  by_contra h
  have he : smallFunctionField = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hz := congrArg ENNReal.toReal smallFunctionField_measure
  rw [he, measure_empty] at hz
  norm_num [ENNReal.toReal_div] at hz

end FunctionFieldCertificates

end DleenMath.MultiScale.CriticalMeasureAndCertificates
