import DleenMath.IntervalEndpoints.CollisionIdentification

/-!
# Actual sparse-word collision probabilities

The sample space is two independently labelled groups of eight sparse binary
words. Its cardinality is |F|^16. Transposition to columns identifies the
collision numerator with the already certified occupancy transfer.
-/
namespace DleenMath.IntervalEndpoints.CollisionModel
open scoped BigOperators
abbrev WordTuple := Fin 8 → List Bool
abbrev TuplePair := WordTuple × WordTuple

def sampleSpace (F : Finset (List Bool)) : Finset TuplePair :=
  (Fintype.piFinset fun _ : Fin 8 => F) ×ˢ (Fintype.piFinset fun _ : Fin 8 => F)

def collisions (F : Finset (List Bool)) (n : ℕ) : Finset TuplePair :=
  (sampleSpace F).filter fun p => (5 : ℤ) ^ n ∣ groupCode p.1 - groupCode p.2

/-- Finite uniform collision probability; defined as zero for an empty sample
space. All probability bounds below have positive filling counts. -/
noncomputable def probability (F : Finset (List Bool)) (n : ℕ) : ℝ :=
  ((collisions F n).card : ℝ) / ((sampleSpace F).card : ℝ)

def columns (p : TuplePair) (n : ℕ) : List Column := List.ofFn fun j : Fin n =>
  (Finset.univ.filter (fun i : Fin 8 => (p.1 i)[j.val]?.getD false = true),
   Finset.univ.filter (fun i : Fin 8 => (p.2 i)[j.val]?.getD false = true))

@[simp] theorem columns_length (p : TuplePair) (n : ℕ) : (columns p n).length = n := by
  simp [columns]

theorem leftRow_columns (p : TuplePair) (n : ℕ) (hl : ∀ i, (p.1 i).length = n) (i : Fin 8) :
    leftRow (columns p n) i = p.1 i := by
  simp only [leftRow, columns, List.map_ofFn]
  apply List.ext_getElem (by simp [hl])
  intro j hj hj'
  simp [List.getElem?_eq_getElem hj']

theorem rightRow_columns (p : TuplePair) (n : ℕ) (hr : ∀ i, (p.2 i).length = n) (i : Fin 8) :
    rightRow (columns p n) i = p.2 i := by
  simp only [rightRow, columns, List.map_ofFn]
  apply List.ext_getElem (by simp [hr])
  intro j hj hj'
  simp [List.getElem?_eq_getElem hj']

theorem columns_rows (w : List Column) : columns (leftRow w, rightRow w) w.length = w := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [columns, List.getElem_ofFn]
  apply Prod.ext
  · apply Finset.ext
    intro i
    simp [leftRow, List.getElem?_eq_getElem hj']
  · apply Finset.ext
    intro i
    simp [rightRow, List.getElem?_eq_getElem hj']

theorem columns_injective (p q : TuplePair) (n : ℕ)
    (hp : (∀ i, (p.1 i).length = n) ∧ ∀ i, (p.2 i).length = n)
    (hq : (∀ i, (q.1 i).length = n) ∧ ∀ i, (q.2 i).length = n)
    (he : columns p n = columns q n) : p = q := by
  apply Prod.ext
  · funext i
    have h := congrArg (fun w => leftRow w i) he
    simpa only [leftRow_columns _ _ hp.1, leftRow_columns _ _ hq.1] using h
  · funext i
    have h := congrArg (fun w => rightRow w i) he
    simpa only [rightRow_columns _ _ hp.2, rightRow_columns _ _ hq.2] using h

theorem sample_properties (two : Bool) (n : ℕ) (p : TuplePair)
    (hp : p ∈ sampleSpace (sparseWords (memory two) 0 n)) :
    ((∀ i, (p.1 i).length = n) ∧ ∀ i, (p.2 i).length = n) ∧
    SparseRows two initial (columns p n) := by
  obtain ⟨hL, hR⟩ := Finset.mem_product.mp hp
  have hleft (i) := (mem_sparseWords (memory two) 0 n (p.1 i)).mp (Fintype.mem_piFinset.mp hL i)
  have hright (i) := (mem_sparseWords (memory two) 0 n (p.2 i)).mp (Fintype.mem_piFinset.mp hR i)
  have hl : ∀ i, (p.1 i).length = n := fun i => (hleft i).1
  have hr : ∀ i, (p.2 i).length = n := fun i => (hright i).1
  refine ⟨⟨hl, hr⟩, ?_⟩
  unfold SparseRows
  simp only [initial, forced, Finset.notMem_empty, ite_false]
  constructor
  · intro i
    rw [leftRow_columns p n hl]
    exact (hleft i).2
  · intro i
    rw [rightRow_columns p n hr]
    exact (hright i).2

theorem digitCode_columns (p : TuplePair) (n : ℕ)
    (hp : (∀ i, (p.1 i).length = n) ∧ ∀ i, (p.2 i).length = n) :
    digitCode (columns p n) = groupCode p.1 - groupCode p.2 := by
  rw [digitCode_rows]
  have hl : leftRow (columns p n) = p.1 := funext (leftRow_columns p n hp.1)
  have hr : rightRow (columns p n) = p.2 := funext (rightRow_columns p n hp.2)
  rw [hl, hr]

theorem collision_to_words (two : Bool) (n : ℕ) (p : TuplePair)
    (hp : p ∈ collisions (sparseWords (memory two) 0 n) n) :
    columns p n ∈ words two initial n := by
  obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlen, hrows⟩ := sample_properties two n p hs
  apply (mem_words_iff two initial n _).mpr
  refine ⟨columns_length p n, hrows, ?_⟩
  have hd : (5 : ℤ) ^ (columns p n).length ∣ digitCode (columns p n) := by
    rw [columns_length, digitCode_columns p n hlen]
    exact hc
  simpa only [columns_length] using (target_initial (columns p n)).mpr hd

theorem words_to_collision (two : Bool) (n : ℕ) (w : List Column) (hw : w ∈ words two initial n) :
    (leftRow w, rightRow w) ∈ collisions (sparseWords (memory two) 0 n) n := by
  obtain ⟨hlen, hrows, htarget⟩ := (mem_words_iff two initial n w).mp hw
  have hrows' : (∀ i, SparseAllowed (memory two) 0 (leftRow w i)) ∧
      ∀ i, SparseAllowed (memory two) 0 (rightRow w i) := by
    simpa [SparseRows, initial, forced] using hrows
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact (mem_sparseWords (memory two) 0 n _).mpr ⟨by simpa [leftRow] using hlen, hrows'.1 i⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact (mem_sparseWords (memory two) 0 n _).mpr ⟨by simpa [rightRow] using hlen, hrows'.2 i⟩
  · have hd := (target_initial w).mp (by simpa [hlen] using htarget)
    simpa [digitCode_rows, hlen] using hd

/-- Exact identification of actual 16-word collision counts with M^n 1 at
zero occupancy and zero carry. No transfer-count identification is assumed. -/
theorem actual_collision_count (two : Bool) (n : ℕ) :
    (collisions (sparseWords (memory two) 0 n) n).card = MomentTransfer.iterate two n 2 := by
  classical
  let S := collisions (sparseWords (memory two) 0 n) n
  have hinj : (↑S : Set TuplePair).InjOn (fun p => columns p n) := by
    intro p hp q hq he
    exact columns_injective p q n
      (sample_properties two n p (Finset.mem_filter.mp hp).1).1
      (sample_properties two n q (Finset.mem_filter.mp hq).1).1 he
  have himg : S.image (fun p => columns p n) = words two initial n := by
    apply Finset.ext
    intro w
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact collision_to_words two n p hp
    · intro hw
      have hp := words_to_collision two n w hw
      apply Finset.mem_image.mpr
      refine ⟨(leftRow w, rightRow w), hp, ?_⟩
      have hlen := words_length two initial n w hw
      rw [← hlen]
      exact columns_rows w
  calc
    _ = (S.image (fun p => columns p n)).card := (Finset.card_image_of_injOn hinj).symm
    _ = (words two initial n).card := by rw [himg]
    _ = _ := by rw [card_words_eq_iterate two initial (initial_valid two), encode_initial]

theorem sampleSpace_card (F : Finset (List Bool)) : (sampleSpace F).card = F.card ^ 16 := by
  simp only [sampleSpace, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← pow_add]

theorem probability_eq (F : Finset (List Bool)) (n : ℕ) :
    probability F n = (collisions F n).card / (F.card : ℝ) ^ 16 := by
  rw [probability, sampleSpace_card, Nat.cast_pow]

theorem collisions_mono {F G : Finset (List Bool)} (hFG : F ⊆ G) (n : ℕ) :
    collisions F n ⊆ collisions G n := by
  intro p hp
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hL, hR⟩ := Finset.mem_product.mp hs
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hd⟩
  · exact Fintype.mem_piFinset.mpr (fun i => hFG (Fintype.mem_piFinset.mp hL i))
  · exact Fintype.mem_piFinset.mpr (fun i => hFG (Fintype.mem_piFinset.mp hR i))

theorem actual_collision_count_le (two : Bool) (n : ℕ) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords (memory two) 0 n) :
    (collisions F n).card ≤ MomentTransfer.iterate two n 2 := by
  rw [← actual_collision_count]
  exact Finset.card_le_card (collisions_mono hF n)

/-- Genuine collision probability bound for every K=1 boundary family with
the manuscript's filling lower bound. -/
theorem probability_bound_one (b : ℕ) (hb : 2 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 1 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 2) ≤ (F.card : ℝ)) :
    probability F b ≤ 2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  rw [probability_eq]
  calc
    _ ≤ (MomentTransfer.iterate false b 2 : ℝ) / (F.card : ℝ) ^ 16 :=
      div_le_div_of_nonneg_right (by exact_mod_cast actual_collision_count_le false b F hF) (by positivity)
    _ ≤ _ := sparse_collision_bound_one b 2 F.card (by decide) hb lam hl1 hl2 hN

/-- Genuine collision probability bound for every K=2 boundary family. -/
theorem probability_bound_two (b : ℕ) (hb : 4 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 2 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 4) ≤ (F.card : ℝ)) :
    probability F b ≤ 2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  rw [probability_eq]
  calc
    _ ≤ (MomentTransfer.iterate true b 2 : ℝ) / (F.card : ℝ) ^ 16 :=
      div_le_div_of_nonneg_right (by exact_mod_cast actual_collision_count_le true b F hF) (by positivity)
    _ ≤ _ := sparse_collision_bound_two b 2 F.card (by decide) hb lam hl1 hl2 hN

/-- The full K=1 sparse family: all filling-count hypotheses are discharged. -/
theorem probability_full_one (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 2 = lam + 1) :
    probability (sparseWords 1 0 b) b ≤ 2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b := by
  apply probability_bound_one b hb _ (fun _ h => h) lam hl1 hl2
  exact (pow_le_pow_right₀ hl1 (Nat.sub_le b 2)).trans
    (sparseWordCount_bounds 1 lam hl1 (by simpa using hroot) b).1

/-- The full K=2 sparse family. -/
theorem probability_full_two (b : ℕ) (hb : 4 ≤ b) (lam : ℝ)
    (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2) (hroot : lam ^ 3 = lam ^ 2 + 1) :
    probability (sparseWords 2 0 b) b ≤ 2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b := by
  apply probability_bound_two b hb _ (fun _ h => h) lam hl1 hl2
  exact (pow_le_pow_right₀ hl1 (Nat.sub_le b 4)).trans
    (sparseWordCount_bounds 2 lam hl1 hroot b).1

/-- Equality of two eight-word code sums, before reducing modulo 5^b. -/
def exactCollisions (F : Finset (List Bool)) : Finset TuplePair :=
  (sampleSpace F).filter fun p => groupCode p.1 = groupCode p.2

noncomputable def exactProbability (F : Finset (List Bool)) : ℝ :=
  ((exactCollisions F).card : ℝ) / ((sampleSpace F).card : ℝ)

theorem exactCollisions_subset (F : Finset (List Bool)) (b : ℕ) :
    exactCollisions F ⊆ collisions F b := by
  intro p hp
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hs, by rw [he, sub_self]; exact dvd_zero _⟩

theorem exactProbability_le (F : Finset (List Bool)) (b : ℕ) : exactProbability F ≤ probability F b := by
  unfold exactProbability probability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (exactCollisions_subset F b)

/-- The actual exact-collision probability bound used for sixteenth moments,
for every K=1 boundary family satisfying the proved filling lower bound. -/
theorem exact_probability_bound_one (b : ℕ) (hb : 2 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 1 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 2) ≤ (F.card : ℝ)) :
    exactProbability F ≤ 2 ^ 288 * ((536 : ℝ) / lam ^ 16) ^ b :=
  (exactProbability_le F b).trans (probability_bound_one b hb F hF lam hl1 hl2 hN)

/-- The actual exact-collision probability bound for K=2. -/
theorem exact_probability_bound_two (b : ℕ) (hb : 4 ≤ b) (F : Finset (List Bool))
    (hF : F ⊆ sparseWords 2 0 b) (lam : ℝ) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hN : lam ^ (b - 4) ≤ (F.card : ℝ)) :
    exactProbability F ≤ 2 ^ 288 * ((124 : ℝ) / lam ^ 16) ^ b :=
  (exactProbability_le F b).trans (probability_bound_two b hb F hF lam hl1 hl2 hN)

end DleenMath.IntervalEndpoints.CollisionModel
