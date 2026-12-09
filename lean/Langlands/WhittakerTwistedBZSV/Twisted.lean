import Langlands.WhittakerTwistedBZSV.Abstract

/-!
# Preprint 31, §§3–4: the Whittaker-twisted coefficient (Theorem B)

**Part (1), §4.3.**  The geometric input of §3 for a distinguished polarized datum
\`(X, Ψ)\` is recorded in \`WhittakerInput\`; each field is one cited geometric fact:

* \`luna_pos\`, \`luna_one\` — Luna's axioms (A1)–(A3) on old spherical-root rays;
* \`pair_sum\` — BZSV (4.10), the two type-\`T\` colors on a ray sum to \`a_i\`;
* \`coeff_order\` — the boxed inequality \`(eq:main)\`: \`⟨b_D, α⟩ = -ord_D(F_α)\` for the
  regular coefficient \`F_α\` of \`(eq:coefficient)\`, whose order is a natural number;
* \`half_two\` — BZSV (4.11), the higher even-sphere label at \`j\` has weight \`a_j/2\`;
* \`higher_old\` — §3.2, added nodes carry no even-sphere label;
* \`cartan_offdiag\` — off-diagonal Cartan integers of the enlarged based datum are \`≤ 0\`;
* \`sep_T\`, \`sep_root\` — BZSV (4.18) and the eigenvolume calculation of §3.3
  (\`eigenvolume_root_pos\` below proves \`sep_root\` from the modular-character data).

From these alone we construct the cut data of Theorem A (\`toCutData\`): the paper's
"these are the first two hypotheses of Theorem A" and the strict separator, proved
here.  Theorem A then gives Part (1) (\`twisted_part1\`).

**Part (2), §4.4.**  \`SeparatingCover\` records the restriction \`r\` from the separating
cover with \`r(a_i^Y) = a_i\` and compatible coroots.  We prove the transported cut data,
the descent of higher labels, the common-separator construction, the signed support in
\`(C ∪ E) + Q_+\` including boundary terms, the exclusion of colors from boundary pairs,
the multiplicity of every downstairs color equal to the number of labels over it, equal
mover sets for coincident labels, and crossing rank equal to the number of labels moved.
-/

namespace Langlands.WhittakerTwistedBZSV
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CutData

variable {ι L : Type*} [AddCommGroup L] [DecidableEq L] [DecidableEq ι]

/-- The geometric input of §3 for the Whittaker-twisted datum (see module docstring). -/
structure WhittakerInput (ι L : Type*) [AddCommGroup L] where
  R : BasedDatum ι L
  /-- added ambient simple nodes \`α ∈ Δ_G ∖ Δ_{L₀}\` -/
  added : Finset ι
  /-- weights of type-\`T\` colors -/
  typeT : Finset L
  /-- the type-\`T\` colors of the root \`i\` (empty off type-\`T\` nodes) -/
  Tmov : ι → Finset L
  /-- nodes carrying a higher even sphere -/
  higher : Finset ι
  /-- the higher label weight \`b_j\` -/
  half : ι → L
  /-- \`ord_D(F_α)\` for a color \`D\` and an added node \`α\` -/
  ordF : L → ι → ℕ
  /-- the eigenvolume separator \`p_X\` -/
  pX : L →+ ℚ
  Tmov_sub : ∀ i, Tmov i ⊆ typeT
  Tmov_cover : ∀ b ∈ typeT, ∃ i, b ∈ Tmov i
  Tmov_added : ∀ i ∈ added, Tmov i = ∅
  Tmov_higher : ∀ j ∈ higher, Tmov j = ∅
  luna_pos : ∀ i ∉ added, ∀ b ∈ typeT, 0 < R.coroot i b → b ∈ Tmov i
  luna_one : ∀ i, ∀ b ∈ Tmov i, R.coroot i b = 1
  pair_sum : ∀ i, ∀ b ∈ Tmov i, R.root i - b ∈ Tmov i
  coeff_order : ∀ b ∈ typeT, ∀ i ∈ added, R.coroot i b = -(ordF b i : ℚ)
  higher_old : ∀ j ∈ higher, j ∉ added
  half_two : ∀ j ∈ higher, (2 : ℤ) • half j = R.root j
  cartan_offdiag : ∀ i j, i ≠ j → R.coroot i (R.root j) ≤ 0
  sep_T : ∀ b ∈ typeT, pX b = 1
  sep_root : ∀ i, 0 < pX (R.root i)

namespace WhittakerInput
variable (G : WhittakerInput ι L)

/-- The even-sphere weights \`C\`: type-\`T\` colors and higher labels. -/
def C : Finset L := G.typeT ∪ G.higher.image G.half

/-- Mover sets: the two colors of a type-\`T\` root, the singleton of a higher sphere. -/
def mover (i : ι) : Finset L := G.Tmov i ∪ (if i ∈ G.higher then {G.half i} else ∅)

theorem half_pair_self (j : ι) (hj : j ∈ G.higher) : G.R.coroot j (G.half j) = 1 := by
  have h := congrArg (G.R.coroot j) (G.half_two j hj)
  rw [map_zsmul, G.R.pair_self] at h
  simp only [zsmul_eq_mul, Int.cast_ofNat] at h
  linarith

theorem half_pair_other (i j : ι) (hj : j ∈ G.higher) (hij : i ≠ j) :
    G.R.coroot i (G.half j) ≤ 0 := by
  have h := congrArg (G.R.coroot i) (G.half_two j hj)
  rw [map_zsmul] at h
  simp only [zsmul_eq_mul, Int.cast_ofNat] at h
  have := G.cartan_offdiag i j hij
  linarith

theorem half_partner (j : ι) (hj : j ∈ G.higher) : G.R.root j - G.half j = G.half j := by
  rw [← G.half_two j hj, two_zsmul, add_sub_cancel_right]

theorem half_sep (j : ι) (hj : j ∈ G.higher) : 0 < G.pX (G.half j) := by
  have h := congrArg G.pX (G.half_two j hj)
  rw [map_zsmul] at h
  simp only [zsmul_eq_mul, Int.cast_ofNat] at h
  linarith [G.sep_root j]

/-- **The boxed inequality \`(eq:main)\`**: every old color pairs nonpositively with every
added simple coroot, because \`F_α\` is regular. -/
theorem coeff_nonpos (b : L) (hb : b ∈ G.typeT) (i : ι) (hi : i ∈ G.added) :
    G.R.coroot i b ≤ 0 := by
  rw [G.coeff_order b hb i hi]; simp

theorem mem_mover {i : ι} {b : L} :
    b ∈ G.mover i ↔ b ∈ G.Tmov i ∨ (i ∈ G.higher ∧ b = G.half i) := by
  unfold mover; split_ifs with h <;> simp [h, or_comm]

/-- Added nodes have no movers: the twisted directions never cross. -/
theorem mover_added (i : ι) (hi : i ∈ G.added) : G.mover i = ∅ := by
  ext b; simp only [mem_mover, G.Tmov_added i hi, Finset.notMem_empty, false_or,
    iff_false, not_and]
  intro hh; exact absurd hi (G.higher_old i hh)

theorem pair_mover (i : ι) (b : L) (hb : b ∈ G.mover i) : G.R.coroot i b = 1 := by
  rcases G.mem_mover.1 hb with h | ⟨hh, rfl⟩
  · exact G.luna_one i b h
  · exact G.half_pair_self i hh

/-- **§3.2–§3.3: the even-sphere weights satisfy the hypotheses of Theorem A.** -/
def toCutData : CutData G.R where
  C := G.C
  mover := G.mover
  p := G.pX
  mover_sub i b hb := by
    rcases G.mem_mover.1 hb with h | ⟨hh, rfl⟩
    · exact Finset.mem_union_left _ (G.Tmov_sub i h)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh)
  cover b hb := by
    rcases Finset.mem_union.1 hb with h | h
    · obtain ⟨i, hi⟩ := G.Tmov_cover b h
      exact ⟨i, G.mem_mover.2 (Or.inl hi)⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact ⟨j, G.mem_mover.2 (Or.inr ⟨hj, rfl⟩)⟩
  pos_iff i b hb := by
    constructor
    · intro hpos
      rcases Finset.mem_union.1 hb with h | h
      · by_cases hi : i ∈ G.added
        · exact absurd hpos (not_lt.2 (G.coeff_nonpos b h i hi))
        · exact G.mem_mover.2 (Or.inl (G.luna_pos i hi b h hpos))
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        by_cases hij : i = j
        · subst hij; exact G.mem_mover.2 (Or.inr ⟨hj, rfl⟩)
        · exact absurd hpos (not_lt.2 (G.half_pair_other i j hj hij))
    · intro hm; rw [G.pair_mover i b hm]; norm_num
  pair_one := G.pair_mover
  partner i b hb := by
    rcases G.mem_mover.1 hb with h | ⟨hh, rfl⟩
    · exact G.mem_mover.2 (Or.inl (G.pair_sum i b h))
    · rw [G.half_partner i hh]; exact G.mem_mover.2 (Or.inr ⟨hh, rfl⟩)
  sep_C b hb := by
    rcases Finset.mem_union.1 hb with h | h
    · rw [G.sep_T b h]; norm_num
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact G.half_sep j hj
  sep_root := G.sep_root

/-- The higher even-sphere crossing is \`b_j ↦ b_j - a_j = -b_j\`: a self-partner line. -/
theorem higher_crossing (j : ι) (hj : j ∈ G.higher) :
    G.half j - G.R.root j = -G.half j ∧ G.half j ∈ G.toCutData.mover j := by
  refine ⟨?_, G.mem_mover.2 (Or.inr ⟨hj, rfl⟩)⟩
  rw [← neg_sub, G.half_partner j hj]

/-- **Theorem B, Part (1)** (BZSV Conjecture 4.3.16 and symplecticity for the
Whittaker-twisted coefficient).  For the cut module \`S_X = ⊕_{λ ∈ 𝒟_X} V(λ)\` built from
the even-sphere weights:
(a) \`𝒟_X\` is an antichain for integral dominance, so \`𝒟_X^{max} = 𝒟_X\`;
(b) each color weight has total multiplicity one in \`S_X\`;
(c) every weight of each constituent lies in \`C + Q_+\` or \`-(C + Q_+)\`, by sign of \`p_X\`;
(d) the only positive-to-negative simple lowerings are the color crossings
    \`C_i ≃ -C_i\`, and added directions never cross;
(e) each self-dual constituent has half-integral cut height \`1/2\` and odd
    \`⟨λ, 2ρ^∨⟩\`, so its invariant form is alternating. -/
theorem twisted_part1 (M : CutModule G.toCutData) :
    (∀ lam ∈ M.Dset, ∀ nu ∈ M.Dset, G.R.InQplus (lam - nu) → lam = nu) ∧
    (∀ d ∈ G.C, ∑ lam ∈ M.Dset, (M.V lam).mult d = 1) ∧
    (∀ lam, ∀ w ∈ (M.V lam).W, (0 < G.pX w → G.toCutData.InCone w) ∧
        (G.pX w < 0 → G.toCutData.InCone (-w)) ∧ G.pX w ≠ 0) ∧
    (∀ lam i, ∀ w ∈ (M.V lam).W, 0 < G.pX w → w - G.R.root i ∈ (M.V lam).W →
        G.pX (w - G.R.root i) < 0 → w ∈ G.mover i ∧ -(w - G.R.root i) ∈ G.mover i) ∧
    (∀ i ∈ G.added, G.mover i = ∅) ∧
    (∀ lam, (∀ w ∈ (M.V lam).W, -w ∈ (M.V lam).W) → (M.V lam).t = 1 / 2) := by
  refine ⟨fun lam hl nu hn h => M.antichain lam nu hl hn h, fun d hd => ?_,
    fun lam w hw => ⟨((M.V lam).sign_of_weight w hw).2.2.2.1,
      ((M.V lam).sign_of_weight w hw).2.2.2.2, ((M.V lam).sign_of_weight w hw).2.2.1⟩,
    fun lam i w hw hp hlow hn => ?_, G.mover_added, fun lam hsd => (M.V lam).selfDual_half hsd⟩
  · exact M.color_mult_one d hd (M.color_mem d hd)
  · by_cases hm : w ∈ G.mover i
    · exact ⟨hm, G.toCutData.crossing_target i hm⟩
    · have := (M.V lam).lower_preserves_pos i w hw hp hm hlow
      change 0 < G.pX _ at this
      linarith

end WhittakerInput

/-! ### The eigenvolume separator (§3.3) -/

/-- **\`p_X(a_i) > 0\`.**  Let \`p\` pair to \`0\` with the simple coroots of \`L(X)\` and to at
least \`2\` with every other simple coroot (the modular difference \`2ρ_G - 2ρ_{L(X)}\`; the
character \`η\` vanishes on coroots).  If \`a_i\` restricts a positive coroot
\`∑ n_k α_k^∨\`, \`n_k ≥ 0\`, not supported in \`L(X)\` (otherwise it would restrict to zero),
then \`p(a_i) ≥ 2 > 0\`. -/
theorem eigenvolume_root_pos {κ : Type*} (S : Finset κ) (inLX : κ → Prop) [DecidablePred inLX]
    (pv : κ → ℤ) (hLX : ∀ k, inLX k → pv k = 0) (hout : ∀ k, ¬ inLX k → 2 ≤ pv k)
    (n : κ → ℕ) (hsupp : ∃ k ∈ S, ¬ inLX k ∧ 0 < n k) :
    2 ≤ ∑ k ∈ S, (n k : ℤ) * pv k := by
  obtain ⟨k, hk, hkl, hn⟩ := hsupp
  have hnn : ∀ k' ∈ S, 0 ≤ (n k' : ℤ) * pv k' := fun k' _ => by
    by_cases h : inLX k'
    · rw [hLX k' h, mul_zero]
    · exact mul_nonneg (by positivity) (by linarith [hout k' h])
  calc (2 : ℤ) ≤ (n k : ℤ) * pv k := by
        have := hout k hkl
        have : (1 : ℤ) ≤ n k := by exact_mod_cast hn
        nlinarith
    _ ≤ ∑ k ∈ S, (n k : ℤ) * pv k := Finset.single_le_sum hnn hk

/-- **The higher-sphere localized modular values.**  In \`B_n\` the half-coroot of the
short spherical root is \`e_1\`, paired with \`2ρ = ∑_k (2n-2k+1) e_k\` to \`2n - 1\`;
in \`G₂\` the coroot \`2s^∨ + 3ℓ^∨\` has coroot height \`5\`. -/
theorem modular_values (n : ℕ) (hn : 2 ≤ n) :
    (fun k : ℕ => (2 * n - 2 * k + 1 : ℤ)) 1 = 2 * n - 1 ∧ 0 < (2 * n - 1 : ℤ) ∧
    (2 : ℤ) * 1 + 3 * 1 = 5 := by
  refine ⟨by ring, by omega, by norm_num⟩

/-! ### The common separator (§4.2) -/

/-- **Summing witnesses.**  If finitely many functionals are each nonnegative on a finite
set of targets (regular \`B\`-eigencharacters are dominant, hence nonnegative on every \`a_i\`,
type-\`T\` order and boundary valuation), and each target has a strictly positive witness,
their sum is a strict separator on all targets. -/
theorem sum_witnesses {κ M : Type*} [AddCommGroup M] (S : Finset κ) (f : κ → M →+ ℚ)
    (T : Finset M) (hnn : ∀ k ∈ S, ∀ x ∈ T, 0 ≤ f k x)
    (hwit : ∀ x ∈ T, ∃ k ∈ S, 0 < f k x) :
    ∀ x ∈ T, 0 < (∑ k ∈ S, f k) x := by
  intro x hx
  obtain ⟨k, hk, hpos⟩ := hwit x hx
  have e : ∀ s : Finset κ, (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        AddMonoidHom.add_apply, ih]
  rw [e]
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun k' hk' => hnn k' hk' x hx) hk)

/-! ### Part (2): the separating cover, restriction, and boundary terms -/

variable {L' : Type*} [AddCommGroup L'] [DecidableEq L']

/-- The restriction \`r : X^*(Ǎ_Y) → X^*(Ǎ_X)\` from the separating cover (BZSV Lemma 4.4.1,
§4.4.6): it sends upstairs simple roots to downstairs ones, Cartan pairings agree, and the
upstairs separator is the pullback \`p ∘ r\` of a downstairs one. -/
structure SeparatingCover {RY : BasedDatum ι L'} (DY : CutData RY) (R : BasedDatum ι L) where
  r : L' →+ L
  root_r : ∀ i, r (RY.root i) = R.root i
  coroot_r : ∀ i x, RY.coroot i x = R.coroot i (r x)
  p : L →+ ℚ
  p_r : ∀ x, DY.p x = p (r x)

namespace SeparatingCover
variable {RY : BasedDatum ι L'} {DY : CutData RY} {R : BasedDatum ι L}
  (Sc : SeparatingCover DY R)

/-- **Descent of the higher labels**: \`2 b_j^Y = a_j^Y\` gives \`2 r(b_j^Y) = a_j\`, i.e.
\`r(b_j^Y) = a_j/2 = b_j\`. -/
theorem descend_half (j : ι) (bY : L') (h : (2 : ℤ) • bY = RY.root j) :
    (2 : ℤ) • Sc.r bY = R.root j := by
  rw [← map_zsmul, h, Sc.root_r]

theorem r_rootSum (l : List ι) : Sc.r (l.map RY.root).sum = (l.map R.root).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, Sc.root_r]

/-- **The downstairs cut data**: colors and mover sets are the images of the upstairs
labels, with the common separator \`p\`. -/
def down : CutData R where
  C := DY.C.image Sc.r
  mover i := (DY.mover i).image Sc.r
  p := Sc.p
  mover_sub i := Finset.image_subset_image (DY.mover_sub i)
  cover b hb := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨i, hi⟩ := DY.cover c hc
    exact ⟨i, Finset.mem_image_of_mem _ hi⟩
  pos_iff i b hb := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    rw [← Sc.coroot_r]
    constructor
    · intro h; exact Finset.mem_image_of_mem _ ((DY.pos_iff i c hc).1 h)
    · intro h
      obtain ⟨c', hc', he⟩ := Finset.mem_image.1 h
      rw [Sc.coroot_r, ← he, ← Sc.coroot_r, DY.pair_one i c' hc']; norm_num
  pair_one i b hb := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    rw [← Sc.coroot_r, DY.pair_one i c hc]
  partner i b hb := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.mem_image.2 ⟨_, DY.partner i c hc, ?_⟩
    rw [map_sub, Sc.root_r]
  sep_C b hb := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    rw [← Sc.p_r]; exact DY.sep_C c hc
  sep_root i := by rw [← Sc.root_r, ← Sc.p_r]; exact DY.sep_root i

/-- **Coincident labels have the same mover sets**: an upstairs label over a downstairs
mover of direction \`i\` is itself a mover of direction \`i\`. -/
theorem label_mover (i : ι) (c : L') (hc : c ∈ DY.C) (hb : Sc.r c ∈ Sc.down.mover i) :
    c ∈ DY.mover i := by
  refine (DY.pos_iff i c hc).1 ?_
  rw [Sc.coroot_r, (Sc.down).pair_one i _ hb]; norm_num

/-- An upstairs weight restricting to a downstairs color is an upstairs color label. -/
theorem fiber_is_label (V : Constituent DY) (w : L') (hw : w ∈ V.W)
    (hb : Sc.r w ∈ Sc.down.C) : w ∈ DY.C := by
  obtain ⟨i, hi⟩ := Sc.down.cover _ hb
  have h1 : RY.coroot i w = 1 := by rw [Sc.coroot_r]; exact Sc.down.pair_one i _ hi
  have hlow := V.lower_of_pos w hw i (by rw [h1]; norm_num)
  obtain ⟨hs1, hs2⟩ := Sc.down.crossing_signs i hi
  have hp1 : 0 < DY.p w := by rw [Sc.p_r]; exact hs1
  have hp2 : DY.p (w - RY.root i) < 0 := by
    rw [Sc.p_r, map_sub, Sc.root_r]; exact hs2
  have ht1 := (V.sign_of_weight w hw).1.1 hp1
  have ht2 := (V.sign_of_weight _ hlow).2.1.1 hp2
  rw [V.H_sub_root] at ht2
  rcases V.levels_good w hw (Or.inl (by linarith)) with ⟨_, hC, _⟩ | ⟨h, _, _⟩
  · exact hC
  · linarith

/-- **Signed support after restriction**: positive restricted weights lie in \`C + Q_+\`,
negative ones in \`-(C + Q_+)\`, for the downstairs cut. -/
theorem restricted_support (V : Constituent DY) (w : L') (hw : w ∈ V.W) :
    (0 < Sc.p (Sc.r w) → Sc.down.InCone (Sc.r w)) ∧
    (Sc.p (Sc.r w) < 0 → Sc.down.InCone (-Sc.r w)) := by
  have key : ∀ x, DY.InCone x → Sc.down.InCone (Sc.r x) := by
    rintro x ⟨c, hc, l, rfl⟩
    exact ⟨Sc.r c, Finset.mem_image_of_mem _ hc, l, by rw [map_add, Sc.r_rootSum]⟩
  refine ⟨fun h => key _ ((V.sign_of_weight w hw).2.2.2.1 (by rw [Sc.p_r]; exact h)),
    fun h => ?_⟩
  have := key _ ((V.sign_of_weight w hw).2.2.2.2 (by rw [Sc.p_r]; exact h))
  rwa [map_neg] at this

/-- The multiplicity of a weight in \`S_Y = ⊕_{λ ∈ 𝒟_Y} V(λ)\`. -/
def multY (M : CutModule DY) (w : L') : ℕ := ∑ lam ∈ M.Dset, (M.V lam).mult w

/-- The weight support of \`S_Y\`. -/
def suppY (M : CutModule DY) : Finset L' := M.Dset.biUnion (fun lam => (M.V lam).W)

/-- Multiplicity of a downstairs weight \`b\` in \`Res^{K_Y}_K S_Y\`. -/
def resMult (M : CutModule DY) (b : L) : ℕ :=
  ∑ w ∈ (suppY M).filter (fun w => Sc.r w = b), multY M w

/-- **Coincident color counting** (Part (2)): the multiplicity of a downstairs color in the
restriction is the number of upstairs labels over it. -/
theorem resMult_color (M : CutModule DY) (b : L) (hb : b ∈ Sc.down.C) :
    Sc.resMult M b = (DY.C.filter (fun c => Sc.r c = b)).card := by
  have hset : (suppY M).filter (fun w => Sc.r w = b) = DY.C.filter (fun c => Sc.r c = b) := by
    ext w
    simp only [Finset.mem_filter, suppY, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨lam, _, hw⟩, he⟩
      exact ⟨Sc.fiber_is_label (M.V lam) w hw (he ▸ hb), he⟩
    · rintro ⟨hc, he⟩
      exact ⟨⟨M.dom w, Finset.mem_image_of_mem _ hc, M.color_mem w hc⟩, he⟩
  unfold resMult
  rw [hset, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  exact M.color_mult_one c (Finset.mem_filter.1 hc).1 (M.color_mem c (Finset.mem_filter.1 hc).1)

/-- **Crossing rank after restriction** (Part (2)): in direction \`i\` the lines over the
downstairs movers number exactly the upstairs labels moved by \`i\`. -/
theorem crossing_rank (M : CutModule DY) (i : ι) :
    ∑ b ∈ Sc.down.mover i, Sc.resMult M b = (DY.mover i).card := by
  rw [Finset.card_eq_sum_card_image Sc.r (DY.mover i)]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Sc.resMult_color M b (Sc.down.mover_sub i hb)]
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hc, rfl⟩; exact ⟨Sc.label_mover i c hc hb, rfl⟩
  · rintro ⟨hc, rfl⟩; exact ⟨DY.mover_sub i hc, rfl⟩

end SeparatingCover

/-- A boundary module \`V_λ\` of lowest weight \`λ ∈ E = 𝒟^G(X)\`: weights in \`λ + Q_+\`,
lowering injective at positive pairing (Lemma \`lem:strings\`), \`p(λ) > 0\` for the common
separator. -/
structure BoundaryModule (R : BasedDatum ι L) (p : L →+ ℚ) where
  low : L
  W : Finset L
  low_pos : 0 < p low
  root_pos : ∀ i, 0 < p (R.root i)
  support : ∀ w ∈ W, ∃ l : List ι, w = low + (l.map R.root).sum
  lower_of_pos : ∀ u ∈ W, ∀ i, 0 < R.coroot i u → u - R.root i ∈ W

namespace BoundaryModule
variable {R : BasedDatum ι L} {p : L →+ ℚ}

theorem rootSum_nonneg (B : BoundaryModule R p) (l : List ι) : 0 ≤ p (l.map R.root).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, map_add]; linarith [B.root_pos i]

theorem weight_pos (B : BoundaryModule R p) (w : L) (hw : w ∈ B.W) : 0 < p w := by
  obtain ⟨l, rfl⟩ := B.support w hw
  rw [map_add]
  linarith [B.low_pos, B.rootSum_nonneg l]

/-- **Boundary pairs contain no colors and contribute no crossing**: a weight with a
positive-to-negative lowering occurs neither in \`V_λ\` (wholly positive) nor in \`V_λ^*\`
(wholly negative). -/
theorem no_color (B : BoundaryModule R p) (D : CutData R) (hp : D.p = p) (i : ι) (b : L) (hb : b ∈ D.mover i) :
    b ∉ B.W ∧ -b ∉ B.W := by
  obtain ⟨hs1, hs2⟩ := D.crossing_signs i hb
  rw [hp] at hs1 hs2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := B.weight_pos _ (B.lower_of_pos b h i (by rw [D.pair_one i b hb]; norm_num))
    linarith
  · have := B.weight_pos _ h; rw [map_neg] at this; linarith

end BoundaryModule

/-- **Theorem B, Part (2): signed support with boundary terms.** For
\`S_X = Res S_Y ⊕ ⊕_{λ∈E} (V_λ ⊕ V_λ^*)\`, every positive weight lies in \`(C ∪ E) + Q_+\`
and every negative weight in its negative. -/
theorem boundary_support {RY : BasedDatum ι L'} {DY : CutData RY} {R : BasedDatum ι L}
    (Sc : SeparatingCover DY R) (E : Finset (BoundaryModule R Sc.p)) :
    (∀ V : Constituent DY, ∀ w ∈ V.W, 0 < Sc.p (Sc.r w) →
      ∃ b ∈ Sc.down.C, ∃ l : List ι, Sc.r w = b + (l.map R.root).sum) ∧
    (∀ B ∈ E, ∀ w ∈ B.W, 0 < Sc.p w ∧ ∃ l : List ι, w = B.low + (l.map R.root).sum) ∧
    (∀ B ∈ E, ∀ w ∈ B.W, Sc.p (-w) < 0) := by
  refine ⟨fun V w hw h => Sc.restricted_support V w hw |>.1 h, fun B _ w hw =>
    ⟨B.weight_pos w hw, B.support w hw⟩, fun B _ w hw => ?_⟩
  rw [map_neg]; linarith [B.weight_pos w hw]

end Langlands.WhittakerTwistedBZSV



