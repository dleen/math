import DleenMath.IntervalEndpoints.Repetitions

/-!
# Finite balanced words and canonical height bounds

The balanced-prefix arguments of `prop:four-thirds-balanced` are proved using
finite factors, including the finite mechanical representation. No infinite
Sturmian characterization is assumed.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- Integer value of a binary letter. -/
def binaryLetter (c : ℕ → Bool) (i : ℕ) : ℤ := if c i then 1 else 0

/-- Number of ones in a finite factor, kept in the integers. -/
def ones (c : ℕ → Bool) (a m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, binaryLetter c (a + j)

@[simp] theorem ones_zero (c : ℕ → Bool) (a : ℕ) : ones c a 0 = 0 := by simp [ones]

theorem ones_succ (c : ℕ → Bool) (a m : ℕ) :
    ones c a (m + 1) = ones c a m + binaryLetter c (a + m) := by
  simp only [ones, Finset.sum_range_succ]

theorem ones_add (c : ℕ → Bool) (a m n : ℕ) :
    ones c a (m + n) = ones c a m + ones c (a + m) n := by
  simp only [ones, Finset.sum_range_add, Nat.add_assoc]

/-- Trivial counting bounds, including empty factors. -/
theorem ones_bounds (c : ℕ → Bool) (a m : ℕ) : 0 ≤ ones c a m ∧ ones c a m ≤ (m : ℤ) := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => by dsimp [binaryLetter]; split_ifs <;> omega)
  · calc
      _ ≤ ∑ _j ∈ Finset.range m, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [binaryLetter]
        split_ifs <;> omega
      _ = _ := by simp

/-- Balance of every two factors contained in the prefix of length s. -/
def BalancedPrefix (c : ℕ → Bool) (s : ℕ) : Prop :=
  ∀ a b m, a + m ≤ s → b + m ≤ s → |ones c a m - ones c b m| ≤ 1

/-- The length-and-count descent from `thm:fast` and `prop:four-thirds-balanced`.
All densities of a finite balanced language have a common open slope interval. -/
theorem balanced_density_separation (c : ℕ → Bool) (s : ℕ) (hc : BalancedPrefix c s)
    (a b h k : ℕ) (hh : 0 < h) (hk : 0 < k) (ha : a + h ≤ s) (hb : b + k ≤ s) :
    (k : ℤ) * (ones c a h - 1) < (h : ℤ) * (ones c b k + 1) := by
  have main : ∀ N : ℕ, ∀ a b h k : ℕ, h + k = N →
      0 < h → 0 < k → a + h ≤ s → b + k ≤ s →
      (k : ℤ) * (ones c a h - 1) < (h : ℤ) * (ones c b k + 1) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b h k heq hh hk ha hb
      rcases lt_trichotomy h k with hlt | he | hgt
      · have hk' : 0 < k - h := by omega
        have hi := ih (h + (k - h)) (by omega) a (b + h) h (k - h) rfl hh hk'
          ha (by omega)
        have hbalance := (abs_le.mp (hc a b h ha (by omega))).2
        have hm := mul_le_mul_of_nonneg_left hbalance (show (0 : ℤ) ≤ h by omega)
        have hsplit := ones_add c b h (k - h)
        rw [Nat.add_sub_of_le hlt.le] at hsplit
        rw [Nat.cast_sub hlt.le] at hi
        have hs := congrArg (fun v : ℤ => (h : ℤ) * v) hsplit
        nlinarith [hs]
      · subst k
        have hbala := (abs_le.mp (hc a b h ha hb)).2
        have hcount : ones c a h - 1 < ones c b h + 1 := by omega
        exact mul_lt_mul_of_pos_left hcount (by exact_mod_cast hh)
      · have hh' : 0 < h - k := by omega
        have hi := ih ((h - k) + k) (by omega) (a + k) b (h - k) k rfl hh' hk
          (by omega) hb
        have hbalance := (abs_le.mp (hc a b k (by omega) hb)).2
        have hm := mul_le_mul_of_nonneg_left hbalance (show (0 : ℤ) ≤ k by omega)
        have hsplit := ones_add c a k (h - k)
        rw [Nat.add_sub_of_le hgt.le] at hsplit
        rw [Nat.cast_sub hgt.le] at hi
        have hs := congrArg (fun v : ℤ => (k : ℤ) * v) hsplit
        nlinarith [hs]
  exact main (h + k) a b h k rfl hh hk ha hb

/-- A common irrational mechanical slope for every factor of a finite
balanced prefix. This proves the density/intercept construction rather than
assuming an extension theorem for finite Sturmian words. -/
theorem balanced_common_slope (c : ℕ → Bool) (s : ℕ) (hc : BalancedPrefix c s) :
    ∃ theta : ℝ, Irrational theta ∧ 0 < theta ∧ theta < 1 ∧
      ∀ a m : ℕ, 0 < m → a + m ≤ s → |(ones c a m : ℝ) - m * theta| < 1 := by
  classical
  let F : Finset (Fin (s + 1) × Fin (s + 1)) :=
    Finset.univ.filter fun ah => 0 < ah.2.val ∧ ah.1.val + ah.2.val ≤ s
  let lo (ah : Fin (s + 1) × Fin (s + 1)) : ℝ :=
    ((ones c ah.1.val ah.2.val : ℝ) - 1) / ah.2.val
  let up (ah : Fin (s + 1) × Fin (s + 1)) : ℝ :=
    ((ones c ah.1.val ah.2.val : ℝ) + 1) / ah.2.val
  let lowers := insert (0 : ℝ) (F.image lo)
  let uppers := insert (1 : ℝ) (F.image up)
  have hpos (ah : Fin (s + 1) × Fin (s + 1)) (ha : ah ∈ F) : (0 : ℝ) < ah.2.val := by
    exact_mod_cast (Finset.mem_filter.mp ha).2.1
  have hl1 (ah : Fin (s + 1) × Fin (s + 1)) (ha : ah ∈ F) : lo ah < 1 := by
    apply (div_lt_one (hpos ah ha)).mpr
    have hb : (ones c ah.1.val ah.2.val : ℝ) ≤ ah.2.val := by
      exact_mod_cast (ones_bounds c ah.1.val ah.2.val).2
    linarith
  have hu0 (ah : Fin (s + 1) × Fin (s + 1)) (ha : ah ∈ F) : 0 < up ah := by
    have hb : (0 : ℝ) ≤ ones c ah.1.val ah.2.val := by
      exact_mod_cast (ones_bounds c ah.1.val ah.2.val).1
    exact div_pos (by linarith) (hpos ah ha)
  have hcross (a b : Fin (s + 1) × Fin (s + 1)) (ha : a ∈ F) (hb : b ∈ F) : lo a < up b := by
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hd := balanced_density_separation c s hc a.1.val b.1.val a.2.val b.2.val
      ha'.1 hb'.1 ha'.2 hb'.2
    have hdr : (b.2.val : ℝ) * ((ones c a.1.val a.2.val : ℝ) - 1) <
        (a.2.val : ℝ) * ((ones c b.1.val b.2.val : ℝ) + 1) := by exact_mod_cast hd
    apply (div_lt_div_iff₀ (hpos a ha) (hpos b hb)).mpr
    nlinarith
  have hsep : ∀ x ∈ lowers, ∀ y ∈ uppers, x < y := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · norm_num
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hu0 b hb
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hl1 a ha
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hcross a b ha hb
  have hln : lowers.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hun : uppers.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  obtain ⟨theta, hirr, hlt, htu⟩ := exists_irrational_btwn
    (hsep (lowers.max' hln) (Finset.max'_mem _ _) (uppers.min' hun) (Finset.min'_mem _ _))
  have ht0 : 0 < theta := lt_of_le_of_lt
    (lowers.le_max' 0 (Finset.mem_insert_self _ _)) hlt
  have ht1 : theta < 1 := lt_of_lt_of_le htu
    (uppers.min'_le 1 (Finset.mem_insert_self _ _))
  refine ⟨theta, hirr, ht0, ht1, ?_⟩
  intro a m hm ham
  let ah : Fin (s + 1) × Fin (s + 1) := (⟨a, by omega⟩, ⟨m, by omega⟩)
  have hah : ah ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ham⟩
  have hlo : lo ah < theta := lt_of_le_of_lt
    (lowers.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ah, hah, rfl⟩))) hlt
  have hup : theta < up ah := lt_of_lt_of_le htu
    (uppers.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨ah, hah, rfl⟩)))
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hlr : (ones c a m : ℝ) - 1 < theta * m := (div_lt_iff₀ hmp).mp hlo
  have hur : theta * m < (ones c a m : ℝ) + 1 := (lt_div_iff₀ hmp).mp hup
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- Lower mechanical coding, including rational slopes and cut intercepts. -/
noncomputable def lowerMechanical (theta tau : ℝ) (n : ℕ) : ℤ :=
  ⌊((n : ℝ) + 1) * theta + tau⌋ - ⌊(n : ℝ) * theta + tau⌋

/-- Every finite balanced binary prefix has an irrational lower-mechanical
representation. This is the finite representation used in the manuscript. -/
theorem balanced_mechanical_representation (c : ℕ → Bool) (s : ℕ)
    (hc : BalancedPrefix c s) :
    ∃ theta tau : ℝ, Irrational theta ∧ 0 < theta ∧ theta < 1 ∧
      0 ≤ tau ∧ tau < 1 ∧ ∀ n < s, binaryLetter c n = lowerMechanical theta tau n := by
  classical
  obtain ⟨theta, hirr, ht0, ht1, htheta⟩ := balanced_common_slope c s hc
  let v (i : ℕ) : ℝ := (ones c 0 i : ℝ) - i * theta
  have hord (i j : ℕ) (hij : i < j) (hj : j ≤ s) : |v j - v i| < 1 := by
    have hd := htheta i (j - i) (by omega) (by omega)
    have hs := ones_add c 0 i (j - i)
    simp only [zero_add, Nat.add_sub_of_le hij.le] at hs
    have hsr : (ones c 0 j : ℝ) = (ones c 0 i : ℝ) + ones c i (j - i) := by exact_mod_cast hs
    have heq : v j - v i = (ones c i (j - i) : ℝ) - (j - i : ℝ) * theta := by
      dsimp [v]
      rw [hsr]
      ring
    rw [heq]
    simpa only [Nat.cast_sub hij.le] using hd
  have hdiam (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s) : |v j - v i| < 1 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hord i j hij hj
    · simp
    · rw [abs_sub_comm]
      exact hord j i hji hi
  let values := (Finset.range (s + 1)).image v
  have hne : values.Nonempty := ⟨v 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  let tau := values.max' hne
  have hupper (i : ℕ) (hi : i ≤ s) : v i ≤ tau :=
    values.le_max' _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp (Finset.max'_mem values hne)
  have hgap (i : ℕ) (hi : i ≤ s) : tau - v i < 1 := by
    change values.max' hne - v i < 1
    rw [← hjv]
    exact (abs_lt.mp (hdiam i j hi (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).2
  have htau0 : 0 ≤ tau := by simpa [v] using hupper 0 (by omega)
  have htau1 : tau < 1 := by simpa [v] using hgap 0 (by omega)
  have hfloor (i : ℕ) (hi : i ≤ s) : ⌊(i : ℝ) * theta + tau⌋ = ones c 0 i := by
    apply Int.floor_eq_iff.mpr
    have hu := hupper i hi
    have hg := hgap i hi
    dsimp [v] at hu hg
    constructor <;> linarith
  refine ⟨theta, tau, hirr, ht0, ht1, htau0, htau1, ?_⟩
  intro n hn
  dsimp [lowerMechanical]
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    hfloor (n + 1) (by omega), hfloor n (by omega), ones_succ]
  simp

/-- Shifting an intercept by less than one changes each floor by zero or one. -/
theorem floor_phase_bounds (x z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ ⌊x + z⌋ - ⌊x⌋ ∧ ⌊x + z⌋ - ⌊x⌋ ≤ 1 := by
  have hlo := Int.floor_mono (show x ≤ x + z by linarith)
  have hhi : ⌊x + z⌋ < ⌊x⌋ + 2 := Int.floor_lt.mpr (by
    push_cast
    linarith [Int.lt_floor_add_one x])
  omega

/-- A key with m+1 possible values identifies every length-m mechanical word. -/
noncomputable def mechanicalKey (theta z : ℝ) (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range m, (⌊((k : ℝ) + 1) * theta + z⌋ - ⌊((k : ℝ) + 1) * theta⌋)

theorem mechanicalKey_bounds (theta z : ℝ) (m : ℕ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ mechanicalKey theta z m ∧ mechanicalKey theta z m ≤ (m : ℤ) := by
  constructor
  · exact Finset.sum_nonneg (fun k _ => (floor_phase_bounds _ z hz0 hz1).1)
  · calc
      _ ≤ ∑ _k ∈ Finset.range m, (1 : ℤ) :=
        Finset.sum_le_sum (fun k _ => (floor_phase_bounds _ z hz0 hz1).2)
      _ = _ := by simp

/-- Equal keys force equality of all prefix floors and hence all letters. -/
theorem mechanicalKey_identifies (theta z z' : ℝ) (m : ℕ)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (hz'0 : 0 ≤ z') (hz'1 : z' < 1)
    (hkey : mechanicalKey theta z m = mechanicalKey theta z' m) :
    ∀ k < m, lowerMechanical theta z k = lowerMechanical theta z' k := by
  have ordered (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
      (hab : a ≤ b) (hkey : mechanicalKey theta a m = mechanicalKey theta b m) :
      ∀ k ≤ m, ⌊(k : ℝ) * theta + a⌋ = ⌊(k : ℝ) * theta + b⌋ := by
    have hnonneg (k : ℕ) : 0 ≤
        ⌊((k : ℝ) + 1) * theta + b⌋ - ⌊((k : ℝ) + 1) * theta + a⌋ :=
      sub_nonneg.mpr (Int.floor_mono (by linarith))
    have hsum : (∑ k ∈ Finset.range m,
        (⌊((k : ℝ) + 1) * theta + b⌋ - ⌊((k : ℝ) + 1) * theta + a⌋)) = 0 := by
      simp only [mechanicalKey, Finset.sum_sub_distrib] at hkey ⊢
      omega
    intro k hk
    by_cases hk0 : k = 0
    · subst k
      simp [Int.floor_eq_zero_iff.mpr ⟨ha0, ha1⟩, Int.floor_eq_zero_iff.mpr ⟨hb0, hb1⟩]
    · have hb := Finset.single_le_sum (f := fun j : ℕ =>
          ⌊((j : ℝ) + 1) * theta + b⌋ - ⌊((j : ℝ) + 1) * theta + a⌋)
          (fun j _ => hnonneg j) (Finset.mem_range.mpr (show k - 1 < m by omega))
      rw [hsum] at hb
      have hnn := hnonneg (k - 1)
      have heq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [heq] at hb hnn
      omega
  have hfloor : ∀ k ≤ m, ⌊(k : ℝ) * theta + z⌋ = ⌊(k : ℝ) * theta + z'⌋ := by
    rcases le_total z z' with hle | hle
    · exact ordered z z' hz0 hz1 hz'0 hz'1 hle hkey
    · intro k hk
      exact (ordered z' z hz'0 hz'1 hz0 hz1 hle hkey.symm k hk).symm
  intro k hk
  dsimp [lowerMechanical]
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
    hfloor (k + 1) (by omega), hfloor k (by omega)]

/-- Taking a suffix of a mechanical word changes its intercept to a circle
phase. This identity includes phases that fall exactly on a cut. -/
theorem lowerMechanical_shift (theta tau : ℝ) (a k : ℕ) :
    lowerMechanical theta tau (a + k) =
      lowerMechanical theta (Int.fract ((a : ℝ) * theta + tau)) k := by
  have hfloor (j : ℕ) : ⌊((a + j : ℕ) : ℝ) * theta + tau⌋ =
      ⌊(j : ℝ) * theta + Int.fract ((a : ℝ) * theta + tau)⌋ + ⌊(a : ℝ) * theta + tau⌋ := by
    have heq : ((a + j : ℕ) : ℝ) * theta + tau =
        ((j : ℝ) * theta + Int.fract ((a : ℝ) * theta + tau)) +
          (⌊(a : ℝ) * theta + tau⌋ : ℝ) := by
      rw [Int.fract]
      push_cast
      ring
    rw [heq, Int.floor_add_intCast]
  dsimp [lowerMechanical]
  rw [show ((a + k : ℕ) : ℝ) + 1 = ((a + (k + 1) : ℕ) : ℝ) by push_cast; ring,
    hfloor (k + 1), hfloor k]
  push_cast
  ring

/-- At most m+1 mechanical factors gives an early repeated length-m factor.
This is the pigeonhole step of `prop:four-thirds-balanced`. -/
theorem mechanical_early_repeat (theta tau : ℝ) (m : ℕ) :
    ∃ i j : ℕ, i < j ∧ j ≤ m + 1 ∧
      ∀ k < m, lowerMechanical theta tau (i + k) = lowerMechanical theta tau (j + k) := by
  classical
  let key (i : ℕ) := mechanicalKey theta (Int.fract ((i : ℝ) * theta + tau)) m
  let keys := Finset.Icc (0 : ℤ) (m : ℤ)
  have hcard : keys.card < (Finset.range (m + 2)).card := by simp [keys]
  have hmem (i : ℕ) : key i ∈ keys :=
    Finset.mem_Icc.mpr (mechanicalKey_bounds theta _ m (Int.fract_nonneg _) (Int.fract_lt_one _))
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := key) (fun i _ => hmem i)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hmatch : ∀ k < m, lowerMechanical theta tau (i + k) = lowerMechanical theta tau (j + k) := by
    intro k hk
    rw [lowerMechanical_shift, lowerMechanical_shift]
    exact mechanicalKey_identifies theta _ _ m (Int.fract_nonneg _) (Int.fract_lt_one _)
      (Int.fract_nonneg _) (Int.fract_lt_one _) heq k hk
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, by omega, hmatch⟩
  · exact ⟨j, i, hji, by omega, fun k hk => (hmatch k hk).symm⟩

/-- The same early repeat for any coding of a finite balanced binary prefix. -/
theorem balanced_early_repeat (c : ℕ → Bool) (s m : ℕ) (hc : BalancedPrefix c s)
    (hfit : 2 * m + 1 ≤ s) (phi : Bool → ℤ) :
    ∃ i j : ℕ, i < j ∧ j ≤ m + 1 ∧ j + m ≤ s ∧
      ∀ k < m, phi (c (i + k)) = phi (c (j + k)) := by
  obtain ⟨theta, tau, _, _, _, _, _, hrepr⟩ := balanced_mechanical_representation c s hc
  obtain ⟨i, j, hij, hj, hmatch⟩ := mechanical_early_repeat theta tau m
  refine ⟨i, j, hij, hj, by omega, ?_⟩
  intro k hk
  have hbi := hrepr (i + k) (by omega)
  have hbj := hrepr (j + k) (by omega)
  have heq : binaryLetter c (i + k) = binaryLetter c (j + k) := hbi.trans ((hmatch k hk).trans hbj.symm)
  have heq' : c (i + k) = c (j + k) := by
    dsimp [binaryLetter] at heq
    cases hci : c (i + k) <;> cases hcj : c (j + k) <;> simp_all
  rw [heq']

/-- First balanced-prefix height bound of `prop:four-thirds-balanced`, with
arbitrary fixed coding into canonical carries. -/
theorem four_thirds_balanced_height_main (z : ℤ) (hz : 0 < z) (s : ℕ)
    (c : ℕ → Bool) (phi : Bool → ℤ) (hc : BalancedPrefix c s)
    (hcode : ∀ n < s, carry 4 3 (ceilingOrbit 4 3 z) n = phi (c n)) :
    (3 / 4 : ℝ) * (9 / 4 : ℝ) ^ ((s - 1) / 2) - 2 ≤ (z : ℝ) := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  by_cases hs : s = 0
  · subst s
    norm_num
    linarith
  let m := (s - 1) / 2
  obtain ⟨i, j, hij, hj, hjm, hmatch⟩ := balanced_early_repeat c s m hc (by dsimp [m]; omega) phi
  have hrep := canonical_repeated_factor_bound 4 3 z (by norm_num) (by norm_num)
    (show IsCoprime (4 : ℤ) 3 from ⟨1, -1, by norm_num⟩) hz i j m hij (by
      intro k hk
      rw [hcode (j + k) (by omega), hcode (i + k) (by omega)]
      exact (hmatch k hk).symm)
  norm_num at hrep
  have hbound : (3 : ℝ) ^ m < ((z : ℝ) + 2) * (4 / 3 : ℝ) ^ (m + 1) := by
    calc
      _ < ((z : ℝ) + 2) * (4 / 3 : ℝ) ^ j := lt_of_le_of_lt hrep.1 hrep.2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) hj) (by linarith)
  have heq : ((3 / 4 : ℝ) * (9 / 4 : ℝ) ^ m) * (4 / 3 : ℝ) ^ (m + 1) = (3 : ℝ) ^ m := by
    rw [pow_succ]
    calc
      _ = ((9 / 4 : ℝ) ^ m * (4 / 3 : ℝ) ^ m) * ((3 / 4 : ℝ) * (4 / 3 : ℝ)) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [← heq] at hbound
  have hh := (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ (m + 1))).mp hbound
  linarith

/-- Second balanced-prefix height bound of `prop:four-thirds-balanced`. -/
theorem four_thirds_balanced_height (z : ℤ) (hz : 0 < z) (s : ℕ)
    (c : ℕ → Bool) (phi : Bool → ℤ) (hc : BalancedPrefix c s)
    (hcode : ∀ n < s, carry 4 3 (ceilingOrbit 4 3 z) n = phi (c n)) :
    (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ s - 2 ≤ (z : ℝ) := by
  have hh := four_thirds_balanced_height_main z hz s c phi hc hcode
  let m := (s - 1) / 2
  have hs : s ≤ 2 * m + 2 := by dsimp [m]; omega
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hs
  have heq : (3 / 2 : ℝ) ^ (2 * m + 2) = (9 / 4 : ℝ) ^ m * (9 / 4 : ℝ) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_succ]
    norm_num
  rw [heq] at hp
  change (3 / 4 : ℝ) * (9 / 4 : ℝ) ^ m - 2 ≤ (z : ℝ) at hh
  nlinarith

/-- The final explicit s>=8 consequence of `prop:four-thirds-balanced`. -/
theorem four_thirds_balanced_height_large (z : ℤ) (hz : 0 < z) (s : ℕ) (hs : 8 ≤ s)
    (c : ℕ → Bool) (phi : Bool → ℤ) (hc : BalancedPrefix c s)
    (hcode : ∀ n < s, carry 4 3 (ceilingOrbit 4 3 z) n = phi (c n)) :
    (3 / 2 : ℝ) ^ ((s : ℝ) / 2) ≤ (z : ℝ) := by
  have hh := four_thirds_balanced_height z hz s c phi hc hcode
  let y : ℝ := (3 / 2 : ℝ) ^ ((s : ℝ) / 2)
  have hy2 : y ^ 2 = (3 / 2 : ℝ) ^ s := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    rw [show (s : ℝ) / 2 * (2 : ℝ) = (s : ℝ) by ring, Real.rpow_natCast]
  have hybig : (3 / 2 : ℝ) ^ (4 : ℕ) ≤ y := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsr : (8 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  rw [← hy2] at hh
  norm_num at hybig
  change y ≤ (z : ℝ)
  nlinarith [sq_nonneg (y - 5)]

end DleenMath.IntervalEndpoints
