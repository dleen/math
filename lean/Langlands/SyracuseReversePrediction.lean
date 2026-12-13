import Langlands.SyracuseMeasureBook.Words

/-!
# Predicting the incoming Syracuse gap from the endpoint

A vote uses only the endpoint modulo a power of three. The proof follows a
moving interval of auxiliary clock cutoffs. Its common subinterval is public.
All words are in composition order, most recent gap first.
-/

namespace Langlands.SyracuseReversePrediction
open Langlands.SyracuseMeasureBook Finset
noncomputable section
open scoped Classical

/-- The two integer coordinates of an inverse history at a fixed endpoint. -/
def code (j : ℕ) (w : List ℕ) := (wordClock w, wordNum w / 3 ^ j)

/-- The integer numerator cutoff and the exact ternary compatibility test. -/
def admissible (z j k A : ℕ) : Set (List ℕ) :=
  {w | Positive w ∧ w.length = j ∧ wordClock w ≤ k ∧
    wordNum w ≤ j * A * 3 ^ j ∧ wordNum w ≡ 2 ^ wordClock w * z [MOD 3 ^ j]}

private theorem code_maps (z j k A : ℕ) : Set.MapsTo (code j) (admissible z j k A)
    (↑(range (k+1) ×ˢ range (j*A+1))) := by
  rintro w ⟨_, _, hc, hn, _⟩
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by rw [mul_comm]; exact hn)))⟩

private theorem code_inj (z j k A : ℕ) :
    Set.InjOn (code j) (admissible z j k A) := by
  rintro u ⟨pu,lu,_,_,ru⟩ v ⟨pv,lv,_,_,rv⟩ h
  obtain ⟨hc,hq⟩ := Prod.mk.inj h
  rw [hc] at ru
  exact wordNum_injective_of_length_and_clock pu pv (lu.trans lv.symm) hc
    (Nat.ext_div_modEq hq (ru.trans rv.symm))

def histories (z j k A : ℕ) : Finset (List ℕ) :=
  (Set.Finite.of_injOn (code_maps z j k A) (code_inj z j k A) (finite_toSet _)).toFinset

@[simp] theorem mem_histories {w : List ℕ} {z j k A : ℕ} :
    w ∈ histories z j k A ↔ w ∈ admissible z j k A := Set.Finite.mem_toFinset _

theorem count_le (z j k A : ℕ) : (histories z j k A).card ≤ (k+1)*(j*A+1) := by
  have hx : (↑(histories z j k A) : Set (List ℕ)) = admissible z j k A := by
    ext; simp
  have hm := code_maps z j k A
  have hi := code_inj z j k A
  rw [← hx] at hm hi
  simpa using card_le_card_of_injOn (code j) hm hi

theorem endpoint_only {z y j k A : ℕ} (he : z ≡ y [MOD 3 ^ j]) :
    histories z j k A = histories y j k A := by
  ext w
  simp only [mem_histories, admissible, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h => h.trans (he.mul_left _),
      fun h => h.trans (he.symm.mul_left _)⟩

/-- Clearing the old inverse slope adds precisely one term to the numerator.
The cap allows this operation without checking any other prefixes. -/
theorem extend {x z g j k l A : ℕ} {w : List ℕ}
    (hw : w ∈ histories x j k A) (hg : 0 < g) (hedge : 2^g*z = 3*x + 1)
    (hkl : k + g ≤ l) (hcap : 2^k ≤ A * 3^j) :
    g :: w ∈ histories z (j+1) l A := by
  obtain ⟨hp,hl,hk,hB,hr⟩ := mem_histories.mp hw
  have hpow : 2 ^ wordClock w ≤ A * 3 ^ j :=
    (Nat.pow_le_pow_right (by decide) hk).trans hcap
  refine mem_histories.mpr ⟨?_, by simp [hl], ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact hg
    · exact hp e h
  · change g + wordClock w ≤ l
    omega
  · rw [wordNum, pow_succ]
    nlinarith only [hB,hpow, Nat.zero_le (A*3^j)]
  · have r := (hr.mul_left' 3).add_left (2 ^ wordClock w)
    rw [wordNum, show wordClock (g::w) = wordClock w + g by simp [wordClock, add_comm],
      pow_add 2, mul_assoc _ _ z, hedge, pow_succ']
    convert r using 1
    ring

def branch (s : Finset (List ℕ)) (g : ℕ) := s.filter (fun w => w.head? = some g)

/-- Vote for a strict majority, with 1 as the fallback. -/
def vote (s : Finset (List ℕ)) : ℕ :=
  if h : ∃ g, s.card < 2 * (branch s g).card then h.choose else 1

theorem wrong_vote {s : Finset (List ℕ)} {g : ℕ} (h : vote s ≠ g) :
    2 * (branch s g).card ≤ s.card := by
  by_contra! hg
  have ex : ∃ f, s.card < 2 * (branch s f).card := ⟨g,hg⟩
  have hf : s.card < 2 * (branch s (vote s)).card := by
    rw [vote, dite_eq_left ex]
    exact ex.choose_spec
  have hd : Disjoint (branch s (vote s)) (branch s g) := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact h (Option.some.inj ((mem_filter.mp hw).2.symm.trans (mem_filter.mp hw').2))
  have hm := card_le_card (union_subset (filter_subset _ s) (filter_subset _ s) :
      branch s (vote s) ∪ branch s g ⊆ s)
  rw [card_union_of_disjoint hd] at hm
  omega

theorem branch_bound {x z g j k l A : ℕ} (hg : 0 < g) (hedge : 2^g*z = 3*x + 1)
    (hkl : k + g ≤ l) (hcap : 2^k ≤ A * 3^j) :
    (histories x j k A).card ≤ (branch (histories z (j+1) l A) g).card := by
  apply card_le_card_of_injOn (List.cons g)
  · intro w hw
    exact mem_filter.mpr ⟨extend hw hg hedge hkl hcap, rfl⟩
  · intro u _ v _ h
    exact (List.cons.inj h).2

def bits (s : Finset (List ℕ)) := Nat.log 2 s.card
def miss (s : Finset (List ℕ)) (g : ℕ) : ℕ := if vote s = g then 0 else 1

theorem step {x z g j k l A : ℕ} (hg : 0 < g) (hedge : 2^g*z = 3*x + 1)
    (hkl : k + g ≤ l) (hcap : 2^k ≤ A * 3^j)
    (hp : (histories x j k A).Nonempty) :
    bits (histories x j k A) + miss (histories z (j+1) l A) g ≤
      bits (histories z (j+1) l A) := by
  have h := branch_bound hg hedge hkl hcap
  unfold bits miss
  split
  · rw [Nat.add_zero]
    exact Nat.log_mono_right (h.trans (card_le_card (filter_subset _ _)))
  · next hn =>
      rw [← Nat.log_mul_base (by decide) (card_pos.mpr hp).ne']
      apply Nat.log_mono_right
      have := wrong_vote hn
      omega

def base (j : ℕ) := Nat.log 2 (3^j)
def scale (W : ℕ) := 2^(3*W)
def score (W x j b : ℕ) :=
  ∑ c ∈ range (2*W+1), bits (histories x j (b+c) (scale W))

def losses (W z j g : ℕ) :=
  ∑ c ∈ range (W+1), miss (histories z j (base j + W + c) (scale W)) g

theorem shared_offsets {W j b : ℕ} (f : ℕ → ℕ)
    (lo : base j ≤ b) (hi : b ≤ base j + W) :
    ∑ c ∈ range (W+1), f (base j + W + c) ≤ ∑ c ∈ range (2*W+1), f (b+c) := by
  let d := base j + W - b
  have hsub : range (d + (W+1)) ⊆ range (2*W+1) := range_mono (by unfold d; omega)
  have h := sum_le_sum_of_subset hsub (f := fun c => f (b+c))
  rw [sum_range_add] at h
  have he : ∀ c, b + (d+c) = base j + W + c := by intro c; unfold d; omega
  simp_rw [he] at h
  exact (Nat.le_add_left _ _).trans h

theorem pow_cap {b j W c : ℕ} (hi : b ≤ base j + W) (hc : c ≤ 2*W) :
    2^(b+c) ≤ scale W * 3^j := by
  calc
    _ ≤ 2^(3*W + base j) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by positivity))

theorem row_step {x z g j b b' W : ℕ} (hg : 0 < g) (hedge : 2^g*z = 3*x + 1)
    (hi : b ≤ base j + W) (lo' : base (j+1) ≤ b') (hi' : b' ≤ base (j+1) + W)
    (hshift : b + g ≤ b')
    (hp : ∀ c, c ≤ 2*W → (histories x j (b+c) (scale W)).Nonempty) :
    score W x j b + losses W z (j+1) g ≤ score W z (j+1) b' := by
  unfold score losses
  apply (Nat.add_le_add_left (shared_offsets (fun k => miss (histories z (j+1) k (scale W)) g)
    lo' hi') _).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  have h := Nat.le_of_lt_succ (mem_range.mp hc)
  exact step hg hedge (by omega) (pow_cap hi h) (hp c h)

/-- Total number of votes against a given incoming gap. -/
def panel (W h z g : ℕ) := ∑ j ∈ range h, losses W z (j+1) g

/-- The only endpoint data used by the predictor. -/
def predict (W h z : ℕ) :=
  if hp : ∃ g, 2 * panel W h (z % 3^h) g < h*(W+1) then hp.choose else 1

theorem panel_mod (W h z g : ℕ) : panel W h (z % 3^h) g = panel W h z g := by
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro c _
  have he : z % 3^h ≡ z [MOD 3^(j+1)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 (mem_range.mp hj)) (Nat.mod_modEq _ _)
  rw [endpoint_only he]

theorem vote_cost (W h z g : ℕ) :
    (if predict W h z = g then 0 else h*(W+1)) ≤ 2 * panel W h z g := by
  split
  · exact Nat.zero_le _
  · next hw =>
      by_contra! bad
      rw [← panel_mod] at bad
      have hex : ∃ f, 2 * panel W h (z % 3^h) f < h*(W+1) := ⟨g,bad⟩
      have hwin : 2 * panel W h (z % 3^h) (predict W h z) < h*(W+1) := by
        rw [predict, dite_eq_left hex]
        exact hex.choose_spec
      have hpair : h*(W+1) ≤ panel W h (z % 3^h) g +
          panel W h (z % 3^h) (predict W h z) := by
        unfold panel
        rw [← sum_add_distrib, show h * (W+1) = ∑ _j ∈ range h, (W+1) by simp]
        apply sum_le_sum
        intro j _
        unfold losses
        rw [← sum_add_distrib]
        conv_lhs => rw [show W+1 = ∑ _c ∈ range (W+1), 1 by simp]
        apply sum_le_sum
        intro c _
        unfold miss
        split <;> split <;> omega
      omega

/-- The exact positive gap equations. -/
structure Path (N : ℕ) (x g : ℕ → ℕ) : Prop where
  positive : ∀ t < N, 0 < g t
  edge : ∀ t < N, 2 ^ g t * x (t+1) = 3 * x t + 1

/-- A certificate of bounded drawdown, indexed by time and depth. -/
structure Budget (N W : ℕ) (g : ℕ → ℕ) (b : ℕ → ℕ → ℕ) : Prop where
  lo : ∀ t j, base j ≤ b t j
  hi : ∀ t j, b t j ≤ base j + W
  advance : ∀ t < N, ∀ j, b t j + g t ≤ b (t+1) (j+1)

variable {N W : ℕ} {x g : ℕ → ℕ} {b : ℕ → ℕ → ℕ}

theorem valid_history (P : Path N x g) (Q : Budget N W g b) {t j c : ℕ}
    (ht : t ≤ N) (hj : j ≤ t) (hc : c ≤ 2*W) :
    (histories (x t) j (b t j + c) (scale W)).Nonempty := by
  induction j generalizing t with
  | zero =>
    refine ⟨[], mem_histories.mpr ?_⟩
    simp [admissible, Positive, wordClock, wordNum, Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨w,hw⟩ := ih (t := t) (by omega) (by omega)
    have ha : b t j + g t ≤ b t.succ (j+1) := Q.advance t ht j
    exact ⟨g t :: w, extend hw (P.positive t ht) (P.edge t ht) (by omega) (pow_cap (Q.hi t j) hc)⟩

def cost (W h : ℕ) := (2*W+1) *
  Nat.log 2 ((base h + 3*W + 1)*(h*scale W + 1))

theorem score_le {z j k W : ℕ} (hk : k ≤ base j + W) :
    score W z j k ≤ cost W j := by
  unfold score cost
  rw [show (2*W+1) * Nat.log 2 ((base j + 3*W + 1)*(j*scale W + 1)) =
    ∑ _c ∈ range (2*W+1), Nat.log 2 ((base j + 3*W + 1)*(j*scale W + 1)) by simp]
  apply sum_le_sum
  intro c hc
  have := mem_range.mp hc
  apply Nat.log_mono_right
  exact (count_le _ _ _ _).trans (Nat.mul_le_mul_right _ (by omega))

theorem score_zero (W x b : ℕ) : score W x 0 b = 0 := by
  apply sum_eq_zero
  intro c _
  have hs : histories x 0 (b+c) (scale W) ⊆ {[]} := by
    intro w hw
    exact mem_singleton.mpr (List.length_eq_zero_iff.mp (mem_histories.mp hw).2.1)
  have h := Nat.log_mono_right (b := 2) (card_le_card hs)
  simpa [bits] using h

def potential (W h : ℕ) (b : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (t : ℕ) :=
  ∑ j ∈ range (min t h), score W (x t) j (b t j)

/-- Truncate the diagonal telescoping sum at depth h. The only boundary
charge comes from histories that have reached that depth. -/
theorem amortize (P : Path N x g) (Q : Budget N W g b) (h t : ℕ) (ht : t < N) :
    potential W h b x t + panel W (min t h) (x (t+1)) (g t) ≤
      potential W h b x (t+1) + (if h ≤ t then cost W h else 0) := by
  let F := fun j => score W (x (t+1)) j (b (t+1) j)
  have hh : potential W h b x t + panel W (min t h) (x (t+1)) (g t) ≤
      ∑ j ∈ range (min t h), F (j+1) := by
    unfold potential panel
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact row_step (P.positive t ht) (P.edge t ht) (Q.hi t j) (Q.lo _ _) (Q.hi _ _)
      (Q.advance t ht j) (fun _ hc => valid_history P Q ht.le (by omega) hc)
  have hz : F 0 = 0 := score_zero _ _ _
  rw [← Nat.add_zero (∑ j ∈ range (min t h), F (j+1)), ← hz, ← sum_range_succ'] at hh
  apply hh.trans
  by_cases hth : t < h
  · have he : min t h + 1 = min (t+1) h := by omega
    rw [he]
    exact Nat.le_add_right _ _
  · rw [min_eq_right (by omega : h ≤ t), sum_range_succ]
    unfold potential
    rw [ite_eq_left (by omega : h ≤ t), min_eq_right (by omega : h ≤ t+1)]
    exact Nat.add_le_add_left (score_le (Q.hi _ _)) _

/-- Errors on the N edges excluding the first h. -/
def mistakes (W h : ℕ) (x g : ℕ → ℕ) (N : ℕ) :=
  ((range N).filter fun t => h ≤ t ∧ predict W h (x (t+1)) ≠ g t).card

theorem cost_mono {j h : ℕ} (hj : j ≤ h) : cost W j ≤ cost W h := by
  have hb : base j ≤ base h := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hj)
  unfold cost
  apply Nat.mul_le_mul_left
  apply Nat.log_mono_right
  gcongr

theorem potential_le (Q : Budget N W g b) (h t : ℕ) :
    potential W h b x t ≤ min t h * cost W h := by
  unfold potential
  rw [show min t h * cost W h = ∑ _j ∈ range (min t h), cost W h by simp]
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  exact (score_le (Q.hi t j)).trans (cost_mono (by omega))

theorem mistake_bound (P : Path N x g) (Q : Budget N W g b) (h : ℕ) :
    mistakes W h x g N * (h*(W+1)) ≤ 2 * N * cost W h := by
  suffices ∀ t ≤ N, mistakes W h x g t * (h*(W+1)) ≤
      2 * potential W h b x t + 2 * ((t-h) * cost W h) by
    have hp := potential_le (x := x) Q h N
    have he : 2 * N * cost W h =
        2 * (min N h * cost W h) + 2 * ((N-h) * cost W h) := by
      rw [← mul_add, ← add_mul, show min N h + (N-h) = N by omega, mul_assoc]
    rw [he]
    exact (this N le_rfl).trans (by omega)
  intro t ht
  induction t with
  | zero => simp [potential, mistakes]
  | succ t ih =>
    specialize ih (by omega)
    have ha := amortize P Q h t ht
    have hc := vote_cost W h (x (t+1)) (g t)
    change mistakes W h x g (t+1) * _ ≤ 2 * potential W h b x (t+1) + 2 * ((t+1-h) * cost W h)
    have he : (t+1-h) * cost W h = (t-h) * cost W h + (if h ≤ t then cost W h else 0) := by
      split
      · rw [show t+1-h = t-h+1 by omega, add_mul, one_mul]
      · rw [show t+1-h = t-h by omega, add_zero]
    rw [he]
    unfold mistakes at *
    rw [range_add_one, filter_insert]
    split
    · next he =>
      rw [card_insert_of_notMem (by simp), add_mul, one_mul]
      rw [ite_eq_right he.2] at hc
      rw [min_eq_right he.1] at ha
      omega
    · omega

/-- An inverse derivative bound on every contiguous piece, expressed as a
running maximum. Take d 0 = 1 and update d by max 1 (d * 2^g / 3). -/
structure Drawdown (N W : ℕ) (g : ℕ → ℕ) (d : ℕ → ℚ) : Prop where
  lower : ∀ t, 1 ≤ d t
  upper : ∀ t, d t ≤ 2^W
  update : ∀ t < N, d t * 2^g t ≤ 3 * d (t+1)

def cutoff (d : ℕ → ℚ) (t j : ℕ) := Nat.log 2 ⌊3^j * d t⌋₊

theorem clock_budget {d : ℕ → ℚ} (D : Drawdown N W g d) :
    Budget N W g (cutoff d) := by
  have hlow (t j : ℕ) : 3^j ≤ ⌊3^j * d t⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact le_mul_of_one_le_right (by positivity) (D.lower t)
  constructor
  · exact fun t j => Nat.log_mono_right (hlow t j)
  · intro t j
    have hm : ⌊3^j * d t⌋₊ ≤ 3^j * 2^W := by
      have hd := D.lower t
      rw [← Nat.cast_le (α := ℚ)]
      push_cast
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left (D.upper t) (by positivity))
    apply (Nat.log_mono_right hm).trans
    have eq (r : ℕ) : Nat.log 2 (3^j * 2^r) = base j + r := by
      induction r with
      | zero => simp [base]
      | succ r ih => rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by decide) (by positivity), ih,
          Nat.add_assoc]
    exact (eq W).le
  · intro t ht j
    unfold cutoff
    apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_floor
    rw [pow_add]
    push_cast
    have hp := Nat.pow_log_le_self 2 (ne_of_gt ((by positivity : 0 < 3^j).trans_le (hlow t j)))
    have hd := D.lower t
    have hx : (2:ℚ) ^ Nat.log 2 ⌊3^j * d t⌋₊ ≤ 3^j * d t := by
      have hl := Nat.cast_le (α := ℚ) |>.mpr hp
      push_cast at hl
      exact hl.trans (Nat.floor_le (by positivity))
    calc
      _ ≤ 3^j * d t * 2^g t := by gcongr
      _ ≤ _ := by
        rw [mul_assoc, pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (D.update t ht) (by positivity)

/-- No independence, stationarity, upper bound on x, or initial residue assumption. -/
theorem reverse_prediction {d : ℕ → ℚ} (P : Path N x g)
    (D : Drawdown N W g d) (h : ℕ) :
    mistakes W h x g N * (h*(W+1)) ≤ 2 * N * cost W h :=
  mistake_bound P (clock_budget D) h

end
end Langlands.SyracuseReversePrediction
