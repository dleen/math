import DleenMath.NegativeHaarDrift.Completion

/-! # Full-shift coding by complete residue classes -/
namespace DleenMath.NegativeHaarDrift.Completion
open PowerSeries Set
open scoped Classical PowerSeries.WithPiTopology
variable {k : Type*} [Field k]

noncomputable def itinerary (b p : ℕ) (f : PowerSeries k) (n : ℕ) : Fin b → k :=
  head b ((U b p)^[n] f)

theorem itinerary_shift (b p : ℕ) (f : PowerSeries k) :
    itinerary b p (U b p f) = fun n => itinerary b p f (n + 1) := by
  funext n
  exact congrArg (head b) (Function.iterate_succ_apply _ _ _).symm

theorem same_head_difference {b : ℕ} {f g : PowerSeries k} (hh : head b f = head b g) :
    f - g = X ^ b * (tail b f - tail b g) := by
  have hf := join_head_tail b f
  have hg : join (head b f) (tail b g) = g := by rw [hh, join_head_tail]
  calc
    f - g = join (head b f) (tail b f) - join (head b f) (tail b g) :=
      congrArg₂ (fun x y : PowerSeries k => x - y) hf.symm hg.symm
    _ = _ := by unfold join; ring

theorem same_head_U_difference {b p : ℕ} {f g : PowerSeries k} (hh : head b f = head b g) :
    U b p f - U b p g = multiplier b p (head b f) * (tail b f - tail b g) := by
  have hf := join_head_tail b f
  have hg : join (head b f) (tail b g) = g := by rw [hh, join_head_tail]
  calc
    U b p f - U b p g = U b p (join (head b f) (tail b f)) - U b p (join (head b f) (tail b g)) :=
      congrArg₂ (fun x y : PowerSeries k => U b p x - U b p y) hf.symm hg.symm
    _ = _ := branch_difference b p (head b f) (tail b f) (tail b g)

theorem lift_difference_divisibility {b p n : ℕ} (hb : 0 < b) (hp : 0 < p)
    {f g : PowerSeries k} (hh : head b f = head b g)
    (hdiv : X ^ (b * n) ∣ U b p f - U b p g) : X ^ (b * (n + 1)) ∣ f - g := by
  obtain ⟨z, hz⟩ := hdiv
  have he := same_head_U_difference (p := p) hh
  obtain ⟨u, hu⟩ := multiplier_isUnit hb hp (head b f)
  have ht : tail b f - tail b g = (↑(u⁻¹) : PowerSeries k) * (X ^ (b * n) * z) := by
    calc
      _ = (↑(u⁻¹) : PowerSeries k) * ((↑u : PowerSeries k) * (tail b f - tail b g)) := (u.inv_mul_cancel_left _).symm
      _ = _ := by rw [hu, ← he, hz]
  refine ⟨(↑(u⁻¹) : PowerSeries k) * z, ?_⟩
  rw [same_head_difference hh, ht, show b * (n + 1) = b + b * n by ring, pow_add]
  ring

/-- Equal first `N` residue digits force equal first `bN` coefficients. -/
theorem same_prefix_divisible {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (N : ℕ)
    (f g : PowerSeries k) (h : ∀ i < N, itinerary b p f i = itinerary b p g i) :
    X ^ (b * N) ∣ f - g := by
  induction N generalizing f g with
  | zero => simp
  | succ N ih =>
    apply lift_difference_divisibility hb hp (h 0 (by omega))
    apply ih
    intro i hi
    exact h (i + 1) (by omega)

/-- The complete residue itinerary determines a unique series. -/
theorem itinerary_injective {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    Function.Injective (itinerary (k := k) b p) := by
  intro f g h
  apply sub_eq_zero.mp
  ext j
  have hd := same_prefix_divisible hb hp (j + 1) f g (fun i _ => congrFun h i)
  have hc := PowerSeries.X_pow_dvd_iff.mp hd j (by nlinarith)
  simpa using hc

/-- A genuine inverse branch, obtained from the checked affine bijection. -/
noncomputable def inverseBranch {b p : ℕ} (hb : 0 < b) (hp : 0 < p)
    (r : Fin b → k) (g : PowerSeries k) : PowerSeries k :=
  join r (Classical.choose ((branch_bijective hb hp r).surjective g))

@[simp] theorem head_inverseBranch {b p : ℕ} (hb : 0 < b) (hp : 0 < p)
    (r : Fin b → k) (g : PowerSeries k) : head b (inverseBranch hb hp r g) = r := by
  simp [inverseBranch]

@[simp] theorem U_inverseBranch {b p : ℕ} (hb : 0 < b) (hp : 0 < p)
    (r : Fin b → k) (g : PowerSeries k) : U b p (inverseBranch hb hp r g) = g := by
  rw [inverseBranch, U_join]
  exact Classical.choose_spec ((branch_bijective hb hp r).surjective g)

noncomputable def realizePrefix {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    ℕ → (ℕ → Fin b → k) → PowerSeries k
  | 0, _ => 0
  | N + 1, w => inverseBranch hb hp (w 0) (realizePrefix hb hp N (fun i => w (i + 1)))

theorem realizePrefix_spec {b p : ℕ} (hb : 0 < b) (hp : 0 < p)
    (N : ℕ) (w : ℕ → Fin b → k) :
    ∀ i < N, itinerary b p (realizePrefix hb hp N w) i = w i := by
  induction N generalizing w with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    cases i with
    | zero => simp [itinerary, realizePrefix]
    | succ i =>
      change head b ((U b p)^[i + 1] (realizePrefix hb hp (N + 1) w)) = _
      rw [Function.iterate_succ_apply, realizePrefix, U_inverseBranch]
      exact ih (fun j => w (j + 1)) i (by omega)

section Topology
variable [TopologicalSpace k] [DiscreteTopology k] [Fintype k]

theorem continuous_itinerary (b p : ℕ) : Continuous (itinerary (k := k) b p) := by
  apply continuous_pi
  intro n
  exact (continuous_head b).comp ((continuous_U b p).iterate n)

/-- Every infinite residue word is realized by a power series. Compactness
of the actual completion supplies the limit of the finite realizations. -/
theorem itinerary_surjective {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    Function.Surjective (itinerary (k := k) b p) := by
  intro w
  let C : ℕ → Set (PowerSeries k) := fun N => {f | ∀ i < N, itinerary b p f i = w i}
  have hclosed : ∀ N, IsClosed (C N) := by
    intro N
    have hC : C N = ⋂ i : ℕ, ⋂ _hi : i < N, {f : PowerSeries k | itinerary b p f i = w i} := by
      ext f
      simp [C]
    rw [hC]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro hi
    exact isClosed_eq ((continuous_apply i).comp (continuous_itinerary b p)) continuous_const
  have hnonempty : ∀ N, (C N).Nonempty := by
    intro N
    exact ⟨realizePrefix hb hp N w, realizePrefix_spec hb hp N w⟩
  have hnested : ∀ N, C (N + 1) ⊆ C N := by
    intro N f hf i hi
    exact hf i (by omega)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    hnested hnonempty (hclosed 0).isCompact hclosed
  refine ⟨f, ?_⟩
  funext i
  exact (Set.mem_iInter.mp hf (i + 1)) i (by omega)

/-- The full-shift topological conjugacy in Theorem `exact`. Together with
`itinerary_shift`, this is coding by all `|k|^b` residue symbols. -/
theorem itinerary_isHomeomorph {b p : ℕ} (hb : 0 < b) (hp : 0 < p) :
    IsHomeomorph (itinerary (k := k) b p) := by
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_itinerary b p, itinerary_injective hb hp, itinerary_surjective hb hp⟩

theorem residue_alphabet_card (b : ℕ) : Fintype.card (Fin b → k) = Fintype.card k ^ b := by simp
end Topology

end DleenMath.NegativeHaarDrift.Completion
