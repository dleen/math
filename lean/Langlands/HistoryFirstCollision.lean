import Langlands.HistoryClassification

/-! An earliest state collision simultaneously identifies the transient length
and the primitive eventual period. No bound on either is assumed. -/

namespace Langlands.History

/-- Distinct forward states up to, but excluding, the first repeated state. -/
def DistinctBefore (f : ℕ → ℕ) (n N : ℕ) : Prop :=
  Set.InjOn (fun i => (f^[i]) n) (Set.Iio N)

/-- Data from the first repeated state of a deterministic orbit. -/
structure FirstCollision (f : ℕ → ℕ) (n t p : ℕ) : Prop where
  pos : 0 < p
  returns : (f^[p]) ((f^[t]) n) = (f^[t]) n
  distinct : DistinctBefore f n (t+p)

theorem exists_firstCollision {f : ℕ → ℕ} {n : ℕ} (hp : EventuallyPeriodic f n) :
    ∃ t p, FirstCollision f n t p := by
  classical
  have hx : ∃ j : ℕ, ∃ i < j, (f^[i]) n = (f^[j]) n := by
    obtain ⟨t,p,hp,he⟩ := hp
    exact ⟨p+t,t,by omega,by simpa only [Function.iterate_add_apply] using he.symm⟩
  let j := Nat.find hx
  obtain ⟨i,hij,he⟩ := Nat.find_spec hx
  change i < j at hij
  change (f^[i]) n = (f^[j]) n at he
  refine ⟨i,j-i,by omega,?_,?_⟩
  · rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, eq_comm]
  · intro a ha b hb hab
    change a < i + (j-i) at ha
    change b < i + (j-i) at hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min hx (by omega : b < j) ⟨a,hlt,hab⟩
    · exact Nat.find_min hx (by omega : a < j) ⟨b,hgt,hab.symm⟩

theorem FirstCollision.leastLag {f : ℕ → ℕ} {n t p : ℕ}
    (h : FirstCollision f n t p) : LeastLag f n p := by
  rintro ⟨s,q,hq,hqp,he⟩
  let N := p*(s+1)+t
  have hperiod : Function.IsPeriodicPt f p ((f^[t]) n) := h.returns
  have hN : (f^[N]) n = (f^[t]) n := by
    rw [show N = p*(s+1)+t from rfl, Function.iterate_add_apply]
    exact hperiod.mul_const (s+1)
  have hsN : s ≤ N := by
    have := Nat.le_mul_of_pos_left (s+1) h.pos
    dsimp only [N]; omega
  have hNq : Function.IsPeriodicPt f q ((f^[N]) n) := by
    have hper : Function.IsPeriodicPt f q ((f^[s]) n) := he
    have := hper.apply_iterate (N-s)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hsN] at this
  rw [hN] at hNq
  have hpair : (f^[q+t]) n = (f^[t]) n := by
    rw [Function.iterate_add_apply]; exact hNq
  have ht := h.distinct (show q+t ∈ Set.Iio (t+p) from by change q+t<t+p; omega)
    (show t ∈ Set.Iio (t+p) from by change t<t+p; omega) hpair
  omega

end Langlands.History
