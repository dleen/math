import Langlands.HistoryEvents
import Mathlib.Data.Fintype.EquivFin

/-!
# A common forward cut for each component of a finite family

Forward orbit meeting is an equivalence relation for a deterministic map.
For a finite family, choose one starting state in each class and finitely
many meeting clocks. Advancing each representative beyond all those clocks
produces common endpoints with pairwise disjoint forward orbits. This is an
existence statement and makes no periodicity or termination assumption.
-/

namespace Langlands.History

private def componentMeetingSetoid {ι : Type*} (f : ℕ → ℕ) (b : ι → ℕ) : Setoid ι where
  r i l := ∃ u v : ℕ, (f^[u]) (b i) = (f^[v]) (b l)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨0, 0, rfl⟩
    · intro i l h
      obtain ⟨u, v, he⟩ := h
      exact ⟨v, u, he.symm⟩
    · intro i l k hil hlk
      obtain ⟨u, v, huv⟩ := hil
      obtain ⟨a, c, hac⟩ := hlk
      refine ⟨a + u, v + c, ?_⟩
      calc
        (f^[a + u]) (b i) = (f^[a]) ((f^[v]) (b l)) := by
          rw [Function.iterate_add_apply, huv]
        _ = (f^[v]) ((f^[a]) (b l)) := by
          rw [← Function.iterate_add_apply, Nat.add_comm a v, Function.iterate_add_apply]
        _ = (f^[v + c]) (b k) := by rw [hac, Function.iterate_add_apply]

/-- Any finite family under a positivity-preserving deterministic map admits
one positive common forward endpoint per orbit-meeting class. Every endpoint
is used, and distinct endpoints have disjoint forward orbits. The finite
index type may be empty. -/
theorem exists_finite_component_cut {ι : Type*} [Fintype ι]
    (f : ℕ → ℕ) (hf : ∀ n, 0 < n → 0 < f n)
    (b : ι → ℕ) (hb : ∀ i, 0 < b i) :
    ∃ (r : ℕ) (c : Fin r → ℕ) (group : ι → Fin r) (k : ι → ℕ),
      Function.Surjective group ∧
      (∀ a, 0 < c a) ∧
      (∀ i, (f^[k i]) (b i) = c (group i)) ∧
      (∀ a d, a ≠ d → ∀ u v : ℕ, (f^[u]) (c a) ≠ (f^[v]) (c d)) := by
  classical
  let S := componentMeetingSetoid f b
  let Q := Quotient S
  let : Fintype Q := Fintype.ofFinite Q
  let classOf : ι → Q := Quotient.mk S
  let rep : Q → ι := Quotient.out
  have hrep (q : Q) : classOf (rep q) = q := Quotient.out_eq q
  have hmerge (i : ι) : ∃ u v : ℕ, (f^[u]) (b i) = (f^[v]) (b (rep (classOf i))) := by
    exact Quotient.exact (hrep (classOf i)).symm
  choose u v huv using hmerge
  let M := ∑ i, v i
  have hv (i : ι) : v i ≤ M :=
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let c₀ : Q → ℕ := fun q => (f^[M]) (b (rep q))
  let k : ι → ℕ := fun i => (M - v i) + u i
  have hhit (i : ι) : (f^[k i]) (b i) = c₀ (classOf i) := by
    dsimp only [k, c₀]
    rw [Function.iterate_add_apply, huv i, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (hv i)]
  have hpositive (q : Q) : 0 < c₀ q := by
    have hall : ∀ t : ℕ, 0 < (f^[t]) (b (rep q)) := by
      intro t
      induction t with
      | zero => exact hb (rep q)
      | succ t ih =>
          rw [Function.iterate_succ_apply']
          exact hf _ ih
    exact hall M
  have hdisjoint (q q' : Q) (hne : q ≠ q') (a d : ℕ) :
      (f^[a]) (c₀ q) ≠ (f^[d]) (c₀ q') := by
    intro he
    have hrelated : S.r (rep q) (rep q') := by
      refine ⟨a + M, d + M, ?_⟩
      simpa only [Function.iterate_add_apply] using he
    exact hne ((hrep q).symm.trans ((Quotient.sound hrelated).trans (hrep q')))
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun a => c₀ (e.symm a), fun i => e (classOf i), k,
    ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨rep (e.symm a), ?_⟩
    change e (classOf (rep (e.symm a))) = a
    rw [hrep, e.apply_symm_apply]
  · intro a
    exact hpositive (e.symm a)
  · intro i
    simpa only [e.symm_apply_apply] using hhit i
  · intro a d had u v he
    exact hdisjoint (e.symm a) (e.symm d) (fun hq => had (e.symm.injective hq)) u v he

/-- Every finite tuple of positive shortcut sources can be advanced to a
finite tuple of positive, pairwise orbit-disjoint component representatives.
No cycles or hits of one need be supplied; the empty tuple is included. -/
theorem exists_shortcut_component_cut (L : ℕ) (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    ∃ (r : ℕ) (c : Fin r → ℕ) (group : Fin L → Fin r) (k : Fin L → ℕ),
      Function.Surjective group ∧
      (∀ a, 0 < c a) ∧
      (∀ i, (shortcut^[k i]) (b i) = c (group i)) ∧
      (∀ a d, a ≠ d → ∀ u v : ℕ, (shortcut^[u]) (c a) ≠ (shortcut^[v]) (c d)) :=
  exists_finite_component_cut shortcut (fun _ hn => Collatz.shortcutStep_pos hn) b hb

end Langlands.History
