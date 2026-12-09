import DleenMath.WeightedDivisionFlags.Chain

/-! The simultaneous-isotropy dimension bound of Paper 17, Lemma `lem:common-iso`.
The proof works over every field, including characteristic three. -/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

section Isotropy

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

private theorem wedge_zero_of_contraction (a b : W →ₗ[K] K) (u : W)
    (ha : a u ≠ 0) (h : wedge a b u = 0) : wedge a b = 0 := by
  apply LinearMap.ext
  intro p
  apply LinearMap.ext
  intro q
  have hp : a u * b p - a p * b u = 0 := congrArg (fun f : W →ₗ[K] K => f p) h
  have hq : a u * b q - a q * b u = 0 := congrArg (fun f : W →ₗ[K] K => f q) h
  have hh : a u * wedge a b p q = 0 := by
    rw [wedge_apply]
    linear_combination a p * hq - a q * hp
  exact (mul_eq_zero.mp hh).resolve_left ha

theorem nonzero_wedge_contraction_iff (a b : W →ₗ[K] K) (hab : wedge a b ≠ 0) (u : W) :
    wedge a b u = 0 ↔ a u = 0 ∧ b u = 0 := by
  constructor
  · intro h
    have ha : a u = 0 := by
      by_contra ha
      exact hab (wedge_zero_of_contraction a b u ha h)
    have hb : b u = 0 := by
      by_contra hb
      have he : wedge b a u = 0 := by
        rw [wedge_skew]
        simp only [LinearMap.neg_apply, h, neg_zero]
      have hz := wedge_zero_of_contraction b a u hb he
      apply hab
      rw [wedge_skew, hz]
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro q
      simp only [LinearMap.neg_apply, LinearMap.zero_apply, neg_zero]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    ext v
    simp [ha, hb]

theorem wedge_zero_kernel (a b : W →ₗ[K] K) (ha : a ≠ 0) (hab : wedge a b = 0)
    (u : W) (hu : a u = 0) : b u = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  have he : a v * b u - a u * b v = 0 :=
    congrArg (fun B : LinearMap.BilinForm K W => B v u) hab
  rw [hu, zero_mul, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hv

/-- A separating sequence of functionals with constant adjacent area has dimension
at most `ceil(d/2)`. This proves the upper bound without assuming a normal form. -/
theorem constant_area_dimension_bound (f : ℕ → W →ₗ[K] K) {d : ℕ} (hd : 4 ≤ d)
    (hsep : ∀ u : W, (∀ j < d, f j u = 0) → u = 0)
    (harea : ∀ i, i + 1 < d → wedge (f i) (f (i + 1)) = wedge (f 0) (f 1)) :
    Module.finrank K W ≤ (d + 1) / 2 := by
  classical
  by_cases hzero : wedge (f 0) (f 1) = 0
  · let g : Fin ((d + 1) / 2) → W →ₗ[K] K := fun m =>
      if f (2 * m.val) = 0 then f (2 * m.val + 1) else f (2 * m.val)
    let Φ : W →ₗ[K] (Fin ((d + 1) / 2) → K) := LinearMap.pi g
    have hinj : Function.Injective Φ := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro u hu
      apply hsep
      intro j hj
      let m : Fin ((d + 1) / 2) := ⟨j / 2, by omega⟩
      have hg : g m u = 0 := congrFun (show Φ u = 0 from hu) m
      by_cases heven : f (2 * m.val) = 0
      · have hodd : f (2 * m.val + 1) u = 0 := by simpa [g, heven] using hg
        rcases Nat.mod_two_eq_zero_or_one j with hj₀ | hj₁
        · rw [show j = 2 * m.val by dsimp [m]; omega, heven]
          rfl
        · simpa only [show j = 2 * m.val + 1 by dsimp [m]; omega] using hodd
      · have hev : f (2 * m.val) u = 0 := by simpa [g, heven] using hg
        rcases Nat.mod_two_eq_zero_or_one j with hj₀ | hj₁
        · simpa only [show j = 2 * m.val by dsimp [m]; omega] using hev
        · have hidx : 2 * m.val + 1 < d := by dsimp [m]; omega
          have hz := (harea (2 * m.val) hidx).trans hzero
          have hodd := wedge_zero_kernel _ _ heven hz u hev
          simpa only [show j = 2 * m.val + 1 by dsimp [m]; omega] using hodd
    simpa using Φ.finrank_le_finrank_of_injective hinj
  · let g : Fin 2 → W →ₗ[K] K := ![f 0, f 1]
    let Φ : W →ₗ[K] (Fin 2 → K) := LinearMap.pi g
    have hinj : Function.Injective Φ := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro u hu
      have h₀ : f 0 u = 0 := congrFun (show Φ u = 0 from hu) 0
      have h₁ : f 1 u = 0 := congrFun (show Φ u = 0 from hu) 1
      have hz : wedge (f 0) (f 1) u = 0 :=
        (nonzero_wedge_contraction_iff _ _ hzero u).mpr ⟨h₀, h₁⟩
      apply hsep
      intro j hj
      by_cases hjlast : j + 1 < d
      · have he := harea j hjlast
        have hn : wedge (f j) (f (j + 1)) ≠ 0 := he ▸ hzero
        exact ((nonzero_wedge_contraction_iff _ _ hn u).mp (by rw [he]; exact hz)).1
      · have hidx : j - 1 + 1 < d := by omega
        have he := harea (j - 1) hidx
        have hn : wedge (f (j - 1)) (f (j - 1 + 1)) ≠ 0 := he ▸ hzero
        have hh := ((nonzero_wedge_contraction_iff _ _ hn u).mp (by rw [he]; exact hz)).2
        simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using hh
    have hdim : Module.finrank K W ≤ 2 := by
      simpa using Φ.finrank_le_finrank_of_injective hinj
    omega

/-- Common-isotropy upper bound on an actual finite coordinate subspace. -/
theorem common_isotropic_dimension_bound {N : ℕ} (hN : 2 ≤ N)
    (S : Submodule K (Fin (N + 2) → K))
    (hiso : ∀ i (hi : i < N) (u v : S),
      u.val ⟨i + 1, by omega⟩ * (v.val ⟨i, by omega⟩ + v.val ⟨i + 2, by omega⟩) -
      v.val ⟨i + 1, by omega⟩ * (u.val ⟨i, by omega⟩ + u.val ⟨i + 2, by omega⟩) = 0) :
    Module.finrank K S ≤ (N + 3) / 2 := by
  let f : ℕ → S →ₗ[K] K := fun j =>
    if hj : j < N + 2 then (LinearMap.proj ⟨j, hj⟩).comp S.subtype else 0
  have hf (j : ℕ) (hj : j < N + 2) (u : S) : f j u = u.val ⟨j, hj⟩ := by
    simp only [f, dite_eq_left hj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  apply constant_area_dimension_bound f (show 4 ≤ N + 2 by omega)
  · intro u hu
    apply Subtype.ext
    funext j
    change u.val j = 0
    exact (hf j j.isLt u).symm.trans (hu j j.isLt)
  · have hsucc (i : ℕ) (hi : i < N) :
        wedge (f (i + 1)) (f (i + 2)) = wedge (f i) (f (i + 1)) := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      have h := hiso i hi u v
      simp only [wedge_apply, hf i (by omega), hf (i + 1) (by omega), hf (i + 2) (by omega)]
      linear_combination h
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (hsucc i (by omega)).trans (ih (by omega))

/-- Embed exactly the even coordinates of a finite path. -/
def evenEmbedding (d : ℕ) : (Fin ((d + 1) / 2) → K) →ₗ[K] (Fin d → K) where
  toFun v j := if hj : j.val % 2 = 0 then v ⟨j.val / 2, by omega⟩ else 0
  map_add' := by
    intro u v
    funext j
    by_cases hj : j.val % 2 = 0 <;> simp [hj]
  map_smul' := by
    intro c u
    funext j
    by_cases hj : j.val % 2 = 0 <;> simp [hj]

theorem evenEmbedding_injective (d : ℕ) : Function.Injective (evenEmbedding (K := K) d) := by
  intro u v h
  funext i
  have hi : 2 * i.val < d := by omega
  have he := congrFun h ⟨2 * i.val, hi⟩
  simpa [evenEmbedding] using he

/-- The lower bound in the common-isotropy lemma is attained. -/
theorem even_subspace_dimension (d : ℕ) :
    Module.finrank K (LinearMap.range (evenEmbedding (K := K) d)) = (d + 1) / 2 := by
  rw [LinearMap.finrank_range_of_inj (evenEmbedding_injective d)]
  simp

theorem even_subspace_isotropic {N : ℕ} (i : ℕ) (hi : i < N)
    (u v : LinearMap.range (evenEmbedding (K := K) (N + 2))) :
    u.val ⟨i + 1, by omega⟩ * (v.val ⟨i, by omega⟩ + v.val ⟨i + 2, by omega⟩) -
      v.val ⟨i + 1, by omega⟩ * (u.val ⟨i, by omega⟩ + u.val ⟨i + 2, by omega⟩) = 0 := by
  obtain ⟨a, ha⟩ := u.property
  obtain ⟨b, hb⟩ := v.property
  rw [← ha, ← hb]
  by_cases heven : i % 2 = 0
  · have hodd : (i + 1) % 2 ≠ 0 := by omega
    simp [evenEmbedding, hodd]
  · simp [evenEmbedding, heven]

/-- Full maximum-dimension assertion of Lemma `lem:common-iso`. -/
theorem common_isotropic_maximum {N : ℕ} (hN : 2 ≤ N) :
    ∃ S : Submodule K (Fin (N + 2) → K),
      Module.finrank K S = (N + 3) / 2 ∧
      (∀ i (hi : i < N) (u v : S),
        u.val ⟨i + 1, by omega⟩ * (v.val ⟨i, by omega⟩ + v.val ⟨i + 2, by omega⟩) -
        v.val ⟨i + 1, by omega⟩ * (u.val ⟨i, by omega⟩ + u.val ⟨i + 2, by omega⟩) = 0) ∧
      ∀ S' : Submodule K (Fin (N + 2) → K),
        (∀ i (hi : i < N) (u v : S'),
          u.val ⟨i + 1, by omega⟩ * (v.val ⟨i, by omega⟩ + v.val ⟨i + 2, by omega⟩) -
          v.val ⟨i + 1, by omega⟩ * (u.val ⟨i, by omega⟩ + u.val ⟨i + 2, by omega⟩) = 0) →
        Module.finrank K S' ≤ Module.finrank K S := by
  refine ⟨LinearMap.range (evenEmbedding (K := K) (N + 2)),
    even_subspace_dimension (N + 2), even_subspace_isotropic, ?_⟩
  intro S' hS'
  rw [even_subspace_dimension]
  exact common_isotropic_dimension_bound hN S' hS'

end Isotropy

end DleenMath.WeightedDivisionFlags
