import Mathlib.Analysis.PSeries
import DleenMath.MultiScale.MultiScaleRigidityBook
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Submonoid.Centralizer
import Mathlib.Algebra.AlgebraicCard

/-!
# Multi-scale covering and generic intersections

The covering law counts a leaf by its ancestor and its commuting suffix product.
On the circle, polynomial-logarithmic gauge nullity permits simultaneous removal
of the algebraic, Diophantine, and digit-frequency exceptional sets.
-/

namespace DleenMath.MultiScale.MultiScaleDeepBook

open Set Metric MeasureTheory Filter
open DleenMath.MultiScale.TwoScaleCovering DleenMath.MultiScale.TwoScaleLogGauge
open DleenMath.MultiScale.CartierFiveSlot DleenMath.MultiScale.MultiScaleRigidityBook
open scoped ENNReal NNReal IsMulCommutative

private lemma circle_nsmul_mk (n : ℕ) (t : ℝ) :
    n • (t : CircleT) = (((n : ℝ) * t : ℝ) : CircleT) := by
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

/-! ## Covering in translation-invariant metrics -/

section Covering

variable {G : Type*} [AddCommGroup G]

private abbrev PreimageLevel (D : G →+ G) (b : G) (n : ℕ) :=
  {x : G // (D^[n]) x = b}

private noncomputable def preimageLevelZero (D : G →+ G) (b : G) :
    PreimageLevel D b 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨b, rfl⟩
  left_inv x := Subtype.ext x.property.symm
  right_inv _ := rfl

private noncomputable def preimageLevelSucc (D : G →+ G) (b : G)
    (lift : G → G) (hlift : ∀ x, D (lift x) = x) (n : ℕ) :
    PreimageLevel D b (n + 1) ≃ PreimageLevel D b n × D.ker where
  toFun x := (⟨D x, by simpa only [Function.iterate_succ_apply] using x.property⟩,
    ⟨x - lift (D x), by rw [AddMonoidHom.mem_ker, map_sub, hlift, sub_self]⟩)
  invFun y := ⟨lift y.1 + y.2, by
    rw [Function.iterate_succ_apply, map_add, hlift, AddMonoidHom.mem_ker.mp y.2.property, add_zero]
    exact y.1.property⟩
  left_inv x := Subtype.ext (by dsimp; abel)
  right_inv y := by
    have h : D (lift y.1 + y.2) = y.1 := by
      rw [map_add, hlift, AddMonoidHom.mem_ker.mp y.2.property, add_zero]
    exact Prod.ext (Subtype.ext h) (Subtype.ext (by
      change lift y.1 + y.2 - lift (D (lift y.1 + y.2)) = (y.2 : G)
      rw [h, add_comm, add_sub_cancel_right]))

@[instance_reducible]
private noncomputable def preimageLevelFintype (D : G →+ G) [Fintype D.ker] (b : G)
    (lift : G → G) (hlift : ∀ x, D (lift x) = x) : ∀ n, Fintype (PreimageLevel D b n)
  | 0 => Fintype.ofEquiv Unit (preimageLevelZero D b).symm
  | n + 1 =>
    letI := preimageLevelFintype D b lift hlift n
    Fintype.ofEquiv (PreimageLevel D b n × D.ker) (preimageLevelSucc D b lift hlift n).symm

private lemma preimageLevel_card (D : G →+ G) [Fintype D.ker] (b : G)
    (lift : G → G) (hlift : ∀ x, D (lift x) = x) (n : ℕ) :
    letI := preimageLevelFintype D b lift hlift n
    Fintype.card (PreimageLevel D b n) = Fintype.card D.ker ^ n := by
  induction n with
  | zero =>
    let := preimageLevelFintype D b lift hlift 0
    simpa using Fintype.card_congr (preimageLevelZero D b)
  | succ n ih =>
    let := preimageLevelFintype D b lift hlift n
    let := preimageLevelFintype D b lift hlift (n + 1)
    simpa only [Fintype.card_prod, ih, pow_succ] using
      Fintype.card_congr (preimageLevelSucc D b lift hlift n)

private def preimageMultiplier (D : G →+ G) {A : Finset (AddMonoid.End G)} (pick : G → A) :
    ℕ → G → AddMonoid.End G
  | 0, _ => 1
  | n + 1, x =>
    let c := preimageMultiplier D pick n (D x)
    (pick (c x)).val * c

private lemma iterate_map_sub (D : G →+ G) (n : ℕ) (x y : G) :
    (D^[n]) (x - y) = (D^[n]) x - (D^[n]) y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

private lemma preimageMultiplier_properties (D : G →+ G) {A : Finset (AddMonoid.End G)}
    (pick : G → A)
    (hcomm : ∀ a ∈ A, ∀ x, a (D x) = D (a x))
    (hinj : ∀ a ∈ A, ∀ m z, (D^[m]) z = 0 → a z = 0 → z = 0)
    (n : ℕ) (x : G) :
    let c := preimageMultiplier D pick n x
    (∀ m z, c ((D^[m]) z) = (D^[m]) (c z)) ∧
      (∀ m z, (D^[m]) z = 0 → c z = 0 → z = 0) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ hz => hz⟩
  | succ n ih =>
    let c := preimageMultiplier D pick n (D x)
    let a := pick (c x)
    have ha (m : ℕ) (z : G) : a.val ((D^[m]) z) = (D^[m]) (a.val z) :=
      (show Function.Commute a.val D from hcomm _ a.property).iterate_right m z
    have hc := ih (D x)
    change (∀ m z, a.val (c ((D^[m]) z)) = (D^[m]) (a.val (c z))) ∧
      (∀ m z, (D^[m]) z = 0 → a.val (c z) = 0 → z = 0)
    refine ⟨fun m z => (congrArg a.val (hc.1 m z)).trans (ha m (c z)), ?_⟩
    intro m z hz hcz
    apply hc.2 m z hz
    exact hinj _ a.property m (c z) (by rw [← hc.1, hz, map_zero]) hcz

private lemma preimageMultiplier_factor (D : G →+ G) {A : Finset (AddMonoid.End G)}
    (pick : G → A) {C : Type*} [CommMonoid C] (incl : A → C) (eval : C →* AddMonoid.End G)
    (heval : ∀ a, eval (incl a) = a.val) (k m : ℕ) (x : G) :
    ∃ q : Sym A m, preimageMultiplier D pick (k + m) x =
      eval ((q.val.map incl).prod) * preimageMultiplier D pick k ((D^[m]) x) := by
  induction m generalizing x with
  | zero => exact ⟨Sym.nil, by simp [Sym.nil]⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih (D x)
    let a := pick (preimageMultiplier D pick (k + m) (D x) x)
    refine ⟨Sym.cons a q, ?_⟩
    change a.val * preimageMultiplier D pick (k + m) (D x) = _
    change a.val * preimageMultiplier D pick (k + m) (D x) =
      eval (((a ::ₘ q.val).map incl).prod) * preimageMultiplier D pick k ((D^[m + 1]) x)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, heval,
      Function.iterate_succ_apply, hq, mul_assoc]

/-- A cover of a multi-scale set pays for every preimage, grouped by its ancestor and suffix. -/
theorem compactGroup_multiScale_covering_bound [MetricSpace G]
    (hdist : ∀ x y z : G, dist (x + z) (y + z) = dist x y)
    (D : G →+ G) (hDsurj : Function.Surjective D) [Fintype D.ker]
    (hN : 2 ≤ Fintype.card D.ker) (δ : ℕ → ℝ)
    (hsep : ∀ m : ℕ, ∀ z : G, (D^[m]) z = 0 → z ≠ 0 → δ m ≤ dist (0 : G) z)
    (A : Finset (AddMonoid.End G)) (hA : A.Nonempty)
    (hcomm : ∀ a ∈ A, ∀ x, a (D x) = D (a x))
    (hpair : ∀ a ∈ A, ∀ b ∈ A, ∀ x, a (b x) = b (a x))
    (hinj : ∀ a ∈ A, ∀ m z, (D^[m]) z = 0 → a z = 0 → z = 0)
    {B : Set G} (hBne : B.Nonempty) (hB : ∀ x, D x ∈ B → ∃ a ∈ A, a x ∈ B)
    {ι : Type*} (s : Finset ι) (J : ι → Set G) (m : ι → ℕ)
    (hcov : B ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < δ (m i)) :
    (1 : ℝ) ≤ ∑ i ∈ s, (Nat.choose (m i + A.card - 1) (A.card - 1) : ℝ) *
      ((Fintype.card D.ker : ℝ) ^ m i)⁻¹ := by
  classical
  choose lift hlift using hDsurj
  obtain ⟨b, hb⟩ := hBne
  let L := PreimageLevel D b
  let (n : ℕ) : Fintype (L n) := preimageLevelFintype D b lift hlift n
  have hL (n : ℕ) : Fintype.card (L n) = Fintype.card D.ker ^ n :=
    preimageLevel_card D b lift hlift n
  let pick (x : G) : A :=
    if hx : D x ∈ B then ⟨(hB x hx).choose, (hB x hx).choose_spec.1⟩
    else ⟨hA.choose, hA.choose_spec⟩
  have hpick x (hx : D x ∈ B) : (pick x).val x ∈ B := by
    simpa only [pick, dif_pos hx] using (hB x hx).choose_spec.2
  let c := preimageMultiplier D pick
  have hc n x := preimageMultiplier_properties D pick hcomm hinj n x
  have hp : ∀ n x, (D^[n]) x = b → c n x x ∈ B := by
    intro n
    induction n with
    | zero =>
      intro x hx
      change x = b at hx
      change x ∈ B
      rwa [hx]
    | succ n ih =>
      intro x hx
      change (pick (c n (D x) x)).val (c n (D x) x) ∈ B
      apply hpick
      have hh := (hc n (D x)).1 1 x
      change c n (D x) (D x) = D (c n (D x) x) at hh
      rw [← hh]
      exact ih (D x) (by simpa only [Function.iterate_succ_apply] using hx)
  let C := Submonoid.closure (A : Set (AddMonoid.End G))
  let : IsMulCommutative C :=
    Submonoid.isMulCommutative_closure _ fun a ha b hb' _ => AddMonoidHom.ext (hpair a ha b hb')
  let incl (a : A) : C := ⟨a, Submonoid.subset_closure a.property⟩
  let M := s.sup m
  let p (x : L M) := c M x x
  let fiber (i : ι) := Finset.univ.filter (fun x : L M => p x ∈ J i)
  have hcard (i : ι) (hi : i ∈ s) :
      (fiber i).card ≤ Nat.choose (m i + A.card - 1) (A.card - 1) *
        Fintype.card D.ker ^ (M - m i) := by
    have hm : m i ≤ M := Finset.le_sup hi
    let k := M - m i
    have hk : k + m i = M := Nat.sub_add_cancel hm
    let anc (x : L M) : L k := ⟨(D^[m i]) x, by
      rw [← Function.iterate_add_apply, hk]; exact x.property⟩
    have hsuffix (x : L M) : ∃ q : Sym A (m i),
        c M x = C.subtype ((q.val.map incl).prod) * c k (anc x) := by
      simpa only [hk] using preimageMultiplier_factor D pick incl C.subtype (fun _ => rfl) k (m i) x
    choose q hq using hsuffix
    let f (x : L M) : L k × Sym A (m i) := (anc x, q x)
    have hf : Set.InjOn f (fiber i) := by
      intro x hx y hy hxy
      have hanc : anc x = anc y := congrArg Prod.fst hxy
      have hqeq : q x = q y := congrArg Prod.snd hxy
      have hceq : c M x = c M y := by rw [hq x, hq y, hanc, hqeq]
      have hroot : (D^[m i]) (x : G) = (D^[m i]) (y : G) := congrArg Subtype.val hanc
      let z := p y - p x
      have hz : (D^[m i]) z = 0 := by
        have hc' (t : G) : c M x ((D^[m i]) t) = (D^[m i]) (c M x t) := (hc M x).1 _ _
        change (D^[m i]) (c M y y - c M x x) = 0
        rw [iterate_map_sub, ← hceq, ← hc', ← hc', hroot, sub_self]
      have hdist' : dist (0 : G) z = dist (p x) (p y) := by
        rw [← hdist 0 z (p x), zero_add, show z + p x = p y by dsimp [z]; abel]
      have hz0 : z = 0 := by
        by_contra hne
        exact (hdiam i hi _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2).not_ge
          (hdist' ▸ hsep _ _ hz hne)
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply (hc M x).2 (m i)
      · rw [iterate_map_sub, hroot, sub_self]
      · change c M x ((x : G) - y) = 0
        rw [map_sub]
        have h := (sub_eq_zero.mp hz0).symm
        change c M x x = c M y y at h
        rw [← hceq] at h
        exact sub_eq_zero.mpr h
    have hchoose : Fintype.card (Sym A (m i)) =
        Nat.choose (m i + A.card - 1) (A.card - 1) := by
      rw [Sym.card_sym_eq_choose, Fintype.card_coe, add_comm A.card,
        ← Nat.choose_symm (by omega : A.card - 1 ≤ m i + A.card - 1)]
      congr 2
      have := hA.card_pos
      omega
    simpa only [Finset.card_univ, Fintype.card_prod, hL, hchoose, mul_comm] using
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf
  have hcover : (Finset.univ : Finset (L M)) ⊆ s.biUnion fiber := by
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hp M x x.property))
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨i, his, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
  have hsum : Fintype.card D.ker ^ M ≤ ∑ i ∈ s,
      Nat.choose (m i + A.card - 1) (A.card - 1) * Fintype.card D.ker ^ (M - m i) := by
    rw [← hL, ← Finset.card_univ]
    exact (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard))
  have hsum' : (Fintype.card D.ker : ℝ) ^ M ≤ ∑ i ∈ s,
      (Nat.choose (m i + A.card - 1) (A.card - 1) : ℝ) * (Fintype.card D.ker : ℝ) ^ (M - m i) := by
    exact_mod_cast hsum
  have hNpos : (0 : ℝ) < Fintype.card D.ker := by exact_mod_cast (show 0 < Fintype.card D.ker by omega)
  rw [← div_self (pow_pos hNpos M).ne', div_le_iff₀ (pow_pos hNpos M), Finset.sum_mul]
  refine hsum'.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  have hm : m i ≤ M := Finset.le_sup hi
  have hpow : (Fintype.card D.ker : ℝ) ^ M =
      (Fintype.card D.ker : ℝ) ^ m i * (Fintype.card D.ker : ℝ) ^ (M - m i) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hpow]
  field_simp [(pow_pos hNpos (m i)).ne']

end Covering

/-! ## The sup-metric torus -/

section Torus

/-- The rank-`r` torus with the sup metric. -/
abbrev Torus (r : ℕ) := Fin r → CircleT

private noncomputable def circleKernelEquiv (d : ℕ) (hd : 0 < d) :
    Fin d ≃ ((d : AddMonoid.End CircleT).ker) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let f (i : Fin d) : (d : AddMonoid.End CircleT).ker := ⟨dyadicRoot d 0 1
    (Fin.cast (pow_one d).symm i), by
      change d • dyadicRoot d 0 1 _ = 0
      rw [nsmul_dyadicRoot_succ hd, dyadicRoot_zero]
      rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    exact (Fin.cast_injective _ (dyadicRoot_injective hd 0 1 (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    change d • (t : CircleT) = 0 at hx
    rw [circle_nsmul_mk, QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨j, hj⟩ := hx
    have hj' : (j : ℝ) = (d : ℝ) * t := by simpa [zsmul_eq_mul] using hj
    have hrange : (0 : ℝ) ≤ j ∧ (j : ℝ) < d := by
      rw [hj']
      exact ⟨mul_nonneg hd'.le ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hd'⟩
    have hj0 : (0 : ℤ) ≤ j := by exact_mod_cast hrange.1
    have hjd : j < (d : ℤ) := by exact_mod_cast hrange.2
    have hjnat : j.toNat < d := by omega
    refine ⟨⟨j.toNat, hjnat⟩, Subtype.ext (congrArg ((↑) : ℝ → CircleT) ?_)⟩
    change (0 + (j.toNat : ℝ)) / (d : ℝ) ^ 1 = t
    rw [zero_add, pow_one, div_eq_iff hd'.ne']
    exact_mod_cast (show ((j.toNat : ℕ) : ℝ) = t * d by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hj0, hj', mul_comm])

private def torusKernelEquiv (r d : ℕ) :
    ((d : AddMonoid.End (Torus r)).ker) ≃
      (Fin r → (d : AddMonoid.End CircleT).ker) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma iterate_nsmul {H : Type*} [AddCommMonoid H] (d m : ℕ) (x : H) :
    (((d : AddMonoid.End H) : H → H)^[m]) x = (d ^ m) • x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, mul_smul]
    rfl

private lemma nsmul_surj_circle (d : ℕ) (hd : 0 < d) :
    Function.Surjective (fun x : CircleT => d • x) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  intro x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((u / (d : ℝ) : ℝ) : CircleT), ?_⟩
  change _ • (_ : CircleT) = _
  rw [circle_nsmul_mk]
  congr 1
  field_simp

/-- The rank-`r` torus covering law has branching number `d ^ r`. -/
theorem torus_multiScale_covering_bound {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {A : Finset ℕ} (hA : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a)
    {B : Set (Torus r)} (hBne : B.Nonempty)
    (hB : ∀ x : Torus r, d • x ∈ B → ∃ a ∈ A, a • x ∈ B)
    {ι : Type*} (s : Finset ι) (J : ι → Set (Torus r)) (m : ι → ℕ)
    (hcov : B ⊆ ⋃ i ∈ s, J i)
    (hdiam : ∀ i ∈ s, ∀ x ∈ J i, ∀ y ∈ J i, dist x y < ((d : ℝ) ^ m i)⁻¹) :
    (1 : ℝ) ≤ ∑ i ∈ s, (Nat.choose (m i + A.card - 1) (A.card - 1) : ℝ) *
      (((d : ℝ) ^ r) ^ m i)⁻¹ := by
  classical
  let D : AddMonoid.End (Torus r) := d
  have hd0 : 0 < d := by omega
  let e : D.ker ≃ (Fin r → Fin d) :=
    (torusKernelEquiv r d).trans (Equiv.piCongrRight fun _ => (circleKernelEquiv d hd0).symm)
  let := Fintype.ofEquiv (Fin r → Fin d) e.symm
  have hcard : Fintype.card D.ker = d ^ r := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hN : 2 ≤ Fintype.card D.ker := by
    rw [hcard]
    exact hd.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hd0 hr)
  let f (a : ℕ) : AddMonoid.End (Torus r) := a
  have hf : Function.Injective f := by
    intro a b hab
    have hi : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    obtain ⟨i⟩ := hi
    by_contra hne
    let n := a + b + 1
    have hnp : 0 < n := by dsimp [n]; omega
    let z : CircleT := (((1 : ℝ) / (n : ℝ) : ℝ) : CircleT)
    have horder : addOrderOf z = n := AddCircle.addOrderOf_period_div (p := (1 : ℝ)) hnp
    have heq : a • z = b • z := congrFun (DFunLike.congr_fun hab (fun _ => z)) i
    have hall (j : ℕ) (hj : j < n) : j ∈ Iio (addOrderOf z) := by rwa [mem_Iio, horder]
    exact hne (nsmul_injOn_Iio_addOrderOf (hall a (by dsimp [n]; omega))
      (hall b (by dsimp [n]; omega)) heq)
  let A' := A.map ⟨f, hf⟩
  have hA' : A'.Nonempty := hA.map
  have hDA : ∀ a ∈ A', ∃ n ∈ A, f n = a := fun a ha => Finset.mem_map.mp ha
  have hsurj : Function.Surjective D := by
    intro x
    choose z hz using fun i => nsmul_surj_circle d hd0 (x i)
    exact ⟨z, funext hz⟩
  have hsep (n : ℕ) (z : Torus r) (hz : (D^[n]) z = 0) (hne : z ≠ 0) :
      ((d : ℝ) ^ n)⁻¹ ≤ dist 0 z := by
    have hh : ∃ i, z i ≠ 0 := by
      by_contra! hh
      exact hne (funext hh)
    obtain ⟨i, hi⟩ := hh
    have hzi : d ^ n • z i = 0 := by
      rw [show D = (d : AddMonoid.End (Torus r)) from rfl, iterate_nsmul] at hz
      exact congrFun hz i
    exact (dist_ge_inv_pow_of_nsmul_eq hd0 (Ne.symm hi) (by simp [hzi])).trans
      (dist_le_pi_dist (0 : Torus r) z i)
  have hacomm : ∀ a ∈ A', ∀ x, a (D x) = D (a x) := by
    intro a ha x
    obtain ⟨n, _, rfl⟩ := hDA a ha
    exact smul_comm n d x
  have hpair : ∀ a ∈ A', ∀ b ∈ A', ∀ x, a (b x) = b (a x) := by
    intro a ha b hb x
    obtain ⟨n, _, rfl⟩ := hDA a ha
    obtain ⟨l, _, rfl⟩ := hDA b hb
    exact smul_comm n l x
  have hinj : ∀ a ∈ A', ∀ n z, (D^[n]) z = 0 → a z = 0 → z = 0 := by
    intro a ha n z hz haz
    obtain ⟨l, hl, rfl⟩ := hDA a ha
    rw [show D = (d : AddMonoid.End (Torus r)) from rfl, iterate_nsmul] at hz
    change l • z = 0 at haz
    funext i
    exact nsmul_coprime_inj_general (hcop l hl) (m := n)
      (by simpa using congrFun hz i) (by simpa using congrFun haz i)
  have hB' : ∀ x : Torus r, D x ∈ B → ∃ a ∈ A', a x ∈ B := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hB x hx
    exact ⟨f a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, hax⟩
  simpa only [A', Finset.card_map, hcard, Nat.cast_pow] using
    compactGroup_multiScale_covering_bound (G := Torus r) dist_add_right D hsurj hN
      (fun n => ((d : ℝ) ^ n)⁻¹) hsep A' hA' hacomm hpair hinj hBne hB' s J m hcov hdiam

end Torus

section TorusDimension

private lemma torus_dimH_le_rank {r : ℕ} (B : Set (Torus r)) : dimH B ≤ r := by
  let f (x : Fin r → ℝ) : Torus r := fun i => (x i : CircleT)
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    apply le_trans _ (dist_le_pi_dist x y i)
    change dist (↑(x i) : CircleT) ↑(y i) ≤ _
    rw [dist_eq_norm, Real.dist_eq, ← QuotientAddGroup.mk_sub]
    exact norm_mk_le_abs _
  have hsurj : Function.Surjective f := by
    intro z
    choose x hx using fun i => QuotientAddGroup.mk_surjective (z i)
    exact ⟨x, funext hx⟩
  calc
    dimH B ≤ dimH (range f) := dimH_mono fun z _ => hsurj z
    _ ≤ dimH (univ : Set (Fin r → ℝ)) := hf.dimH_range_le
    _ = r := Real.dimH_univ_pi_fin r

private lemma depth_for_diameter {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ m : ℕ, t < ((d : ℝ) ^ m)⁻¹ ∧ ((d : ℝ) ^ m)⁻¹ ≤ (d : ℝ) * t := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 := zero_lt_one.trans hd1
  have hex : ∃ n : ℕ, t⁻¹ ≤ (d : ℝ) ^ n :=
    ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hd1)) t⁻¹).exists
  let N := Nat.find hex
  have hN : t⁻¹ ≤ (d : ℝ) ^ N := Nat.find_spec hex
  have hN0 : 0 < N := by
    by_contra! hh
    have hzero : N = 0 := by omega
    rw [hzero, pow_zero] at hN
    exact ((one_lt_inv₀ ht).mpr ht1).not_ge hN
  let m := N - 1
  have hmN : m + 1 = N := by dsimp [m]; omega
  have hm : (d : ℝ) ^ m < t⁻¹ := lt_of_not_ge (Nat.find_min hex (by omega : m < N))
  refine ⟨m, (lt_inv_comm₀ ht (pow_pos hd0 m)).2 hm, ?_⟩
  rw [inv_le_iff_one_le_mul₀ (pow_pos hd0 m)]
  have hh := (inv_le_iff_one_le_mul₀ ht).mp hN
  rw [← hmN, pow_succ] at hh
  convert hh using 1
  ring

private lemma torus_scale_cost {r d k : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : σ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (Nat.choose (m + k) k : ℝ) *
        (((d : ℝ) ^ r) ^ m)⁻¹ ≤ C * (((d : ℝ) ^ m)⁻¹) ^ σ := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 := zero_lt_one.trans hd1
  let q : ℝ := (d : ℝ) ^ ((r : ℝ) - σ)
  have hq : 1 < q := Real.one_lt_rpow hd1 (sub_pos.mpr hσ)
  obtain ⟨C, hC, hchoose⟩ := choose_add_le_pow_const k hq
  refine ⟨C, hC, fun m => ?_⟩
  have hpow : q ^ m * (((d : ℝ) ^ r) ^ m)⁻¹ = (((d : ℝ) ^ m)⁻¹) ^ σ := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← pow_mul, ← Real.rpow_natCast (d : ℝ),
      ← Real.rpow_neg hd0.le, ← Real.rpow_add hd0, Real.inv_rpow (pow_nonneg hd0.le _),
      ← Real.rpow_natCast (d : ℝ), ← Real.rpow_mul hd0.le, ← Real.rpow_neg hd0.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (C * q ^ m) * (((d : ℝ) ^ r) ^ m)⁻¹ :=
      mul_le_mul_of_nonneg_right (hchoose m) (by positivity)
    _ = _ := by rw [mul_assoc, hpow]

set_option maxHeartbeats 1000000 in
private lemma torus_hausdorffMeasure_ne_zero {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {A : Finset ℕ} (hA : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a)
    {B : Set (Torus r)} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : Torus r, d • x ∈ B → ∃ a ∈ A, a • x ∈ B)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ < r) : μH[σ] B ≠ 0 := by
  classical
  have hd0 : (0 : ℝ) < d := by positivity
  obtain ⟨C, hC, hscale⟩ := torus_scale_cost (k := A.card - 1) hd hσ
  let K := C * (d : ℝ) ^ σ
  have hK : 0 < K := mul_pos hC (Real.rpow_pos_of_pos hd0 _)
  let F : ℝ := (4 : ℝ) ^ σ
  have hF : 0 < F := by dsimp [F]; positivity
  let ε : ℝ := (4 * K * F)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  intro hzero
  rw [Measure.hausdorffMeasure_apply] at hzero
  have hcost (S : Set (Torus r)) : (⨆ _ : S.Nonempty, ediam S ^ σ) = ediam S ^ σ := by
    by_cases hS : S.Nonempty
    · simp [hS]
    · simp [not_nonempty_iff_eq_empty.mp hS, ENNReal.zero_rpow_of_pos hσ0]
  simp_rw [hcost] at hzero
  have hinf : (⨅ (U : ℕ → Set (Torus r)) (_ : B ⊆ ⋃ n, U n)
        (_ : ∀ n, ediam (U n) ≤ ENNReal.ofReal (1 / 8)), ∑' n, ediam (U n) ^ σ) <
      ENNReal.ofReal ε := by
    exact (le_iSup₂_of_le (ENNReal.ofReal (1 / 8))
      (ENNReal.ofReal_pos.mpr (by norm_num)) le_rfl).trans_lt (hzero ▸ ENNReal.ofReal_pos.mpr hε)
  obtain ⟨U, hcov, hdiam, hsum⟩ := by simpa only [iInf_lt_iff] using hinf
  have hfin n : ediam (U n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
  have hsumFin := ne_top_of_lt (hsum.trans ENNReal.ofReal_lt_top)
  let a (n : ℕ) := diam (U n)
  have ha0 (n : ℕ) : 0 ≤ a n := diam_nonneg
  have ha (n : ℕ) : a n ≤ 1 / 8 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (hdiam n)
  have hasum : Summable (fun n => a n ^ σ) := by
    simpa only [a, Metric.diam, ENNReal.toReal_rpow] using ENNReal.summable_toReal hsumFin
  have halt : ∑' n, a n ^ σ < ε := by
    simp only [a, Metric.diam, ENNReal.toReal_rpow]
    rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top hsumFin (ENNReal.le_tsum n))]
    exact ENNReal.toReal_lt_of_lt_ofReal hsum
  let budget (n : ℕ) : ℝ := (4 * K)⁻¹ * (1 / 2 : ℝ) ^ (n + 1)
  have hbudgetpos (n : ℕ) : 0 < budget n := by dsimp [budget]; positivity
  have hbudget : Summable budget := by
    simpa [budget, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      (summable_geometric_two.mul_left ((4 * K)⁻¹ * (1 / 2)))
  have hbudgetSum : ∑' n, budget n = (4 * K)⁻¹ := by
    simp only [budget, pow_succ, ← mul_assoc, tsum_mul_left, tsum_mul_right, tsum_geometric_two]
    ring
  let R (n : ℕ) := max (2 * a n) (min (1 / 8) ((budget n ^ (1 / σ)) / 2))
  have hR0 (n : ℕ) : 0 < R n := by
    dsimp [R]
    exact (lt_min (by norm_num) (by positivity)).trans_le (le_max_right _ _)
  have hR1 (n : ℕ) : 2 * R n < 1 := by
    have hle : R n ≤ 1 / 4 := max_le (by linarith [ha n])
      ((min_le_left _ _).trans (by norm_num))
    linarith
  have hRcost (n : ℕ) : (2 * R n) ^ σ ≤ F * a n ^ σ + budget n := by
    unfold R
    rcases le_total (2 * a n) (min (1 / 8) ((budget n ^ (1 / σ)) / 2)) with h | h
    · rw [max_eq_right h]
      have hh : 2 * min (1 / 8) ((budget n ^ (1 / σ)) / 2) ≤ budget n ^ (1 / σ) := by
        linarith [min_le_right (1 / 8 : ℝ) ((budget n ^ (1 / σ)) / 2)]
      have hb : (budget n ^ (1 / σ)) ^ σ = budget n := by
        rw [← Real.rpow_mul (hbudgetpos n).le, one_div_mul_cancel hσ0.ne', Real.rpow_one]
      calc
        _ ≤ (budget n ^ (1 / σ)) ^ σ := Real.rpow_le_rpow (by positivity) hh hσ0.le
        _ = budget n := hb
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h, show 2 * (2 * a n) = 4 * a n by ring,
        Real.mul_rpow (by norm_num) (ha0 n)]
      exact le_add_of_nonneg_right (hbudgetpos n).le
  let V (n : ℕ) := if h : (U n).Nonempty then ball h.some (R n) else ∅
  have hVopen (n : ℕ) : IsOpen (V n) := by
    unfold V
    split <;> first | exact isOpen_ball | exact isOpen_empty
  have hsub (n : ℕ) : U n ⊆ V n := by
    intro x hx
    have hne : (U n).Nonempty := ⟨x, hx⟩
    change x ∈ (if h : (U n).Nonempty then ball h.some (R n) else ∅)
    rw [dif_pos hne, mem_ball]
    have hdist := dist_le_diam_of_mem' (hfin n) hx hne.some_mem
    have hl : 2 * a n ≤ R n := le_max_left _ _
    exact (show dist x hne.some ≤ a n from hdist).trans_lt
      (by linarith [hR0 n])
  obtain ⟨s, hs⟩ := hBclosed.isCompact.elim_finite_subcover V hVopen
    (hcov.trans (iUnion_mono hsub))
  choose m hm hms using fun n => depth_for_diameter hd (by linarith [hR0 n]) (hR1 n)
  have hVdiam (n : ℕ) (_ : n ∈ s) (x : Torus r) (hx : x ∈ V n)
      (y : Torus r) (hy : y ∈ V n) : dist x y < ((d : ℝ) ^ m n)⁻¹ := by
    by_cases hne : (U n).Nonempty
    · simp only [V, dif_pos hne, mem_ball] at hx hy
      exact ((dist_triangle_right x y hne.some).trans_lt (by linarith)).trans_le (hm n).le
    · simp [V, hne] at hx
  have hcover := torus_multiScale_covering_bound hr hd hA hcop hBne hB s V m hs hVdiam
  have hApos := hA.card_pos
  have hterm (n : ℕ) : (Nat.choose (m n + A.card - 1) (A.card - 1) : ℝ) *
      (((d : ℝ) ^ r) ^ m n)⁻¹ ≤ K * (F * a n ^ σ + budget n) := by
    rw [show m n + A.card - 1 = m n + (A.card - 1) by omega]
    apply (hscale (m n)).trans
    calc
      C * (((d : ℝ) ^ m n)⁻¹) ^ σ ≤ C * ((d : ℝ) * (2 * R n)) ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hms n) hσ0.le) hC.le
      _ = K * (2 * R n) ^ σ := by rw [Real.mul_rpow hd0.le (by positivity), ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRcost n) hK.le
  have hs1 : (∑ n ∈ s, a n ^ σ) ≤ ∑' n, a n ^ σ :=
    hasum.sum_le_tsum s (fun n _ => by positivity)
  have hs2 : (∑ n ∈ s, budget n) ≤ (4 * K)⁻¹ := by
    rw [← hbudgetSum]
    exact hbudget.sum_le_tsum s (fun n _ => (hbudgetpos n).le)
  have hh := hcover.trans (Finset.sum_le_sum fun n _ => hterm n)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have h1 : K * (F * ε) = 1 / 4 := by dsimp [ε]; field_simp
  have h2 : K * (4 * K)⁻¹ = 1 / 4 := by field_simp
  have h3 : K * (F * ∑ n ∈ s, a n ^ σ) < 1 / 4 := by
    rw [← h1]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hs1.trans_lt halt) hF) hK
  have h4 := mul_le_mul_of_nonneg_left hs2 hK.le
  rw [h2] at h4
  linarith

/-- Closed nonempty multi-scale subsets of the sup-metric torus have full dimension. -/
theorem torus_multiScale_dimH_eq_rank {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {A : Finset ℕ} (hA : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a)
    {B : Set (Torus r)} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : Torus r, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    dimH B = (r : ℝ≥0∞) := by
  refine le_antisymm (torus_dimH_le_rank B) (le_of_not_gt fun hlt => ?_)
  obtain ⟨σ, hlo, hhi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hσ0 : (0 : ℝ) < σ := by exact_mod_cast (zero_le (a := dimH B)).trans_lt hlo
  have hσ : (σ : ℝ) < r := by exact_mod_cast hhi
  exact hlo.not_ge (le_dimH_of_hausdorffMeasure_ne_zero
    (torus_hausdorffMeasure_ne_zero hr hd hA hcop hBclosed hBne hB hσ0 hσ))

end TorusDimension

/-! ## Gauge-null exceptional sets -/

section ExceptionalSets

private lemma gauge_zero (k : ℕ) : polyLogGauge k 0 = 0 := by simp [polyLogGauge]

private lemma gauge_nonneg (k : ℕ) (t : ℝ) : 0 ≤ polyLogGauge k t := by
  unfold polyLogGauge
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (le_of_lt (lt_of_not_ge h)) (pow_nonneg (by positivity) _)

/-- A countable set has a cover by singletons of diameter zero. -/
theorem isPolyLogGaugeNull_countable (k : ℕ) {E : Set CircleT} (hE : E.Countable) :
    IsPolyLogGaugeNull k E := by
  classical
  let := hE.to_subtype
  have hs (x : E) : IsPolyLogGaugeNull k ({(x : CircleT)} : Set CircleT) := by
    intro ε hε
    refine ⟨fun _ => {x.val}, fun _ => 0, fun _ => le_rfl,
      fun y hy => mem_iUnion.mpr ⟨0, hy⟩, ?_, ?_, ?_⟩
    · intro n y hy z hz
      simp only [mem_singleton_iff] at hy hz
      simp [hy, hz]
    · simp [gauge_zero]
    · simpa [gauge_zero] using hε
  apply isPolyLogGaugeNull_mono _ (isPolyLogGaugeNull_iUnion hs)
  exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_singleton x⟩

/-- The images of rationally algebraic reals form a gauge-null subset of the circle. -/
theorem isPolyLogGaugeNull_algebraic (k : ℕ) :
    IsPolyLogGaugeNull k (((↑) : ℝ → CircleT) '' {x : ℝ | IsAlgebraic ℚ x}) :=
  isPolyLogGaugeNull_countable k ((Algebraic.countable ℚ ℝ).image _)

private lemma gauge_cover_of_cost {ι : Type*} [Countable ι] {k : ℕ} {E : Set CircleT}
    {ε : ℝ} (U : ι → Set CircleT) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hcov : E ⊆ ⋃ i, U i) (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ r i)
    (hsum : Summable fun i => polyLogGauge k (r i)) (hlt : ∑' i, polyLogGauge k (r i) < ε) :
    ∃ (V : ℕ → Set CircleT) (s : ℕ → ℝ), (∀ n, 0 ≤ s n) ∧ (E ⊆ ⋃ n, V n) ∧
      (∀ n, ∀ x ∈ V n, ∀ y ∈ V n, dist x y ≤ s n) ∧
      Summable (fun n => polyLogGauge k (s n)) ∧ ∑' n, polyLogGauge k (s n) < ε := by
  classical
  let := Encodable.ofCountable ι
  let V (n : ℕ) := ((Encodable.decode₂ ι n).map U).getD ∅
  let s (n : ℕ) := ((Encodable.decode₂ ι n).map r).getD 0
  have hcost : HasSum (fun n => polyLogGauge k (s n)) (∑' i, polyLogGauge k (r i)) := by
    let e := Encodable.equivRangeEncode ι
    have h := (e.symm.hasSum_iff).2 hsum.hasSum
    have hh : HasSum ((fun n => polyLogGauge k (s n)) ∘ Subtype.val)
          (∑' i, polyLogGauge k (r i)) := h.congr_fun fun n => by
      obtain ⟨i, rfl⟩ := e.surjective n
      change polyLogGauge k (s (Encodable.encode i)) = _
      simp [s]
    refine (hasSum_subtype_iff_indicator.mp hh).congr_fun fun n => ?_
    by_cases hn : n ∈ Set.range (@Encodable.encode ι _)
    · rw [indicator_of_mem hn]
    · rw [indicator_of_notMem hn]
      have hd : Encodable.decode₂ ι n = none := by
        by_contra hne
        exact hn (Encodable.decode₂_ne_none_iff.mp hne)
      simp [s, hd, gauge_zero]
  refine ⟨V, s, ?_, ?_, ?_, hcost.summable, hcost.tsum_eq ▸ hlt⟩
  · intro n
    cases hd : Encodable.decode₂ ι n with
    | none => simp [s, hd]
    | some i => simpa [s, hd] using hr i
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨Encodable.encode i, by simpa [V] using hi⟩
  · intro n x hx y hy
    cases hd : Encodable.decode₂ ι n with
    | none => simp [V, hd] at hx
    | some i =>
      simp only [V, hd, Option.map_some, Option.getD_some] at hx hy
      simpa [s, hd] using hdiam i x hx y hy

private lemma gaugeNull_of_finite_tail_covers {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {k : ℕ} {E : Set CircleT} (U : ∀ n, ι n → Set CircleT) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n)
    (hcov : ∀ x ∈ E, ∀ Q : ℕ, ∃ n ≥ Q, ∃ i : ι n, x ∈ U n i)
    (hdiam : ∀ n i, ∀ x ∈ U n i, ∀ y ∈ U n i, dist x y ≤ r n)
    (hsum : Summable fun n => (Fintype.card (ι n) : ℝ) * polyLogGauge k (r n)) :
    IsPolyLogGaugeNull k E := by
  intro ε hε
  let cost (n : ℕ) := (Fintype.card (ι n) : ℝ) * polyLogGauge k (r n)
  obtain ⟨Q, hQ⟩ := ((tendsto_sum_nat_add cost).eventually_lt_const hε).exists
  let I := Σ n : ℕ, ι (n + Q)
  let f (p : I) := polyLogGauge k (r (p.1 + Q))
  have hrows (n : ℕ) : (∑' i : ι (n + Q), f ⟨n, i⟩) = cost (n + Q) := by
    simp [f, cost, tsum_fintype]
  have hf : Summable f :=
    (summable_sigma_of_nonneg fun p => gauge_nonneg k (r (p.1 + Q))).2
      ⟨fun _ => (hasSum_fintype _).summable, by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact (summable_nat_add_iff Q).2 hsum⟩
  refine gauge_cover_of_cost (fun p : I => U (p.1 + Q) p.2) (fun p => r (p.1 + Q))
    (fun p => hr _) ?_ (fun p => hdiam _ p.2) hf ?_
  · intro x hx
    obtain ⟨n, hn, i, hi⟩ := hcov x hx Q
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm] at hj
    subst n
    exact mem_iUnion.mpr ⟨⟨j, i⟩, hi⟩
  · rw [hf.tsum_sigma, show (fun n => ∑' i : ι (n + Q), f ⟨n, i⟩) = fun n => cost (n + Q)
      from funext hrows]
    exact hQ

/-- Points with rational approximations of error at most `ψ q` at unbounded denominators. -/
def WellApprox (ψ : ℕ → ℝ) : Set CircleT :=
  {x | ∀ Q : ℕ, ∃ q ≥ Q, 1 ≤ q ∧ ∃ p : ℕ, p < q ∧
    dist x (((p : ℝ) / q : ℝ) : CircleT) ≤ ψ q}

/-- Khintchine convergence in the polynomial-logarithmic gauge. -/
theorem isPolyLogGaugeNull_khintchine (k : ℕ) {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q)
    (hsum : Summable fun q : ℕ => (q : ℝ) * polyLogGauge k (2 * ψ q)) :
    IsPolyLogGaugeNull k (WellApprox ψ) := by
  let U (q : ℕ) (p : Fin q) := closedBall (((p.val : ℝ) / q : ℝ) : CircleT) (ψ q)
  refine gaugeNull_of_finite_tail_covers U (fun q => 2 * ψ q) (fun q => mul_nonneg (by norm_num) (hψ q)) ?_ ?_ ?_
  · intro x hx Q
    obtain ⟨q, hq, _, p, hp, hdist⟩ := hx Q
    exact ⟨q, hq, ⟨p, hp⟩, mem_closedBall.mpr hdist⟩
  · intro q p x hx y hy
    have h := dist_triangle_right x y (((p.val : ℝ) / q : ℝ) : CircleT)
    linarith [mem_closedBall.mp hx, mem_closedBall.mp hy]
  · simpa only [Fintype.card_fin] using hsum

/-- The irrationality exponent exceeds two in the rational-approximation sense. -/
def HasIrrationalityExponentGtTwo (x : CircleT) : Prop :=
  ∃ τ : ℝ, 2 < τ ∧ x ∈ WellApprox (fun q => ((q : ℝ) ^ τ)⁻¹)

private lemma gauge_le_rpow (k : ℕ) {σ : ℝ} (hσ : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → polyLogGauge k t ≤ C * t ^ σ := by
  let η : ℝ := (1 - σ) / (k + 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hσ) (by positivity)
  refine ⟨(1 + 1 / η) ^ (k + 1), by positivity, ?_⟩
  intro t ht ht1
  have hinv : 1 ≤ 1 / t := (one_le_div ht).2 ht1
  have hp : 1 ≤ (1 / t) ^ η := Real.one_le_rpow hinv hη.le
  have hlog := Real.log_nonneg hinv
  have hbase : 1 + Real.log (1 / t) ≤ (1 + 1 / η) * (1 / t) ^ η := by
    linarith [Real.log_le_rpow_div (zero_le_one.trans hinv) hη,
      show (1 + 1 / η) * (1 / t) ^ η = (1 / t) ^ η + (1 / t) ^ η / η by ring]
  rw [polyLogGauge, if_neg ht.not_ge, max_eq_right hlog]
  calc
    _ ≤ t * ((1 + 1 / η) * (1 / t) ^ η) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (by linarith) (Nat.le_succ _)).trans
          (pow_le_pow_left₀ (by linarith) hbase _)) ht.le
    _ = (1 + 1 / η) ^ (k + 1) * t ^ σ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 / t)]
      push_cast
      rw [show η * (↑k + 1) = 1 - σ by dsimp [η]; field_simp, mul_left_comm]
      congr 1
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht, show 1 + -(1 - σ) = σ by ring]

private lemma summable_gauge_power (k : ℕ) {τ : ℝ} (hτ : 2 < τ) :
    Summable fun q : ℕ => (q : ℝ) * polyLogGauge k (2 * ((q : ℝ) ^ τ)⁻¹) := by
  let σ : ℝ := (1 + 2 / τ) / 2
  have hτ0 : 0 < τ := by linarith
  have hσ : σ < 1 := by dsimp [σ]; linarith [(div_lt_one hτ0).mpr hτ]
  have hpower : 1 < τ * σ - 1 := by
    have h : τ * σ = (τ + 2) / 2 := by dsimp [σ]; field_simp
    linarith
  obtain ⟨C, hC, hbound⟩ := gauge_le_rpow k hσ
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun q => mul_nonneg (by positivity) (gauge_nonneg k _))
    (f := fun q => (C * (2 : ℝ) ^ σ) * (((q + 2 : ℕ) : ℝ) ^ (τ * σ - 1))⁻¹)
    (fun n => ?_) (((summable_nat_add_iff 2).2
      (Real.summable_nat_rpow_inv.mpr hpower)).mul_left _)
  let q : ℝ := ((n + 2 : ℕ) : ℝ)
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hq0 : 0 < q := by linarith
  have hqt : 2 ≤ q ^ τ :=
    hq.trans (by nth_rw 1 [← Real.rpow_one q]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have ht : 2 * (q ^ τ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hq0 _)).2 hqt
  calc
    _ ≤ q * (C * (2 * (q ^ τ)⁻¹) ^ σ) :=
      mul_le_mul_of_nonneg_left (hbound _ (by positivity) ht) hq0.le
    _ = _ := by
      change q * (C * (2 * (q ^ τ)⁻¹) ^ σ) = (C * (2 : ℝ) ^ σ) * (q ^ (τ * σ - 1))⁻¹
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
        Real.inv_rpow (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le,
        ← Real.rpow_neg hq0.le, ← Real.rpow_neg hq0.le]
      calc _ = (C * (2 : ℝ) ^ σ) * (q * q ^ (-(τ * σ))) := by ring
        _ = _ := by
          nth_rw 1 [← Real.rpow_one q]
          rw [← Real.rpow_add hq0]
          congr 2
          ring

/-- Exponents strictly greater than two form a null set in every polynomial-logarithmic gauge. -/
theorem isPolyLogGaugeNull_irrationalityExponent_gt_two (k : ℕ) :
    IsPolyLogGaugeNull k {x : CircleT | HasIrrationalityExponentGtTwo x} := by
  let t (n : ℕ) : ℝ := 2 + ((n : ℝ) + 1)⁻¹
  have ht (n : ℕ) : 2 < t n := lt_add_of_pos_right _ (by positivity)
  refine isPolyLogGaugeNull_mono (F := ⋃ n, WellApprox (fun q => ((q : ℝ) ^ t n)⁻¹)) ?_
    (isPolyLogGaugeNull_iUnion fun n => isPolyLogGaugeNull_khintchine k
      (fun _ => by positivity) (summable_gauge_power k (ht n)))
  intro x hx
  obtain ⟨τ, hτ, happrox⟩ := hx
  obtain ⟨n, hn⟩ := exists_nat_gt ((τ - 2)⁻¹)
  have hn' : ((n : ℝ) + 1)⁻¹ < τ - 2 :=
    (inv_lt_comm₀ (by positivity) (sub_pos.mpr hτ)).2 (by linarith)
  have he : t n ≤ τ := by dsimp [t]; linarith
  apply mem_iUnion.mpr
  refine ⟨n, fun Q => ?_⟩
  obtain ⟨q, hq, hq1, p, hp, hdist⟩ := happrox Q
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  refine ⟨q, hq, hq1, p, hp, hdist.trans ?_⟩
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hq' he)

end ExceptionalSets

section QuantitativeNormality

private noncomputable def discrepancyRate (k n : ℕ) : ℝ :=
  2 * Real.sqrt (((k : ℝ) + 2) * Real.log n / n)

private noncomputable def digitCount (b d : ℕ) (x : CircleT) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun j => baseDigitT b x j = d)).card

/-- In every base, each digit has eventual discrepancy at most
`2 * sqrt ((k + 2) * log n / n)`. -/
def IsQuantNormal (k : ℕ) (x : CircleT) : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, d < b →
    ∀ᶠ n : ℕ in atTop, |(digitCount b d x n : ℝ) / n - (b : ℝ)⁻¹| ≤ discrepancyRate k n

private def cylinderDigits {b n : ℕ} (hb : 0 < b) (u : Fin (b ^ n)) (i : Fin n) : Fin b :=
  ⟨u.val / b ^ (n - 1 - i.val) % b, Nat.mod_lt _ hb⟩

private lemma cylinderDigits_injective {b n : ℕ} (hb : 0 < b) :
    Function.Injective (cylinderDigits (n := n) hb) := by
  intro u v h
  apply Fin.ext
  have hprefix : ∀ j ≤ n, u.val / b ^ (n - j) = v.val / b ^ (n - j) := by
    intro j
    induction j with
    | zero => intro _; simpa using
        (Nat.div_eq_of_lt u.isLt).trans (Nat.div_eq_of_lt v.isLt).symm
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep (w : Fin (b ^ n)) :
          (w.val / b ^ (n - (j + 1))) / b = w.val / b ^ (n - j) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show n - (j + 1) + 1 = n - j by omega]
      have hdigit : (u.val / b ^ (n - (j + 1))) % b = (v.val / b ^ (n - (j + 1))) % b := by
        have he := congrArg (fun f => (f ⟨j, by omega⟩).val) h
        simpa only [cylinderDigits, show n - 1 - j = n - (j + 1) by omega] using he
      have hu := Nat.div_add_mod (u.val / b ^ (n - (j + 1))) b
      have hv := Nat.div_add_mod (v.val / b ^ (n - (j + 1))) b
      rw [hstep, hprev, hdigit] at hu
      rw [hstep] at hv
      exact hu.symm.trans hv
  simpa using hprefix n le_rfl

private noncomputable def digitCylinder (b n : ℕ) (u : Fin (b ^ n)) : Set CircleT :=
  ((↑) : ℝ → CircleT) '' Icc ((u.val : ℝ) / (b : ℝ) ^ n)
    (((u.val : ℝ) + 1) / (b : ℝ) ^ n)

private lemma digitCylinder_diam {b n : ℕ} (_hb : 0 < b) (u : Fin (b ^ n)) :
    ∀ x ∈ digitCylinder b n u, ∀ y ∈ digitCylinder b n u,
      dist x y ≤ ((b : ℝ) ^ n)⁻¹ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  apply (norm_mk_le_abs (x - y)).trans
  rw [abs_le]
  have h : ((u.val : ℝ) + 1) / (b : ℝ) ^ n = (u.val : ℝ) / (b : ℝ) ^ n +
      ((b : ℝ) ^ n)⁻¹ := by rw [add_div, one_div]
  change (u.val : ℝ) / (b : ℝ) ^ n ≤ x ∧ x ≤ _ at hx
  change (u.val : ℝ) / (b : ℝ) ^ n ≤ y ∧ y ≤ _ at hy
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma eventual_discrepancy_exponent (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < discrepancyRate k n ∧
    (min 1 (discrepancyRate k n / 2)) ^ 2 * n = ((k : ℝ) + 2) * Real.log n := by
  have hK : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog := tendsto_natCast_atTop_atTop.eventually
    (Real.isLittleO_log_id_atTop.bound (inv_pos.mpr hK))
  filter_upwards [hlog, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hlogpos := Real.log_pos hn'
  have hlo : 0 < ((k : ℝ) + 2) * Real.log n / n := by positivity
  have hhi : ((k : ℝ) + 2) * Real.log n / n ≤ 1 := by
    have hh : Real.log n ≤ ((k : ℝ) + 2)⁻¹ * n := by
      simpa [Real.norm_eq_abs, abs_of_pos hn0, abs_of_pos hlogpos, Function.id_def] using hn
    rw [div_le_one hn0]
    exact (le_inv_mul_iff₀ hK).mp hh
  refine ⟨hn2, by unfold discrepancyRate; positivity, ?_⟩
  have hs : Real.sqrt (((k : ℝ) + 2) * Real.log n / n) ≤ 1 :=
    Real.sqrt_le_one.mpr hhi
  unfold discrepancyRate
  rw [show 2 * Real.sqrt (((k : ℝ) + 2) * Real.log n / n) / 2 =
      Real.sqrt (((k : ℝ) + 2) * Real.log n / n) by ring, min_eq_right hs,
    Real.sq_sqrt hlo.le, div_mul_cancel₀ _ hn0.ne']

set_option maxHeartbeats 1200000 in
private lemma isPolyLogGaugeNull_bad_digit (k : ℕ) {b d : ℕ} (hb : 2 ≤ b) (hd : d < b) :
    IsPolyLogGaugeNull k {x : CircleT | ¬ (∀ᶠ n : ℕ in atTop,
      |(digitCount b d x n : ℝ) / n - (b : ℝ)⁻¹| ≤ discrepancyRate k n)} := by
  classical
  have hb0 : 0 < b := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbR : (0 : ℝ) < b := zero_lt_one.trans hb1
  let code : Fin b := ⟨d, hd⟩
  let hits (n : ℕ) (f : Fin n → Fin b) : ℕ := (Finset.univ.filter (fun i => f i = code)).card
  let bad (n : ℕ) : Finset (Fin (b ^ n)) := Finset.univ.filter fun u =>
    discrepancyRate k n * n ≤ |(hits n (cylinderDigits hb0 u) : ℝ) - (n : ℝ) * (b : ℝ)⁻¹|
  let r (n : ℕ) := ((b : ℝ) ^ n)⁻¹
  refine gaugeNull_of_finite_tail_covers (ι := fun n => ↥(bad n))
    (fun n u => digitCylinder b n u) r (fun _ => by dsimp [r]; positivity) ?_
    (fun n u => digitCylinder_diam (n := n) hb0 u.val) ?_
  · intro x hx Q
    change ¬ (∀ᶠ n : ℕ in atTop, _) at hx
    rw [eventually_atTop] at hx
    push Not at hx
    obtain ⟨n, hn, hdev⟩ := hx (max Q 2)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
    have hp : 0 < (b : ℝ) ^ n := pow_pos hbR _
    let uval := ⌊(b : ℝ) ^ n * t⌋₊
    have hmul : 0 ≤ (b : ℝ) ^ n * t := mul_nonneg hp.le ht.1
    have hu_lt : uval < b ^ n := (Nat.floor_lt hmul).2 (by
      push_cast
      simpa using mul_lt_mul_of_pos_left ht.2 hp)
    let u : Fin (b ^ n) := ⟨uval, hu_lt⟩
    have hlo : (u.val : ℝ) / (b : ℝ) ^ n ≤ t := by
      rw [div_le_iff₀ hp, mul_comm]
      exact Nat.floor_le hmul
    have hhi : t < ((u.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ n := by
      rw [lt_div_iff₀ hp, mul_comm]
      push_cast
      exact Nat.lt_floor_add_one _
    have hcount : digitCount b d (t : CircleT) n = hits n (cylinderDigits hb0 u) := by
      unfold digitCount hits
      refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
        (fun j hj => ?_) (fun _ _ _ _ he => congrArg Fin.val he) ?_
      · have hjn := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
        have he := (Finset.mem_filter.mp hj).2
        rwa [baseDigitT_mk, baseDigit_of_cylinder hb hjn hlo hhi] at he
      · intro i hi
        have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
        refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, ?_⟩, rfl⟩
        rwa [baseDigitT_mk, baseDigit_of_cylinder hb i.isLt hlo hhi]
    have hbad : u ∈ bad n := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hh : (digitCount b d (t : CircleT) n : ℝ) / n - (b : ℝ)⁻¹ =
          ((digitCount b d (t : CircleT) n : ℝ) - n * (b : ℝ)⁻¹) / n := by
        field_simp
      rw [hh, abs_div, abs_of_pos hn0, hcount] at hdev
      exact (lt_div_iff₀ hn0).mp hdev |>.le
    exact ⟨n, (le_max_left _ _).trans hn, ⟨u, hbad⟩,
      t, ⟨hlo, by exact_mod_cast hhi.le⟩, rfl⟩
  · obtain ⟨Q, hQ⟩ := eventually_atTop.mp (eventual_discrepancy_exponent k)
    rw [← summable_nat_add_iff Q]
    let C : ℝ := 2 * (1 + Real.log b) ^ k
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (gauge_nonneg _ _))
      (f := fun n => C * (((n + Q : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) (fun j => ?_)
      (((summable_nat_add_iff Q).2 (Real.summable_nat_rpow_inv.mpr (by norm_num))).mul_left C)
    let n := j + Q
    obtain ⟨hn2, hRate, hExp⟩ := hQ n (by dsimp [n]; omega)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn
    let badF : Finset (Fin n → Fin b) := Finset.univ.filter fun f =>
      discrepancyRate k n * n ≤ |(hits n f : ℝ) - (n : ℝ) * (b : ℝ)⁻¹|
    have hcard : ((bad n).card : ℝ) ≤ 2 * (b : ℝ) ^ n *
        Real.exp (-((min 1 (discrepancyRate k n / 2)) ^ 2) * (n : ℝ)) := by
      have hle := Finset.card_le_card_of_injOn (cylinderDigits hb0) (s := bad n) (t := badF)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (cylinderDigits_injective hb0).injOn
      exact (by exact_mod_cast hle : ((bad n).card : ℝ) ≤ badF.card).trans
        (chernoff_fin_count (by omega) code n hRate)
    have he : Real.exp (-((min 1 (discrepancyRate k n / 2)) ^ 2) * (n : ℝ)) =
        ((n : ℝ) ^ ((k : ℝ) + 2))⁻¹ := by
      rw [neg_mul, hExp, Real.exp_neg, Real.rpow_def_of_pos hn0, mul_comm ((k : ℝ) + 2)]
    have hr : 0 < r n := by dsimp [r]; positivity
    have hlog : Real.log (1 / r n) = (n : ℝ) * Real.log b := by
      simp only [r, div_inv_eq_mul, one_mul, Real.log_pow]
    have hlog0 : 0 ≤ Real.log b := Real.log_nonneg hb1.le
    have hg : polyLogGauge k (r n) ≤ r n * ((n : ℝ) * (1 + Real.log b)) ^ k := by
      rw [polyLogGauge, if_neg hr.not_ge, hlog, max_eq_right (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by nlinarith only [hn]) k) hr.le
    change (Fintype.card ↥(bad n) : ℝ) * polyLogGauge k (r n) ≤ _
    rw [Fintype.card_coe]
    calc
      _ ≤ (2 * (b : ℝ) ^ n * ((n : ℝ) ^ ((k : ℝ) + 2))⁻¹) *
          (r n * ((n : ℝ) * (1 + Real.log b)) ^ k) :=
        mul_le_mul ((he ▸ hcard)) hg (gauge_nonneg _ _) (by positivity)
      _ = C * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [Real.rpow_add hn0, Real.rpow_natCast, mul_pow]
        dsimp [C, r]
        field_simp [pow_ne_zero _ hbR.ne', pow_ne_zero _ hn0.ne',
          (Real.rpow_pos_of_pos hn0 (2 : ℝ)).ne']

/-- Points violating the discrepancy bound infinitely often in any base are gauge null. -/
theorem isPolyLogGaugeNull_not_quantNormal (k : ℕ) :
    IsPolyLogGaugeNull k {x : CircleT | ¬ IsQuantNormal k x} := by
  let I := {bd : ℕ × ℕ // 2 ≤ bd.1 ∧ bd.2 < bd.1}
  let E (i : I) : Set CircleT := {x | ¬ (∀ᶠ n : ℕ in atTop,
    |(digitCount i.val.1 i.val.2 x n : ℝ) / n - (i.val.1 : ℝ)⁻¹| ≤ discrepancyRate k n)}
  refine isPolyLogGaugeNull_mono (F := ⋃ i, E i) ?_
    (isPolyLogGaugeNull_iUnion fun i => isPolyLogGaugeNull_bad_digit k i.property.1 i.property.2)
  intro x hx
  simp only [mem_ofPred_eq, IsQuantNormal] at hx
  push Not at hx
  obtain ⟨b, hb, d, hd, hx⟩ := hx
  refine mem_iUnion.mpr ⟨⟨(b, d), hb, hd⟩, ?_⟩
  intro hn
  exact hx (hn.mono fun _ h => not_lt_of_ge h)

end QuantitativeNormality

/-- A circle point with no algebraic real representative. -/
def IsTranscendentalCircle (x : CircleT) : Prop :=
  x ∉ ((↑) : ℝ → CircleT) '' {t : ℝ | IsAlgebraic ℚ t}

/-- Points with the simultaneous algebraic, normality, and Diophantine properties. -/
def GenericSet (k : ℕ) : Set CircleT :=
  {x | IsTranscendentalCircle x ∧ IsAbsolutelyNormal x ∧ IsQuantNormal k x ∧
    ¬ HasIrrationalityExponentGtTwo x}

private lemma gaugeNull_union {k : ℕ} {E F : Set CircleT}
    (hE : IsPolyLogGaugeNull k E) (hF : IsPolyLogGaugeNull k F) :
    IsPolyLogGaugeNull k (E ∪ F) := by
  let U (i : Bool) := if i then E else F
  apply isPolyLogGaugeNull_mono (F := ⋃ i, U i) _ (isPolyLogGaugeNull_iUnion fun i => ?_)
  · rintro x (hx | hx)
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, hx⟩
  · cases i
    · exact hF
    · exact hE

/-- The complement of the simultaneous generic set is gauge null. -/
theorem isPolyLogGaugeNull_compl_genericSet (k : ℕ) :
    IsPolyLogGaugeNull k (GenericSet k)ᶜ := by
  refine isPolyLogGaugeNull_mono ?_ (gaugeNull_union
    (gaugeNull_union (gaugeNull_union (isPolyLogGaugeNull_algebraic k)
      (isPolyLogGaugeNull_not_absolutelyNormal k)) (isPolyLogGaugeNull_not_quantNormal k))
    (isPolyLogGaugeNull_irrationalityExponent_gt_two k))
  intro x hx
  simp only [GenericSet, IsTranscendentalCircle, mem_compl_iff, mem_ofPred_eq] at hx
  push Not at hx
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- Removing all four exceptional sets preserves gauge non-nullity and dimension one. -/
theorem multiScale_simultaneous_generic_dimH_eq_one {d : ℕ} (hd : 2 ≤ d)
    {A : Finset ℕ} (hA : A.Nonempty) (hcop : ∀ a ∈ A, Nat.Coprime d a)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    let k := A.card - 1
    ¬ IsPolyLogGaugeNull k (B ∩ GenericSet k) ∧ dimH (B ∩ GenericSet k) = 1 := by
  let k := A.card - 1
  have hn : ¬ IsPolyLogGaugeNull k (B ∩ GenericSet k) := by
    intro h
    apply not_isPolyLogGaugeNull_of_multiScale hd hA hcop hBclosed hBne hB
    refine isPolyLogGaugeNull_mono ?_ (gaugeNull_union h (isPolyLogGaugeNull_compl_genericSet k))
    intro x hx
    by_cases hg : x ∈ GenericSet k
    · exact Or.inl ⟨hx, hg⟩
    · exact Or.inr hg
  exact ⟨hn, dimH_eq_one_of_not_isPolyLogGaugeNull hn⟩

/-- With two multipliers, no countable Beurling–Carleson cover contains the generic intersection. -/
theorem multiScale_generic_not_subset_countable_beurlingCarleson {d : ℕ} (hd : 2 ≤ d)
    {A : Finset ℕ} (hA : A.card = 2) (hcop : ∀ a ∈ A, Nat.Coprime d a)
    {B : Set CircleT} (hBclosed : IsClosed B) (hBne : B.Nonempty)
    (hB : ∀ x : CircleT, d • x ∈ B → ∃ a ∈ A, a • x ∈ B) :
    ¬ ∃ E : ℕ → Set CircleT, (∀ n, IsBeurlingCarleson (E n)) ∧
      B ∩ GenericSet 1 ⊆ ⋃ n, E n := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have h := (multiScale_simultaneous_generic_dimH_eq_one hd hAne hcop hBclosed hBne hB).1
  rw [hA] at h
  rintro ⟨E, hE, hcov⟩
  exact h (isLogGaugeNull_iff_isPolyLogGaugeNull_one.mp (isLogGaugeNull_mono hcov
    (isLogGaugeNull_iUnion fun n => isLogGaugeNull_of_beurlingCarleson (hE n))))

/-! ## Antipodal freeness and explicit survivors -/

section GeometricExamples

/-- Antipodal freeness forces the multiplier branch at one of the two halves of each point. -/
theorem antipodalFree_twoScale_iterated_inclusion {e : ℕ} (_he : Odd e)
    {B : Set CircleT} (haf : AntipodalFree B)
    (hB : ∀ x : CircleT, 2 • x ∈ B → x ∈ B ∨ e • x ∈ B)
    (n : ℕ) : ∀ y ∈ B, (e ^ n) • y ∈ (fun z : CircleT => (2 ^ n) • z) '' B := by
  have step (y : CircleT) (hy : y ∈ B) : ∃ z ∈ B, 2 • z = e • y := by
    obtain ⟨x, hx⟩ := exists_two_nsmul y
    by_cases h : x ∈ B
    · obtain hz := (hB (x + half) (by rwa [two_nsmul_add_half, hx])).resolve_left (haf x h)
      exact ⟨e • (x + half), hz, by rw [smul_comm, two_nsmul_add_half, hx]⟩
    · exact ⟨e • x, (hB x (hx ▸ hy)).resolve_left h, by rw [smul_comm, hx]⟩
  induction n with
  | zero => intro y hy; exact ⟨y, hy, by simp⟩
  | succ n ih =>
    intro y hy
    obtain ⟨z, hz, heq⟩ := ih y hy
    change (2 ^ n) • z = (e ^ n) • y at heq
    obtain ⟨w, hw, hzw⟩ := step z hz
    refine ⟨w, hw, ?_⟩
    change (2 ^ (n + 1)) • w = (e ^ (n + 1)) • y
    rw [pow_succ, mul_smul, hzw, smul_comm, heq, pow_succ', mul_smul]

/-- No singleton satisfies the two-scale condition with multipliers two and three. -/
theorem twoScale_no_singleton (a : CircleT) :
    ¬ (∀ x : CircleT, 2 • x ∈ ({a} : Set CircleT) → x ∈ ({a} : Set CircleT) ∨
      3 • x ∈ ({a} : Set CircleT)) := by
  intro hB
  have haf : AntipodalFree ({a} : Set CircleT) := by
    intro x hx hxh
    have h : x + half = x := (mem_singleton_iff.mp hxh).trans (mem_singleton_iff.mp hx).symm
    exact half_ne_zero (add_left_cancel (h.trans (add_zero x).symm))
  obtain ⟨z, hz, heq⟩ := antipodalFree_twoScale_iterated_inclusion (e := 3)
    (by decide) haf hB 1 a (mem_singleton a)
  rw [mem_singleton_iff.mp hz] at heq
  change (2 : ℕ) ^ 1 • a = (3 : ℕ) ^ 1 • a at heq
  have ha : a = 0 := by
    have h : 2 • a = 2 • a + a := by
      rw [← succ_nsmul]
      exact heq
    exact add_left_cancel (h.symm.trans (add_zero (2 • a)).symm)
  have h := hB half (by simp only [two_nsmul_half, ha, mem_singleton_iff])
  exact half_ne_zero (by simpa only [three_nsmul_half, mem_singleton_iff, ha, or_self] using h)

private lemma circle_mk_eq_of_sub_int {t u : ℝ} (j : ℤ) (h : t - u = (j : ℝ)) :
    (t : CircleT) = (u : CircleT) := by
  exact QuotientAddGroup.eq.mpr ⟨-j, by simp [zsmul_eq_mul]; linarith⟩

private lemma closedArc_mem_of_rep {a L t u : ℝ} (j : ℤ) (h : t - u = (j : ℝ))
    (hlo : a ≤ u) (hhi : u ≤ a + L) : (t : CircleT) ∈ closedArc a L :=
  ⟨u, ⟨hlo, hhi⟩, (circle_mk_eq_of_sub_int j h).symm⟩

private lemma doubled_closedArc_real {a L t : ℝ} (ha : 0 ≤ a) (hL : a + L < 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (h : 2 • (t : CircleT) ∈ closedArc a L) :
    2 * t ∈ Icc a (a + L) ∨ 2 * t - 1 ∈ Icc a (a + L) := by
  rw [circle_nsmul_mk] at h
  obtain ⟨u, ⟨hu, hu'⟩, heq⟩ := h
  obtain ⟨j, hj⟩ := QuotientAddGroup.eq.mp heq
  have hj' : (j : ℝ) = 2 * t - u := by
    norm_num [zsmul_eq_mul] at hj
    linarith
  have hjlo : (-1 : ℝ) < j := by linarith [ht.1]
  have hjhi : (j : ℝ) < 2 := by linarith [ht.2]
  have hlo : (-1 : ℤ) < j := by exact_mod_cast hjlo
  have hhi : j < 2 := by exact_mod_cast hjhi
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · left; norm_num at hj'; exact ⟨by linarith, by linarith⟩
  · right; norm_num at hj'; exact ⟨by linarith, by linarith⟩

private lemma closedArc_nonempty (a : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (closedArc a L).Nonempty :=
  ⟨(a : CircleT), a, ⟨le_rfl, le_add_of_nonneg_right hL⟩, rfl⟩

/-- The quarter-to-three-quarter semicircle satisfies the two-scale condition. -/
theorem semicircle_quarter_threeQuarter_twoScale :
    let B := closedArc (1 / 4) (1 / 2)
    B.Nonempty ∧ IsClosed B ∧ (∀ x : CircleT, 2 • x ∈ B → x ∈ B ∨ 3 • x ∈ B) := by
  dsimp only
  refine ⟨closedArc_nonempty _ (by norm_num), isClosed_closedArc _ _, ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  rcases doubled_closedArc_real (by norm_num) (by norm_num) ht hx with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · by_cases h : (1 : ℝ) / 4 ≤ t
    · exact Or.inl (closedArc_mem_of_rep 0 (u := t) (by simp) h (by linarith))
    · right
      rw [circle_nsmul_mk]
      exact closedArc_mem_of_rep 0 (u := 3 * t) (by norm_num) (by linarith) (by linarith)
  · by_cases h : t ≤ (3 : ℝ) / 4
    · exact Or.inl (closedArc_mem_of_rep 0 (u := t) (by simp) (by linarith) (by linarith))
    · right
      rw [circle_nsmul_mk]
      exact closedArc_mem_of_rep 2 (u := 3 * t - 2) (by norm_num)
        (by linarith) (by linarith)

/-- A four-arc two-scale survivor, with total arc width five twelfths. -/
noncomputable def B24 : Set CircleT :=
  closedArc (1 / 12) (1 / 6) ∪ closedArc (5 / 12) (1 / 24) ∪
    closedArc (13 / 24) (1 / 24) ∪ closedArc (3 / 4) (1 / 6)

/-- The four-arc example satisfies the two-scale condition at every point, including endpoints. -/
theorem b24_twoScale_survivor :
    B24.Nonempty ∧ IsClosed B24 ∧ (∀ x : CircleT, 2 • x ∈ B24 → x ∈ B24 ∨ 3 • x ∈ B24) := by
  refine ⟨⟨_, Or.inl (Or.inl (Or.inl (closedArc_nonempty _ (by norm_num)).some_mem))⟩,
    (((isClosed_closedArc _ _).union (isClosed_closedArc _ _)).union
      (isClosed_closedArc _ _)).union (isClosed_closedArc _ _), ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  simp only [B24, mem_union] at hx ⊢
  rcases hx with ((h | h) | h) | h
  · rcases doubled_closedArc_real (by norm_num) (by norm_num) ht h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · by_cases h : (1 : ℝ) / 12 ≤ t
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          (closedArc_mem_of_rep 0 (u := t) (by simp) h (by linarith)))))
      · right
        rw [circle_nsmul_mk]
        exact Or.inl (Or.inl (Or.inl (closedArc_mem_of_rep 0 (u := 3 * t)
          (by norm_num) (by linarith) (by linarith))))
    · by_cases h : t ≤ (7 : ℝ) / 12
      · exact Or.inl (Or.inl (Or.inr
          (closedArc_mem_of_rep 0 (u := t) (by simp) (by linarith) (by linarith))))
      · right
        rw [circle_nsmul_mk]
        exact Or.inr (closedArc_mem_of_rep 1 (u := 3 * t - 1) (by norm_num)
          (by linarith) (by linarith))
  · rcases doubled_closedArc_real (by norm_num) (by norm_num) ht h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        (closedArc_mem_of_rep 0 (u := t) (by simp) (by linarith) (by linarith)))))
    · right
      rw [circle_nsmul_mk]
      exact Or.inl (Or.inl (Or.inl (closedArc_mem_of_rep 2 (u := 3 * t - 2)
        (by norm_num) (by linarith) (by linarith))))
  · rcases doubled_closedArc_real (by norm_num) (by norm_num) ht h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · right
      rw [circle_nsmul_mk]
      exact Or.inr (closedArc_mem_of_rep 0 (u := 3 * t) (by norm_num)
        (by linarith) (by linarith))
    · exact Or.inl (Or.inr (closedArc_mem_of_rep 0 (u := t) (by simp) (by linarith) (by linarith)))
  · rcases doubled_closedArc_real (by norm_num) (by norm_num) ht h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · by_cases h : (5 : ℝ) / 12 ≤ t
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          (closedArc_mem_of_rep 0 (u := t) (by simp) h (by linarith)))))
      · right
        rw [circle_nsmul_mk]
        exact Or.inl (Or.inl (Or.inl (closedArc_mem_of_rep 1 (u := 3 * t - 1)
          (by norm_num) (by linarith) (by linarith))))
    · by_cases h : t ≤ (11 : ℝ) / 12
      · exact Or.inl (Or.inr (closedArc_mem_of_rep 0 (u := t) (by simp) (by linarith) (by linarith)))
      · right
        rw [circle_nsmul_mk]
        exact Or.inr (closedArc_mem_of_rep 2 (u := 3 * t - 2) (by norm_num)
          (by linarith) (by linarith))

end GeometricExamples


/-! ## Entropy dimension, iterated preimage chains, and sublacunary filling -/

section EntropyAndPreimage

/-- Finite-resolution Shannon entropy `H(p) = ∑_j (-p_j log p_j)` (with `0 log 0 = 0`). -/
noncomputable def shannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, -(p j * Real.log (p j))

/-- Every probability distribution on `n ≥ 1` bins has Shannon entropy at most `log n`. -/
theorem shannonEntropy_le_log {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin n, p j = 1) :
    shannonEntropy p ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ j : Fin n, -(p j * Real.log (p j)) - p j * Real.log (n : ℝ) ≤
      (if p j = 0 then 0 else (1 : ℝ) / (n : ℝ)) - p j := by
    intro j
    by_cases hpj : p j = 0
    · simp [hpj]
    · have hpj_pos : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm hpj)
      simp only [hpj, ↓reduceIte]
      have hlog_inv : Real.log (1 / ((n : ℝ) * p j)) ≤ 1 / ((n : ℝ) * p j) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul : p j * Real.log (1 / ((n : ℝ) * p j)) ≤
          p j * (1 / ((n : ℝ) * p j) - 1) :=
        mul_le_mul_of_nonneg_left hlog_inv hpj_pos.le
      have hlog_eq : Real.log (1 / ((n : ℝ) * p j)) =
          -(Real.log (n : ℝ) + Real.log (p j)) := by
        rw [one_div, Real.log_inv, Real.log_mul hn_pos.ne' hpj_pos.ne']
      have hrhs_eq : p j * (1 / ((n : ℝ) * p j) - 1) = 1 / (n : ℝ) - p j := by
        field_simp [hn_pos.ne', hpj_pos.ne']
      rw [hlog_eq, hrhs_eq] at hmul
      linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
  have hleft : (∑ j : Fin n, (-(p j * Real.log (p j)) - p j * Real.log (n : ℝ))) =
      shannonEntropy p - Real.log (n : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]; rfl
  have hind_le : (∑ j : Fin n, (if p j = 0 then (0 : ℝ) else 1 / (n : ℝ))) ≤ 1 := by
    calc (∑ j : Fin n, (if p j = 0 then (0 : ℝ) else 1 / (n : ℝ)))
        ≤ ∑ _j : Fin n, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · positivity
          · exact le_rfl
      _ = (n : ℝ) * (1 / (n : ℝ)) := by simp
      _ = 1 := by field_simp [hn_pos.ne']
  rw [hleft, Finset.sum_sub_distrib, hsum] at hsum_le
  linarith

/-- Quantitative Shannon entropy lower bound from a polynomial-logarithmic Frostman cap
    `p_j ≤ C (1 + log n)^k / n`. -/
theorem shannonEntropy_ge_of_polyLog_frostman {n k : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 < C)
    {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin n, p j = 1)
    (hcap : ∀ j, p j ≤ C * (1 + Real.log (n : ℝ)) ^ k / (n : ℝ)) :
    Real.log (n : ℝ) - (k : ℝ) * Real.log (1 + Real.log (n : ℝ)) - Real.log C ≤
      shannonEntropy p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1log_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hterm : ∀ j : Fin n,
      p j * (Real.log (n : ℝ) - (k : ℝ) * Real.log (1 + Real.log (n : ℝ)) - Real.log C) ≤
        -(p j * Real.log (p j)) := by
    intro j
    by_cases hpj : p j = 0
    · simp [hpj]
    · have hpj_pos : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm hpj)
      have hlog_le : Real.log (p j) ≤
          Real.log (C * (1 + Real.log (n : ℝ)) ^ k / (n : ℝ)) :=
        Real.log_le_log hpj_pos (hcap j)
      have hlog_rhs : Real.log (C * (1 + Real.log (n : ℝ)) ^ k / (n : ℝ)) =
          Real.log C + (k : ℝ) * Real.log (1 + Real.log (n : ℝ)) - Real.log (n : ℝ) := by
        rw [Real.log_div (by positivity) hn_pos.ne', Real.log_mul hC.ne' (by positivity),
          Real.log_pow]
      rw [hlog_rhs] at hlog_le
      nlinarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
  rw [← Finset.sum_mul, hsum, one_mul] at hsum_le
  exact hsum_le

/-- Every sequence of `n`-bin probability distributions obeying an `h_k`-Frostman bound has
    full lower and upper entropy dimension `lim_{n → ∞} H(p_n) / log n = 1`. -/
theorem entropyDimension_tendsto_one_of_polyLog_frostman (k : ℕ) {C : ℝ} (hC : 0 < C)
    (p : (n : ℕ) → Fin n → ℝ)
    (hp0 : ∀ n ≥ 2, ∀ j, 0 ≤ p n j)
    (hsum : ∀ n ≥ 2, ∑ j : Fin n, p n j = 1)
    (hcap : ∀ n ≥ 2, ∀ j, p n j ≤ C * (1 + Real.log (n : ℝ)) ^ k / (n : ℝ)) :
    Tendsto (fun n : ℕ => shannonEntropy (p n) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog1_top : Tendsto (fun n : ℕ => 1 + Real.log (n : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1 hlog_top)
  have hlog_div : Tendsto (fun n : ℕ => Real.log (1 + Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have hcomp : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hratio : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hlog_top
      have h1 := hinv.add_const (1 : ℝ)
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hl : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hl]
    have hprod := (hcomp.comp hlog1_top).mul hratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1l : (1 : ℝ) + Real.log (n : ℝ) ≠ 0 := by
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      linarith
    dsimp [Function.comp]
    field_simp [h1l]
  have hC_div : Tendsto (fun n : ℕ => Real.log C / Real.log (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlog_top).const_mul (Real.log C)
  have hlo_lim : Tendsto
      (fun n : ℕ => 1 - (k : ℝ) * (Real.log (1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        Real.log C / Real.log (n : ℝ)) atTop (nhds 1) := by
    simpa [mul_zero, sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlog_div.const_mul (k : ℝ))).sub hC_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hge := shannonEntropy_ge_of_polyLog_frostman hn hC (hp0 n hn) (hsum n hn) (hcap n hn)
    have hdiv := div_le_div_of_nonneg_right hge hlog_pos.le
    calc 1 - (k : ℝ) * (Real.log (1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) -
            Real.log C / Real.log (n : ℝ)
        = (Real.log (n : ℝ) - (k : ℝ) * Real.log (1 + Real.log (n : ℝ)) - Real.log C) /
            Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
      _ ≤ shannonEntropy (p n) / Real.log (n : ℝ) := hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle := shannonEntropy_le_log (by omega : 1 ≤ n) (hp0 n hn) (hsum n hn)
    exact (div_le_one hlog_pos).mpr hle

/-- Iterated backward branching chain: `D⁻¹ B ⊆ B ∪ E⁻¹ B` for commuting endomorphisms `D, E`
    forces `D⁻ⁿ B ⊆ ⋃_{j ≤ n} E⁻ʲ B` for every `n : ℕ`. -/
theorem twoScale_iterated_preimage_chain {G : Type*} [AddCommGroup G]
    (D E : G →+ G) (hcomm : ∀ x, D (E x) = E (D x)) {B : Set G}
    (hB : ∀ x, D x ∈ B → x ∈ B ∨ E x ∈ B) :
    ∀ n : ℕ, ∀ x : G, (D^[n]) x ∈ B → ∃ j ≤ n, (E^[j]) x ∈ B := by
  intro n
  induction n with
  | zero =>
    intro x hx
    exact ⟨0, le_rfl, hx⟩
  | succ n ih =>
    intro x hx
    have hD : (D^[n]) (D x) ∈ B := by
      simpa only [Function.iterate_succ_apply] using hx
    obtain ⟨j, hj, hEj⟩ := ih (D x) hD
    have hcomm_iter : ∀ m : ℕ, ∀ y : G, (E^[m]) (D y) = D ((E^[m]) y) := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ihm =>
        intro y
        simp only [Function.iterate_succ_apply', ihm, hcomm]
    rw [hcomm_iter j x] at hEj
    rcases hB ((E^[j]) x) hEj with h1 | h2
    · exact ⟨j, Nat.le_succ_of_le hj, h1⟩
    · refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
      simpa only [Function.iterate_succ_apply'] using h2

/-- Dual open-complement form of `twoScale_iterated_preimage_chain`:
    `⋂_{j ≤ n} E⁻ʲ Bᶜ ⊆ D⁻ⁿ Bᶜ`. -/
theorem twoScale_compl_iterated_inclusion {G : Type*} [AddCommGroup G]
    (D E : G →+ G) (hcomm : ∀ x, D (E x) = E (D x)) {B : Set G}
    (hB : ∀ x, D x ∈ B → x ∈ B ∨ E x ∈ B) (n : ℕ) (x : G)
    (hx : ∀ j ≤ n, (E^[j]) x ∉ B) : (D^[n]) x ∉ B := by
  intro hmem
  obtain ⟨j, hj, hEj⟩ := twoScale_iterated_preimage_chain D E hcomm hB n x hmem
  exact hx j hj hEj

/-- Any set supporting a measure whose dilates `(m_j)_* μ` eventually assign positive mass to a
    set `U` (e.g., via Burton--Juschenko weak-star convergence to Lebesgue measure) has dilates
    `m_j • B` eventually meeting `U`. -/
theorem dilates_eventually_meet_of_pushforward_pos {B U : Set CircleT}
    {μ : Measure CircleT} (hsupp : μ Bᶜ = 0) (m : ℕ → ℕ)
    (hpos : ∀ᶠ j in atTop, 0 < μ ((fun x : CircleT => m j • x) ⁻¹' U)) :
    ∀ᶠ j in atTop, ((fun x : CircleT => m j • x) '' B ∩ U).Nonempty := by
  filter_upwards [hpos] with j hj
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : (fun x : CircleT => m j • x) ⁻¹' U ⊆ Bᶜ := by
    intro x hx hxB
    have hmem : m j • x ∈ (fun x : CircleT => m j • x) '' B ∩ U :=
      ⟨⟨x, hxB, rfl⟩, hx⟩
    rw [hne] at hmem
    exact hmem
  have hzero : μ ((fun x : CircleT => m j • x) ⁻¹' U) = 0 :=
    le_antisymm ((measure_mono hsub).trans hsupp.le) zero_le
  exact (ne_of_gt hj) hzero


/-- General Shannon entropy floor from any uniform bin cap `p_j ≤ g / n`. -/
theorem shannonEntropy_ge_of_cap {n : ℕ} (hn : 2 ≤ n) {g : ℝ} (hg : 0 < g)
    {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin n, p j = 1)
    (hcap : ∀ j, p j ≤ g / (n : ℝ)) :
    Real.log (n : ℝ) - Real.log g ≤ shannonEntropy p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ j : Fin n, p j * (Real.log (n : ℝ) - Real.log g) ≤ -(p j * Real.log (p j)) := by
    intro j
    by_cases hpj : p j = 0
    · simp [hpj]
    · have hpj_pos : 0 < p j := lt_of_le_of_ne (hp0 j) (Ne.symm hpj)
      have hlog_le : Real.log (p j) ≤ Real.log (g / (n : ℝ)) := Real.log_le_log hpj_pos (hcap j)
      rw [Real.log_div hg.ne' hn_pos.ne'] at hlog_le
      nlinarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
  rw [← Finset.sum_mul, hsum, one_mul] at hsum_le
  exact hsum_le

/-- Universal sub-polynomial gauge entropy-dimension theorem: any sequence of `n`-bin probability
    distributions obeying `p_n(j) ≤ g(n) / n` with `log(g(n)) / log n → 0` has full lower and
    upper Shannon entropy dimension `1`. -/
theorem entropyDimension_tendsto_one_of_subpoly_cap
    (g : ℕ → ℝ) (hg_pos : ∀ n ≥ 2, 0 < g n)
    (hg_sub : Tendsto (fun n : ℕ => Real.log (g n) / Real.log (n : ℝ)) atTop (nhds 0))
    (p : (n : ℕ) → Fin n → ℝ)
    (hp0 : ∀ n ≥ 2, ∀ j, 0 ≤ p n j)
    (hsum : ∀ n ≥ 2, ∑ j : Fin n, p n j = 1)
    (hcap : ∀ n ≥ 2, ∀ j, p n j ≤ g n / (n : ℝ)) :
    Tendsto (fun n : ℕ => shannonEntropy (p n) / Real.log (n : ℝ)) atTop (nhds 1) := by
  have hlo_lim : Tendsto (fun n : ℕ => 1 - Real.log (g n) / Real.log (n : ℝ)) atTop (nhds 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hg_sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hge := shannonEntropy_ge_of_cap hn (hg_pos n hn) (hp0 n hn) (hsum n hn) (hcap n hn)
    have hdiv := div_le_div_of_nonneg_right hge hlog_pos.le
    calc 1 - Real.log (g n) / Real.log (n : ℝ)
        = (Real.log (n : ℝ) - Real.log (g n)) / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
      _ ≤ shannonEntropy (p n) / Real.log (n : ℝ) := hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (div_le_one hlog_pos).mpr (shannonEntropy_le_log (by omega : 1 ≤ n) (hp0 n hn) (hsum n hn))

/-- General abelian-group coset-free iterated inclusion: if `D` is surjective with a nonzero kernel
    element `z₀`, `E` commutes with `D`, `B` meets every `ker D`-coset in at most one point, and
    `D⁻¹ B ⊆ B ∪ E⁻¹ B`, then `Eⁿ B ⊆ Dⁿ B` for every `n : ℕ` (with no coprimality needed). -/
theorem cosetFree_twoScale_iterated_inclusion {G : Type*} [AddCommGroup G]
    (D E : G →+ G) (hD_surj : Function.Surjective D)
    (hcomm : ∀ x, D (E x) = E (D x))
    {z₀ : G} (hz₀_ker : D z₀ = 0) (hz₀_ne : z₀ ≠ 0)
    {B : Set G} (hcoset : ∀ x ∈ B, ∀ z, D z = 0 → z ≠ 0 → x + z ∉ B)
    (hB : ∀ x, D x ∈ B → x ∈ B ∨ E x ∈ B) :
    ∀ n : ℕ, (E^[n]) '' B ⊆ (D^[n]) '' B := by
  have hstep : E '' B ⊆ D '' B := by
    rintro _ ⟨y, hyB, rfl⟩
    obtain ⟨x, rfl⟩ := hD_surj y
    by_cases hxB : x ∈ B
    · have hxz_notB : x + z₀ ∉ B := hcoset x hxB z₀ hz₀_ker hz₀_ne
      have hDxz : D (x + z₀) ∈ B := by simpa [map_add, hz₀_ker] using hyB
      have hExz : E (x + z₀) ∈ B := (hB (x + z₀) hDxz).resolve_left hxz_notB
      exact ⟨E (x + z₀), hExz, by rw [hcomm, map_add, hz₀_ker, add_zero]⟩
    · have hEx : E x ∈ B := (hB x hyB).resolve_left hxB
      exact ⟨E x, hEx, hcomm x⟩
  intro n
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    rintro _ ⟨y, hyB, rfl⟩
    have h1 : (E^[n]) y ∈ (D^[n]) '' B := ih ⟨y, hyB, rfl⟩
    rcases h1 with ⟨u, huB, hu⟩
    have h2 : E u ∈ D '' B := hstep ⟨u, huB, rfl⟩
    rcases h2 with ⟨v, hvB, hv⟩
    have hcomm_iter : ∀ m : ℕ, ∀ w : G, (D^[m]) (E w) = E ((D^[m]) w) := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ m ihm => intro w; simp only [Function.iterate_succ_apply', ihm, hcomm]
    refine ⟨v, hvB, ?_⟩
    calc (D^[n + 1]) v = (D^[n]) (D v) := by rw [Function.iterate_succ_apply]
      _ = (D^[n]) (E u) := by rw [hv]
      _ = E ((D^[n]) u) := hcomm_iter n u
      _ = E ((E^[n]) y) := by rw [hu]
      _ = (E^[n + 1]) y := by rw [Function.iterate_succ_apply']

end EntropyAndPreimage

end DleenMath.MultiScale.MultiScaleDeepBook
