import Langlands.CartierBasinDistance
import Langlands.SyracuseMeasureBook

/-!
# Three periodic Cartier obstructions

The odd predecessor reads one extra ternary digit. Its exact contribution to the
depth defect comes from averaging three lifts. The periodic variational defect
uses the Dirichlet mass of each residue class. On units, the second-order
transfer preserves the mean while its forcing has mean one quarter.
-/

namespace Langlands.CartierObstructions

open Filter Set
open scoped BigOperators Classical Topology

/-- The quotient of the ternary integers at a specified depth. -/
abbrev Residue (m : ℕ) := ZMod (3 ^ m)

local instance depthNeZero (m : ℕ) : NeZero (3 ^ m) := ⟨by positivity⟩

/-- Drop the last ternary digit. -/
def reduce (m : ℕ) : Residue (m + 1) →+* Residue m :=
  ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) _

private lemma reduce_natCast (m b : ℕ) : reduce m (b : Residue (m + 1)) = b :=
  map_natCast (reduce m) b

private lemma reduce_val (m : ℕ) (x : Residue (m + 1)) :
    (reduce m x).val = x.val % 3 ^ m := by
  simpa only [reduce_natCast, ZMod.val_natCast] using
    congrArg (fun y => (reduce m y).val) (ZMod.natCast_zmod_val x).symm

/-- Probability average over a finite quotient. -/
noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

/-- Squared norm for uniform probability at depth m. -/
noncomputable def normSq (m : ℕ) (f : Residue m → ℝ) : ℝ := mean fun x => f x ^ 2

/-- Average over all three lifts of the depth-m residue. -/
noncomputable def project (m : ℕ) (f : Residue (m + 1) → ℝ)
    (x : Residue (m + 1)) : ℝ :=
  (f x + f (x + (3 ^ m : ℕ)) + f (x + 2 * (3 ^ m : ℕ))) / 3

private lemma three_shift (m : ℕ) : (3 : Residue (m + 1)) * (3 ^ m : ℕ) = 0 := by
  simpa [pow_succ', Nat.cast_mul] using ZMod.natCast_self (3 ^ (m + 1))

private lemma project_shift (m : ℕ) (f : Residue (m + 1) → ℝ) (x : Residue (m + 1)) :
    project m f (x + (3 ^ m : ℕ)) = project m f x := by
  have h₁ : x + (3 ^ m : ℕ) + (3 ^ m : ℕ) = x + 2 * (3 ^ m : ℕ) := by ring
  have h₂ : x + (3 ^ m : ℕ) + 2 * (3 ^ m : ℕ) = x := by
    calc
      _ = x + 3 * (3 ^ m : ℕ) := by ring
      _ = x := by rw [three_shift, add_zero]
  unfold project
  rw [h₁, h₂]
  ring

private lemma project_reduce (m : ℕ) (f : Residue (m + 1) → ℝ)
    (x : Residue (m + 1)) :
    project m f x = project m f (↑(reduce m x).val : Residue (m + 1)) := by
  let a : Residue (m + 1) := (reduce m x).val
  have hx : x = a + (3 ^ m : ℕ) * (x.val / 3 ^ m : ℕ) := by
    dsimp only [a]
    rw [reduce_val, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  have hd : x.val / 3 ^ m < 3 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ m)).mpr
    simpa [pow_succ, Nat.mul_comm] using x.val_lt
  change project m f x = project m f a
  conv_lhs => rw [hx]
  interval_cases x.val / 3 ^ m
  · simp
  · simpa using project_shift m f a
  · have hxx : a + (3 ^ m : ℕ) * (2 : ℕ) = a + (3 ^ m : ℕ) + (3 ^ m : ℕ) := by
      push_cast
      ring
    rw [hxx, project_shift, project_shift]

/-- The even predecessor acts at a single depth. -/
def U (m : ℕ) (f : Residue m → ℝ) (x : Residue m) : ℝ := f (2 * x)

/-- The odd predecessor consumes one ternary digit. -/
def V (m : ℕ) (f : Residue m → ℝ) (x : Residue (m + 1)) : ℝ :=
  if x.val % 3 = 2 then f (↑((2 * x.val - 1) / 3) : Residue m) else 0

/-- The fair transfer of a depth-m function to depth m+1. -/
noncomputable def transfer (m : ℕ) (f : Residue m → ℝ) (x : Residue (m + 1)) : ℝ :=
  1 / 2 * U m f (reduce m x) + 3 / 2 * V m f x

/-- The fair transfer defect after lifting the original profile one level. -/
noncomputable def defect (m : ℕ) (f : Residue m → ℝ) (x : Residue (m + 1)) : ℝ :=
  f (reduce m x) - transfer m f x

private lemma pow_succ_dvd_three (m : ℕ) : 3 ∣ 3 ^ (m + 1) :=
  ⟨3 ^ m, pow_succ' 3 m⟩

private lemma V_natCast (m : ℕ) (f : Residue m → ℝ) (b : ℕ) :
    V m f (b : Residue (m + 1)) =
      if b % 3 = 2 then f (↑((2 * b - 1) / 3) : Residue m) else 0 := by
  rw [V, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_succ_dvd_three m)]
  split_ifs with h
  swap
  · rfl
  let a := b % 3 ^ (m + 1)
  have ha : a % 3 = 2 := by simpa [a, Nat.mod_mod_of_dvd _ (pow_succ_dvd_three m)] using h
  have hrepr : b = a + 3 * (3 ^ m * (b / 3 ^ (m + 1))) := by
    simpa [a, pow_succ', Nat.mul_assoc] using (Nat.mod_add_div b (3 ^ (m + 1))).symm
  have hdiv : (2 * b - 1) / 3 = (2 * a - 1) / 3 + 3 ^ m * (b / 3 ^ (m + 1)) * 2 := by
    omega
  congr 1
  change (↑((2 * a - 1) / 3) : Residue m) = ↑((2 * b - 1) / 3)
  rw [hdiv]
  simp

private lemma project_V (m : ℕ) (f : Residue (m + 1) → ℝ)
    (x : Residue (m + 2)) :
    project (m + 1) (V (m + 1) f) x = V (m + 1) (project m f) x := by
  let b := x.val
  let y : Residue (m + 1) := ↑((2 * b - 1) / 3 : ℕ)
  have h₁ : x + (3 ^ (m + 1) : ℕ) = (↑(b + 3 ^ (m + 1)) : Residue (m + 2)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  have h₂ : x + 2 * (3 ^ (m + 1) : ℕ) = (↑(b + 2 * 3 ^ (m + 1)) : Residue (m + 2)) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]
  have hm₁ : (b + 3 ^ (m + 1)) % 3 = b % 3 := by simp [pow_succ']
  have hm₂ : (b + 2 * 3 ^ (m + 1)) % 3 = b % 3 := by
    rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm 2 3, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  unfold project
  rw [h₁, h₂, V_natCast, V_natCast, hm₁, hm₂]
  by_cases hb : b % 3 = 2
  · have hd₁ : (2 * (b + 3 ^ (m + 1)) - 1) / 3 = (2 * b - 1) / 3 + 2 * 3 ^ m := by
      rw [pow_succ']; omega
    have hd₂ : (2 * (b + 2 * 3 ^ (m + 1)) - 1) / 3 = (2 * b - 1) / 3 + 4 * 3 ^ m := by
      rw [pow_succ']; omega
    have hy : y + 4 * (3 ^ m : ℕ) = y + (3 ^ m : ℕ) := by
      calc
        _ = y + (3 ^ m : ℕ) + 3 * (3 ^ m : ℕ) := by ring
        _ = _ := by rw [three_shift, add_zero]
    have hbx : x.val % 3 = 2 := hb
    simp only [hd₁, hd₂, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hb, hbx, if_true, V]
    change (f y + f (y + 2 * (3 ^ m : ℕ)) + f (y + 4 * (3 ^ m : ℕ))) / 3 =
      (f y + f (y + (3 ^ m : ℕ)) + f (y + 2 * (3 ^ m : ℕ))) / 3
    rw [hy]
    ring
  · simp [V, hb, b]

private def twoUnit (m : ℕ) : (Residue m)ˣ :=
  ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right m)

private lemma twoUnit_val (m : ℕ) : (twoUnit m : Residue m) = 2 := rfl

private lemma V_doubled (m : ℕ) (f : Residue m → ℝ) (x : Residue (m + 1)) :
    V m f x = if (2 * x : Residue (m + 1)).val % 3 = 1
      then f (↑((2 * x : Residue (m + 1)).val / 3) : Residue m) else 0 := by
  let b := x.val
  have hx : (2 * x : Residue (m + 1)).val = (2 * b) % 3 ^ (m + 1) := by
    simpa [b, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using
      ZMod.val_natCast (3 ^ (m + 1)) (2 * b)
  rw [V, hx, Nat.mod_mod_of_dvd _ (pow_succ_dvd_three m)]
  have hb : x.val % 3 = 2 ↔ (2 * b) % 3 = 1 := by omega
  simp only [hb]
  split_ifs with h
  swap
  · rfl
  let a := (2 * b) % 3 ^ (m + 1)
  have hrepr : 2 * b = a + 3 * (3 ^ m * ((2 * b) / 3 ^ (m + 1))) := by
    simpa [a, pow_succ', Nat.mul_assoc] using (Nat.mod_add_div (2 * b) (3 ^ (m + 1))).symm
  have hdiv : (2 * x.val - 1) / 3 = a / 3 + 3 ^ m * ((2 * b) / 3 ^ (m + 1)) := by
    omega
  rw [hdiv]
  simp [a]

private def lowDigits (m : ℕ) : Residue m × Fin 3 ≃ Residue (m + 1) :=
  (Equiv.prodCongr (ZMod.finEquiv _).toEquiv.symm (Equiv.refl _)).trans
    (finProdFinEquiv.trans ((finCongr (pow_succ 3 m).symm).trans (ZMod.finEquiv _).toEquiv))

private lemma val_finEquiv (n : ℕ) [NeZero n] (z : Fin n) :
    (ZMod.finEquiv n z).val = z.val := by
  cases n with
  | zero => exact Fin.elim0 z
  | succ n => rfl

private lemma val_finEquiv_symm (n : ℕ) [NeZero n] (z : ZMod n) :
    ((ZMod.finEquiv n).symm z).val = z.val := by
  simpa using (val_finEquiv n ((ZMod.finEquiv n).symm z)).symm

private lemma lowDigits_val (m : ℕ) (y : Residue m) (j : Fin 3) :
    (lowDigits m (y, j)).val = j.val + 3 * y.val := by
  simp [lowDigits, val_finEquiv, finProdFinEquiv, val_finEquiv_symm]

private lemma sum_V (m : ℕ) (f : Residue m → ℝ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ x, g (V m f x) = ∑ y, g (f y) := by
  let e := (Units.mulLeft (twoUnit (m + 1))).trans (lowDigits m).symm
  calc
    ∑ x, g (V m f x) =
        ∑ p : Residue m × Fin 3, if p.2 = 1 then g (f p.1) else 0 := by
      apply Fintype.sum_equiv e
      intro x
      have hx : lowDigits m (e x) = 2 * x := by simp [e, Units.mulLeft, twoUnit_val]
      rw [V_doubled, ← hx, lowDigits_val]
      have hm : ((e x).2.val + 3 * (e x).1.val) % 3 = (e x).2.val :=
        (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (e x).2.isLt)
      have hd : ((e x).2.val + 3 * (e x).1.val) / 3 = (e x).1.val := by omega
      rw [hm, hd, ZMod.natCast_zmod_val]
      by_cases h : (e x).2 = 1
      · rw [h]; simp
      · have hn : (e x).2.val ≠ 1 := fun he => h (Fin.ext he)
        simp [h, hn, hg]
    _ = _ := by simp [Fintype.sum_prod_type]

private lemma normSq_V (m : ℕ) (f : Residue m → ℝ) :
    normSq (m + 1) (V m f) = (1 / 3) * normSq m f := by
  unfold normSq mean
  rw [sum_V m f (· ^ 2) (by norm_num)]
  simp only [ZMod.card, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma reduce_shift (m k : ℕ) (x : Residue (m + 1)) :
    reduce m (x + (k : Residue (m + 1)) * (3 ^ m : ℕ)) = reduce m x := by
  rw [map_add, map_mul]
  have hz : reduce m ((3 ^ m : ℕ) : Residue (m + 1)) = 0 :=
    (reduce_natCast m (3 ^ m)).trans (ZMod.natCast_self _)
  rw [hz, mul_zero, add_zero]

private lemma defect_center (m : ℕ) (f : Residue (m + 1) → ℝ) (x : Residue (m + 2)) :
    defect (m + 1) f x - project (m + 1) (defect (m + 1) f) x =
      -(3 / 2) * V (m + 1) (f - project m f) x := by
  have hv := project_V m f x
  simp only [project] at hv
  have h₁ := reduce_shift (m + 1) 1 x
  have h₂ := reduce_shift (m + 1) 2 x
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h₁ h₂
  have hsub : V (m + 1) (f - project m f) x =
      V (m + 1) f x - V (m + 1) (project m f) x := by
    simp only [V, Pi.sub_apply]
    split <;> simp
  rw [hsub]
  unfold project defect transfer
  rw [h₁, h₂]
  change _ = -(3 / 2) * (V (m + 1) f x - V (m + 1) (project m f) x)
  linarith

/-- The squared residual exposed by one more digit is three quarters of the
squared part of the profile exposed at its current depth. -/
theorem depth_defect_norm_sq_eq (m : ℕ) (f : Residue (m + 1) → ℝ) :
    normSq (m + 2) (defect (m + 1) f - project (m + 1) (defect (m + 1) f)) =
      (3 / 4) * normSq (m + 1) (f - project m f) := by
  have hscale (k : ℕ) (c : ℝ) (g : Residue k → ℝ) :
      normSq k (fun x => c * g x) = c ^ 2 * normSq k g := by
    simp only [normSq, mean, mul_pow, ← Finset.mul_sum]
    ring
  rw [show defect (m + 1) f - project (m + 1) (defect (m + 1) f) =
      (fun x => -(3 / 2) * V (m + 1) (f - project m f) x) from
      funext (defect_center m f)]
  rw [hscale, normSq_V]
  ring

private lemma fixed_norm_zero {m : ℕ} {f : Residue m → ℝ} (hf : normSq m f = 0) : f = 0 := by
  apply funext
  intro x
  have hc : (Fintype.card (Residue m) : ℝ) ≠ 0 := by simp [ZMod.card]
  have hs := (div_eq_zero_iff.mp hf).resolve_right hc
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y (_ : y ∈ Finset.univ) => sq_nonneg (f y))).mp hs x (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp hx

private lemma transfer_lift (m : ℕ) (f : Residue m → ℝ) (x : Residue (m + 2)) :
    transfer (m + 1) (f ∘ reduce m) x = transfer m f (reduce (m + 1) x) := by
  have hx := ZMod.natCast_zmod_val x
  unfold transfer U
  simp only [Function.comp_apply, map_mul, map_ofNat]
  rw [← hx, V_natCast, reduce_natCast, V_natCast]
  split <;> simp [Function.comp_apply, map_natCast]

/-- Any exactly stationary finite-depth profile is zero. -/
theorem finite_depth_fixed_point_eq_zero (m : ℕ) (f : Residue m → ℝ)
    (hf : defect m f = 0) : f = 0 := by
  induction m with
  | zero =>
    have h := congrFun hf 0
    have hz : V 0 f 0 = 0 := by simp [V]
    simp only [defect, transfer, U, map_zero, mul_zero, hz, add_zero, Pi.zero_apply] at h
    have h0 : f 0 = 0 := by linarith
    funext x
    have hx : x = 0 := Subsingleton.elim (α := ZMod 1) _ _
    simpa [hx] using h0
  | succ m ih =>
    have hd := depth_defect_norm_sq_eq m f
    rw [hf, show project (m + 1) (0 : Residue (m + 2) → ℝ) = 0 by
      funext x
      simp [project], sub_zero, show normSq (m + 2) 0 = 0 by simp [normSq, mean]] at hd
    have hnorm : normSq (m + 1) (f - project m f) = 0 := by linarith
    have hp : f = project m f := sub_eq_zero.mp (fixed_norm_zero hnorm)
    let g : Residue m → ℝ := fun x => project m f (x.val : Residue (m + 1))
    have hg : f = g ∘ reduce m := by
      funext x
      exact (congrFun hp x).trans (project_reduce m f x)
    have hs : defect m g = 0 := by
      funext x
      let y : Residue (m + 2) := x.val
      have hy : reduce (m + 1) y = x :=
        (reduce_natCast _ _).trans (ZMod.natCast_zmod_val x)
      have hz := congrFun hf y
      rw [hg] at hz
      simpa only [defect, Function.comp_apply, transfer_lift, hy, Pi.zero_apply] using hz
    rw [hg, ih g hs]
    rfl

open SyracuseMeasureBook in
/-- The fair density defect is the difference between consecutive cylinder
densities after applying the even part of the transfer. -/
theorem cylDensity_transfer_defect (m : ℕ) (x : ℤ_[3]) :
    cylDensity (1 / 2) m x -
        (1 / 2 * cylDensity (1 / 2) m (2 * x) + 3 / 2 * splitAt (cylDensity (1 / 2) m) x) =
      (cylDensity (1 / 2) m x - cylDensity (1 / 2) (m + 1) x) -
        1 / 2 * (cylDensity (1 / 2) m (2 * x) - cylDensity (1 / 2) (m + 1) (2 * x)) := by
  have h := cylDensity_stationarity 1 m x
  norm_num [tiltRatio, meanWeight, Real.rpow_neg_one] at h
  linarith

/-! ## The second-order transfer on units -/

/-- Drop the last digit of a unit residue. -/
def unitReduce (m : ℕ) : (Residue (m + 1))ˣ →* (Residue m)ˣ :=
  Units.map (reduce m).toMonoidHom

private noncomputable def extendUnit (m : ℕ) (f : (Residue m)ˣ → ℝ) (x : Residue m) : ℝ :=
  if h : IsUnit x then f h.unit else 0

private lemma extendUnit_coe (m : ℕ) (f : (Residue m)ˣ → ℝ) (x : (Residue m)ˣ) :
    extendUnit m f x = f x := by
  simp [extendUnit, x.isUnit]

private lemma isUnit_iff_digit (m : ℕ) (x : Residue (m + 1)) :
    IsUnit x ↔ x.val % 3 ≠ 0 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3) (Nat.succ_pos _),
    Nat.dvd_iff_mod_eq_zero]

private lemma sum_units_eq_sum_extension (m : ℕ) (f : (Residue m)ˣ → ℝ) :
    ∑ x, f x = ∑ x, extendUnit m f x := by
  classical
  let e : (Residue m)ˣ ≃ {x : Residue m // IsUnit x} :=
    ⟨fun x => ⟨x, x.isUnit⟩, fun x => x.2.unit,
      fun x => Units.ext x.isUnit.unit_spec, fun x => Subtype.ext x.2.unit_spec⟩
  calc
    ∑ x, f x = ∑ x : {x : Residue m // IsUnit x}, extendUnit m f x.1 :=
      Fintype.sum_equiv e _ _ fun x => (extendUnit_coe m f x).symm
    _ = ∑ x ∈ Finset.univ.filter (IsUnit : Residue m → Prop), extendUnit m f x := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : IsUnit x <;> simp [extendUnit, hx]

private lemma unitCard (m : ℕ) : Fintype.card (Residue (m + 1))ˣ = 3 ^ m * 2 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]

private lemma unitCard_succ (m : ℕ) :
    Fintype.card (Residue (m + 2))ˣ = 3 * Fintype.card (Residue (m + 1))ˣ := by
  simp only [unitCard, pow_succ']
  ring

private lemma extendUnit_reduce (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) (x : Residue (m + 2)) :
    extendUnit (m + 2) (f ∘ unitReduce (m + 1)) x =
      extendUnit (m + 1) f (reduce (m + 1) x) := by
  have hiff : IsUnit (reduce (m + 1) x) ↔ IsUnit x := by
    rw [isUnit_iff_digit, isUnit_iff_digit, reduce_val,
      Nat.mod_mod_of_dvd _ (pow_succ_dvd_three m)]
  by_cases hx : IsUnit x
  · rw [extendUnit, dif_pos hx, extendUnit, dif_pos (hiff.mpr hx)]
    apply congrArg f
    apply Units.ext
    change reduce (m + 1) (↑hx.unit) = ↑(hiff.mpr hx).unit
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
  · simp [extendUnit, hx, hiff]

private def highDigits (m : ℕ) : Fin 3 × Residue m ≃ Residue (m + 1) :=
  (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv _).toEquiv.symm).trans
    (finProdFinEquiv.trans ((finCongr (pow_succ' 3 m).symm).trans (ZMod.finEquiv _).toEquiv))

private lemma highDigits_reduce (m : ℕ) (i : Fin 3) (y : Residue m) :
    reduce m (highDigits m (i, y)) = y := by
  have hv : (highDigits m (i, y)).val = y.val + 3 ^ m * i.val := by
    simp [highDigits, val_finEquiv, finProdFinEquiv, val_finEquiv_symm]
  have h := reduce_val m (highDigits m (i, y))
  rw [hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.val_lt] at h
  exact ZMod.val_injective (3 ^ m) h

private lemma sum_unitEven (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) :
    ∑ x, f (twoUnit (m + 1) * unitReduce (m + 1) x) = 3 * ∑ y, f y := by
  let g : (Residue (m + 1))ˣ → ℝ := fun y => f (twoUnit (m + 1) * y)
  change ∑ x, (g ∘ unitReduce (m + 1)) x = _
  rw [sum_units_eq_sum_extension]
  simp_rw [extendUnit_reduce]
  have h := Fintype.sum_equiv (highDigits (m + 1))
    (fun p => extendUnit (m + 1) g p.2)
    (fun x => extendUnit (m + 1) g (reduce (m + 1) x))
    (fun p => by rw [highDigits_reduce])
  rw [← h, Fintype.sum_prod_type]
  change (∑ _ : Fin 3, ∑ y, extendUnit (m + 1) g y) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← sum_units_eq_sum_extension]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (twoUnit (m + 1))) g f (fun _ => rfl)

/-- The odd branch on units. Evaluating a depth-m profile consumes one digit. -/
noncomputable def unitOdd (m : ℕ) (f : (Residue m)ˣ → ℝ) (x : (Residue (m + 1))ˣ) : ℝ :=
  V m (extendUnit m f) x

private lemma child_isUnit (m n : ℕ) :
    IsUnit (↑((2 * n - 1) / 3 : ℕ) : Residue (m + 1)) ↔
      ((2 * n - 1) / 3) % 3 ≠ 0 := by
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3) (Nat.succ_pos _),
    Nat.dvd_iff_mod_eq_zero]

/-- The supported odd branch consists precisely of the two classes modulo nine
whose odd predecessor is an available unit. -/
theorem unitOdd_eq (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) (x : (Residue (m + 2))ˣ) :
    unitOdd (m + 1) f x =
      if h : (x : Residue (m + 2)).val % 9 = 2 ∨ (x : Residue (m + 2)).val % 9 = 8
      then f ((child_isUnit m (x : Residue (m + 2)).val).mpr (by omega)).unit else 0 := by
  let n := (x : Residue (m + 2)).val
  change (if n % 3 = 2 then extendUnit (m + 1) f (↑((2 * n - 1) / 3 : ℕ)) else 0) = _
  by_cases h : n % 9 = 2 ∨ n % 9 = 8
  · have ha : n % 3 = 2 := by omega
    have hc := (child_isUnit m n).mpr (by omega)
    simp only [show (x : Residue (m + 2)).val = n from rfl, dif_pos h, if_pos ha,
      extendUnit, dif_pos hc]
  · by_cases ha : n % 3 = 2
    · have hc : ¬IsUnit (↑((2 * n - 1) / 3 : ℕ) : Residue (m + 1)) := by
        rw [child_isUnit]
        omega
      simp [show (x : Residue (m + 2)).val = n from rfl, h, ha, extendUnit, hc]
    · simp [show (x : Residue (m + 2)).val = n from rfl, h, ha]

private lemma sum_unitOdd (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) :
    ∑ x, unitOdd (m + 1) f x = ∑ y, f y := by
  have h := sum_V (m + 1) (extendUnit (m + 1) f) id rfl
  simp only [id_eq] at h
  rw [sum_units_eq_sum_extension (m + 2), sum_units_eq_sum_extension (m + 1), ← h]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : IsUnit x
  · simp [extendUnit, hx, unitOdd, IsUnit.unit_spec]
  · have h : x.val % 3 ≠ 2 := by
      rw [isUnit_iff_digit, not_ne_iff] at hx
      omega
    simp [extendUnit, hx, V, h]

/-- The second-order transfer from a unit profile to the next finer quotient. -/
noncomputable def secondOrderTransfer (m : ℕ) (f : (Residue m)ˣ → ℝ)
    (x : (Residue (m + 1))ˣ) : ℝ :=
  1 / 4 * f (twoUnit m * unitReduce m x) + 9 / 4 * unitOdd m f x

/-- The second-order forcing from the reciprocal odd-predecessor denominator. -/
noncomputable def secondOrderForcing (m : ℕ) (f : (Residue m)ˣ → ℝ)
    (x : (Residue (m + 1))ˣ) : ℝ :=
  3 / 4 * unitOdd m f x

open SyracuseMeasureBook in
/-- The transfer multiplier at order two is exactly one. -/
theorem second_order_multiplier_eq : meanWeight 2 = 1 := by
  norm_num [meanWeight, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]

private lemma mean_unitLift (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) :
    mean (f ∘ unitReduce (m + 1)) = mean f := by
  have h := sum_unitEven m (fun y => f ((twoUnit (m + 1))⁻¹ * y))
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at h
  have hp : ∑ y, f ((twoUnit (m + 1))⁻¹ * y) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.mulLeft ((twoUnit (m + 1))⁻¹)) _ _ (fun _ => rfl)
  unfold mean
  simp only [Function.comp_apply, h, hp, unitCard_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The second-order transfer preserves uniform probability mean on units. -/
theorem second_order_transfer_mean_eq (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) :
    mean (secondOrderTransfer (m + 1) f) = mean f := by
  simp only [mean, secondOrderTransfer, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_unitOdd, sum_unitEven, unitCard_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The second-order defect has zero mean. -/
theorem second_order_defect_mean_eq_zero (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ) :
    mean (f ∘ unitReduce (m + 1) - secondOrderTransfer (m + 1) f) = 0 := by
  have h₁ := mean_unitLift m f
  have h₂ := second_order_transfer_mean_eq m f
  simp only [mean, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
  unfold mean at h₁ h₂
  rw [h₁, h₂, sub_self]

/-- A unit-mean-one profile produces forcing of mean one quarter. -/
theorem second_order_forcing_mean_eq (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ)
    (hf : mean f = 1) : mean (secondOrderForcing (m + 1) f) = 1 / 4 := by
  have h : mean (secondOrderForcing (m + 1) f) = (1 / 4) * mean f := by
    simp only [mean, secondOrderForcing, ← Finset.mul_sum, sum_unitOdd, unitCard_succ,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [h, hf, mul_one]

/-- The isolated second-order equation has no finite-depth periodic solution. -/
theorem second_order_periodic_unsolvable (m : ℕ) (f : (Residue (m + 1))ˣ → ℝ)
    (hf : mean f = 1) :
    ¬ ∃ ψ : (Residue (m + 1))ˣ → ℝ,
      ψ ∘ unitReduce (m + 1) - secondOrderTransfer (m + 1) ψ =
        secondOrderForcing (m + 1) f := by
  rintro ⟨ψ, hψ⟩
  have h := congrArg mean hψ
  rw [second_order_defect_mean_eq_zero, second_order_forcing_mean_eq m f hf] at h
  norm_num at h

/-! ## Periodic profiles in the logarithmic Dirichlet space -/

open CartierBasinDistance DirichletCartierRange

/-- The natural numbers in one residue class. The mass sums over positive members. -/
def residueClass (q : ℕ) (a : ZMod q) : Set ℕ := {n | (n : ZMod q) = a}

private lemma residueClass_density {q : ℕ} [NeZero q] (a : ZMod q) :
    Tendsto (fun N : ℕ => (count (residueClass q a) N : ℝ) / N) atTop (𝓝 (1 / (q : ℝ))) := by
  have hq : 0 < q := NeZero.pos q
  have hclass (x : ℕ) :
      x + 1 ∈ residueClass q a ↔ x ≡ (a - 1).val [MOD q] := by
    change ((↑(x + 1 : ℕ) : ZMod q) = a) ↔ _
    rw [Nat.cast_add, Nat.cast_one, ← eq_sub_iff_add_eq]
    conv_lhs => rw [← ZMod.natCast_zmod_val (a - 1)]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  have hcount (N : ℕ) :
      count (residueClass q a) N = Nat.count (fun x => x ≡ (a - 1).val [MOD q]) N := by
    rw [count, Nat.count_eq_card_filter_range]
    refine Finset.card_bij (fun n _ => n - 1) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn, ha⟩
      rcases Finset.mem_Icc.mp hn with ⟨hl, hu⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (hclass (n - 1)).mp (by simpa only [Nat.sub_add_cancel hl] using ha)⟩
    · intro x hx y hy he
      have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
      have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
      omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn, ha⟩
      exact ⟨n + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩,
          (hclass n).mpr ha⟩, by omega⟩
  have hfloor : Tendsto (fun N : ℕ => ((N / q : ℕ) : ℝ) / N) atTop (𝓝 (1 / (q : ℝ))) := by
    have ht : Tendsto (fun N : ℕ => (1 - ((N % q : ℕ) : ℝ) / N) / (q : ℝ)) atTop
        (𝓝 (1 / (q : ℝ))) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hq)).div_const
          (q : ℝ)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have h := Nat.mod_add_div N q
    have hcast : ((N % q : ℕ) : ℝ) + (q : ℝ) * ((N / q : ℕ) : ℝ) = N := by
      exact_mod_cast h
    field_simp [(Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne',
      (Nat.cast_pos.mpr hq : (0 : ℝ) < q).ne']
    linarith
  let e (N : ℕ) : ℝ := if (a - 1).val % q < N % q then 1 else 0
  have he : Tendsto (fun N : ℕ => e N / N) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 1)
      (.of_forall fun N => by unfold e; split <;> norm_num)
      (.of_forall fun N => by unfold e; split <;> norm_num) tendsto_natCast_atTop_atTop
  simpa only [hcount, Nat.count_modEq_card _ hq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, add_div, e, add_zero] using hfloor.add he

private noncomputable def reciprocalWeight (η : ℝ) (n : ℕ+) : ℝ :=
  (dirWeight η n)⁻¹

private lemma summable_reciprocalWeight {η : ℝ} (hη : 1 < η) :
    Summable (reciprocalWeight η) := by
  have hd : Tendsto (fun N : ℕ => (count univ N : ℝ) / N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simp [count, Nat.card_Icc, (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
  have hnonzero := (tendsto_normalized_dirichletMass hd).eventually
    (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  let _ : (𝓝[>] (1 : ℝ)).NeBot := nhdsGT_neBot 1
  have habove : ∀ᶠ θ : ℝ in 𝓝[>] 1, 1 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ1, hθη, hθmass⟩ := (show ∀ᶠ θ : ℝ in 𝓝[>] 1,
      1 < θ ∧ θ < η ∧ 0 < (θ - 1) * dirichletMass θ univ from
    habove.and (((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and
      hnonzero)).exists
  have hs : Summable (reciprocalWeight θ) := by
    by_contra hn
    have hz : dirichletMass θ univ = 0 := by
      simpa only [dirichletMass, mem_univ, if_true, reciprocalWeight] using
        tsum_eq_zero_of_not_summable hn
    simp [hz] at hθmass
  refine .of_nonneg_of_le (fun n => (inv_pos.mpr (dirWeight_pos η n.2)).le) (fun n => ?_) hs
  exact inv_anti₀ (dirWeight_pos θ n.2) (dirWeight_mono_eta hθη.le n.2)

private noncomputable def massWeight (η : ℝ) (S : Set ℕ) (n : ℕ+) : ℝ :=
  if (n : ℕ) ∈ S then reciprocalWeight η n else 0

private lemma summable_massWeight {η : ℝ} (hη : 1 < η) (S : Set ℕ) :
    Summable (massWeight η S) := by
  have hp (n : ℕ+) : 0 ≤ reciprocalWeight η n := (inv_pos.mpr (dirWeight_pos η n.2)).le
  exact .of_nonneg_of_le (fun n => by unfold massWeight; split <;> simp [hp])
    (fun n => by unfold massWeight; split <;> simp [hp]) (summable_reciprocalWeight hη)

private lemma sum_residue_weights {q : ℕ} [NeZero q] (η : ℝ) (S : Set ℕ) (f : ZMod q → ℝ)
    (n : ℕ+) :
    ∑ a, massWeight η (S ∩ residueClass q a) n * f a =
      massWeight η S n * f ((n : ℕ) : ZMod q) := by
  by_cases hn : (n : ℕ) ∈ S
  · simp [massWeight, residueClass, hn, eq_comm, ite_mul]
  · simp [massWeight, hn]

private lemma summable_weightedProfile {q : ℕ} [NeZero q] {η : ℝ} (hη : 1 < η)
    (S : Set ℕ) (f : ZMod q → ℝ) :
    Summable (fun n : ℕ+ => massWeight η S n * f ((n : ℕ) : ZMod q)) := by
  let C := ∑ a, |f a|
  apply ((summable_massWeight hη S).mul_right C).of_norm_bounded
  intro n
  have hp : 0 ≤ massWeight η S n := by
    unfold massWeight reciprocalWeight
    split
    · exact (inv_pos.mpr (dirWeight_pos η n.2)).le
    · rfl
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => abs_nonneg (f a))
      (Finset.mem_univ ((n : ℕ) : ZMod q))) hp

private lemma weightedProfile_tsum {q : ℕ} [NeZero q] {η : ℝ} (hη : 1 < η)
    (S : Set ℕ) (f : ZMod q → ℝ) :
    ∑' n : ℕ+, massWeight η S n * f ((n : ℕ) : ZMod q) =
      ∑ a, dirichletMass η (S ∩ residueClass q a) * f a := by
  simp_rw [← sum_residue_weights η S f]
  rw [Summable.tsum_finsetSum (fun a _ =>
    (summable_massWeight hη (S ∩ residueClass q a)).mul_right (f a))]
  simp_rw [tsum_mul_right]
  rfl

private noncomputable def rootWeight (η : ℝ) (n : ℕ+) : ℝ :=
  Real.sqrt (dirWeight η n)

private lemma norm_rootWeight_scaled (η : ℝ) (n : ℕ+) (c : ℝ) :
    ‖((c * (rootWeight η n)⁻¹ : ℝ) : ℂ)‖ ^ 2 = reciprocalWeight η n * c ^ 2 := by
  have hs : (rootWeight η n) ^ 2 = dirWeight η n :=
    Real.sq_sqrt (dirWeight_pos η n.2).le
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, hs, reciprocalWeight,
    mul_comm]

open scoped ENNReal in
/-- The vector with Dirichlet coefficients equal to the reciprocal weight times
the periodic profile. Its coordinates here include the square-root weight. -/
noncomputable def dirichletProfile {q : ℕ} [NeZero q] (η : ℝ) (φ : ZMod q → ℝ) : L2N :=
  if hη : 1 < η then
    ⟨fun n => ((φ ((n : ℕ) : ZMod q) * (rootWeight η n)⁻¹ : ℝ) : ℂ),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_rootWeight_scaled]
        simpa [massWeight] using summable_weightedProfile hη univ (fun a => φ a ^ 2))⟩
  else 0

/-- The optimal residual given by the normalized basin vector. -/
noncomputable def optimalResidual (η : ℝ) : L2N :=
  if hη : 1 < η then (((dirichletMass η basin)⁻¹ : ℝ) : ℂ) • basinVector hη else 0

/-- The normalized basin vector is the residual of the orthogonal projection
onto the closure of the Cartier range. -/
theorem optimalResidual_eq_sub_starProjection {η : ℝ} (hη : 1 < η) :
    optimalResidual η = dirMonomial η 1 -
      (cartierRange η).topologicalClosure.starProjection (dirMonomial η 1) := by
  rw [optimalResidual, dif_pos hη, cartier_starProjection_dirMonomial_one hη, sub_sub_cancel]

private lemma profile_distance_tsum {q : ℕ} [NeZero q] {η : ℝ} (hη : 1 < η)
    (φ : ZMod q → ℝ) :
    ‖((η - 1 : ℝ) : ℂ) • dirichletProfile η φ - optimalResidual η‖ ^ 2 =
      ∑' n : ℕ+, reciprocalWeight η n *
        ((η - 1) * φ ((n : ℕ) : ZMod q) -
          if (n : ℕ) ∈ basin then (dirichletMass η basin)⁻¹ else 0) ^ 2 := by
  rw [norm_sq_eq_tsum_L2N]
  apply tsum_congr
  intro n
  have hpoint : (((η - 1 : ℝ) : ℂ) • dirichletProfile η φ - optimalResidual η) n =
      (↑(((η - 1) * φ ((n : ℕ) : ZMod q) -
        if (n : ℕ) ∈ basin then (dirichletMass η basin)⁻¹ else 0) * (rootWeight η n)⁻¹) : ℂ) := by
    rw [dirichletProfile, optimalResidual, dif_pos hη, dif_pos hη]
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change (↑(η - 1 : ℝ) : ℂ) * ↑(φ ((n : ℕ) : ZMod q) * (rootWeight η n)⁻¹) -
      ↑((dirichletMass η basin)⁻¹ : ℝ) *
        (if (n : ℕ) ∈ basin then ↑((rootWeight η n)⁻¹ : ℝ) else 0) = _
    by_cases hn : (n : ℕ) ∈ basin <;> simp only [hn, if_true, if_false] <;> push_cast <;> ring
  rw [hpoint, norm_rootWeight_scaled]

private noncomputable def normalizedMass (η : ℝ) (S : Set ℕ) : ℝ :=
  (η - 1) * dirichletMass η S

private lemma mass_partition {q : ℕ} [NeZero q] {η : ℝ} (hη : 1 < η) (S : Set ℕ) :
    normalizedMass η S = ∑ a : ZMod q, normalizedMass η (S ∩ residueClass q a) := by
  have h := weightedProfile_tsum hη S (fun _ : ZMod q => 1)
  simp only [mul_one] at h
  simpa [normalizedMass, dirichletMass, massWeight, reciprocalWeight, Finset.mul_sum] using
    congrArg ((η - 1) * ·) h

private lemma normalizedProfile_distance {q : ℕ} [NeZero q] {η : ℝ} (hη : 1 < η)
    (φ : ZMod q → ℝ) :
    ‖((η - 1 : ℝ) : ℂ) • dirichletProfile η φ - optimalResidual η‖ ^ 2 / (η - 1) =
      ∑ a, (normalizedMass η (residueClass q a) * φ a ^ 2 +
        normalizedMass η (basin ∩ residueClass q a) *
          ((φ a - (normalizedMass η basin)⁻¹) ^ 2 - φ a ^ 2)) := by
  let c := (normalizedMass η basin)⁻¹
  have hε : η - 1 ≠ 0 := sub_ne_zero.mpr hη.ne'
  rw [profile_distance_tsum hη, div_eq_mul_inv, ← tsum_mul_right]
  have hpoint (n : ℕ+) :
      reciprocalWeight η n *
          ((η - 1) * φ ((n : ℕ) : ZMod q) -
            if (n : ℕ) ∈ basin then (dirichletMass η basin)⁻¹ else 0) ^ 2 *
          (η - 1)⁻¹ =
        (η - 1) * (massWeight η univ n * φ ((n : ℕ) : ZMod q) ^ 2 +
          massWeight η basin n *
            ((φ ((n : ℕ) : ZMod q) - c) ^ 2 - φ ((n : ℕ) : ZMod q) ^ 2)) := by
    by_cases hn : (n : ℕ) ∈ basin
    · simp [massWeight, hn, c, normalizedMass, mul_inv_rev]
      field_simp
      ring
    · simp [massWeight, hn]
      field_simp
  simp_rw [hpoint]
  rw [tsum_mul_left, (summable_weightedProfile hη univ (fun a => φ a ^ 2)).tsum_add
    (summable_weightedProfile hη basin (fun a => (φ a - c) ^ 2 - φ a ^ 2)),
    weightedProfile_tsum hη univ (fun a => φ a ^ 2),
    weightedProfile_tsum hη basin (fun a => (φ a - c) ^ 2 - φ a ^ 2), mul_add,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp [normalizedMass, ← mul_assoc, c]

/-- The mean square deviation of the periodic profile from the constant one. -/
noncomputable def meanSqSubOne {q : ℕ} [NeZero q] (φ : ZMod q → ℝ) : ℝ :=
  mean fun a => (φ a - 1) ^ 2

/-- Equidistribution of the basin across a fixed modulus gives the exact
critical coefficient for the distance from the optimal residual. -/
theorem periodic_profile_variational_defect {q : ℕ} [NeZero q] {δ : ℝ} (hδ : 0 < δ)
    (φ : ZMod q → ℝ)
    (hB : ∀ a : ZMod q, Tendsto
      (fun N : ℕ => (count (basin ∩ residueClass q a) N : ℝ) / N) atTop
      (𝓝 (δ / (q : ℝ)))) :
    Tendsto (fun η => ‖((η - 1 : ℝ) : ℂ) • dirichletProfile η φ - optimalResidual η‖ ^ 2 /
      (η - 1)) (𝓝[>] 1) (𝓝 (meanSqSubOne φ + 1 / δ - 1)) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hres (a : ZMod q) : Tendsto (fun η => normalizedMass η (residueClass q a))
      (𝓝[>] 1) (𝓝 (1 / (q : ℝ))) := tendsto_normalized_dirichletMass (residueClass_density a)
  have hb (a : ZMod q) : Tendsto (fun η => normalizedMass η (basin ∩ residueClass q a))
      (𝓝[>] 1) (𝓝 (δ / (q : ℝ))) := tendsto_normalized_dirichletMass (hB a)
  have hsum : (∑ _ : ZMod q, δ / (q : ℝ)) = δ := by
    simp [ZMod.card, hq, mul_comm (q : ℝ)]
  have hbasin : Tendsto (fun η => normalizedMass η basin) (𝓝[>] 1) (𝓝 δ) := by
    rw [← hsum]
    apply (tendsto_finsetSum Finset.univ (fun a _ => hb a)).congr'
    filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    exact (mass_partition (q := q) hη basin).symm
  have ht (a : ZMod q) : Tendsto (fun η =>
      normalizedMass η (residueClass q a) * φ a ^ 2 +
        normalizedMass η (basin ∩ residueClass q a) *
          ((φ a - (normalizedMass η basin)⁻¹) ^ 2 - φ a ^ 2)) (𝓝[>] 1)
      (𝓝 (1 / (q : ℝ) * φ a ^ 2 + δ / (q : ℝ) * ((φ a - δ⁻¹) ^ 2 - φ a ^ 2))) :=
    ((hres a).mul_const (φ a ^ 2)).add ((hb a).mul
      (((tendsto_const_nhds.sub (hbasin.inv₀ hδ.ne')).pow 2).sub_const (φ a ^ 2)))
  have heq : (∑ a : ZMod q, (1 / (q : ℝ) * φ a ^ 2 +
      δ / (q : ℝ) * ((φ a - δ⁻¹) ^ 2 - φ a ^ 2))) =
        meanSqSubOne φ + 1 / δ - 1 := by
    calc
      _ = ∑ a : ZMod q, ((φ a - 1) ^ 2 / (q : ℝ) + (1 / δ - 1) / (q : ℝ)) := by
        apply Finset.sum_congr rfl
        intro a _
        field_simp [hδ.ne', hq]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
        have hc : (∑ _ : ZMod q, (1 / δ - 1) / (q : ℝ)) = 1 / δ - 1 := by
          simp [ZMod.card, hq, mul_comm (q : ℝ)]
        rw [hc]
        simp only [meanSqSubOne, mean, ZMod.card]
        ring
  rw [← heq]
  apply (tendsto_finsetSum Finset.univ (fun a _ => ht a)).congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  exact (normalizedProfile_distance hη φ).symm

/-- The critical coefficient is minimized uniquely by the constant-one profile. -/
theorem periodic_profile_variational_defect_ge {q : ℕ} [NeZero q] (φ : ZMod q → ℝ)
    (δ : ℝ) :
    1 / δ - 1 ≤ meanSqSubOne φ + 1 / δ - 1 ∧
      (meanSqSubOne φ + 1 / δ - 1 = 1 / δ - 1 ↔ φ = fun _ => 1) := by
  have hnonneg : 0 ≤ meanSqSubOne φ :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have hz : meanSqSubOne φ = 0 := by linarith
    have hq : (Fintype.card (ZMod q) : ℝ) ≠ 0 := by simp [ZMod.card, NeZero.ne q]
    have hs := (div_eq_zero_iff.mp hz).resolve_right hq
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ Finset.univ) => sq_nonneg (φ a - 1))).mp hs
    funext a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (ht a (Finset.mem_univ a)))
  · rintro rfl
    simp [meanSqSubOne, mean]


/-- Nonuniform periodic variational defect for residue-class basin densities `d : ZMod q → ℝ`
with total density `δ = ∑ a, d a`. -/
noncomputable def nonuniformVariationalDefect {q : ℕ} [NeZero q] (d : ZMod q → ℝ)
    (φ : ZMod q → ℝ) : ℝ :=
  let δ := ∑ a : ZMod q, d a
  (1 / (q : ℝ)) * (∑ a : ZMod q, φ a ^ 2) - (2 / δ) * (∑ a : ZMod q, d a * φ a) + 1 / δ

/-- General (nonuniform) periodic variational defect: when each residue class `B ∩ (a + qℤ)`
has natural density `d a` with total density `δ = ∑ a, d a > 0`, the normalized squared
distance of the scaled `q`-periodic profile `φ` to the optimal residual converges as `η ↘ 1`
to `(1/q) ∑ φ(a)² - (2/δ) ∑ d(a) φ(a) + 1/δ`. -/
theorem periodic_profile_variational_defect_nonuniform {q : ℕ} [NeZero q]
    (d : ZMod q → ℝ) (hδ : 0 < ∑ a : ZMod q, d a) (φ : ZMod q → ℝ)
    (hB : ∀ a : ZMod q, Tendsto
      (fun N : ℕ => (count (basin ∩ residueClass q a) N : ℝ) / N) atTop
      (𝓝 (d a))) :
    Tendsto (fun η => ‖((η - 1 : ℝ) : ℂ) • dirichletProfile η φ - optimalResidual η‖ ^ 2 /
      (η - 1)) (𝓝[>] 1) (𝓝 (nonuniformVariationalDefect d φ)) := by
  set δ := ∑ a : ZMod q, d a
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hres (a : ZMod q) : Tendsto (fun η => normalizedMass η (residueClass q a))
      (𝓝[>] 1) (𝓝 (1 / (q : ℝ))) := tendsto_normalized_dirichletMass (residueClass_density a)
  have hb (a : ZMod q) : Tendsto (fun η => normalizedMass η (basin ∩ residueClass q a))
      (𝓝[>] 1) (𝓝 (d a)) := tendsto_normalized_dirichletMass (hB a)
  have hbasin : Tendsto (fun η => normalizedMass η basin) (𝓝[>] 1) (𝓝 δ) := by
    apply (tendsto_finsetSum Finset.univ (fun a _ => hb a)).congr'
    filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    exact (mass_partition (q := q) hη basin).symm
  have ht (a : ZMod q) : Tendsto (fun η =>
      normalizedMass η (residueClass q a) * φ a ^ 2 +
        normalizedMass η (basin ∩ residueClass q a) *
          ((φ a - (normalizedMass η basin)⁻¹) ^ 2 - φ a ^ 2)) (𝓝[>] 1)
      (𝓝 (1 / (q : ℝ) * φ a ^ 2 + d a * ((φ a - δ⁻¹) ^ 2 - φ a ^ 2))) :=
    ((hres a).mul_const (φ a ^ 2)).add ((hb a).mul
      (((tendsto_const_nhds.sub (hbasin.inv₀ hδ.ne')).pow 2).sub_const (φ a ^ 2)))
  have heq : (∑ a : ZMod q, (1 / (q : ℝ) * φ a ^ 2 +
      d a * ((φ a - δ⁻¹) ^ 2 - φ a ^ 2))) = nonuniformVariationalDefect d φ := by
    calc
      _ = ∑ a : ZMod q, (1 / (q : ℝ) * φ a ^ 2 - (2 / δ) * (d a * φ a) + d a / δ ^ 2) := by
        apply Finset.sum_congr rfl
        intro a _
        field_simp [hδ.ne', hq]
        ring
      _ = (∑ a : ZMod q, 1 / (q : ℝ) * φ a ^ 2) - (∑ a : ZMod q, (2 / δ) * (d a * φ a)) +
          (∑ a : ZMod q, d a / δ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (1 / (q : ℝ)) * (∑ a : ZMod q, φ a ^ 2) - (2 / δ) * (∑ a : ZMod q, d a * φ a) +
          δ / δ ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
      _ = nonuniformVariationalDefect d φ := by
        dsimp only [nonuniformVariationalDefect]
        change (1 / (q : ℝ)) * (∑ a : ZMod q, φ a ^ 2) - (2 / δ) * (∑ a : ZMod q, d a * φ a) + δ / δ ^ 2 =
          (1 / (q : ℝ)) * (∑ a : ZMod q, φ a ^ 2) - (2 / δ) * (∑ a : ZMod q, d a * φ a) + 1 / δ
        have h1 : δ / δ ^ 2 = 1 / δ := by field_simp [hδ.ne']
        rw [h1]
  rw [← heq]
  apply (tendsto_finsetSum Finset.univ (fun a _ => ht a)).congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  exact (normalizedProfile_distance hη φ).symm

/-- Exact square-completion lower bound and unique minimizer for the nonuniform periodic
variational defect: minimized uniquely at `φ a = q * d a / δ`. -/
theorem nonuniformVariationalDefect_ge {q : ℕ} [NeZero q] (d : ZMod q → ℝ)
    (hδ : 0 < ∑ a : ZMod q, d a) (φ : ZMod q → ℝ) :
    let δ := ∑ a : ZMod q, d a
    1 / δ - (q : ℝ) / δ ^ 2 * (∑ a : ZMod q, d a ^ 2) ≤ nonuniformVariationalDefect d φ ∧
      (nonuniformVariationalDefect d φ = 1 / δ - (q : ℝ) / δ ^ 2 * (∑ a : ZMod q, d a ^ 2) ↔
        φ = fun a => (q : ℝ) * d a / δ) := by
  intro δ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hident : nonuniformVariationalDefect d φ -
      (1 / δ - (q : ℝ) / δ ^ 2 * (∑ a : ZMod q, d a ^ 2)) =
      (1 / (q : ℝ)) * ∑ a : ZMod q, (φ a - (q : ℝ) * d a / δ) ^ 2 := by
    have hterm : ∀ a : ZMod q,
        (1 / (q : ℝ)) * (φ a - (q : ℝ) * d a / δ) ^ 2 =
          (1 / (q : ℝ)) * φ a ^ 2 - (2 / δ) * (d a * φ a) + (q : ℝ) / δ ^ 2 * d a ^ 2 := by
      intro a; field_simp [hq, hδ.ne']; ring
    have hrhs : (1 / (q : ℝ)) * ∑ a : ZMod q, (φ a - (q : ℝ) * d a / δ) ^ 2 =
        (1 / (q : ℝ)) * (∑ a : ZMod q, φ a ^ 2) - (2 / δ) * (∑ a : ZMod q, d a * φ a) +
          (q : ℝ) / δ ^ 2 * (∑ a : ZMod q, d a ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => hterm a,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrhs]
    dsimp only [nonuniformVariationalDefect]
    ring
  have hnonneg : 0 ≤ (1 / (q : ℝ)) * ∑ a : ZMod q, (φ a - (q : ℝ) * d a / δ) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hz : (1 / (q : ℝ)) * ∑ a : ZMod q, (φ a - (q : ℝ) * d a / δ) ^ 2 = 0 := by linarith
    have hsum0 : ∑ a : ZMod q, (φ a - (q : ℝ) * d a / δ) ^ 2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by positivity)
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ Finset.univ) => sq_nonneg (φ a - (q : ℝ) * d a / δ))).mp hsum0
    funext a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (ht a (Finset.mem_univ a)))
  · rintro rfl
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero] at hident
    linarith

end Langlands.CartierObstructions
