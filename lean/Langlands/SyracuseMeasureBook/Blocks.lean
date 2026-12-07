import Langlands.SyracuseMeasureBook.Certificate
import Langlands.SyracuseMeasureBook.Orbit

/-! # From the finite certificate to actual ternary continuations -/

namespace Langlands.SyracuseMeasureBook

private def enumBlocks : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,b,d => if b%3 ≠ 0 ∧ d=0 then [[]] else []
  | k+1,b,d => (List.range (d+1)).flatMap fun i =>
      let y := 2^(i+1)*b
      if y%3=1 then (enumBlocks k (y/3) (d-i)).map (List.cons (i+1)) else []

private lemma enum_length (k b d : ℕ) : (enumBlocks k b d).length = admissibleCount k b d := by
  induction k generalizing b d with
  | zero => simp [enumBlocks,admissibleCount]; split <;> rfl
  | succ k ih =>
    rw [enumBlocks,admissibleCount,List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp
    split <;> simp [ih]

private lemma enum_nodup (k b d : ℕ) : (enumBlocks k b d).Nodup := by
  induction k generalizing b d with
  | zero => unfold enumBlocks; split <;> simp
  | succ k ih =>
    rw [enumBlocks,List.nodup_flatMap]
    constructor
    · intro i _
      dsimp
      split
      · exact (ih _ _).map List.cons_injective
      · simp
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j _ _ hij
      dsimp [Function.onFun]
      split <;> split <;> simp_all [List.disjoint_left,List.mem_map,Ne.symm hij]

private lemma enum_spec {k b d : ℕ} {w : List ℕ} (hw : w ∈ enumBlocks k b d)
    (x : ℤ_[3]) (hx : PadicInt.toZModPow (k+1) x = (b : ZMod (3^(k+1)))) :
    w.length = k ∧ wordClock w = k+d ∧ Positive w ∧ ∃ z : ℤ_[3], IsUnit z ∧ x = applySyracuseSim w z := by
  induction k generalizing b d w x with
  | zero =>
    simp only [enumBlocks] at hw
    split at hw
    · rename_i h
      simp only [List.mem_singleton] at hw
      subst w
      refine ⟨rfl,by simp [wordClock,h.2],by simp [Positive],x,?_,rfl⟩
      by_contra hy
      obtain ⟨u,hu⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hy)
      rw [hu,map_mul,map_natCast] at hx
      have he : ((3 : ZMod 3) * _ = (b : ZMod 3)) := hx
      rw [show (3 : ZMod 3)=0 by decide,zero_mul] at he
      exact h.1 ((ZMod.natCast_eq_zero_iff b 3).mp he.symm |> Nat.mod_eq_zero_of_dvd)
    · simp at hw
  | succ k ih =>
    obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_range] at hi
    dsimp only at hw
    split at hw
    · rename_i hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      let y := 2^(i+1)*b
      have hc : 2^(i+1)*x - (y : ℤ_[3]) ∈ RingHom.ker (PadicInt.toZModPow (k+2)) := by
        simp [RingHom.mem_ker,map_ofNat,hx,y]
      rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at hc
      obtain ⟨t,ht⟩ := hc
      let z : ℤ_[3] := (y/3:ℕ)+ (3:ℤ_[3])^(k+1)*t
      have hz : PadicInt.toZModPow (k+1) z = (y/3 : ℕ) := by
        have h0 : (3:ZMod (3^(k+1)))^(k+1)=0 := by exact_mod_cast ZMod.natCast_self _
        simp [z,map_ofNat,h0]
      obtain ⟨hl,hs,hp,v,hv,hz'⟩ := ih hu z hz
      refine ⟨by simp [hl],by change i+1+wordClock u = _; omega,by simpa [Positive] using hp,v,hv,?_⟩
      change x = phi (i+1) (applySyracuseSim u v)
      rw [← hz']
      apply mul_left_cancel₀ (a := (2 : ℤ_[3])^(i+1)) (pow_ne_zero _ (by norm_num))
      rw [phi_spec]
      have hdiv : (y:ℤ_[3]) = 1+3*((y/3:ℕ):ℤ_[3]) := by
        exact_mod_cast (show y = 1+3*(y/3) by have := Nat.mod_add_div y 3; change y%3=1 at hy; omega)
      dsimp [z]
      rw [pow_succ] at ht
      linear_combination ht+hdiv
    · simp at hw

/-- The actual three-gap block of excess `d` at a ternary unit root. -/
noncomputable def blocks (x : ℤ_[3]) (d : ℕ) : Finset (List ℕ) :=
  (enumBlocks 3 (PadicInt.toZModPow 4 x).val d).toFinset

theorem block_spec {x : ℤ_[3]} {d : ℕ} {w : List ℕ} (hw : w ∈ blocks x d) :
    w.length=3 ∧ wordClock w=3+d ∧ Positive w ∧ ∃ z : ℤ_[3], IsUnit z ∧ x = applySyracuseSim w z := by
  apply enum_spec (List.mem_toFinset.mp hw)
  simp

private lemma block_card (x : ℤ_[3]) (d : ℕ) :
    (blocks x d).card = admissibleCount 3 (PadicInt.toZModPow 4 x).val d := by
  rw [blocks,List.toFinset_card_of_nodup (enum_nodup ..),enum_length]

/-- The integer certificate counts distinct words with a unit terminal carry
for every actual 3-adic unit in the corresponding level-four cylinder. -/
theorem block_weight_lower {x : ℤ_[3]} (hx : IsUnit x) :
    (7/6:ℝ) < ∑ i ∈ Finset.range 21, ((blocks x (i+4)).card : ℝ)*(3/4:ℝ)^(i+4) := by
  let b := (PadicInt.toZModPow 4 x).val
  have hcop := ZMod.val_coe_unit_coprime ((hx.map (PadicInt.toZModPow 4)).unit)
  have hb : b%3 ≠ 0 := by
    have H : b.Coprime (3^4) := by simpa [b] using hcop
    exact Nat.Prime.not_dvd_one (p := 3) (by decide) ∘ fun h => by
      have h' := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide : 3 ∣ 3^4)
      rwa [show b.gcd (3^4)=1 from H] at h'
  have H := threeGapRow_lower hb
  have he : threeGapRow b = ∑ i ∈ Finset.range 21, admissibleCount 3 b (i+4)*3^(i+4)*4^(24-(i+4)) := by
    unfold threeGapRow
    generalize (fun i : ℕ => admissibleCount 3 b (i+4)*3^(i+4)*4^(24-(i+4))) = f
    generalize (21:ℕ) = n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  rw [he] at H
  have hp (i : ℕ) (hi : i ∈ Finset.range 21) : (3/4:ℝ)^(i+4)*4^24 =
      3^(i+4)*4^(24-(i+4)) := by
    have he : (4:ℝ)^24 = 4^(i+4)*4^(24-(i+4)) := by
      rw [← pow_add,Nat.add_sub_of_le (by simp at hi; omega)]
    rw [he,div_pow]; field_simp
  rw [← mul_lt_mul_iff_left₀ (by norm_num : 0 < (4:ℝ)^24),Finset.sum_mul]
  calc
    _ < (333499058914194:ℝ) := by norm_num
    _ ≤ ∑ i ∈ Finset.range 21, (admissibleCount 3 b (i+4):ℝ)*3^(i+4)*4^(24-(i+4)) := by exact_mod_cast H
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [block_card,mul_assoc,← hp i hi]
      ring

end Langlands.SyracuseMeasureBook
