import DleenCollatz.PrescribedContinuations.CanonicalEncoder
import DleenCollatz.PrescribedContinuations.PeakFibres

/-! # Binary words and reversed positive gaps

The slack is exactly the initial run of zeros; the gaps are read from the
endpoint. Both inverse identities are proved, including the empty word.
-/

namespace Collatz.PrescribedContinuations

open SeamAffineWord Langlands.SyracuseMeasureBook

/-- Initial zeros, followed by the positive odd-position gaps in reverse order. -/
def binaryGaps : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: u => ((binaryGaps u).1 + 1, (binaryGaps u).2)
  | true :: u => (0, (binaryGaps u).2 ++ [(binaryGaps u).1 + 1])

theorem gapsWord_append (gs hs : List ℕ) :
    gapsWord (gs ++ hs) = gapsWord hs ++ gapsWord gs := by
  induction gs with
  | nil => simp [gapsWord]
  | cons g gs ih => simp [gapsWord, ih, List.append_assoc]

theorem binaryGaps_zeros (p : ℕ) (u : List Bool) :
    binaryGaps (List.replicate p false ++ u) =
      ((binaryGaps u).1 + p, (binaryGaps u).2) := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, binaryGaps, ih, Nat.add_assoc]

theorem binaryGaps_encode (p : ℕ) {gs : List ℕ} (hg : ∀ g ∈ gs, 0 < g) :
    binaryGaps (List.replicate p false ++ gapsWord gs) = (p, gs) := by
  have h : binaryGaps (gapsWord gs) = (0, gs) := by
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
      have hp := hg g (by simp)
      have hi := ih (fun a ha => hg a (by simp [ha]))
      rw [gapsWord_append]
      simp only [gapsWord, List.nil_append, List.cons_append]
      rw [binaryGaps, binaryGaps_zeros, hi]
      simp only [Nat.zero_add, Prod.mk.injEq, true_and]
      have he : g - 1 + 1 = g := by omega
      simp [he]
  rw [binaryGaps_zeros, h]
  simp

theorem binaryGaps_positive (u : List Bool) : ∀ g ∈ (binaryGaps u).2, 0 < g := by
  induction u with
  | nil => simp [binaryGaps]
  | cons b u ih =>
    cases b
    · exact ih
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ih g hg
      · have := List.mem_singleton.mp hg
        omega

theorem encode_binaryGaps (u : List Bool) :
    List.replicate (binaryGaps u).1 false ++ gapsWord (binaryGaps u).2 = u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · simpa [binaryGaps, List.replicate_succ] using congrArg (List.cons false) ih
    · simp only [binaryGaps, List.replicate_zero, List.nil_append, gapsWord_append,
        gapsWord, Nat.add_sub_cancel, List.cons_append]
      simpa using congrArg (List.cons true) ih

theorem binaryGaps_data (u : List Bool) :
    (binaryGaps u).1 + (binaryGaps u).2.sum = u.length ∧
      (binaryGaps u).2.length = oddCount u := by
  have h := encode_binaryGaps u
  have hd := gapsWord_data (binaryGaps_positive u)
  constructor
  · have := congrArg List.length h
    simpa [hd.1] using this
  · have := congrArg oddCount h
    have hz : oddCount (List.replicate (binaryGaps u).1 false) = 0 := by
      generalize (binaryGaps u).1 = p
      induction p with
      | zero => rfl
      | succ p ih => simpa [List.replicate_succ, oddCount, FirstReturn.ones] using ih
    simpa [oddCount_append, hz, hd.2.1] using this

/-- An actual equivalence, rather than only an injection or a parametrization. -/
def binaryGapEquiv (m k : ℕ) :
    {u : List Bool // u.length = m ∧ oddCount u = k} ≃
      {gs : List ℕ // gs.length = k ∧ gs.sum ≤ m ∧ ∀ g ∈ gs, 0 < g} where
  toFun u := ⟨(binaryGaps u).2, by
    have h := binaryGaps_data u
    exact ⟨h.2.trans u.property.2, by omega, binaryGaps_positive u⟩⟩
  invFun gs := ⟨List.replicate (m-gs.val.sum) false ++ gapsWord gs, by
    have hd := gapsWord_data gs.property.2.2
    constructor
    · simp only [List.length_append, List.length_replicate, hd.1]
      omega
    · have hz : oddCount (List.replicate (m-gs.val.sum) false) = 0 := by
        generalize m-gs.val.sum = p
        induction p with
        | zero => rfl
        | succ p ih => simpa [List.replicate_succ, oddCount, FirstReturn.ones] using ih
      simp [oddCount_append, hz, hd.2.1, gs.property.1]⟩
  left_inv u := by
    apply Subtype.ext
    have h := binaryGaps_data u
    have hp : m - (binaryGaps u).2.sum = (binaryGaps u).1 := by omega
    change List.replicate (m - (binaryGaps u).2.sum) false ++ _ = _
    rw [hp, encode_binaryGaps]
  right_inv gs := by
    apply Subtype.ext
    exact congrArg Prod.snd (binaryGaps_encode (m-gs.val.sum) gs.property.2.2)

/-- The cleared gap numerator used by the encoder is exactly the Syracuse numerator. -/
theorem inverseNumerator_eq_wordNum (gs : List ℕ) :
    inverseNumerator gs = (wordNum gs : ℤ) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [inverseNumerator, wordNum, wordClock, ih]

theorem wordC_initial_zeros (p : ℕ) (u : List Bool) :
    wordC (List.replicate p false ++ u) = (2 : ℤ)^p * wordC u := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, wordC, ih, pow_succ]; ring

/-- The same reversed gaps belong to the actual Syracuse endpoint cylinder.
Multiplication by the sign handles both signed Collatz maps. -/
theorem binaryGaps_endpoint_compatible {σ z : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (u : List Bool) (hf : Follows σ u z) :
    wordCompat (oddCount u) (binaryGaps u).2
      (((σ * (shortcut σ)^[u.length] z : ℤ) : ℤ_[3])) := by
  let gs := (binaryGaps u).2
  let p := (binaryGaps u).1
  have hd := binaryGaps_data u
  have hgs := gapsWord_data (binaryGaps_positive u)
  have hc : wordC u = (2 : ℤ)^p * (wordNum gs : ℤ) := by
    conv_lhs => rw [← encode_binaryGaps u]
    rw [wordC_initial_zeros,hgs.2.2,inverseNumerator_eq_wordNum]
  have hodd : Odd σ := by rcases hσ with rfl | rfl <;> norm_num
  have ha := signed_affine hodd u z hf
  have hlen : u.length = p + gs.sum := hd.1.symm
  rw [wordP,wordQ,hlen,hc,pow_add] at ha
  have hm := congrArg (fun a : ℤ => (a : ZMod (3^(oddCount u)))) ha
  have hz : (3 : ZMod (3^(oddCount u)))^(oddCount u) = 0 := by
    exact_mod_cast ZMod.natCast_self (3^(oddCount u))
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,hz,
    zero_mul,zero_add] at hm
  have htwo : IsUnit (2 : ZMod (3^(oddCount u))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 2 3).pow_right _)
  simp only [Int.cast_natCast, ← hlen] at hm
  have he : (2 : ZMod (3^(oddCount u)))^gs.sum *
      ((shortcut σ)^[u.length] z : ℤ) = σ * (wordNum gs : ZMod (3^(oddCount u))) := by
    apply (htwo.pow p).mul_right_inj.mp
    linear_combination hm
  have hs : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  unfold wordCompat
  simp only [Int.cast_mul,wordClock,map_mul,map_intCast]
  change (2 : ZMod (3^(oddCount u)))^gs.sum *
    ((σ : ZMod (3^(oddCount u))) * ((shortcut σ)^[u.length] z : ℤ)) = _
  calc
    _ = (σ : ZMod (3^(oddCount u))) *
        ((2 : ZMod (3^(oddCount u)))^gs.sum * ((shortcut σ)^[u.length] z : ℤ)) := by ring
    _ = _ := by rw [he,← mul_assoc,← Int.cast_mul,hs]; simp [gs]

/-- Reindex a reversed gap list by the prescribed odd count. -/
def reversedGapTuple {m k : ℕ}
    (u : {u : List Bool // u.length = m ∧ oddCount u = k}) : Fin k → ℕ :=
  fun i => ((binaryGapEquiv m k u).val)[i.val]'(by
    rw [(binaryGapEquiv m k u).property.1]
    exact i.isLt)

theorem ofFn_reversedGapTuple {m k : ℕ}
    (u : {u : List Bool // u.length = m ∧ oddCount u = k}) :
    List.ofFn (reversedGapTuple u) = (binaryGaps u.val).2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn]
    exact ((binaryGaps_data u.val).2.trans u.property.2).symm
  · intro i hi hj
    simp [reversedGapTuple,binaryGapEquiv]

theorem reversedGapTuple_injective (m k : ℕ) :
    Function.Injective (@reversedGapTuple m k) := by
  intro u v h
  apply (binaryGapEquiv m k).injective
  apply Subtype.ext
  exact (ofFn_reversedGapTuple u).symm.trans
    ((congrArg List.ofFn h).trans (ofFn_reversedGapTuple v))

/-- The peak estimate now bounds genuine binary parity words with one
endpoint. The words in `S` need not be supplied by the inverse encoder. -/
theorem binary_endpoint_fibre_bound {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {r C : ℝ} (hr : 0 < r) (hr' : r < 1) (hpeak : UniformPeak r C)
    (m k : ℕ) (y : ℤ) (S : Finset (List Bool))
    (hL : ∀ u ∈ S, u.length = m) (hK : ∀ u ∈ S, oddCount u = k)
    (hE : ∀ u ∈ S, ∃ z : ℤ, Follows σ u z ∧ (shortcut σ)^[m] z = y) :
    (S.card : ℝ) ≤ C / r^(m-k) := by
  classical
  let f : {u // u ∈ S} → Fin k → ℕ := fun u =>
    reversedGapTuple ⟨u.val,hL u.val u.property,hK u.val u.property⟩
  have hmem (u : {u // u ∈ S}) : f u ∈
      compatibleGapPrefixes k m (((σ*y : ℤ) : ℤ_[3])) := by
    have hdata := binaryGaps_data u.val
    have ho := ofFn_reversedGapTuple
      (⟨u.val,hL u.val u.property,hK u.val u.property⟩ :
        {u : List Bool // u.length = m ∧ oddCount u = k})
    apply mem_compatibleGapPrefixes.mpr
    refine ⟨?_,?_,?_⟩
    · rw [← Fin.sum_ofFn]
      change (List.ofFn (f u)).sum ≤ m
      rw [show List.ofFn (f u) = (binaryGaps u.val).2 from ho]
      have := hL u.val u.property
      omega
    · intro i
      exact (binaryGapEquiv m k
        ⟨u.val,hL u.val u.property,hK u.val u.property⟩).property.2.2 _ (List.getElem_mem _)
    · rw [show List.ofFn (f u) = (binaryGaps u.val).2 from ho]
      obtain ⟨z,hf,he⟩ := hE u.val u.property
      have hc := binaryGaps_endpoint_compatible hσ u.val hf
      rwa [hL u.val u.property,he,hK u.val u.property] at hc
  have hinj : Function.Injective f := by
    intro u v h
    have hh := reversedGapTuple_injective m k h
    apply Subtype.ext
    exact congrArg (fun x : {u : List Bool // u.length = m ∧ oddCount u = k} => x.val) hh
  have hc : S.card ≤ (compatibleGapPrefixes k m (((σ*y : ℤ) : ℤ_[3]))).card := by
    have hh := Fintype.card_le_of_injective
      (fun u : {u // u ∈ S} => (⟨f u,hmem u⟩ :
        {a // a ∈ compatibleGapPrefixes k m (((σ*y : ℤ) : ℤ_[3]))}))
      (fun u v h => hinj (congrArg Subtype.val h))
    simpa using hh
  exact (by exact_mod_cast hc : (S.card : ℝ) ≤
    (compatibleGapPrefixes k m (((σ*y : ℤ) : ℤ_[3]))).card).trans
      (gap_fibre_bound hr hr' hpeak k m _)

/-- The binary-word fibre theorem with the peak bound actually available
in the imported library; no unproved peak hypothesis remains. -/
theorem binary_endpoint_fibre_bound_eight_fifteenths :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) →
      ∀ (m k : ℕ) (y : ℤ) (S : Finset (List Bool)),
      (∀ u ∈ S, u.length = m) → (∀ u ∈ S, oddCount u = k) →
      (∀ u ∈ S, ∃ z : ℤ, Follows σ u z ∧ (shortcut σ)^[m] z = y) →
      (S.card : ℝ) ≤ C / (8/15 : ℝ)^(m-k) := by
  obtain ⟨C,hC,hpeak⟩ := cylMass_max_asymp
  refine ⟨C,hC,?_⟩
  intro σ hσ m k y S hL hK hE
  exact binary_endpoint_fibre_bound hσ (by norm_num) (by norm_num)
    (fun j x => (hpeak (r := 8/15) (by norm_num) le_rfl j).2 x) m k y S hL hK hE

end Collatz.PrescribedContinuations
