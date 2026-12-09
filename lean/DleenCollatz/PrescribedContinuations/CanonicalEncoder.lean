import DleenCollatz.PrescribedContinuations.Basic
import DleenCollatz.PrescribedContinuations.EightGapCertificate

/-! # Paper 25: from the checked inverse gaps to actual canonical cylinders -/

namespace Collatz.PrescribedContinuations

open SeamAffineWord

private theorem positive_unit_chain_gaps {gs : List ℕ} {y : ℤ}
    (h : PositiveUnitChain gs y) : ∀ g ∈ gs, 0 < g := by
  induction gs generalizing y with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨_,_,hg,y',_,ht⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hg
    · exact ih ht a ha

/-- Repeat the eight-gap code at a cost of at most 21 per group, on arbitrary
positive unit lifts. This is the concatenation step of `thm:encode`. -/
theorem inverse_encoder_blocks (B : ℕ) (y : ℤ) (hy : 0 < y) (hu : y % 3 ≠ 0) :
    ∃ gs : List ℕ, gs.length = 8*B ∧ gs.sum ≤ 21*B ∧ (∀ g ∈ gs, 0 < g) ∧
      ∃ z : ℤ, InverseChain gs y z ∧ 0 < z ∧ z % 3 ≠ 0 := by
  induction B generalizing y with
  | zero => exact ⟨[],rfl,by simp,by simp,y,rfl,hy,hu⟩
  | succ B ih =>
    have he : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
    have hnat : 0 < y.toNat := by omega
    have hunit : y.toNat % 3 ≠ 0 := by omega
    obtain ⟨gs,hlen,hcost,hpos⟩ := eight_gap_encoder y.toNat hnat hunit
    rw [he] at hpos
    obtain ⟨u,hchain,hup,huu⟩ := positive_unit_chain_terminal hpos
    obtain ⟨hs,hlen',hcost',hpos',z,hchain',hz,huz⟩ := ih u hup huu
    have hgs : ∀ g ∈ gs, 0 < g := positive_unit_chain_gaps hpos
    refine ⟨gs++hs, by simp [hlen,hlen']; omega, by simp only [List.sum_append]; omega,
      ?_,z,(inverse_chain_append gs hs y z).mpr ⟨u,hchain,hchain'⟩,hz,huz⟩
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hgs g hg
    · exact hpos' g hg

def gapsWord : List ℕ → List Bool
  | [] => []
  | g :: gs => gapsWord gs ++ (true :: List.replicate (g-1) false)

private theorem zeros_data (n : ℕ) :
    oddCount (List.replicate n false) = 0 ∧ wordC (List.replicate n false) = 0 := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih => simpa [List.replicate_succ,oddCount,FirstReturn.ones,wordC] using ih

theorem gapsWord_data {gs : List ℕ} (hgs : ∀ g ∈ gs, 0 < g) :
    (gapsWord gs).length = gs.sum ∧ oddCount (gapsWord gs) = gs.length ∧
      wordC (gapsWord gs) = inverseNumerator gs := by
  induction gs with
  | nil => simp [gapsWord,oddCount,inverseNumerator]
  | cons g gs ih =>
    have hg := hgs g (by simp)
    obtain ⟨hl,hk,hc⟩ := ih (fun a ha => hgs a (by simp [ha]))
    have hz := zeros_data (g-1)
    have hblock : oddCount (true :: List.replicate (g-1) false) = 1 := by
      simpa [oddCount, FirstReturn.ones] using hz.1
    have hcblock : wordC (true :: List.replicate (g-1) false) = 1 := by
      simp [wordC, wordQ, hz.1, hz.2]
    refine ⟨?_,?_,?_⟩
    · simp only [gapsWord,List.length_append,List.length_cons,List.length_replicate,hl,
        List.sum_cons]
      omega
    · simp only [gapsWord,oddCount_append,hk,hblock,List.length_cons]
    · rw [gapsWord,wordC_append,hc,hcblock]
      simp only [wordQ,hblock,wordP,hl,inverseNumerator,pow_one,mul_one]
      ring

/-- The inverse chain gives an actual parity cylinder, rather than merely
a formal composition of rational branches. -/
theorem inverse_chain_follows {gs : List ℕ} (hgs : ∀ g ∈ gs, 0 < g) {y z : ℤ}
    (h : InverseChain gs y z) : Follows 1 (gapsWord gs) z ∧
      (shortcut 1)^[(gapsWord gs).length] z = y := by
  obtain ⟨hl,hk,hc⟩ := gapsWord_data hgs
  have h' := (inverse_chain_iff gs y z).mp h
  have he : wordP (gapsWord gs)*y = wordQ (gapsWord gs)*z+wordC (gapsWord gs) := by
    simpa only [wordP,wordQ,hl,hk,hc] using (by linarith :
      (2 : ℤ)^gs.sum*y = 3^gs.length*z+inverseNumerator gs)
  have hf : Follows 1 (gapsWord gs) z :=
    (follows_iff_dvd (by norm_num) _ _).mpr ⟨y,by simpa using he.symm⟩
  refine ⟨hf,?_⟩
  have ha := signed_affine (by norm_num : Odd (1 : ℤ)) _ _ hf
  apply mul_left_cancel₀ (ne_of_gt (wordP_pos _))
  simp only [one_mul] at ha
  exact ha.trans he.symm

/-- Every positive ternary unit is an endpoint residue of an actual
canonical `21B`-bit word with exactly `8B` odd inputs. This is the finite
covering assertion underlying the explicit encoder, with all initial zeros
and the choice of canonical representative accounted for. -/
theorem canonical_encoder_cover (B : ℕ) (y : ℤ) (hy : 0 < y) (hu : y % 3 ≠ 0) :
    ∃ u : List Bool, u.length = 21*B ∧ oddCount u = 8*B ∧
      ∃ z : ℤ, 0 ≤ z ∧ z < (2 : ℤ)^(21*B) ∧ Follows 1 u z ∧
        Int.ModEq ((3 : ℤ)^(8*B)) ((shortcut 1)^[21*B] z) y := by
  obtain ⟨gs,hgslen,hcost,hgs,x,hchain,_,_⟩ := inverse_encoder_blocks B y hy hu
  obtain ⟨hl,hk,hc⟩ := gapsWord_data hgs
  let p := 21*B-gs.sum
  let u := List.replicate p false ++ gapsWord gs
  have hlen : u.length = 21*B := by
    dsimp [u,p]
    simp only [List.length_append,List.length_replicate,hl]
    omega
  have hweight : oddCount u = 8*B := by
    dsimp [u]
    rw [oddCount_append,(zeros_data p).1,hk,hgslen]
    omega
  have hconst : wordC u = (2 : ℤ)^p*inverseNumerator gs := by
    dsimp [u]
    rw [wordC_append,(zeros_data p).2,hc]
    simp [wordP]
  have hchain' := (inverse_chain_iff gs y x).mp hchain
  have hp : p+gs.sum = 21*B := by dsimp [p]; omega
  have hsource : Follows 1 u ((2 : ℤ)^p*x) := by
    rw [follows_iff_dvd (by norm_num)]
    refine ⟨y,?_⟩
    simp only [wordP,wordQ,hlen,hweight,hconst,one_mul]
    rw [← hp,pow_add,← hgslen]
    linear_combination (2 : ℤ)^p*hchain'
  obtain ⟨z,⟨hz₀,hz₁,hz⟩,_⟩ := canonical_exists_unique (by norm_num : Odd (1 : ℤ)) u
  have hmod := (cylinder_class (by norm_num) hz _).mp hsource
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hstart : (2 : ℤ)^p*x = z+wordP u*v := by linarith
  have hend := exact_restart (by norm_num : Odd (1 : ℤ)) hz v
  have hactual := signed_affine (by norm_num : Odd (1 : ℤ)) u _ hsource
  have hyend : (shortcut 1)^[u.length] ((2 : ℤ)^p*x) = y := by
    apply mul_left_cancel₀ (ne_of_gt (wordP_pos u))
    rw [hactual]
    simp only [wordQ,hweight,hconst,one_mul,wordP,hlen]
    rw [← hp,pow_add,← hgslen]
    linear_combination (2 : ℤ)^p*hchain'
  refine ⟨u,hlen,hweight,z,hz₀,by simpa only [wordP,hlen] using hz₁,hz,?_⟩
  rw [← hstart,hyend] at hend
  rw [← hlen]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v,?_⟩
  simpa only [wordQ,hweight] using (by linarith :
    y-(shortcut 1)^[u.length] z = wordQ u*v)

/-- Exact covering of all positive ternary units, not just a modular
covering: canonical endpoint bounds remove the possible multiple of `3^(8B)`. -/
theorem canonical_unit_encoder {B : ℕ} (hB : 0 < B) (y : ℤ)
    (hy : 0 < y) (hy' : y < (3 : ℤ)^(8*B)) (hu : y % 3 ≠ 0) :
    ∃ u : List Bool, u.length = 21*B ∧ oddCount u = 8*B ∧
      ∃ z : ℤ, 0 ≤ z ∧ z < (2 : ℤ)^(21*B) ∧ Follows 1 u z ∧
        (shortcut 1)^[21*B] z = y := by
  obtain ⟨u,hlen,hweight,z,hz₀,hz₁,hf,hm⟩ := canonical_encoder_cover B y hy hu
  have hb := canonical_endpoint_bounds (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1)
    hz₀ (by simpa only [wordP,hlen] using hz₁) (by rw [hweight]; omega) hf
  simp only [wordQ,hweight,hlen] at hb
  refine ⟨u,hlen,hweight,z,hz₀,hz₁,hf,?_⟩
  change ((shortcut 1)^[21*B] z) % 3^(8*B) = y % 3^(8*B) at hm
  simpa only [Int.emod_eq_of_lt hb.1.le hb.2,Int.emod_eq_of_lt hy.le hy'] using hm

/-- Two consecutive terms of a binary progression cannot both lie in a
single omitted ternary class. This is the occurrence step of `thm:encode`. -/
theorem binary_progression_avoids_ternary_class {N M β c : ℕ}
    (hN : 2*M ≤ N) (hM : 0 < M) (hunit : M % 3 ≠ 0) (hβ : β < M) :
    ∃ y : ℕ, y < N ∧ y % M = β ∧ y % 3 ≠ c % 3 := by
  by_cases h : β % 3 ≠ c % 3
  · exact ⟨β,by omega,Nat.mod_eq_of_lt hβ,h⟩
  · have hβ₃ : β % 3 = c % 3 := by omega
    refine ⟨β+M,by omega,by simp [Nat.mod_eq_of_lt hβ],?_⟩
    have hm := Nat.mod_lt M (by decide : 0 < 3)
    have hb := Nat.mod_lt β (by decide : 0 < 3)
    omega

/-- A concrete prescribed-word occurrence theorem from the certified code:
every `t`-word occurs after a canonical `21B`-prefix of weight `8B` whenever
the exact budget `3^(8B) ≥ 2^(t+1)` holds. No distribution hypothesis is used. -/
theorem encoded_continuation_occurs (B : ℕ) (w : List Bool)
    (hbudget : (2 : ℕ)^(w.length+1) ≤ 3^(8*B)) :
    ∃ u : List Bool, u.length = 21*B ∧ oddCount u = 8*B ∧
      ∃ z : ℤ, 0 ≤ z ∧ z < (2 : ℤ)^(21*B) ∧ Follows 1 (u++w) z := by
  obtain ⟨β,⟨hβ₀,hβ₁,hβ⟩,_⟩ := canonical_exists_unique (by norm_num : Odd (1 : ℤ)) w
  change β < (2 : ℤ)^w.length at hβ₁
  have hβnat : β.toNat < 2^w.length := by
    have : β < (2 : ℤ)^w.length := hβ₁
    exact_mod_cast (show (β.toNat : ℤ) < (2 : ℤ)^w.length by omega)
  have hM : (2 : ℕ)^w.length % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ (2 : ℕ)^w.length := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_three.dvd_of_dvd_pow hd)
    norm_num at this
  obtain ⟨y,hy₁,hym,hunit⟩ := binary_progression_avoids_ternary_class
    (N := 3^(8*B)) (M := 2^w.length) (β := β.toNat) (c := 0)
    (by simpa [pow_succ,Nat.mul_comm] using hbudget) (by positivity) hM hβnat
  have hy₀ : 0 < y := by
    by_contra hy
    have he : y = 0 := by omega
    simp [he] at hunit
  have hB : 0 < B := by
    by_contra h
    have he : B = 0 := by omega
    rw [he] at hy₁
    simp at hy₁
    omega
  obtain ⟨u,hlen,hweight,z,hz₀,hz₁,hf,he⟩ := canonical_unit_encoder hB y
    (by exact_mod_cast hy₀) (by exact_mod_cast hy₁) (by exact_mod_cast hunit)
  refine ⟨u,hlen,hweight,z,hz₀,hz₁,(follows_append 1 u w z).mpr ⟨hf,?_⟩⟩
  rw [hlen,he]
  apply (cylinder_class (by norm_num : Odd (1 : ℤ)) hβ y).mpr
  change (y : ℤ) % (2 : ℤ)^w.length = β % (2 : ℤ)^w.length
  rw [Int.emod_eq_of_lt hβ₀ hβ₁]
  calc
    (y : ℤ) % (2 : ℤ)^w.length = (β.toNat : ℤ) := by exact_mod_cast hym
    _ = β := Int.toNat_of_nonneg hβ₀

/-- Reflection supplies the same exact unit cover for the negative sign. -/
theorem canonical_signed_unit_encoder {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {B : ℕ} (hB : 0 < B) (y : ℤ) (hy : 0 < y)
    (hy' : y < (3 : ℤ)^(8*B)) (hu : y % 3 ≠ 0) :
    ∃ u : List Bool, u.length = 21*B ∧ oddCount u = 8*B ∧
      ∃ z : ℤ, 0 ≤ z ∧ z < (2 : ℤ)^(21*B) ∧ Follows σ u z ∧
        (shortcut σ)^[21*B] z = y := by
  rcases hσ with rfl | rfl
  · exact canonical_unit_encoder hB y hy hy' hu
  · have hd : (3 : ℤ) ∣ 3^(8*B) := dvd_pow_self _ (by omega)
    have hmod : ((3 : ℤ)^(8*B)-y) % 3 ≠ 0 := by
      intro h
      have hh := hd.sub (Int.dvd_iff_emod_eq_zero.mpr h)
      have hydiv : (3 : ℤ) ∣ y := by convert hh using 1; ring
      exact hu (Int.dvd_iff_emod_eq_zero.mp hydiv)
    obtain ⟨u,huL,huK,z,hz₀,hz₁,hz,he⟩ := canonical_unit_encoder hB
      (3^(8*B)-y) (by omega) (by omega) hmod
    have hzpos : 0 < z := by
      by_contra hn
      have hez : z = 0 := by omega
      have hh := follows_zero_oddCount (hez ▸ hz)
      omega
    have hf := follows_reflect (by norm_num : Odd (1 : ℤ)) hz
    have hp : wordP u = (2 : ℤ)^(21*B) := by rw [wordP,huL]
    refine ⟨u,huL,huK,wordP u-z,by omega,by omega,hf,?_⟩
    have ha := signed_affine (by norm_num : Odd (1 : ℤ)) u z hz
    have hb := signed_affine (by norm_num : Odd (-1 : ℤ)) u (wordP u-z) hf
    rw [huL,wordQ,huK,he] at ha
    rw [huL,wordQ,huK] at hb
    have := wordP_pos u
    nlinarith

/-- The certified prefix can precede any fixed suffix. Distinct suffixes
therefore produce distinct canonical starts. The budget depends only on the
prescribed continuation, not on the length or weight of the suffix. -/
theorem signed_encoded_suffix_occurs {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (B : ℕ) (v w : List Bool)
    (hbudget : (2 : ℕ)^(w.length+1) ≤ 3^(8*B)) :
    ∃ u : List Bool, u.length = 21*B ∧ oddCount u = 8*B ∧
      ∃ z : ℤ, 0 ≤ z ∧ z < (2 : ℤ)^(21*B+v.length) ∧
        Follows σ (u++v++w) z := by
  have hodd : Odd σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨a,⟨ha₀,ha₁,ha⟩,_⟩ := canonical_exists_unique
    hodd (v++w)
  have hp : 0 < wordP (v++w) := wordP_pos _
  have hunit : wordP (v++w) % 3 ≠ 0 := by
    have hc : IsCoprime (3 : ℤ) (wordP (v++w)) :=
      (show IsCoprime (3 : ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_right
    intro h
    have hd := Int.dvd_iff_emod_eq_zero.mpr h
    have := hc.isUnit_of_dvd hd
    norm_num [Int.isUnit_iff] at this
  have hex : ∃ a' : ℤ, 0 < a' ∧ a' < 2*wordP (v++w) ∧
      a' % 3 ≠ 0 ∧ Follows σ (v++w) a' := by
    by_cases hu : a % 3 = 0
    · refine ⟨a+wordP (v++w),by omega,by omega,?_,?_⟩
      · simpa [Int.add_emod,hu] using hunit
      · simpa using follows_shift hodd ha 1
    · exact ⟨a,by omega,by omega,hu,ha⟩
  obtain ⟨a',ha'₀,ha'₁,ha'u,ha'⟩ := hex
  have hpow : 2*wordP (v++w) ≤ (2 : ℤ)^v.length*3^(8*B) := by
    have hb : (2 : ℤ)^(w.length+1) ≤ 3^(8*B) := by exact_mod_cast hbudget
    simp only [wordP,List.length_append,pow_add,pow_one] at hb ⊢
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℤ) ≤ 2^v.length)]
  have hq : (0 : ℤ) < 3^(8*B) := by positivity
  have hy₀ : 0 < a' % 3^(8*B) := by
    have hnonneg := Int.emod_nonneg a' hq.ne'
    by_contra hn
    have he : a' % 3^(8*B) = 0 := by omega
    have hB : 0 < B := by
      by_contra hn
      have : B = 0 := by omega
      simp [this] at hbudget
    have hd : (3 : ℤ) ∣ 3^(8*B) := dvd_pow_self _ (by omega)
    exact ha'u (Int.dvd_iff_emod_eq_zero.mp
      (dvd_trans hd (Int.dvd_iff_emod_eq_zero.mpr he)))
  have hyu : (a' % 3^(8*B)) % 3 ≠ 0 := by
    have hB : 0 < B := by
      by_contra hn
      have : B = 0 := by omega
      simp [this] at hbudget
    simpa [Int.emod_emod_of_dvd _ (dvd_pow_self (3 : ℤ) (by omega : 8*B ≠ 0))] using ha'u
  have hB : 0 < B := by
    by_contra hn
    have : B = 0 := by omega
    simp [this] at hy₀
  obtain ⟨u,huL,huK,z,hz₀,hz₁,hz,he⟩ := canonical_signed_unit_encoder hσ hB
    (a' % 3^(8*B)) hy₀ (Int.emod_lt_of_pos _ hq) hyu
  let q := a' / 3^(8*B)
  have hq₀ : 0 ≤ q := Int.ediv_nonneg ha'₀.le hq.le
  have hq₁ : q < (2 : ℤ)^v.length := by
    apply (Int.ediv_lt_iff_lt_mul hq).mpr
    nlinarith [ha'₁.trans_le hpow]
  have hrestart := exact_restart hodd hz q
  have heq : (shortcut σ)^[u.length] (z+wordP u*q) = a' := by
    rw [hrestart,huL,he,wordQ,huK]
    exact Int.emod_add_mul_ediv a' (3^(8*B))
  have hpU := wordP_pos u
  refine ⟨u,huL,huK,z+wordP u*q,by positivity,?_,?_⟩
  · simp only [wordP,huL]
    rw [pow_add]
    have hq₂ : q+1 ≤ (2 : ℤ)^v.length := by omega
    nlinarith [mul_le_mul_of_nonneg_left hq₂
      (by positivity : (0 : ℤ) ≤ 2^(21*B))]
  · rw [List.append_assoc,follows_append,heq]
    exact ⟨follows_shift hodd hz q,ha'⟩

/-- Positive-sign specialization retained for existing callers. -/
theorem encoded_suffix_occurs (B : ℕ) (v w : List Bool)
    (hbudget : (2 : ℕ)^(w.length+1) ≤ 3^(8*B)) :
    ∃ u : List Bool, u.length = 21*B ∧ oddCount u = 8*B ∧
      ∃ z : ℤ, 0 ≤ z ∧ z < (2 : ℤ)^(21*B+v.length) ∧
        Follows 1 (u++v++w) z :=
  signed_encoded_suffix_occurs (Or.inl rfl) B v w hbudget

end Collatz.PrescribedContinuations
