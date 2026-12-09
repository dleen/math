import DleenCollatz.PrescribedContinuations.FirstParityHistogram

/-!
# Packed kernel certificate for first-parity arc counts

Each histogram bin occupies a base-`2^32` digit. Multiplication modulo
`(2^32)^q-1` performs the cyclic convolution with the arc mask. The high
bit in each digit certifies a simultaneous lower bound on the windows.

The tables contain window lower bounds, indexed from `L=J` through the
first cutoff that clears the strict endpoint threshold. Every entry is
checked in the kernel. An exponent unresolved at one depth is lifted to
its three classes at the next depth.
-/

namespace Collatz.PrescribedContinuations
open Finset

private def digitBase : ℕ := 2^32
private def digitGuard : ℕ := 2^31

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + digitBase * pack n (fun i => f (i+1))

private theorem pack_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    pack n f = ∑ i ∈ range n, f i * digitBase^i := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, sum_range_succ', mul_sum, add_comm]
    simp only [pow_succ, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

private theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack n f = pack n g := by
  simp only [pack_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

private theorem pack_lt_pow (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < digitBase) :
    pack n f < digitBase^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pow_succ']
    have h := ih (fun i => f (i+1)) (fun i hi => hf _ (by omega))
    have h0 := hf 0 (by omega)
    exact (Nat.add_lt_add_right h0 _).trans_le (by
      rw [add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega))

private theorem pack_lt_modulus {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i + 1 < digitBase) :
    pack n f < digitBase^n-1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := pack_lt_pow (n+1) (fun i => if i = 0 then f i+1 else f i)
    (fun i hi => by have hh := hf i hi; split <;> omega)
  rw [pack] at h ⊢
  simp only [ite_true] at h
  have he : pack n (fun i => if i+1=0 then f (i+1)+1 else f (i+1)) =
      pack n (fun i => f (i+1)) := by simp
  rw [he] at h
  change _ < digitBase^(n+1)-1
  omega

private theorem pack_digit (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < digitBase) :
    ∀ i < n, (pack n f / digitBase^i) % digitBase = f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    intro i hi
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, pack, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [pack, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < digitBase),
        Nat.div_eq_of_lt (hf 0 (by omega)), zero_add]
      exact ih _ (fun j hj => hf _ (by omega)) i (by omega)

private theorem pack_bit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < digitBase)
    {i : ℕ} (hi : i < n) :
    (pack n f).testBit (32*i+31) = decide (digitGuard ≤ f i) := by
  have h := pack_digit n f hf i hi
  rw [digitBase, ← pow_mul] at h
  have he := Nat.testBit_mod_two_pow (pack n f / 2^(32*i)) 32 31
  simp only [show 31 < 32 by decide, decide_true, Bool.true_and] at he
  rw [Nat.add_comm, ← Nat.testBit_div_two_pow, ← he, h]
  by_cases hguard : digitGuard ≤ f i
  · simp only [hguard, decide_true]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hguard (hf i hi)
  · simpa [hguard] using Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hguard)

private theorem pack_ones (n : ℕ) :
    pack n (fun _ => 1) = (digitBase^n-1)/(digitBase-1) := by
  have hb : 1 < digitBase := by decide
  have h : (digitBase-1) * pack n (fun _ => 1) + 1 = digitBase^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, pow_succ']
      have he : digitBase = (digitBase-1)+1 := by omega
      nlinarith
  have he : digitBase^n-1 = (digitBase-1) * pack n (fun _ => 1) := by omega
  rw [he, Nat.mul_div_cancel_left _ (by omega : 0 < digitBase-1)]

private theorem pack_mul (n c : ℕ) (f : ℕ → ℕ) :
    pack n (fun i => c*f i) = c*pack n f := by
  simp only [pack_eq_sum, mul_sum, mul_assoc]

/-- Subtracting a proposed lower bound from every guarded digit in parallel
certifies the bound when all the guard bits survive. -/
private theorem packed_ge_sound {q : ℕ} {f : ℕ → ℕ} {t : ℕ}
    (hf : ∀ i < q, f i < digitGuard) (ht : t ≤ digitGuard)
    (hcheck : let ones := (digitBase^q-1)/(digitBase-1)
      let guard := digitGuard*ones
      ((pack q f + guard - t*ones) &&& guard) = guard) :
    ∀ i < q, t ≤ f i := by
  let g := fun i => f i + digitGuard - t
  have hsmall j (hj : j < q) : g j < digitBase := by
    have hh := hf j hj
    have he : digitBase = 2*digitGuard := by decide
    dsimp [g]
    omega
  have hG : pack q g + t*pack q (fun _ => 1) =
      pack q f + digitGuard * pack q (fun _ => 1) := by
    simp only [pack_eq_sum, one_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      rw [← add_mul, ← add_mul]
      congr 1
      dsimp [g]
      omega
  have hgr : pack q (fun _ => digitGuard) = digitGuard*((digitBase^q-1)/(digitBase-1)) := by
    simpa only [mul_one, pack_ones] using pack_mul q digitGuard (fun _ => 1)
  have hg : pack q f + digitGuard*((digitBase^q-1)/(digitBase-1)) -
      t*((digitBase^q-1)/(digitBase-1)) = pack q g := by
    rw [← pack_ones q]
    omega
  dsimp only at hcheck
  rw [hg, ← hgr] at hcheck
  intro i hi
  have h := congrArg (fun x : ℕ => x.testBit (32*i+31)) hcheck
  have hp : digitGuard < digitBase := by decide
  simp only [Nat.testBit_and, pack_bit hsmall hi, pack_bit (fun _ _ => hp) hi,
    le_refl, decide_true, Bool.and_true, decide_eq_true_eq] at h
  dsimp [g] at h
  have hh := hf i hi
  have hp0 : 0 < digitGuard := by decide
  omega

private def radix (q : ℕ) : ℕ := 1 <<< (32*q)

private theorem radix_eq_pow (q : ℕ) : radix q = digitBase^q := by
  simp [radix,Nat.shiftLeft_eq,digitBase,pow_mul]

private def packedModulus (q : ℕ) : ℕ := radix q-1

private theorem radix_pow_cast (q : ℕ) (_hq : 0 < q) :
    (digitBase : ZMod (packedModulus q))^q = 1 := by
  rw [← Nat.cast_pow, show digitBase^q = packedModulus q + 1 by
    have h := Nat.one_le_pow q digitBase (by decide)
    rw [packedModulus, radix_eq_pow]
    omega, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

private def wrap (q x : ℕ) : ℕ :=
  let r := x % radix q + x / radix q
  if packedModulus q ≤ r then r - packedModulus q else r

private theorem wrap_cast (q x : ℕ) (hq : 0 < q) :
    (wrap q x : ZMod (packedModulus q)) = x := by
  have he := congrArg (fun n : ℕ => (n : ZMod (packedModulus q)))
    (Nat.mod_add_div x (digitBase^q))
  push_cast at he
  rw [radix_pow_cast q hq, one_mul] at he
  unfold wrap
  simp only [radix_eq_pow]
  split
  · rw [Nat.cast_sub (by assumption), ZMod.natCast_self, sub_zero]
    simpa only [Nat.cast_add] using he
  · simpa only [Nat.cast_add] using he

private theorem radix_exp_mod (q e : ℕ) (hq : 0 < q) :
    (digitBase : ZMod (packedModulus q))^(e%q) = (digitBase : ZMod (packedModulus q))^e := by
  conv_rhs => rw [← Nat.mod_add_div e q, pow_add, pow_mul, radix_pow_cast q hq, one_pow, mul_one]

private theorem vector_get_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

private def packedHeadRows (J : ℕ) : ℕ → Vector ℕ (J+1)
  | 0 => Vector.ofFn (fun j => if j.val = 0 then 1 else 0)
  | L+1 =>
    let old := packedHeadRows J L
    Vector.ofFn fun j =>
      if h : j.val = 0 then 1
      else
        old.get j + wrap (3^J)
          (radix (3^(J-j.val)*2^L % 3^J) * old.get ⟨j.val-1,by omega⟩)

private def packedHead (J L : ℕ) : ℕ := (packedHeadRows J L).get ⟨J,by omega⟩

private theorem packedHeadRows_cast {J : ℕ} (L : ℕ) (j : Fin (J+1)) :
    ((packedHeadRows J L).get j : ZMod (packedModulus (3^J))) =
      ∑ p ∈ paritySlice L j.val,
        (digitBase : ZMod (packedModulus (3^J)))^(3^(J-j.val)*headOffset p) := by
  induction L generalizing j with
  | zero =>
    by_cases h : j.val = 0
    · simp only [packedHeadRows, vector_get_ofFn, h, ite_true,
        paritySlice, sum_singleton, headOffset, mul_zero, pow_zero, Nat.cast_one]
    · simp only [packedHeadRows, vector_get_ofFn, h, ite_false,
        paritySlice, sum_empty, Nat.cast_zero]
  | succ L ih =>
    obtain ⟨j,hj⟩ := j
    cases j with
    | zero =>
      simp only [packedHeadRows, vector_get_ofFn, sum_paritySlice_succ_zero,
        headOffset_snoc_false]
      have h := ih ⟨0,by omega⟩
      -- The zero-weight row has a single zero offset.
      have h0 : ∀ K : ℕ, (packedHeadRows J K).get ⟨0,by omega⟩ = 1 := by
        intro K
        cases K <;> simp only [packedHeadRows, vector_get_ofFn, ite_true, dite_true]
      simpa only [h0, Fin.val_mk, dite_true, Nat.cast_one] using h
    | succ j =>
      simp only [packedHeadRows, vector_get_ofFn, Nat.succ_ne_zero,
        dite_false, Nat.succ_sub_one, Nat.cast_add, sum_paritySlice_succ, headOffset_snoc_false,
        headOffset_snoc_true]
      rw [wrap_cast _ _ (by positivity), radix_eq_pow, Nat.cast_mul, Nat.cast_pow,
        radix_exp_mod _ _ (by positivity), ih ⟨j+1,hj⟩, ih ⟨j,by omega⟩, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p hp
      rw [← pow_add, (mem_paritySlice.mp hp).1]
      congr 1
      have he : (3 : ℕ)^(J-j) = 3^(J-(j+1))*3 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [he]
      ring

private def gridPower (q : ℕ) (x : ZMod q) : ZMod (packedModulus q) :=
  (digitBase : ZMod (packedModulus q))^x.val

private theorem gridPower_cast (q a : ℕ) (hq : 0 < q) :
    gridPower q (a : ZMod q) = (digitBase : ZMod (packedModulus q))^a := by
  rw [gridPower, ZMod.val_natCast, radix_exp_mod _ _ hq]

private theorem gridPower_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    gridPower q (x+y) = gridPower q x * gridPower q y := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [show x+y = ((x.val+y.val : ℕ) : ZMod q) by simp, gridPower_cast _ _ hq, pow_add]
  rfl

private theorem pack_cast_eq_sum_grid {q : ℕ} [NeZero q] (f : ℕ → ℕ) :
    (pack q f : ZMod (packedModulus q)) =
      ∑ x : ZMod q, (f x.val : ZMod (packedModulus q)) * gridPower q x := by
  simp only [pack_eq_sum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine sum_bij' (fun a _ => (a : ZMod q)) (fun x _ => x.val)
    (fun _ _ => mem_univ _) (fun _ _ => mem_range.mpr (ZMod.val_lt _))
    (fun _ ha => ZMod.val_natCast_of_lt (mem_range.mp ha))
    (fun _ _ => ZMod.natCast_zmod_val _) ?_
  intro i hi
  rw [ZMod.val_natCast_of_lt (mem_range.mp hi), gridPower_cast _ _ (Nat.pos_of_ne_zero (NeZero.ne _))]

private theorem packedHead_cast (J L : ℕ) :
    (packedHead J L : ZMod (packedModulus (3^J))) =
      ∑ x : ZMod (3^J), (headHistogram L J x.val : ZMod (packedModulus (3^J))) * gridPower (3^J) x := by
  classical
  let q := 3^J
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  unfold packedHead
  rw [packedHeadRows_cast L ⟨J,by omega⟩]
  simp only [Nat.sub_self, pow_zero, one_mul]
  change (∑ v ∈ paritySlice L J, (digitBase : ZMod (packedModulus q))^(headOffset v)) =
    ∑ x : ZMod q, (headHistogram L J x.val : ZMod (packedModulus q)) * gridPower q x
  simp_rw [← gridPower_cast q _ (Nat.pos_of_ne_zero (NeZero.ne _))]
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod q)))
    (g := fun v => (headOffset v : ZMod q)) (fun _ _ => mem_univ _)
      (fun v => gridPower q (headOffset v : ZMod q))]
  apply sum_congr rfl
  intro x _
  have hfilter : (paritySlice L J).filter (fun p => (headOffset p : ZMod q) = x) =
      (paritySlice L J).filter (fun p => headOffset p % q = x.val) := by
    apply filter_congr
    intro p _
    rw [← (ZMod.val_injective q).eq_iff, ZMod.val_natCast]
  rw [headHistogram_eq_card (ZMod.val_lt x), ← hfilter, ← nsmul_eq_mul]
  calc
    _ = ∑ v ∈ (paritySlice L J).filter (fun p => (headOffset p : ZMod q) = x), gridPower q x := by
      apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    _ = _ := by simp

private def packedGeom (q a : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | d+1, n =>
    let ps := packedGeom q a d (n/2)
    let t := wrap q (ps.1*ps.1)
    let u := wrap q ((1+ps.1)*ps.2)
    if n % 2 = 0 then (t,u) else (wrap q (a*t), wrap q (u+t))

private theorem geom_split {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (∑ i ∈ range (2*n), a^i) = (1+a^n)*(∑ i ∈ range n, a^i) := by
  rw [two_mul, sum_range_add, add_mul, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]

private theorem packedGeom_cast (q a d n : ℕ) (hq : 0 < q) (hn : n < 2^d) :
    ((packedGeom q a d n).1 : ZMod (packedModulus q)) = (a : ZMod (packedModulus q))^n ∧
    ((packedGeom q a d n).2 : ZMod (packedModulus q)) =
      ∑ i ∈ range n, (a : ZMod (packedModulus q))^i := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [packedGeom,this]
  | succ d ih =>
    have hd : n/2 < 2^d := by
      rw [pow_succ] at hn
      omega
    obtain ⟨hp,hs⟩ := ih (n/2) hd
    have h := Nat.mod_add_div n 2
    have ha : (a : ZMod (packedModulus q)) ^ (n/2) * (a : ZMod (packedModulus q)) ^ (n/2) =
        (a : ZMod (packedModulus q)) ^ (2*(n/2)) := by rw [← pow_add, two_mul]
    rw [packedGeom]
    by_cases he : n % 2 = 0
    · have hn' : 2*(n/2) = n := by omega
      simp only [he, ite_true, wrap_cast _ _ hq, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        hp, hs, ha, hn', true_and]
      exact (geom_split (a : ZMod (packedModulus q)) (n/2)).symm.trans (by rw [hn'])
    · have hn' : 2*(n/2)+1 = n := by omega
      simp only [he, ite_false, wrap_cast _ _ hq, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        hp, hs, ha]
      constructor
      · rw [← pow_succ', hn']
      · rw [← geom_split, ← sum_range_succ, hn']

private def packedArcRaw (J L e : ℕ) : ℕ :=
  let q := 3^J
  let u := 2^e % q
  let mask := (packedGeom q (radix (q-u)) (2*J) (headArcWidth J)).2
  wrap q (mask * packedHead J L)

private def headerWindow (J L e x : ℕ) : ℕ :=
  ∑ i ∈ range (headArcWidth J), headHistogram L J ((x + (2^e % 3^J)*i) % 3^J)

private theorem headerWindow_cast (J L e x : ℕ) :
    headerWindow J L e x = ∑ i ∈ range (headArcWidth J),
      headHistogram L J (((x : ZMod (3^J)) + (2 : ZMod (3^J))^e * i).val) := by
  apply sum_congr rfl
  intro i _
  rw [← ZMod.val_natCast (3^J) (_ + _ * _), Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem packedArc_cast (J L e : ℕ) :
    (packedArcRaw J L e : ZMod (packedModulus (3^J))) =
      (pack (3^J) (headerWindow J L e) : ZMod (packedModulus (3^J))) := by
  let q := 3^J
  let u₀ : ℕ := 2^e % q
  let u : ZMod q := u₀
  let s := headArcWidth J
  let R := ZMod (packedModulus q)
  have hq : 0 < q := by dsimp [q]; positivity
  have : NeZero q := ⟨hq.ne'⟩
  have hs : s < 2^(2*J) := by
    rw [pow_mul]
    have h := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) J
    have hs' : s < q := by dsimp [s,headArcWidth,q]; omega
    exact hs'.trans_le h
  have hu : (u : ZMod q) = (2 : ZMod q)^e := by simp [u,u₀]
  have hneg : ((q-u₀ : ℕ) : ZMod q) = -u := by
    rw [Nat.cast_sub (Nat.mod_lt _ hq).le, ZMod.natCast_self, zero_sub]
  unfold packedArcRaw
  change ((wrap q ((packedGeom q (radix (q-u₀)) (2*J) s).2 * packedHead J L) : ℕ) : R) = _
  rw [wrap_cast _ _ hq, Nat.cast_mul, (packedGeom_cast _ _ _ _ hq hs).2, packedHead_cast,
    pack_cast_eq_sum_grid]
  have hmask (i : ℕ) : ((radix (q-u₀) : ℕ) : R)^i = gridPower q (-(u * i)) := by
    dsimp [R]
    rw [radix_eq_pow, Nat.cast_pow, ← pow_mul, ← gridPower_cast _ _ hq, Nat.cast_mul, hneg, neg_mul]
  simp_rw [hmask, sum_mul, mul_sum, headerWindow_cast, Nat.cast_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let v : ZMod q := u*i
  change (∑ x : ZMod q, gridPower q (-v) *
      ((headHistogram L J x.val : R) * gridPower q x)) =
    ∑ x : ZMod q, (headHistogram L J (((x.val : ℕ) : ZMod q) + (2 : ZMod q)^e * i).val : R) * gridPower q x
  simp_rw [ZMod.natCast_zmod_val, ← hu]
  let shift : ZMod q ≃ ZMod q :=
    ⟨fun x => x-v, fun x => x+v, fun x => by simp, fun x => by simp⟩
  apply Fintype.sum_equiv shift
  intro x
  change _ = (headHistogram L J (x-v+v).val : R) * gridPower q (x-v)
  rw [show x-v+v = x by simp, sub_eq_add_neg, gridPower_add]
  ring

private theorem headerWindow_at (J L e a : ℕ) :
    headerWindow J L e (2^e*a % 3^J) = headArcCount J L e a := by
  rw [headerWindow_cast, headArcCount_cast]
  apply sum_congr rfl
  intro i _
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add]

private theorem headerWindow_le_choose (J L e x : ℕ) (hx : x < 3^J) :
    headerWindow J L e x ≤ L.choose J := by
  let q := 3^J
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  let a := ((↑((headTwo J)⁻¹ ^ e) : ZMod q) * x).val
  have he : 2^e*a % q = x := by
    rw [← ZMod.val_natCast q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    conv_rhs => rw [← ZMod.val_natCast_of_lt hx]
    congr 1
    dsimp only [a]
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ← headTwo_val J,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, one_mul]
  rw [← he, headerWindow_at, headArcCount_filter, ← card_paritySlice L J]
  exact card_filter_le _ _

private def checkArcLower (J L e t : ℕ) : Bool :=
  let q := 3^J
  let ones := packedModulus q / (digitBase-1)
  let guard := digitGuard * ones
  let w := packedArcRaw J L e % packedModulus q
  ((w + guard - t*ones) &&& guard) == guard

private theorem checkArcLower_sound {J L e t : ℕ}
    (hL : L.choose J < digitGuard) (ht : t ≤ digitGuard)
    (h : checkArcLower J L e t = true) :
    t ≤ headArcMinimum J L e := by
  let q := 3^J
  have hq : 0 < q := by dsimp [q]; positivity
  have hsmall x (hx : x < q) : headerWindow J L e x < digitGuard :=
    (headerWindow_le_choose J L e x hx).trans_lt hL
  have hfit : pack q (headerWindow J L e) < packedModulus q := by
    rw [packedModulus,radix_eq_pow]
    apply pack_lt_modulus hq
    intro x hx
    have := hsmall x hx
    have hd : digitGuard + 1 < digitBase := by decide
    omega
  have he := congrArg ZMod.val (packedArc_cast J L e)
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hfit] at he
  have h' : ∀ i < q, t ≤ headerWindow J L e i := by
    apply packed_ge_sound hsmall ht
    simp only [checkArcLower, beq_iff_eq] at h
    rw [he] at h
    simpa only [packedModulus, radix_eq_pow] using h
  apply le_headArcMinimum_iff.mpr
  intro a _
  rw [← headerWindow_at]
  exact h' _ (Nat.mod_lt _ hq)

private structure ArcCase where
  depth : ℕ
  exponent : ℕ
  lower : List ℕ

private def ArcCase.cutoff (c : ArcCase) : ℕ := c.depth+c.lower.length-1

private def ArcCase.numerator (c : ArcCase) : ℕ :=
  2^(c.depth+1) * ∑ n ∈ range c.lower.length, 3^(c.cutoff-(c.depth+n))*c.lower[n]!

private def ArcCase.checked (c : ArcCase) : Bool :=
  decide (5 ≤ c.depth ∧ c.depth ≤ 9 ∧ 0 < c.lower.length ∧
    c.cutoff ≤ 48 ∧ 5*headTruncatedDenominator c.cutoff < 16*c.numerator) &&
    (List.range c.lower.length).all (fun n =>
      decide (c.lower[n]! ≤ digitGuard) && checkArcLower c.depth (c.depth+n) c.exponent c.lower[n]!)

private theorem choose_cap {J L : ℕ} (hj : 5 ≤ J) (hj' : J ≤ 9) (hl : L ≤ 48) :
    L.choose J < digitGuard := by
  have h := Nat.choose_le_choose J hl
  have h' : ∀ j : Fin 10, 5 ≤ j.val → (48 : ℕ).descFactorial j.val / j.val.factorial < digitGuard := by
    decide +kernel
  exact h.trans_lt (Nat.choose_eq_descFactorial_div_factorial 48 J ▸ h' ⟨J,by omega⟩ hj)

private theorem ArcCase.sound (c : ArcCase) (hc : c.checked = true) :
    (5/16 : ℝ) < headArcLimit c.depth c.exponent (2/3) := by
  simp only [ArcCase.checked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨h₀,h₁,h₂,h₃,h₄⟩,hcheck⟩ := hc
  have hb : c.cutoff + 1 - c.depth = c.lower.length := by dsimp [ArcCase.cutoff]; omega
  have H : c.numerator ≤ headTruncatedNumerator c.depth c.exponent c.cutoff := by
    unfold ArcCase.numerator headTruncatedNumerator
    rw [hb]
    apply Nat.mul_le_mul_left _ (sum_le_sum fun n hn => ?_)
    have hn' : n < c.lower.length := mem_range.mp hn
    have hc := hcheck n hn'
    exact Nat.mul_le_mul_left _ (checkArcLower_sound
      (choose_cap h₀ h₁ (by dsimp [ArcCase.cutoff] at h₃ ⊢; omega)) hc.1 hc.2)
  have hD : (0 : ℝ) < headTruncatedDenominator c.cutoff := by unfold headTruncatedDenominator; positivity
  refine lt_of_lt_of_le ?_ (headArcLimit_truncated c.depth c.exponent c.cutoff).1
  rw [lt_div_iff₀ hD, div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℝ) < 16)]
  rw [mul_comm _ (16 : ℝ)]
  exact_mod_cast h₄.trans_le (Nat.mul_le_mul_left _ H)


private def batch5_1 : List ArcCase := [
  ⟨5, 0, [0, 1, 8, 22, 55, 115, 215, 376]⟩,
  ⟨5, 6, [0, 1, 7, 21, 53, 111, 212, 375, 617, 960]⟩,
  ⟨5, 9, [0, 1, 7, 20, 51, 118, 218, 376, 613, 943]⟩,
  ⟨5, 12, [0, 2, 7, 18, 53, 114, 211, 372]⟩,
  ⟨5, 13, [0, 2, 7, 23, 51, 115, 215]⟩,
  ⟨5, 15, [0, 1, 7, 24, 55, 115, 210, 381]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_1_checked : batch5_1.all ArcCase.checked = true := by
  decide +kernel

private def batch5_2 : List ArcCase := [
  ⟨5, 16, [0, 2, 6, 20, 52, 115, 213, 363]⟩,
  ⟨5, 17, [0, 2, 8, 22, 52, 107, 213]⟩,
  ⟨5, 18, [0, 2, 8, 24, 54, 113]⟩,
  ⟨5, 19, [0, 1, 7, 21, 56, 115, 218, 374, 616]⟩,
  ⟨5, 21, [0, 1, 6, 24, 54, 113, 216, 378, 621]⟩,
  ⟨5, 22, [0, 1, 7, 22, 55, 115, 217, 374, 617]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_2_checked : batch5_2.all ArcCase.checked = true := by
  decide +kernel

private def batch5_3 : List ArcCase := [
  ⟨5, 24, [0, 1, 6, 22, 54, 114, 217, 382, 621, 960]⟩,
  ⟨5, 26, [0, 2, 7, 19, 53, 111, 213, 374]⟩,
  ⟨5, 27, [0, 2, 7, 21, 54, 115, 215]⟩,
  ⟨5, 33, [0, 2, 5, 19, 51, 109, 210, 381, 619]⟩,
  ⟨5, 34, [0, 2, 6, 16, 51, 111, 213, 368, 621]⟩,
  ⟨5, 36, [0, 1, 6, 22, 53, 111, 215, 373, 618, 948, 1461, 2112]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_3_checked : batch5_3.all ArcCase.checked = true := by
  decide +kernel

private def batch5_4 : List ArcCase := [
  ⟨5, 39, [0, 1, 7, 20, 51, 112, 209, 373, 620, 966, 1456]⟩,
  ⟨5, 40, [0, 1, 7, 22, 50, 114, 215, 368, 619]⟩,
  ⟨5, 41, [0, 1, 8, 22, 52, 108, 219, 380]⟩,
  ⟨5, 42, [0, 1, 6, 23, 55, 116, 211, 378, 617]⟩,
  ⟨5, 43, [0, 2, 6, 21, 56, 116, 212]⟩,
  ⟨5, 44, [0, 1, 8, 21, 53, 115, 212, 367]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_4_checked : batch5_4.all ArcCase.checked = true := by
  decide +kernel

private def batch5_5 : List ArcCase := [
  ⟨5, 45, [0, 2, 8, 23, 53, 113, 215]⟩,
  ⟨5, 47, [0, 1, 6, 22, 52, 110, 215, 373, 616, 963, 1447, 2096, 3014]⟩,
  ⟨5, 48, [0, 1, 5, 24, 56, 115, 215, 377, 622, 966, 1453]⟩,
  ⟨5, 53, [0, 2, 7, 20, 52, 111, 213]⟩,
  ⟨5, 54, [0, 1, 8, 22, 55, 116, 215, 374]⟩,
  ⟨5, 59, [0, 2, 6, 22, 51, 112, 218, 374]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_5_checked : batch5_5.all ArcCase.checked = true := by
  decide +kernel

private def batch5_6 : List ArcCase := [
  ⟨5, 60, [0, 1, 6, 23, 54, 114, 213, 379, 620, 960]⟩,
  ⟨5, 63, [0, 2, 8, 22, 51, 115, 218]⟩,
  ⟨5, 64, [0, 2, 6, 21, 51, 110, 220, 377]⟩,
  ⟨5, 66, [0, 2, 7, 20, 56, 113, 211]⟩,
  ⟨5, 67, [0, 1, 8, 22, 52, 118, 216, 370]⟩,
  ⟨5, 68, [0, 1, 6, 23, 51, 107, 220, 379, 613, 963, 1461]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_6_checked : batch5_6.all ArcCase.checked = true := by
  decide +kernel

private def batch5_7 : List ArcCase := [
  ⟨5, 69, [0, 2, 7, 23, 57, 115, 210]⟩,
  ⟨5, 70, [0, 2, 6, 23, 52, 116, 213]⟩,
  ⟨5, 71, [0, 2, 8, 22, 55, 110, 218]⟩,
  ⟨5, 72, [0, 2, 7, 23, 53, 117, 214]⟩,
  ⟨5, 75, [0, 2, 7, 23, 54, 113, 212]⟩,
  ⟨5, 78, [0, 2, 6, 21, 52, 115, 216, 381]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_7_checked : batch5_7.all ArcCase.checked = true := by
  decide +kernel

private def batch5_8 : List ArcCase := [
  ⟨5, 79, [0, 1, 8, 22, 54, 112, 215, 375]⟩,
  ⟨5, 80, [0, 2, 6, 23, 55, 114, 216]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch5_8_checked : batch5_8.all ArcCase.checked = true := by
  decide +kernel

private def batch6_1 : List ArcCase := [
  ⟨6, 5, [0, 1, 9, 30, 84, 199, 419, 801, 1442]⟩,
  ⟨6, 7, [0, 2, 8, 31, 92, 210, 428, 818]⟩,
  ⟨6, 8, [0, 1, 8, 33, 90, 216, 437, 814]⟩,
  ⟨6, 10, [0, 2, 9, 32, 86, 218, 442]⟩,
  ⟨6, 11, [0, 1, 8, 33, 87, 202, 439, 826, 1447]⟩,
  ⟨6, 14, [0, 1, 12, 35, 93, 214, 441]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_1_checked : batch6_1.all ArcCase.checked = true := by
  decide +kernel

private def batch6_2 : List ArcCase := [
  ⟨6, 20, [0, 1, 11, 32, 94, 218, 443]⟩,
  ⟨6, 23, [0, 1, 7, 32, 93, 218, 441, 830, 1467]⟩,
  ⟨6, 25, [0, 1, 7, 32, 88, 212, 436, 830, 1467]⟩,
  ⟨6, 28, [0, 1, 9, 31, 90, 210, 437, 822]⟩,
  ⟨6, 30, [0, 1, 7, 35, 91, 207, 436, 823]⟩,
  ⟨6, 31, [0, 1, 8, 33, 92, 212, 440, 827]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_2_checked : batch6_2.all ArcCase.checked = true := by
  decide +kernel

private def batch6_3 : List ArcCase := [
  ⟨6, 32, [0, 1, 7, 32, 93, 214, 438, 827, 1459]⟩,
  ⟨6, 35, [0, 2, 10, 31, 79, 206, 424, 811]⟩,
  ⟨6, 37, [0, 1, 6, 33, 89, 208, 438, 827, 1462]⟩,
  ⟨6, 38, [0, 2, 7, 26, 88, 208, 435, 820, 1453]⟩,
  ⟨6, 46, [0, 1, 11, 36, 92, 218, 444]⟩,
  ⟨6, 49, [0, 1, 8, 33, 94, 216, 439, 834]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_3_checked : batch6_3.all ArcCase.checked = true := by
  decide +kernel

private def batch6_4 : List ArcCase := [
  ⟨6, 50, [0, 1, 8, 30, 91, 214, 439, 825, 1465]⟩,
  ⟨6, 51, [0, 1, 10, 34, 95, 215, 444]⟩,
  ⟨6, 52, [0, 1, 7, 35, 90, 213, 442, 837]⟩,
  ⟨6, 55, [0, 1, 5, 31, 91, 216, 443, 832, 1468, 2450]⟩,
  ⟨6, 56, [0, 2, 6, 23, 84, 204, 438, 827, 1459, 2448]⟩,
  ⟨6, 57, [0, 1, 9, 31, 89, 209, 437, 827]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_4_checked : batch6_4.all ArcCase.checked = true := by
  decide +kernel

private def batch6_5 : List ArcCase := [
  ⟨6, 58, [0, 1, 9, 32, 89, 215, 439, 833]⟩,
  ⟨6, 61, [0, 2, 8, 29, 92, 213, 433, 825]⟩,
  ⟨6, 62, [0, 1, 8, 31, 83, 209, 433, 812, 1462]⟩,
  ⟨6, 65, [0, 2, 10, 34, 93, 207, 437]⟩,
  ⟨6, 73, [0, 0, 7, 36, 95, 216, 438, 832, 1467]⟩,
  ⟨6, 76, [0, 0, 10, 35, 95, 214, 439, 830]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_5_checked : batch6_5.all ArcCase.checked = true := by
  decide +kernel

private def batch6_6 : List ArcCase := [
  ⟨6, 77, [0, 0, 7, 37, 96, 218, 445, 827, 1463]⟩,
  ⟨6, 82, [0, 1, 6, 36, 97, 214, 437, 818]⟩,
  ⟨6, 84, [0, 1, 7, 28, 77, 213, 435, 819, 1451, 2429, 3929]⟩,
  ⟨6, 85, [0, 1, 7, 31, 85, 207, 437, 820, 1450]⟩,
  ⟨6, 86, [0, 2, 9, 31, 89, 206, 433]⟩,
  ⟨6, 88, [0, 1, 8, 35, 96, 212, 430, 818]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_6_checked : batch6_6.all ArcCase.checked = true := by
  decide +kernel

private def batch6_7 : List ArcCase := [
  ⟨6, 89, [0, 1, 7, 32, 94, 219, 434, 813, 1441]⟩,
  ⟨6, 91, [0, 1, 7, 35, 90, 213, 441, 823]⟩,
  ⟨6, 92, [0, 1, 7, 24, 90, 208, 432, 825, 1447, 2437, 3883]⟩,
  ⟨6, 95, [0, 0, 9, 34, 92, 217, 441, 827, 1451]⟩,
  ⟨6, 101, [0, 0, 10, 36, 95, 215, 440, 823]⟩,
  ⟨6, 104, [0, 1, 9, 33, 95, 214, 439, 830]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_7_checked : batch6_7.all ArcCase.checked = true := by
  decide +kernel

private def batch6_8 : List ArcCase := [
  ⟨6, 106, [0, 1, 7, 28, 93, 213, 437, 826, 1463]⟩,
  ⟨6, 109, [0, 0, 10, 32, 91, 208, 436, 822, 1455]⟩,
  ⟨6, 111, [0, 2, 9, 33, 92, 209, 431]⟩,
  ⟨6, 112, [0, 0, 9, 35, 96, 212, 441, 826, 1465]⟩,
  ⟨6, 113, [0, 1, 8, 34, 93, 218, 439, 824]⟩,
  ⟨6, 116, [0, 2, 9, 35, 85, 201, 420]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_8_checked : batch6_8.all ArcCase.checked = true := by
  decide +kernel

private def batch6_9 : List ArcCase := [
  ⟨6, 118, [0, 1, 5, 35, 89, 205, 433, 825, 1462, 2435]⟩,
  ⟨6, 119, [0, 2, 7, 24, 92, 210, 429, 825, 1455]⟩,
  ⟨6, 127, [0, 0, 10, 34, 90, 215, 442, 834]⟩,
  ⟨6, 130, [0, 2, 9, 33, 98, 218, 444]⟩,
  ⟨6, 131, [0, 2, 9, 33, 88, 217, 440]⟩,
  ⟨6, 132, [0, 2, 8, 35, 95, 216, 445]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_9_checked : batch6_9.all ArcCase.checked = true := by
  decide +kernel

private def batch6_10 : List ArcCase := [
  ⟨6, 133, [0, 1, 10, 34, 89, 212, 439, 836]⟩,
  ⟨6, 136, [0, 1, 7, 34, 94, 213, 438, 828]⟩,
  ⟨6, 138, [0, 2, 8, 27, 84, 215, 435, 828]⟩,
  ⟨6, 139, [0, 2, 10, 33, 87, 211, 444]⟩,
  ⟨6, 142, [0, 1, 8, 36, 96, 213, 437, 817]⟩,
  ⟨6, 143, [0, 1, 7, 28, 96, 217, 435, 826, 1447]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_10_checked : batch6_10.all ArcCase.checked = true := by
  decide +kernel

private def batch6_11 : List ArcCase := [
  ⟨6, 146, [0, 1, 11, 35, 89, 202, 436]⟩,
  ⟨6, 154, [0, 1, 8, 32, 93, 213, 439, 836]⟩,
  ⟨6, 155, [0, 1, 7, 30, 88, 208, 439, 818, 1469]⟩,
  ⟨6, 157, [0, 0, 9, 35, 95, 218, 442, 827]⟩,
  ⟨6, 163, [0, 0, 10, 30, 96, 220, 436, 818, 1452]⟩,
  ⟨6, 165, [0, 1, 7, 27, 91, 207, 439, 833, 1449, 2424]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_11_checked : batch6_11.all ArcCase.checked = true := by
  decide +kernel

private def batch6_12 : List ArcCase := [
  ⟨6, 167, [0, 1, 7, 33, 86, 208, 434, 821, 1463]⟩,
  ⟨6, 169, [0, 1, 6, 30, 90, 207, 435, 824, 1460, 2433]⟩,
  ⟨6, 170, [0, 2, 9, 29, 88, 214, 433, 825]⟩,
  ⟨6, 172, [0, 1, 7, 30, 93, 219, 446, 828, 1458]⟩,
  ⟨6, 176, [0, 1, 8, 33, 94, 214, 441, 824]⟩,
  ⟨6, 182, [0, 1, 8, 35, 90, 209, 442, 824]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_12_checked : batch6_12.all ArcCase.checked = true := by
  decide +kernel

private def batch6_13 : List ArcCase := [
  ⟨6, 185, [0, 0, 8, 35, 95, 218, 443, 835, 1465]⟩,
  ⟨6, 187, [0, 2, 8, 31, 89, 213, 442, 827]⟩,
  ⟨6, 190, [0, 0, 10, 33, 90, 210, 436, 820, 1461]⟩,
  ⟨6, 191, [0, 1, 7, 32, 82, 201, 428, 813, 1436, 2434]⟩,
  ⟨6, 192, [0, 1, 8, 35, 92, 208, 432, 820]⟩,
  ⟨6, 193, [0, 1, 8, 33, 95, 213, 440, 827]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_13_checked : batch6_13.all ArcCase.checked = true := by
  decide +kernel

private def batch6_14 : List ArcCase := [
  ⟨6, 194, [0, 2, 9, 33, 92, 221, 441]⟩,
  ⟨6, 197, [0, 1, 10, 32, 82, 208, 428, 809]⟩,
  ⟨6, 199, [0, 1, 9, 32, 86, 208, 436, 824]⟩,
  ⟨6, 200, [0, 2, 8, 30, 84, 202, 436, 824]⟩,
  ⟨6, 208, [0, 0, 8, 34, 89, 213, 440, 829, 1457, 2433]⟩,
  ⟨6, 211, [0, 1, 7, 36, 95, 215, 438, 827]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_14_checked : batch6_14.all ArcCase.checked = true := by
  decide +kernel

private def batch6_15 : List ArcCase := [
  ⟨6, 212, [0, 2, 8, 29, 96, 219, 442, 827]⟩,
  ⟨6, 213, [0, 1, 10, 34, 90, 218, 445, 834]⟩,
  ⟨6, 214, [0, 1, 8, 35, 91, 218, 443, 833]⟩,
  ⟨6, 217, [0, 1, 8, 33, 91, 210, 435, 831]⟩,
  ⟨6, 218, [0, 1, 8, 31, 86, 203, 423, 812, 1459]⟩,
  ⟨6, 219, [0, 2, 8, 30, 94, 213, 435, 821]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_15_checked : batch6_15.all ArcCase.checked = true := by
  decide +kernel

private def batch6_16 : List ArcCase := [
  ⟨6, 220, [0, 1, 9, 33, 91, 217, 438, 828]⟩,
  ⟨6, 223, [0, 1, 5, 30, 92, 209, 428, 825, 1456, 2431, 3929]⟩,
  ⟨6, 227, [0, 2, 9, 37, 89, 202, 420]⟩,
  ⟨6, 235, [0, 1, 12, 36, 93, 217, 444]⟩,
  ⟨6, 236, [0, 0, 8, 37, 95, 209, 437, 832, 1465]⟩,
  ⟨6, 238, [0, 1, 7, 33, 94, 217, 442, 832]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_16_checked : batch6_16.all ArcCase.checked = true := by
  decide +kernel

private def batch6_17 : List ArcCase := [
  ⟨6, 239, [0, 1, 7, 29, 93, 217, 444, 825, 1456]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch6_17_checked : batch6_17.all ArcCase.checked = true := by
  decide +kernel

private def batch7_1 : List ArcCase := [
  ⟨7, 1, [0, 0, 6, 40, 144, 366, 818, 1679, 3167, 5653]⟩,
  ⟨7, 29, [0, 1, 12, 44, 136, 366, 808, 1637]⟩,
  ⟨7, 74, [0, 0, 8, 42, 140, 367, 821, 1662, 3138]⟩,
  ⟨7, 83, [0, 2, 8, 32, 141, 356, 793, 1657, 3132]⟩,
  ⟨7, 110, [0, 0, 8, 46, 151, 364, 822, 1663, 3151]⟩,
  ⟨7, 137, [0, 2, 9, 36, 145, 364, 824, 1656]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_1_checked : batch7_1.all ArcCase.checked = true := by
  decide +kernel

private def batch7_2 : List ArcCase := [
  ⟨7, 158, [0, 0, 7, 41, 150, 374, 835, 1677, 3171]⟩,
  ⟨7, 164, [0, 0, 6, 52, 137, 353, 807, 1650, 3133]⟩,
  ⟨7, 166, [0, 0, 13, 45, 147, 367, 828, 1676]⟩,
  ⟨7, 173, [0, 1, 11, 48, 136, 369, 831, 1684]⟩,
  ⟨7, 224, [0, 1, 10, 47, 131, 373, 822, 1637]⟩,
  ⟨7, 244, [0, 0, 12, 45, 150, 375, 825, 1676]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_2_checked : batch7_2.all ArcCase.checked = true := by
  decide +kernel

private def batch7_3 : List ArcCase := [
  ⟨7, 245, [0, 0, 5, 44, 122, 368, 814, 1654, 3170, 5659, 9651]⟩,
  ⟨7, 246, [0, 1, 9, 35, 140, 341, 817, 1659, 3134]⟩,
  ⟨7, 247, [0, 0, 10, 38, 134, 350, 799, 1664, 3153, 5628]⟩,
  ⟨7, 272, [0, 1, 10, 48, 131, 357, 800, 1659]⟩,
  ⟨7, 317, [0, 0, 9, 55, 149, 380, 837, 1678]⟩,
  ⟨7, 326, [0, 1, 11, 42, 139, 359, 805, 1677]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_3_checked : batch7_3.all ArcCase.checked = true := by
  decide +kernel

private def batch7_4 : List ArcCase := [
  ⟨7, 353, [0, 0, 10, 51, 142, 350, 791, 1653]⟩,
  ⟨7, 380, [0, 1, 10, 45, 140, 362, 823, 1647]⟩,
  ⟨7, 401, [0, 0, 9, 53, 149, 370, 828, 1677]⟩,
  ⟨7, 407, [0, 0, 9, 44, 129, 361, 817, 1642, 3123]⟩,
  ⟨7, 409, [0, 1, 10, 45, 143, 368, 826, 1682]⟩,
  ⟨7, 416, [0, 1, 8, 39, 138, 368, 827, 1676, 3154]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_4_checked : batch7_4.all ArcCase.checked = true := by
  decide +kernel

private def batch7_5 : List ArcCase := [
  ⟨7, 467, [0, 1, 8, 38, 129, 353, 827, 1645, 3124]⟩,
  ⟨7, 487, [0, 1, 8, 52, 144, 377, 829, 1680]⟩,
  ⟨7, 488, [0, 1, 7, 27, 147, 350, 824, 1663, 3144, 5642]⟩,
  ⟨7, 489, [0, 1, 8, 39, 117, 366, 798, 1669, 3153, 5623]⟩,
  ⟨7, 490, [0, 1, 8, 43, 128, 347, 797, 1629, 3162]⟩,
  ⟨7, 515, [0, 0, 14, 49, 145, 360, 795, 1659]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_5_checked : batch7_5.all ArcCase.checked = true := by
  decide +kernel

private def batch7_6 : List ArcCase := [
  ⟨7, 560, [0, 1, 10, 42, 149, 372, 826, 1673]⟩,
  ⟨7, 569, [0, 1, 7, 37, 143, 362, 826, 1657, 3120]⟩,
  ⟨7, 596, [0, 1, 10, 44, 145, 354, 800, 1662]⟩,
  ⟨7, 623, [0, 1, 7, 41, 145, 367, 811, 1636, 3129]⟩,
  ⟨7, 644, [0, 1, 10, 41, 150, 375, 825, 1672]⟩,
  ⟨7, 650, [0, 1, 9, 46, 129, 364, 814, 1658, 3156]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_6_checked : batch7_6.all ArcCase.checked = true := by
  decide +kernel

private def batch7_7 : List ArcCase := [
  ⟨7, 652, [0, 1, 11, 48, 149, 365, 824, 1681]⟩,
  ⟨7, 659, [0, 1, 9, 37, 151, 376, 827, 1673]⟩,
  ⟨7, 710, [0, 1, 8, 40, 154, 368, 829, 1642, 3169]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch7_7_checked : batch7_7.all ArcCase.checked = true := by
  decide +kernel

private def batch8_1 : List ArcCase := [
  ⟨8, 3, [0, 1, 8, 41, 156, 493, 1323, 3054, 6319, 11996, 21722, 37582]⟩,
  ⟨8, 4, [0, 0, 7, 42, 164, 505, 1324, 3007, 6234, 11981, 21666, 37582, 62701, 101373, 159400, 244633, 366971, 539874, 779952, 1107993, 1552531, 2143629, 2922312]⟩,
  ⟨8, 731, [0, 1, 7, 33, 213, 558, 1442, 3166, 6339, 12016]⟩,
  ⟨8, 732, [0, 1, 9, 51, 166, 583, 1391, 3127, 6382, 12048]⟩,
  ⟨8, 733, [0, 1, 9, 58, 182, 560, 1381, 3046, 6302]⟩,
  ⟨8, 1460, [0, 0, 6, 58, 169, 600, 1419, 3111, 6281, 11992]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch8_1_checked : batch8_1.all ArcCase.checked = true := by
  decide +kernel

private def batch8_2 : List ArcCase := [
  ⟨8, 1461, [0, 1, 11, 45, 199, 534, 1436, 3096, 6313]⟩,
  ⟨8, 1462, [0, 0, 12, 50, 191, 542, 1370, 3114, 6268]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch8_2_checked : batch8_2.all ArcCase.checked = true := by
  decide +kernel

private def batch9_1 : List ArcCase := [
  ⟨9, 2, [0, 0, 6, 41, 200, 767, 2268, 5482, 11891, 24031, 45923, 83688, 146725, 248227]⟩,
  ⟨9, 2189, [0, 0, 7, 73, 225, 934, 2327, 5592, 12025, 24158]⟩,
  ⟨9, 4376, [0, 1, 7, 41, 294, 828, 2410, 5583, 11927, 24116]⟩
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 1000000 in
private theorem batch9_1_checked : batch9_1.all ArcCase.checked = true := by
  decide +kernel

private def certifiedBatches : List {b : List ArcCase // b.all ArcCase.checked = true} := [
  ⟨batch5_1, batch5_1_checked⟩,
  ⟨batch5_2, batch5_2_checked⟩,
  ⟨batch5_3, batch5_3_checked⟩,
  ⟨batch5_4, batch5_4_checked⟩,
  ⟨batch5_5, batch5_5_checked⟩,
  ⟨batch5_6, batch5_6_checked⟩,
  ⟨batch5_7, batch5_7_checked⟩,
  ⟨batch5_8, batch5_8_checked⟩,
  ⟨batch6_1, batch6_1_checked⟩,
  ⟨batch6_2, batch6_2_checked⟩,
  ⟨batch6_3, batch6_3_checked⟩,
  ⟨batch6_4, batch6_4_checked⟩,
  ⟨batch6_5, batch6_5_checked⟩,
  ⟨batch6_6, batch6_6_checked⟩,
  ⟨batch6_7, batch6_7_checked⟩,
  ⟨batch6_8, batch6_8_checked⟩,
  ⟨batch6_9, batch6_9_checked⟩,
  ⟨batch6_10, batch6_10_checked⟩,
  ⟨batch6_11, batch6_11_checked⟩,
  ⟨batch6_12, batch6_12_checked⟩,
  ⟨batch6_13, batch6_13_checked⟩,
  ⟨batch6_14, batch6_14_checked⟩,
  ⟨batch6_15, batch6_15_checked⟩,
  ⟨batch6_16, batch6_16_checked⟩,
  ⟨batch6_17, batch6_17_checked⟩,
  ⟨batch7_1, batch7_1_checked⟩,
  ⟨batch7_2, batch7_2_checked⟩,
  ⟨batch7_3, batch7_3_checked⟩,
  ⟨batch7_4, batch7_4_checked⟩,
  ⟨batch7_5, batch7_5_checked⟩,
  ⟨batch7_6, batch7_6_checked⟩,
  ⟨batch7_7, batch7_7_checked⟩,
  ⟨batch8_1, batch8_1_checked⟩,
  ⟨batch8_2, batch8_2_checked⟩,
  ⟨batch9_1, batch9_1_checked⟩
]

private def unresolved5 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 20, 23, 25, 28, 29, 30, 31, 32, 35, 37, 38, 46, 49, 50, 51, 52, 55, 56, 57, 58, 61, 62, 65, 73, 74, 76, 77]

private def unresolved6 : List ℕ := [1, 2, 3, 4, 29, 74, 83, 110, 137, 158, 164, 166, 173, 224]

private def unresolved7 : List ℕ := [2, 3, 4]

private def unresolved8 : List ℕ := [2]

private def certifiedCases : List ArcCase := certifiedBatches.flatMap Subtype.val

private theorem certifiedCase_sound {c : ArcCase} (hc : c ∈ certifiedCases) :
    (5/16 : ℝ) < headArcLimit c.depth c.exponent (2/3) := by
  obtain ⟨b, _, hcb⟩ := List.mem_flatMap.mp hc
  exact c.sound (List.all_eq_true.mp b.property c hcb)

private def liftCases (p : ℕ) (es : List ℕ) : List ℕ :=
  es.flatMap fun e => [e,e+p,e+2*p]

private theorem mem_liftCases {p e : ℕ} (hp : 0 < p) (he : e < 3*p)
    {es : List ℕ} (h : e%p ∈ es) : e ∈ liftCases p es := by
  refine List.mem_flatMap.mpr ⟨e%p,h,?_⟩
  have hd := Nat.mod_add_div e p
  have h3 : e/p < 3 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    simpa [mul_comm] using he
  have h₀ : 0 ≤ e/p := Nat.zero_le _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases (show e/p = 0 ∨ e/p = 1 ∨ e/p = 2 by omega) with h | h | h
  · exact Or.inl (by simpa only [h,mul_zero,add_zero] using hd.symm)
  · exact Or.inr (Or.inl (by simpa only [h,mul_one] using hd.symm))
  · exact Or.inr (Or.inr (by simpa only [h,mul_comm p 2] using hd.symm))

private def exponentTest (J e : ℕ) : Bool :=
  certifiedCases.any fun c => c.depth == J && c.exponent == e

private def stageCheck (J : ℕ) (es misses : List ℕ) : Bool :=
  es.all fun e => exponentTest J e || misses.contains e

private theorem stageCheck_sound {J e : ℕ} {es misses : List ℕ}
    (h : stageCheck J es misses = true) (he : e ∈ es) :
    (∃ c ∈ certifiedCases, c.depth = J ∧ c.exponent = e) ∨ e ∈ misses := by
  have hh := List.all_eq_true.mp h e he
  simpa only [Bool.or_eq_true, exponentTest, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] using hh

private theorem stage5 : stageCheck 5 (List.range 81) unresolved5 = true := by decide +kernel
private theorem stage6 : stageCheck 6 (liftCases 81 unresolved5) unresolved6 = true := by decide +kernel
private theorem stage7 : stageCheck 7 (liftCases 243 unresolved6) unresolved7 = true := by decide +kernel
private theorem stage8 : stageCheck 8 (liftCases 729 unresolved7) unresolved8 = true := by decide +kernel
private theorem stage9 : stageCheck 9 (liftCases 2187 unresolved8) [] = true := by decide +kernel

private theorem of_stageCase {J e : ℕ}
    (h : ∃ c ∈ certifiedCases, c.depth = J ∧ c.exponent = e % 3^(J-1)) :
    (5/16 : ℝ) < headArcLimit J e (2/3) := by
  obtain ⟨c,hc,rfl,hce⟩ := h
  have hs := certifiedCase_sound hc
  rw [hce] at hs
  simpa only [headArcLimit, headArcMinimum_mod_halfPeriod] using hs

/-- The five certified depths cover every horizon class, with strict margin. -/
theorem firstParity_arc_certificate (e : ℕ) :
    ∃ J, 5 ≤ J ∧ J ≤ 9 ∧ (5/16 : ℝ) < headArcLimit J e (2/3) := by
  have h₅ : e%81 < 81 := Nat.mod_lt _ (by decide)
  have h₆ : e%243 < 3*81 := Nat.mod_lt _ (by decide)
  have h₇ : e%729 < 3*243 := Nat.mod_lt _ (by decide)
  have h₈ : e%2187 < 3*729 := Nat.mod_lt _ (by decide)
  have h₉ : e%6561 < 3*2187 := Nat.mod_lt _ (by decide)
  rcases stageCheck_sound stage5 (List.mem_range.mpr h₅) with h | h
  · exact ⟨5,by decide,by decide,of_stageCase h⟩
  rcases stageCheck_sound stage6 (mem_liftCases (by decide) h₆ (by
    rw [Nat.mod_mod_of_dvd _ (by decide : 81 ∣ 243)]; exact h)) with h | h
  · exact ⟨6,by decide,by decide,of_stageCase h⟩
  rcases stageCheck_sound stage7 (mem_liftCases (by decide) h₇ (by
    rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729)]; exact h)) with h | h
  · exact ⟨7,by decide,by decide,of_stageCase h⟩
  rcases stageCheck_sound stage8 (mem_liftCases (by decide) h₈ (by
    rw [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 2187)]; exact h)) with h | h
  · exact ⟨8,by decide,by decide,of_stageCase h⟩
  rcases stageCheck_sound stage9 (mem_liftCases (by decide) h₉ (by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2187 ∣ 6561)]; exact h)) with h | h
  · exact ⟨9,by decide,by decide,of_stageCase h⟩
  · exact (List.not_mem_nil h).elim

open Filter Topology

private theorem eventually_endpoints_of_certificate (X : ℕ → ℝ)
    (h₀ : ∀ m, 0 ≤ X m) (h₁ : ∀ m, X m ≤ 1)
    (hArc : ∀ J e (f : Filter ℕ) [NeBot f], f ≤ atTop →
      (∀ᶠ m in f, (m+1)%headPeriod J = e%headPeriod J) →
        headArcLimit J e (2/3) ≤ liminf X f ∧ liminf X f ≤ limsup X f ∧
          limsup X f ≤ 1-headArcLimit J e (2/3)) :
    ∀ᶠ m in atTop, (5/16 : ℝ) ≤ X m ∧ X m ≤ 11/16 := by
  let P := headPeriod 9
  have hP : 0 < P := by dsimp [P,headPeriod]; positivity
  have hEach : ∀ᶠ m in atTop, ∀ e ∈ range P, (m+1)%P = e →
      (5/16 : ℝ) ≤ X m ∧ X m ≤ 11/16 := by
    rw [eventually_all_finset]
    intro e he
    let S : Set ℕ := {m | (m+1)%P = e}
    let f := atTop ⊓ 𝓟 S
    apply (eventually_inf_principal (f := atTop) (s := S)).mp
    change ∀ᶠ m in f, (5/16 : ℝ) ≤ X m ∧ X m ≤ 11/16
    by_cases hn : NeBot f
    · have : NeBot f := hn
      obtain ⟨J,_,hj,hc⟩ := firstParity_arc_certificate e
      have hd : headPeriod J ∣ P := by
        unfold P headPeriod
        exact Nat.mul_dvd_mul_left _ (pow_dvd_pow (3 : ℕ) (by omega))
      have hfilter : f ≤ 𝓟 S := inf_le_right
      have hclass : ∀ᶠ m in f, m ∈ S := hfilter (mem_principal_self S)
      have hmod : ∀ᶠ m in f, (m+1)%headPeriod J = e%headPeriod J := by
        filter_upwards [hclass] with m hm
        change (m+1)%P = e at hm
        simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (fun n => n % headPeriod J) hm
      have h := hArc J e f inf_le_left hmod
      have hlo := eventually_lt_of_lt_liminf (hc.trans_le h.1)
        ⟨0,eventually_map.mpr (Eventually.of_forall h₀)⟩
      have hhi := eventually_lt_of_limsup_lt
        (h.2.2.trans_lt (show 1-headArcLimit J e (2/3) < 11/16 by linarith))
        ⟨1,eventually_map.mpr (Eventually.of_forall h₁)⟩
      exact (hlo.and hhi).mono fun _ hw => ⟨hw.1.le,hw.2.le⟩
    · simp [not_neBot.mp hn]
  filter_upwards [hEach] with m hm
  exact hm _ (mem_range.mpr (Nat.mod_lt _ hP)) rfl

/-- At density two-thirds, every sufficiently large exact-weight horizon
has odd-endpoint proportion in `[5/16, 11/16]`, for both signs. -/
theorem firstParity_five_sixteenths_exact {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ)
    {k : ℕ → ℕ} (hk : Tendsto (fun m : ℕ => (k m : ℝ)/m) atTop (𝓝 (2/3))) :
    ∀ᶠ m in atTop, (5/16 : ℝ) ≤ exactParityMass σ hσ true m (k m) ∧
      exactParityMass σ hσ true m (k m) ≤ 11/16 :=
  eventually_endpoints_of_certificate _ (fun m => exactParityMass_nonneg σ hσ true m (k m))
    (fun m => exactParityMass_le_one σ hσ true m (k m)) (fun J e _ _ hf he =>
      exact_headArc_limiting_enclosure hs hσ (by norm_num) (by norm_num) (exactWeight_eventually_le (by norm_num) hk) hk J e hf he)

/-- At density two-thirds, every sufficiently large upper-weight horizon
has odd-endpoint proportion in `[5/16, 11/16]`, for both signs. -/
theorem firstParity_five_sixteenths_upper {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (hσ : Odd σ) :
    ∀ᶠ m in atTop, (5/16 : ℝ) ≤ upperParityMass σ hσ true (2/3) m ∧
      upperParityMass σ hσ true (2/3) m ≤ 11/16 :=
  eventually_endpoints_of_certificate _ (upperParityMass_nonneg σ hσ true (2/3))
    (upperParityMass_le_one σ hσ true (by norm_num)) (fun J e _ _ hf he =>
      upper_headArc_limiting_enclosure hs hσ (by norm_num) (by norm_num) J e hf he)

theorem firstParity_tail_numerators :
    headTailNumerator 8 48 = 127405186371 ∧ headTailNumerator 9 48 = 1179286470979 := by
  simp only [headTailNumerator, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end Collatz.PrescribedContinuations
