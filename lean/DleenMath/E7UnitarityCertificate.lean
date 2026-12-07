import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! Exact finite certificate in the sl₈ realization. Integer roots are twice the
usual roots. Shift triples below are in units of 1/144. The angular coordinates
use formal independent real parameters as in the source verifier. -/
namespace DleenMath.E7Unitarity
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
structure Z8 where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  deriving DecidableEq, Repr
def Z8.atFin (v : Z8) : Fin 8 → ℤ := ![v.a0, v.a1, v.a2, v.a3, v.a4, v.a5, v.a6, v.a7]
def Z8.ofFn (f : Fin 8 → ℤ) : Z8 := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
def dotI (u v : Z8) : ℤ := u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 + u.a4 * v.a4 + u.a5 * v.a5 + u.a6 * v.a6 + u.a7 * v.a7
def combine (m : ℤ) (x : Z8) (n : ℤ) (y : Z8) : Z8 := ⟨m * x.a0 + n * y.a0, m * x.a1 + n * y.a1, m * x.a2 + n * y.a2, m * x.a3 + n * y.a3, m * x.a4 + n * y.a4, m * x.a5 + n * y.a5, m * x.a6 + n * y.a6, m * x.a7 + n * y.a7⟩

abbrev V (K : Type*) := Fin 8 → K
def dotK {K : Type*} [CommRing K] (u v : V K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7
def coords (z : Z8) : V ℚ := fun i => z.atFin i
def root (a : Z8) : V ℚ := fun i => coords a i / 2
def grade {K : Type*} [Field K] : V K := ![1/4,1/4,1/4,1/4,1/4,1/4,1/4,-7/4]
def shift {K : Type*} [Field K] (x y z : K) : V K := ![0,x,-x,y,-y,z,-z,0]
def γ {K : Type*} [Field K] : V K := ![1,0,0,0,0,0,0,-1]
def reflect {K : Type*} [Field K] (α x : V K) : V K :=
  fun i => x i - dotK α x * α i
def rankOne {K : Type*} [Field K] (α : V K) (c : K) (x : V K) : V K :=
  fun i => (x i + c * reflect α x i) / (1 + c)
def quadForm {K : Type*} [Field K] (M : V K → V K) (x : V K) : K := dotK x (M x)
private theorem dot_scalars {K : Type*} [CommRing K] (x y z : V K) (a b : K) :
    dotK x (fun i => a * y i + b * z i) = a * dotK x y + b * dotK x z := by
  unfold dotK
  ring
private theorem dot_swap {K : Type*} [CommRing K] (x y : V K) : dotK x y = dotK y x := by
  unfold dotK
  ring
theorem rankOne_symmetric {K : Type*} [Field K] (α : V K) (c : K) (x y : V K) :
    dotK x (rankOne α c y) = dotK (rankOne α c x) y := by
  have h (v : V K) : rankOne α c v = fun i =>
      ((1+c) / (1+c)) * v i + (-(c * dotK α v) / (1+c)) * α i := by
    funext i
    simp only [rankOne, reflect, div_eq_mul_inv]
    ring
  rw [dot_swap (rankOne α c x), h, h, dot_scalars, dot_scalars, dot_swap y x,
      dot_swap x α, dot_swap y α]
  ring
theorem isolated_all_real_shifts (x y z : ℝ) :
    dotK γ (fun i => (grade : V ℝ) i + shift x y z i) = 2 ∧
    quadForm (rankOne γ (2 : ℝ)) γ = -2/3 ∧ (-2/3 : ℝ) < 0 := by
  simp [quadForm, rankOne, reflect, dotK, γ, grade, shift]
  norm_num

def pairRoot (i j : Nat) := Z8.ofFn fun k => if k.val = i then 2 else if k.val = j then -2 else 0
def halfRoot (mask : Nat) := Z8.ofFn fun k => if mask.testBit k.val then 1 else -1
def gradeZero := (List.range 7).flatMap fun i => ((List.range 7).filter (i < ·)).map (pairRoot i)
def gradeOne := ((List.range 128).filter fun m =>
  ((List.range 7).filter m.testBit).length == 4).map halfRoot
def gradeTwo := (List.range 7).map fun i => pairRoot i 7
def positive := gradeZero ++ gradeOne ++ gradeTwo
theorem positive_roots_certificate :
    positive.length = 63 ∧ positive.Nodup ∧
    gradeZero.length = 21 ∧ gradeOne.length = 35 ∧ gradeTwo.length = 7 ∧
    (∀ a ∈ positive, dotK (root a) (root a) = 2) ∧
    (∀ a ∈ gradeZero, dotK (root a) grade = 0) ∧
    (∀ a ∈ gradeOne, dotK (root a) grade = 1) ∧
    (∀ a ∈ gradeTwo, dotK (root a) grade = 2) := by decide +kernel

/-- Word order is chronological: first head reflection, then the tail. -/
def weyl : List Z8 → V ℚ → V ℚ
  | [], p => p
  | a :: as, p => weyl as (reflect (root a) p)
def long : List Z8 → V ℚ → V ℚ → V ℚ
  | [], _, v => v
  | a :: as, p, v => long as (reflect (root a) p) (rankOne (root a) (dotK (root a) p) v)
def NonnegativeSteps : List Z8 → V ℚ → Prop
  | [], _ => True
  | a :: as, p => 0 ≤ dotK (root a) p ∧ NonnegativeSteps as (reflect (root a) p)

def param (p : Z8) : V ℚ := fun i => coords p i / 576
private theorem coords_combine (m : ℤ) (x : Z8) (n : ℤ) (y : Z8) (i : Fin 8) :
    coords (combine m x n y) i = (m : ℚ) * coords x i + (n : ℚ) * coords y i := by
  fin_cases i <;> simp [combine, coords, Z8.atFin]
private theorem eval_pair (a p : Z8) :
    dotK (root a) (param p) = (dotI a p : ℚ) / 1152 := by
  simp [dotI,dotK,root,param,coords,Z8.atFin]
  ring
private theorem eval_witness (a v : Z8) :
    dotK (root a) (coords v) = (dotI a v : ℚ) / 2 := by
  simp [dotI,dotK,root,coords,Z8.atFin]
  ring
private theorem dot_coords (a v : Z8) :
    dotK (coords a) (coords v) = (dotI a v : ℚ) := by
  simp [dotI,dotK,coords,Z8.atFin]

def nextP (a p : Z8) (k : ℤ) := combine 1 p (-k) a
def nextV (a v : Z8) (k : ℤ) := combine (4*(288+k)) v (-k * dotI a v) a
private theorem nextP_exact (a p : Z8) (k : ℤ) (hk : dotI a p = 4*k) :
    reflect (root a) (param p) = param (nextP a p k) := by
  funext i
  rw [reflect, eval_pair, hk]
  simp [param, root, nextP, coords_combine]
  ring
private theorem nextV_exact (a p v : Z8) (k : ℤ) (hk : dotI a p = 4*k) (hn : 0 ≤ k) :
    rankOne (root a) (dotK (root a) (param p)) (coords v) =
      fun i => coords (nextV a v k) i / (4*(288+(k : ℚ))) := by
  have hp : (0 : ℚ) ≤ k := by exact_mod_cast hn
  funext i
  rw [eval_pair, hk]
  simp only [rankOne, reflect, eval_witness, root, nextV, coords_combine,
    Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_neg]
  field_simp
  ring

private theorem long_scale (w : List Z8) (p v : V ℚ) (b : ℚ) :
    long w p (fun i => b * v i) = fun i => b * long w p v i := by
  induction w generalizing p v with
  | nil => rfl
  | cons a as ih =>
    simp only [long]
    have h : rankOne (root a) (dotK (root a) p) (fun i => b * v i) =
        fun i => b * rankOne (root a) (dotK (root a) p) v i := by
      funext i
      have hd : dotK (root a) (fun i => b * v i) = b * dotK (root a) v := by
        unfold dotK
        ring
      simp only [rankOne, reflect, hd, div_eq_mul_inv]
      ring
    rw [h, ih]

structure Step where
  a : Z8
  k : ℤ
  deriving DecidableEq
def replay (t : List Step) (p v : Z8) : Option (Z8 × Z8) :=
  match t with
  | [] => some (p,v)
  | ⟨a,k⟩ :: rest =>
    if dotI a p = 4*k ∧ 0 ≤ k then replay rest (nextP a p k) (nextV a v k) else none
theorem replay_sound (t : List Step) (p v q z : Z8) (h : replay t p v = some (q,z)) :
    weyl (t.map Step.a) (param p) = param q ∧ NonnegativeSteps (t.map Step.a) (param p) ∧
    ∃ b : ℚ, 0 < b ∧ long (t.map Step.a) (param p) (coords v) = fun i => b * coords z i := by
  induction t generalizing p v with
  | nil =>
    simp [replay] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl, trivial, 1, by decide, by simp [long]⟩
  | cons s ss ih =>
    obtain ⟨a,k⟩ := s
    simp only [replay] at h
    split at h
    next hk =>
      obtain ⟨hw,hn,b,hb,hm⟩ := ih _ _ h
      have hp : (0 : ℚ) ≤ k := by exact_mod_cast hk.2
      simp only [List.map_cons, weyl, NonnegativeSteps, long, nextP_exact a p k hk.1]
      refine ⟨hw, ⟨?_, hn⟩, (4*(288+(k:ℚ)))⁻¹*b, by positivity, ?_⟩
      · rw [eval_pair, hk.1]
        push_cast
        positivity
      · rw [nextV_exact a p v k hk.1 hk.2]
        simp only [div_eq_inv_mul, long_scale, hm, mul_assoc]
    next => contradiction


structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr, Inhabited
def raw (s : Triple) : Z8 := ⟨144,144+4*s.x,144-4*s.x,144+4*s.y,144-4*s.y,
  144+4*s.z,144-4*s.z,-1008⟩
theorem raw_parameter (s : Triple) : param (raw s) = fun i =>
    grade i + shift ((s.x : ℚ)/144) ((s.y : ℚ)/144) ((s.z : ℚ)/144) i := by
  funext i
  fin_cases i <;> simp [raw,param,coords,Z8.atFin,grade,shift] <;> ring

def march : List Z8 → Z8 → Option Z8
  | [], p => some p
  | a :: as, p =>
    let k := dotI a p / 4
    if dotI a p = 4*k then march as (nextP a p k) else none
private theorem march_sound (w : List Z8) (p q : Z8) (h : march w p = some q) :
    weyl w (param p) = param q := by
  induction w generalizing p with
  | nil => simpa [march, weyl] using congrArg (Option.map param) h
  | cons a as ih =>
    simp only [march] at h
    split at h
    next hk => rw [weyl, nextP_exact a p _ hk]; exact ih _ h
    next => contradiction
structure Factor where
  pos : List Z8
  simple : List Z8
  word : List Z8
structure FaceWitness where
  face : Triple
  moves : List Z8
  dom : Z8
  v : Z8
  ks : List ℤ
  coefficients : List ℤ
  deriving DecidableEq
def endCheck (f : Factor) (t : FaceWitness) (r : Option (Z8 × Z8)) : Prop :=
  match r with
  | none => False
  | some (p,z) => (∀ a ∈ f.simple, dotI a p = - dotI a t.dom) ∧ dotI t.v z < 0
instance (f : Factor) (t : FaceWitness) (r : Option (Z8 × Z8)) : Decidable (endCheck f t r) := by
  cases r with
  | none => exact isFalse id
  | some pq => exact instDecidableAnd
def accepted (f : Factor) (t : FaceWitness) : Prop :=
  let path := List.zipWith Step.mk f.word t.ks
  t.moves ⊆ f.simple ∧ march t.moves (raw t.face) = some t.dom ∧
  (∀ a ∈ f.simple, 0 ≤ dotI a t.dom) ∧ path.map Step.a = f.word ∧
  endCheck f t (replay path t.dom t.v)
instance (f : Factor) (t : FaceWitness) : Decidable (accepted f t) := by
  unfold accepted
  infer_instance
def excluded (f : Factor) (t : FaceWitness) : Prop :=
  t.moves ⊆ f.simple ∧ weyl t.moves (param (raw t.face)) = param t.dom ∧
  (∀ a ∈ f.simple, 0 ≤ dotK (root a) (param t.dom)) ∧
  (∀ a ∈ f.simple, dotK (root a) (weyl f.word (param t.dom)) = -dotK (root a) (param t.dom)) ∧
  NonnegativeSteps f.word (param t.dom) ∧
  quadForm (long f.word (param t.dom)) (coords t.v) < 0 ∧
  ¬ ∀ v, 0 ≤ quadForm (long f.word (param t.dom)) v
theorem accepted_excludes (f : Factor) (t : FaceWitness) (h : accepted f t) : excluded f t := by
  obtain ⟨hm,hp,hd,hw,he⟩ := h
  generalize hr : replay (List.zipWith Step.mk f.word t.ks) t.dom t.v = r at he
  cases r with
  | none => exact False.elim he
  | some pq =>
    obtain ⟨p,z⟩ := pq
    obtain ⟨hopp,hneg⟩ := he
    obtain ⟨hw',hn,b,hb,hv⟩ := replay_sound _ _ _ _ _ hr
    rw [hw] at hw' hn hv
    have neg : quadForm (long f.word (param t.dom)) (coords t.v) < 0 := by
      unfold quadForm
      rw [hv]
      have scale (u v : V ℚ) : dotK u (fun i => b*v i) = b*dotK u v := by unfold dotK; ring
      rw [scale, dot_coords]
      exact mul_neg_of_pos_of_neg hb (by exact_mod_cast hneg)
    refine ⟨hm, march_sound _ _ _ hp, ?_, ?_, hn, neg, fun h' => (not_lt_of_ge (h' _)) neg⟩
    · intro a ha
      rw [eval_pair]
      exact div_nonneg (by exact_mod_cast hd a ha) (by decide)
    · intro a ha
      rw [hw', eval_pair, eval_pair, hopp a ha, Int.cast_neg, neg_div]

private def r0 : Z8 := ⟨2, -2, 0, 0, 0, 0, 0, 0⟩
private def r1 : Z8 := ⟨2, 0, -2, 0, 0, 0, 0, 0⟩
private def r2 : Z8 := ⟨2, 0, 0, -2, 0, 0, 0, 0⟩
private def r3 : Z8 := ⟨2, 0, 0, 0, -2, 0, 0, 0⟩
private def r4 : Z8 := ⟨2, 0, 0, 0, 0, -2, 0, 0⟩
private def r5 : Z8 := ⟨2, 0, 0, 0, 0, 0, -2, 0⟩
private def r6 : Z8 := ⟨0, 2, -2, 0, 0, 0, 0, 0⟩
private def r7 : Z8 := ⟨0, 2, 0, -2, 0, 0, 0, 0⟩
private def r8 : Z8 := ⟨0, 2, 0, 0, -2, 0, 0, 0⟩
private def r9 : Z8 := ⟨0, 2, 0, 0, 0, -2, 0, 0⟩
private def r10 : Z8 := ⟨0, 2, 0, 0, 0, 0, -2, 0⟩
private def r11 : Z8 := ⟨0, 0, 2, -2, 0, 0, 0, 0⟩
private def r12 : Z8 := ⟨0, 0, 2, 0, -2, 0, 0, 0⟩
private def r13 : Z8 := ⟨0, 0, 2, 0, 0, -2, 0, 0⟩
private def r14 : Z8 := ⟨0, 0, 2, 0, 0, 0, -2, 0⟩
private def r15 : Z8 := ⟨0, 0, 0, 2, -2, 0, 0, 0⟩
private def r16 : Z8 := ⟨0, 0, 0, 2, 0, -2, 0, 0⟩
private def r17 : Z8 := ⟨0, 0, 0, 2, 0, 0, -2, 0⟩
private def r18 : Z8 := ⟨0, 0, 0, 0, 2, -2, 0, 0⟩
private def r19 : Z8 := ⟨0, 0, 0, 0, 2, 0, -2, 0⟩
private def r20 : Z8 := ⟨0, 0, 0, 0, 0, 2, -2, 0⟩
private def r21 : Z8 := ⟨1, 1, 1, 1, -1, -1, -1, -1⟩
private def r22 : Z8 := ⟨1, 1, 1, -1, 1, -1, -1, -1⟩
private def r23 : Z8 := ⟨1, 1, 1, -1, -1, 1, -1, -1⟩
private def r24 : Z8 := ⟨1, 1, 1, -1, -1, -1, 1, -1⟩
private def r25 : Z8 := ⟨1, 1, -1, 1, 1, -1, -1, -1⟩
private def r26 : Z8 := ⟨1, 1, -1, 1, -1, 1, -1, -1⟩
private def r27 : Z8 := ⟨1, 1, -1, 1, -1, -1, 1, -1⟩
private def r28 : Z8 := ⟨1, 1, -1, -1, 1, 1, -1, -1⟩
private def r29 : Z8 := ⟨1, 1, -1, -1, 1, -1, 1, -1⟩
private def r30 : Z8 := ⟨1, 1, -1, -1, -1, 1, 1, -1⟩
private def r31 : Z8 := ⟨1, -1, 1, 1, 1, -1, -1, -1⟩
private def r32 : Z8 := ⟨1, -1, 1, 1, -1, 1, -1, -1⟩
private def r33 : Z8 := ⟨1, -1, 1, 1, -1, -1, 1, -1⟩
private def r34 : Z8 := ⟨1, -1, 1, -1, 1, 1, -1, -1⟩
private def r35 : Z8 := ⟨1, -1, 1, -1, 1, -1, 1, -1⟩
private def r36 : Z8 := ⟨1, -1, 1, -1, -1, 1, 1, -1⟩
private def r37 : Z8 := ⟨1, -1, -1, 1, 1, 1, -1, -1⟩
private def r38 : Z8 := ⟨1, -1, -1, 1, 1, -1, 1, -1⟩
private def r39 : Z8 := ⟨1, -1, -1, 1, -1, 1, 1, -1⟩
private def r40 : Z8 := ⟨1, -1, -1, -1, 1, 1, 1, -1⟩
private def r41 : Z8 := ⟨-1, 1, 1, 1, 1, -1, -1, -1⟩
private def r42 : Z8 := ⟨-1, 1, 1, 1, -1, 1, -1, -1⟩
private def r43 : Z8 := ⟨-1, 1, 1, 1, -1, -1, 1, -1⟩
private def r44 : Z8 := ⟨-1, 1, 1, -1, 1, 1, -1, -1⟩
private def r45 : Z8 := ⟨-1, 1, 1, -1, 1, -1, 1, -1⟩
private def r46 : Z8 := ⟨-1, 1, 1, -1, -1, 1, 1, -1⟩
private def r47 : Z8 := ⟨-1, 1, -1, 1, 1, 1, -1, -1⟩
private def r48 : Z8 := ⟨-1, 1, -1, 1, 1, -1, 1, -1⟩
private def r49 : Z8 := ⟨-1, 1, -1, 1, -1, 1, 1, -1⟩
private def r50 : Z8 := ⟨-1, 1, -1, -1, 1, 1, 1, -1⟩
private def r51 : Z8 := ⟨-1, -1, 1, 1, 1, 1, -1, -1⟩
private def r52 : Z8 := ⟨-1, -1, 1, 1, 1, -1, 1, -1⟩
private def r53 : Z8 := ⟨-1, -1, 1, 1, -1, 1, 1, -1⟩
private def r54 : Z8 := ⟨-1, -1, 1, -1, 1, 1, 1, -1⟩
private def r55 : Z8 := ⟨-1, -1, -1, 1, 1, 1, 1, -1⟩
private def r56 : Z8 := ⟨2, 0, 0, 0, 0, 0, 0, -2⟩
private def r57 : Z8 := ⟨0, 2, 0, 0, 0, 0, 0, -2⟩
private def r58 : Z8 := ⟨0, 0, 2, 0, 0, 0, 0, -2⟩
private def r59 : Z8 := ⟨0, 0, 0, 2, 0, 0, 0, -2⟩
private def r60 : Z8 := ⟨0, 0, 0, 0, 2, 0, 0, -2⟩
private def r61 : Z8 := ⟨0, 0, 0, 0, 0, 2, 0, -2⟩
private def r62 : Z8 := ⟨0, 0, 0, 0, 0, 0, 2, -2⟩
def factor1 : Factor := ⟨[r56], [r56], [r56]⟩
def factor2 : Factor := ⟨[r56], [r56], [r56]⟩
def factor3 : Factor := ⟨[r56], [r56], [r56]⟩
def factor4 : Factor := ⟨[r29, r56, r32], [r29, r32], [r29, r32, r29]⟩
def factor5 : Factor := ⟨[r4, r61, r62, r37, r23, r56, r55, r46, r38, r24, r20, r5], [r4, r55, r46, r20], [r4, r55, r4, r46, r4, r55, r20, r4, r55, r46, r4, r20]⟩
def f5_0 : FaceWitness := ⟨⟨0, 0, 0⟩, [], ⟨144, 144, 144, 144, 144, 144, 144, -1008⟩, ⟨0, 0, 0, 0, 0, 2, -2, 0⟩, [0, 288, 288, 576, 288, 288, 576, 576, 288, 288, 0, 0], [0, 0, 0, 1]⟩
private theorem check_f5_0 : accepted factor5 f5_0 := by decide +kernel
def f5_1 : FaceWitness := ⟨⟨0, 0, 36⟩, [r4], ⟨288, 144, 144, 144, 144, 144, 0, -1008⟩, ⟨-2, 0, 0, 0, 0, 4, -2, 0⟩, [72, 288, 216, 504, 288, 216, 648, 576, 360, 360, 144, 72], [-1, 0, 0, 1]⟩
private theorem check_f5_1 : accepted factor5 f5_1 := by decide +kernel
def factor6 : Factor := ⟨[r56], [r56], [r56]⟩
def factor7 : Factor := ⟨[r29, r32, r56], [r29, r32], [r29, r32, r29]⟩
def factor8 : Factor := ⟨[r4, r61, r62, r37, r23, r56, r55, r46, r38, r24, r20, r5], [r4, r55, r46, r20], [r4, r55, r4, r46, r4, r55, r20, r4, r55, r46, r4, r20]⟩
def f8_0 : FaceWitness := ⟨⟨0, 0, 0⟩, [], ⟨144, 144, 144, 144, 144, 144, 144, -1008⟩, ⟨0, 0, 0, 0, 0, 2, -2, 0⟩, [0, 288, 288, 576, 288, 288, 576, 576, 288, 288, 0, 0], [0, 0, 0, 1]⟩
private theorem check_f8_0 : accepted factor8 f8_0 := by decide +kernel
def f8_1 : FaceWitness := ⟨⟨0, 0, 36⟩, [r4], ⟨288, 144, 144, 144, 144, 144, 0, -1008⟩, ⟨-2, 0, 0, 0, 0, 4, -2, 0⟩, [72, 288, 216, 504, 288, 216, 648, 576, 360, 360, 144, 72], [-1, 0, 0, 1]⟩
private theorem check_f8_1 : accepted factor8 f8_1 := by decide +kernel
def f8_2 : FaceWitness := ⟨⟨0, 24, 48⟩, [r4], ⟨336, 144, 144, 240, 48, 144, -48, -1008⟩, ⟨-2, 0, 0, 0, 0, 4, -2, 0⟩, [96, 288, 192, 480, 288, 192, 672, 576, 384, 384, 192, 96], [-1, 0, 0, 1]⟩
private theorem check_f8_2 : accepted factor8 f8_2 := by decide +kernel
def f8_3 : FaceWitness := ⟨⟨0, 36, 0⟩, [], ⟨144, 144, 144, 288, 0, 144, 144, -1008⟩, ⟨0, 0, 0, 0, 0, 2, -2, 0⟩, [0, 288, 288, 576, 288, 288, 576, 576, 288, 288, 0, 0], [0, 0, 0, 1]⟩
private theorem check_f8_3 : accepted factor8 f8_3 := by decide +kernel
def f8_4 : FaceWitness := ⟨⟨0, 36, 36⟩, [r4], ⟨288, 144, 144, 288, 0, 144, 0, -1008⟩, ⟨-2, 0, 0, 0, 0, 4, -2, 0⟩, [72, 288, 216, 504, 288, 216, 648, 576, 360, 360, 144, 72], [-1, 0, 0, 1]⟩
private theorem check_f8_4 : accepted factor8 f8_4 := by decide +kernel
def f8_5 : FaceWitness := ⟨⟨0, 48, 24⟩, [r4], ⟨240, 144, 144, 336, -48, 144, 48, -1008⟩, ⟨0, 0, 0, 0, 0, 2, -2, 0⟩, [48, 288, 240, 528, 288, 240, 624, 576, 336, 336, 96, 48], [0, 0, 0, 1]⟩
private theorem check_f8_5 : accepted factor8 f8_5 := by decide +kernel
def factor9 : Factor := ⟨[r20, r33, r56, r32, r29, r28], [r20, r33, r29], [r20, r33, r20, r29, r20, r33]⟩
def f9_0 : FaceWitness := ⟨⟨0, 0, 36⟩, [], ⟨144, 144, 144, 144, 144, 288, 0, -1008⟩, ⟨-15, 17, -17, -17, 17, 25, -25, 15⟩, [144, 360, 216, 576, 360, 216], [5, -16, 1]⟩
private theorem check_f9_0 : accepted factor9 f9_0 := by decide +kernel
def factor10 : Factor := ⟨[r56], [r56], [r56]⟩
def factor11 : Factor := ⟨[r56], [r56], [r56]⟩
def factor12 : Factor := ⟨[r20, r35, r56, r34, r27, r26], [r20, r35, r27], [r20, r35, r20, r27, r20, r35]⟩
def f12_0 : FaceWitness := ⟨⟨0, 0, 36⟩, [], ⟨144, 144, 144, 144, 144, 288, 0, -1008⟩, ⟨-15, 17, -17, 17, -17, 25, -25, 15⟩, [144, 360, 216, 576, 360, 216], [5, -16, 1]⟩
private theorem check_f12_0 : accepted factor12 f12_0 := by decide +kernel
def f12_1 : FaceWitness := ⟨⟨12, -12, 48⟩, [], ⟨144, 192, 96, 96, 192, 336, -48, -1008⟩, ⟨-7, 9, -9, 9, -9, 15, -15, 7⟩, [192, 384, 192, 576, 384, 192], [4, -8, 1]⟩
private theorem check_f12_1 : accepted factor12 f12_1 := by decide +kernel
def f12_2 : FaceWitness := ⟨⟨18, -18, 36⟩, [], ⟨144, 216, 72, 72, 216, 288, 0, -1008⟩, ⟨-15, 17, -17, 17, -17, 25, -25, 15⟩, [144, 360, 216, 576, 360, 216], [5, -16, 1]⟩
private theorem check_f12_2 : accepted factor12 f12_2 := by decide +kernel
def f12_3 : FaceWitness := ⟨⟨24, -24, 24⟩, [], ⟨144, 240, 48, 48, 240, 240, 48, -1008⟩, ⟨-31, 33, -33, 33, -33, 43, -43, 31⟩, [96, 336, 240, 576, 336, 240], [6, -32, 1]⟩
private theorem check_f12_3 : accepted factor12 f12_3 := by decide +kernel
def f12_4 : FaceWitness := ⟨⟨28, -28, 40⟩, [], ⟨144, 256, 32, 32, 256, 304, -16, -1008⟩, ⟨-15, 17, -17, 17, -17, 27, -27, 15⟩, [160, 368, 208, 576, 368, 208], [6, -16, 1]⟩
private theorem check_f12_4 : accepted factor12 f12_4 := by decide +kernel
def f12_5 : FaceWitness := ⟨⟨40, -40, 16⟩, [], ⟨144, 304, -16, -16, 304, 208, 80, -1008⟩, ⟨-127, 129, -129, 129, -129, 159, -159, 127⟩, [64, 320, 256, 576, 320, 256], [16, -128, 1]⟩
private theorem check_f12_5 : accepted factor12 f12_5 := by decide +kernel
def f12_6 : FaceWitness := ⟨⟨42, -42, 60⟩, [], ⟨144, 312, -24, -24, 312, 384, -96, -1008⟩, ⟨-3, 5, -5, 5, -5, 9, -9, 3⟩, [240, 408, 168, 576, 408, 168], [3, -4, 1]⟩
private theorem check_f12_6 : accepted factor12 f12_6 := by decide +kernel
def f12_7 : FaceWitness := ⟨⟨48, -48, 48⟩, [], ⟨144, 336, -48, -48, 336, 336, -48, -1008⟩, ⟨-7, 9, -9, 9, -9, 15, -15, 7⟩, [192, 384, 192, 576, 384, 192], [4, -8, 1]⟩
private theorem check_f12_7 : accepted factor12 f12_7 := by decide +kernel
def f12_8 : FaceWitness := ⟨⟨52, -52, 64⟩, [], ⟨144, 352, -64, -64, 352, 400, -112, -1008⟩, ⟨-3, 5, -5, 5, -5, 9, -9, 3⟩, [256, 416, 160, 576, 416, 160], [3, -4, 1]⟩
private theorem check_f12_8 : accepted factor12 f12_8 := by decide +kernel
def f12_9 : FaceWitness := ⟨⟨60, -60, 24⟩, [], ⟨144, 384, -96, -96, 384, 240, 48, -1008⟩, ⟨-31, 33, -33, 33, -33, 43, -43, 31⟩, [96, 336, 240, 576, 336, 240], [6, -32, 1]⟩
private theorem check_f12_9 : accepted factor12 f12_9 := by decide +kernel
def f12_10 : FaceWitness := ⟨⟨60, -60, 60⟩, [], ⟨144, 384, -96, -96, 384, 384, -96, -1008⟩, ⟨-3, 5, -5, 5, -5, 9, -9, 3⟩, [240, 408, 168, 576, 408, 168], [3, -4, 1]⟩
private theorem check_f12_10 : accepted factor12 f12_10 := by decide +kernel
def f12_11 : FaceWitness := ⟨⟨64, -64, 40⟩, [], ⟨144, 400, -112, -112, 400, 304, -16, -1008⟩, ⟨-15, 17, -17, 17, -17, 27, -27, 15⟩, [160, 368, 208, 576, 368, 208], [6, -16, 1]⟩
private theorem check_f12_11 : accepted factor12 f12_11 := by decide +kernel
def factor13 : Factor := ⟨[r26, r35, r56], [r26, r35], [r26, r35, r26]⟩
def factor14 : Factor := ⟨[r4, r61, r62, r37, r12, r7, r32, r28, r23, r56, r55, r53, r50, r46, r38, r33, r29, r24, r20, r5], [r4, r12, r7, r55, r20], [r4, r12, r7, r55, r4, r12, r7, r55, r4, r12, r7, r55, r20, r4, r55, r12, r7, r55, r4, r20]⟩
def f14_0 : FaceWitness := ⟨⟨0, 0, 36⟩, [r4], ⟨288, 144, 144, 144, 144, 144, 0, -1008⟩, ⟨-2, 0, 0, 0, 0, 4, -2, 0⟩, [72, 0, 0, 288, 216, 288, 288, 504, 288, 216, 216, 216, 648, 576, 360, 360, 360, 360, 144, 72], [-1, 0, 0, 0, 1]⟩
private theorem check_f14_0 : accepted factor14 f14_0 := by decide +kernel
def f14_1 : FaceWitness := ⟨⟨12, -12, 48⟩, [r4, r12], ⟨336, 192, 192, 96, 96, 144, -48, -1008⟩, ⟨-2, 0, 0, 0, 0, 4, -2, 0⟩, [96, 48, 48, 336, 240, 288, 288, 480, 240, 192, 192, 144, 672, 576, 432, 384, 384, 336, 192, 96], [-1, 0, 0, 0, 1]⟩
private theorem check_f14_1 : accepted factor14 f14_1 := by decide +kernel
def f14_2 : FaceWitness := ⟨⟨24, -24, 24⟩, [r4, r12], ⟨240, 240, 240, 48, 48, 144, 48, -1008⟩, ⟨-2, 0, 2, 0, -2, 2, 0, 0⟩, [48, 96, 96, 384, 336, 288, 288, 528, 192, 240, 240, 144, 624, 576, 432, 336, 336, 240, 96, 48], [-1, 1, 0, 0, 0]⟩
private theorem check_f14_2 : accepted factor14 f14_2 := by decide +kernel
def f14_3 : FaceWitness := ⟨⟨28, -28, 40⟩, [r4, r12], ⟨304, 256, 256, 32, 32, 144, -16, -1008⟩, ⟨-2, 0, 2, 0, -2, 2, 0, 0⟩, [80, 112, 112, 400, 320, 288, 288, 496, 176, 208, 208, 96, 656, 576, 480, 368, 368, 256, 160, 80], [-1, 1, 0, 0, 0]⟩
private theorem check_f14_3 : accepted factor14 f14_3 := by decide +kernel
def f14_4 : FaceWitness := ⟨⟨36, -36, 0⟩, [r12], ⟨144, 288, 288, 0, 0, 144, 144, -1008⟩, ⟨52, 0, -128, 0, 128, -50, -2, 0⟩, [0, 144, 144, 432, 432, 288, 288, 576, 144, 288, 288, 144, 576, 576, 432, 288, 288, 144, 0, 0], [26, -64, 0, 0, 1]⟩
private theorem check_f14_4 : accepted factor14 f14_4 := by decide +kernel
def f14_5 : FaceWitness := ⟨⟨40, -40, 16⟩, [r4, r12], ⟨208, 304, 304, -16, -16, 144, 80, -1008⟩, ⟨-2, 0, 4, 0, -4, 2, 0, 0⟩, [32, 160, 160, 448, 416, 288, 288, 544, 128, 256, 256, 96, 608, 576, 480, 320, 320, 160, 64, 32], [-1, 2, 0, 0, 0]⟩
private theorem check_f14_5 : accepted factor14 f14_5 := by decide +kernel
def f14_6 : FaceWitness := ⟨⟨42, -42, 60⟩, [r4, r12], ⟨384, 312, 312, -24, -24, 144, -96, -1008⟩, ⟨-2, 0, 2, 0, -2, 2, 0, 0⟩, [120, 168, 168, 456, 336, 288, 288, 456, 120, 168, 168, 0, 696, 576, 576, 408, 408, 240, 240, 120], [-1, 1, 0, 0, 0]⟩
private theorem check_f14_6 : accepted factor14 f14_6 := by decide +kernel
def f14_7 : FaceWitness := ⟨⟨48, -48, 48⟩, [r4, r12], ⟨336, 336, 336, -48, -48, 144, -48, -1008⟩, ⟨-2, 0, 2, 0, -2, 2, 0, 0⟩, [96, 192, 192, 480, 384, 288, 288, 480, 96, 192, 192, 0, 672, 576, 576, 384, 384, 192, 192, 96], [-1, 1, 0, 0, 0]⟩
private theorem check_f14_7 : accepted factor14 f14_7 := by decide +kernel
def f14_8 : FaceWitness := ⟨⟨52, -52, 64⟩, [r4, r12, r55], ⟨352, 304, 304, -16, -16, 192, -64, -1056⟩, ⟨-2, 0, 2, 0, -2, 2, 0, 0⟩, [80, 160, 160, 448, 368, 288, 288, 496, 128, 208, 208, 48, 704, 624, 576, 416, 416, 256, 208, 128], [-1, 1, 0, 0, 0]⟩
private theorem check_f14_8 : accepted factor14 f14_8 := by decide +kernel
def f14_9 : FaceWitness := ⟨⟨60, -60, 24⟩, [r4, r12], ⟨240, 384, 384, -96, -96, 144, 48, -1008⟩, ⟨-2, 0, 8, 0, -8, 2, 0, 0⟩, [48, 240, 240, 528, 480, 288, 288, 528, 48, 240, 240, 0, 624, 576, 576, 336, 336, 96, 96, 48], [-1, 4, 0, 0, 0]⟩
private theorem check_f14_9 : accepted factor14 f14_9 := by decide +kernel
def f14_10 : FaceWitness := ⟨⟨60, -60, 60⟩, [r4, r12, r55], ⟨312, 312, 312, -24, -24, 216, -24, -1080⟩, ⟨-2, 0, 4, 0, -4, 2, 0, 0⟩, [48, 168, 168, 456, 408, 288, 288, 528, 120, 240, 240, 72, 696, 648, 576, 408, 408, 240, 168, 120], [-1, 2, 0, 0, 0]⟩
private theorem check_f14_10 : accepted factor14 f14_10 := by decide +kernel
def f14_11 : FaceWitness := ⟨⟨64, -64, 40⟩, [r4, r12, r55], ⟨256, 352, 352, -64, -64, 192, 32, -1056⟩, ⟨-2, 0, 4, 0, -4, 2, 0, 0⟩, [32, 208, 208, 496, 464, 288, 288, 544, 80, 256, 256, 48, 656, 624, 576, 368, 368, 160, 112, 80], [-1, 2, 0, 0, 0]⟩
private theorem check_f14_11 : accepted factor14 f14_11 := by decide +kernel
def factor15 : Factor := ⟨[r2, r59, r62, r46, r44, r18, r45, r20, r19, r61, r60, r39, r38, r37, r21, r56, r55, r43, r42, r41, r40, r24, r23, r22, r17, r16, r15, r5, r4, r3], [r2, r46, r18, r20, r55, r15], [r2, r46, r18, r46, r20, r18, r46, r55, r2, r15, r2, r18, r46, r20, r18, r55, r15, r2, r18, r46, r20, r18, r55, r15, r2, r18, r46, r20, r18, r15]⟩
def f15_0 : FaceWitness := ⟨⟨0, 0, 0⟩, [], ⟨144, 144, 144, 144, 144, 144, 144, -1008⟩, ⟨-2, 0, 0, 2, -4, 6, -2, 0⟩, [0, 288, 288, 0, 288, 0, 0, 288, 288, 576, 288, 576, 576, 288, 288, 288, 576, 576, 288, 0, 288, 0, 288, 288, 0, 288, 288, 0, 0, 0], [-1, 0, -2, 1, 0, 0]⟩
private theorem check_f15_0 : accepted factor15 f15_0 := by decide +kernel
def f15_1 : FaceWitness := ⟨⟨0, 36, 0⟩, [r2, r18, r20], ⟨288, 144, 144, 144, 144, 144, 0, -1008⟩, ⟨4, -4, -4, 4, 6, -6, -4, 4⟩, [72, 216, 216, 0, 288, 72, 72, 288, 216, 576, 360, 576, 504, 360, 288, 288, 648, 576, 360, 144, 288, 72, 288, 360, 72, 288, 216, 72, 0, 0], [0, -4, 1, 0, 0, 0]⟩
private theorem check_f15_1 : accepted factor15 f15_1 := by decide +kernel
def f15_2 : FaceWitness := ⟨⟨0, 36, 36⟩, [r2, r18, r15], ⟨288, 144, 144, 288, 144, 0, 0, -1008⟩, ⟨14, -16, -16, 18, 40, -40, -16, 16⟩, [0, 144, 216, 72, 216, 72, 0, 216, 216, 576, 360, 504, 504, 360, 360, 360, 648, 648, 288, 144, 288, 144, 288, 432, 72, 288, 288, 144, 144, 72], [-1, -16, 12, 0, 0, 0]⟩
private theorem check_f15_2 : accepted factor15 f15_2 := by decide +kernel
def f15_3 : FaceWitness := ⟨⟨0, 48, 24⟩, [r2, r18, r20, r15], ⟨336, 144, 144, 240, 144, 48, -48, -1008⟩, ⟨8, -8, -8, 8, 18, -18, -8, 8⟩, [48, 144, 192, 48, 240, 96, 48, 240, 192, 576, 384, 528, 480, 384, 336, 336, 672, 624, 336, 192, 288, 144, 288, 432, 96, 288, 240, 144, 96, 48], [0, -8, 5, 0, 0, 0]⟩
private theorem check_f15_3 : accepted factor15 f15_3 := by decide +kernel
def factor16 : Factor := ⟨[r0, r57, r60, r55, r53, r11, r54, r15, r12, r59, r58, r30, r25, r22, r21, r56, r50, r49, r46, r41, r40, r39, r36, r31, r8, r7, r6, r3, r2, r1], [r0, r55, r11, r15, r41, r6], [r0, r55, r11, r55, r15, r11, r55, r41, r0, r6, r0, r11, r55, r15, r11, r41, r6, r0, r11, r55, r15, r11, r41, r6, r0, r11, r55, r15, r11, r6]⟩
def f16_0 : FaceWitness := ⟨⟨0, 0, 0⟩, [], ⟨144, 144, 144, 144, 144, 144, 144, -1008⟩, ⟨-2, 2, -4, 6, -2, 0, 0, 0⟩, [0, 288, 288, 0, 288, 0, 0, 288, 288, 576, 288, 576, 576, 288, 288, 288, 576, 576, 288, 0, 288, 0, 288, 288, 0, 288, 288, 0, 0, 0], [-1, 0, -2, 1, 0, 0]⟩
private theorem check_f16_0 : accepted factor16 f16_0 := by decide +kernel
def f16_1 : FaceWitness := ⟨⟨0, 0, 36⟩, [], ⟨144, 144, 144, 144, 144, 288, 0, -1008⟩, ⟨-2, 2, -4, 6, -2, 0, 0, 0⟩, [0, 288, 288, 0, 288, 0, 0, 288, 288, 576, 288, 576, 576, 288, 288, 288, 576, 576, 288, 0, 288, 0, 288, 288, 0, 288, 288, 0, 0, 0], [-1, 0, -2, 1, 0, 0]⟩
private theorem check_f16_1 : accepted factor16 f16_1 := by decide +kernel
def f16_2 : FaceWitness := ⟨⟨12, 12, 48⟩, [r0, r11, r6], ⟨192, 192, 144, 96, 96, 336, -48, -1008⟩, ⟨16, 16, 22, -22, -16, -16, -16, 16⟩, [0, 240, 264, 24, 264, 24, 0, 264, 264, 576, 312, 552, 552, 312, 312, 312, 600, 600, 288, 48, 288, 48, 288, 336, 24, 288, 288, 48, 48, 24], [0, -16, 3, 0, 0, 0]⟩
private theorem check_f16_2 : accepted factor16 f16_2 := by decide +kernel
def f16_3 : FaceWitness := ⟨⟨18, 18, 36⟩, [r0, r11, r6], ⟨216, 216, 144, 72, 72, 288, 0, -1008⟩, ⟨32, 32, 50, -50, -32, -32, -32, 32⟩, [0, 216, 252, 36, 252, 36, 0, 252, 252, 576, 324, 540, 540, 324, 324, 324, 612, 612, 288, 72, 288, 72, 288, 360, 36, 288, 288, 72, 72, 36], [0, -32, 9, 0, 0, 0]⟩
private theorem check_f16_3 : accepted factor16 f16_3 := by decide +kernel
def f16_4 : FaceWitness := ⟨⟨24, 0, 48⟩, [r0, r11, r15], ⟨240, 144, 144, 144, 48, 336, -48, -1008⟩, ⟨32, 32, 42, -42, -32, -32, -32, 32⟩, [48, 240, 240, 0, 288, 48, 48, 288, 240, 576, 336, 576, 528, 336, 288, 288, 624, 576, 336, 96, 288, 48, 288, 336, 48, 288, 240, 48, 0, 0], [0, -32, 5, 0, 0, 0]⟩
private theorem check_f16_4 : accepted factor16 f16_4 := by decide +kernel
def f16_5 : FaceWitness := ⟨⟨24, 24, 24⟩, [r0, r11, r6], ⟨240, 240, 144, 48, 48, 240, 48, -1008⟩, ⟨8, 8, 14, -14, -8, -8, -8, 8⟩, [0, 192, 240, 48, 240, 48, 0, 240, 240, 576, 336, 528, 528, 336, 336, 336, 624, 624, 288, 96, 288, 96, 288, 384, 48, 288, 288, 96, 96, 48], [0, -8, 3, 0, 0, 0]⟩
private theorem check_f16_5 : accepted factor16 f16_5 := by decide +kernel
def f16_6 : FaceWitness := ⟨⟨27, 9, 54⟩, [r0, r11, r15, r6], ⟨252, 180, 144, 108, 36, 360, -72, -1008⟩, ⟨4, 4, 6, -6, -4, -4, -4, 4⟩, [36, 216, 234, 18, 270, 54, 36, 270, 234, 576, 342, 558, 522, 342, 306, 306, 630, 594, 324, 108, 288, 72, 288, 360, 54, 288, 252, 72, 36, 18], [0, -4, 1, 0, 0, 0]⟩
private theorem check_f16_6 : accepted factor16 f16_6 := by decide +kernel
def f16_7 : FaceWitness := ⟨⟨28, 28, 40⟩, [r0, r11, r6], ⟨256, 256, 144, 32, 32, 304, -16, -1008⟩, ⟨2, 2, 4, -4, -2, -2, -2, 2⟩, [0, 176, 232, 56, 232, 56, 0, 232, 232, 576, 344, 520, 520, 344, 344, 344, 632, 632, 288, 112, 288, 112, 288, 400, 56, 288, 288, 112, 112, 56], [0, -2, 1, 0, 0, 0]⟩
private theorem check_f16_7 : accepted factor16 f16_7 := by decide +kernel
def f16_8 : FaceWitness := ⟨⟨36, 0, 0⟩, [r0, r11, r15], ⟨288, 144, 144, 144, 0, 144, 144, -1008⟩, ⟨4, 4, 6, -6, -4, -4, -4, 4⟩, [72, 216, 216, 0, 288, 72, 72, 288, 216, 576, 360, 576, 504, 360, 288, 288, 648, 576, 360, 144, 288, 72, 288, 360, 72, 288, 216, 72, 0, 0], [0, -4, 1, 0, 0, 0]⟩
private theorem check_f16_8 : accepted factor16 f16_8 := by decide +kernel
def f16_9 : FaceWitness := ⟨⟨36, 0, 36⟩, [r0, r11, r15], ⟨288, 144, 144, 144, 0, 288, 0, -1008⟩, ⟨4, 4, 6, -6, -4, -4, -4, 4⟩, [72, 216, 216, 0, 288, 72, 72, 288, 216, 576, 360, 576, 504, 360, 288, 288, 648, 576, 360, 144, 288, 72, 288, 360, 72, 288, 216, 72, 0, 0], [0, -4, 1, 0, 0, 0]⟩
private theorem check_f16_9 : accepted factor16 f16_9 := by decide +kernel
def f16_10 : FaceWitness := ⟨⟨36, 12, 48⟩, [r0, r11, r15, r6], ⟨288, 192, 144, 96, 0, 336, -48, -1008⟩, ⟨8, 8, 14, -14, -8, -8, -8, 8⟩, [48, 192, 216, 24, 264, 72, 48, 264, 216, 576, 360, 552, 504, 360, 312, 312, 648, 600, 336, 144, 288, 96, 288, 384, 72, 288, 240, 96, 48, 24], [0, -8, 3, 0, 0, 0]⟩
private theorem check_f16_10 : accepted factor16 f16_10 := by decide +kernel
def f16_11 : FaceWitness := ⟨⟨36, 18, 18⟩, [r0, r11, r15, r6], ⟨288, 216, 144, 72, 0, 216, 72, -1008⟩, ⟨8, 8, 14, -14, -8, -8, -8, 8⟩, [36, 180, 216, 36, 252, 72, 36, 252, 216, 576, 360, 540, 504, 360, 324, 324, 648, 612, 324, 144, 288, 108, 288, 396, 72, 288, 252, 108, 72, 36], [0, -8, 3, 0, 0, 0]⟩
private theorem check_f16_11 : accepted factor16 f16_11 := by decide +kernel
def f16_12 : FaceWitness := ⟨⟨36, 36, 0⟩, [r0, r11, r6], ⟨288, 288, 144, 0, 0, 144, 144, -1008⟩, ⟨14, 18, 40, -40, -16, -16, -16, 16⟩, [0, 144, 216, 72, 216, 72, 0, 216, 216, 576, 360, 504, 504, 360, 360, 360, 648, 648, 288, 144, 288, 144, 288, 432, 72, 288, 288, 144, 144, 72], [-1, -16, 12, 0, 0, 0]⟩
private theorem check_f16_12 : accepted factor16 f16_12 := by decide +kernel
def f16_13 : FaceWitness := ⟨⟨39, 21, 48⟩, [r0, r11, r15, r6], ⟨300, 228, 144, 60, -12, 336, -48, -1008⟩, ⟨2, 2, 4, -4, -2, -2, -2, 2⟩, [36, 168, 210, 42, 246, 78, 36, 246, 210, 576, 366, 534, 498, 366, 330, 330, 654, 618, 324, 156, 288, 120, 288, 408, 78, 288, 252, 120, 84, 42], [0, -2, 1, 0, 0, 0]⟩
private theorem check_f16_13 : accepted factor16 f16_13 := by decide +kernel
def f16_14 : FaceWitness := ⟨⟨40, 16, 40⟩, [r0, r11, r15, r6], ⟨304, 208, 144, 80, -16, 304, -16, -1008⟩, ⟨2, 2, 4, -4, -2, -2, -2, 2⟩, [48, 176, 208, 32, 256, 80, 48, 256, 208, 576, 368, 544, 496, 368, 320, 320, 656, 608, 336, 160, 288, 112, 288, 400, 80, 288, 240, 112, 64, 32], [0, -2, 1, 0, 0, 0]⟩
private theorem check_f16_14 : accepted factor16 f16_14 := by decide +kernel
def f16_15 : FaceWitness := ⟨⟨40, 28, 28⟩, [r0, r11, r15, r6], ⟨304, 256, 144, 32, -16, 256, 32, -1008⟩, ⟨8, 8, 18, -18, -8, -8, -8, 8⟩, [24, 152, 208, 56, 232, 80, 24, 232, 208, 576, 368, 520, 496, 368, 344, 344, 656, 632, 312, 160, 288, 136, 288, 424, 80, 288, 264, 136, 112, 56], [0, -8, 5, 0, 0, 0]⟩
private theorem check_f16_15 : accepted factor16 f16_15 := by decide +kernel
def f16_16 : FaceWitness := ⟨⟨40, 40, 16⟩, [r0, r11, r6], ⟨304, 304, 144, -16, -16, 208, 80, -1008⟩, ⟨6, 10, 22, -22, -8, -8, -8, 8⟩, [0, 128, 208, 80, 208, 80, 0, 208, 208, 576, 368, 496, 496, 368, 368, 368, 656, 656, 288, 160, 288, 160, 288, 448, 80, 288, 288, 160, 160, 80], [-1, -8, 7, 0, 0, 0]⟩
private theorem check_f16_16 : accepted factor16 f16_16 := by decide +kernel
def f16_17 : FaceWitness := ⟨⟨42, 42, 60⟩, [r0, r11, r6], ⟨312, 312, 144, -24, -24, 384, -96, -1008⟩, ⟨6, 10, 22, -22, -8, -8, -8, 8⟩, [0, 120, 204, 84, 204, 84, 0, 204, 204, 576, 372, 492, 492, 372, 372, 372, 660, 660, 288, 168, 288, 168, 288, 456, 84, 288, 288, 168, 168, 84], [-1, -8, 7, 0, 0, 0]⟩
private theorem check_f16_17 : accepted factor16 f16_17 := by decide +kernel
def f16_18 : FaceWitness := ⟨⟨48, 0, 24⟩, [r0, r11, r15], ⟨336, 144, 144, 144, -48, 240, 48, -1008⟩, ⟨8, 8, 14, -14, -8, -8, -8, 8⟩, [96, 192, 192, 0, 288, 96, 96, 288, 192, 576, 384, 576, 480, 384, 288, 288, 672, 576, 384, 192, 288, 96, 288, 384, 96, 288, 192, 96, 0, 0], [0, -8, 3, 0, 0, 0]⟩
private theorem check_f16_18 : accepted factor16 f16_18 := by decide +kernel
def f16_19 : FaceWitness := ⟨⟨48, 12, 12⟩, [r0, r11, r15, r6], ⟨336, 192, 144, 96, -48, 192, 96, -1008⟩, ⟨2, 2, 4, -4, -2, -2, -2, 2⟩, [72, 168, 192, 24, 264, 96, 72, 264, 192, 576, 384, 552, 480, 384, 312, 312, 672, 600, 360, 192, 288, 120, 288, 408, 96, 288, 216, 120, 48, 24], [0, -2, 1, 0, 0, 0]⟩
private theorem check_f16_19 : accepted factor16 f16_19 := by decide +kernel
def f16_20 : FaceWitness := ⟨⟨48, 12, 36⟩, [r0, r11, r15, r6], ⟨336, 192, 144, 96, -48, 288, 0, -1008⟩, ⟨2, 2, 4, -4, -2, -2, -2, 2⟩, [72, 168, 192, 24, 264, 96, 72, 264, 192, 576, 384, 552, 480, 384, 312, 312, 672, 600, 360, 192, 288, 120, 288, 408, 96, 288, 216, 120, 48, 24], [0, -2, 1, 0, 0, 0]⟩
private theorem check_f16_20 : accepted factor16 f16_20 := by decide +kernel
def f16_21 : FaceWitness := ⟨⟨48, 21, 39⟩, [r0, r11, r15, r6], ⟨336, 228, 144, 60, -48, 300, -12, -1008⟩, ⟨8, 8, 18, -18, -8, -8, -8, 8⟩, [54, 150, 192, 42, 246, 96, 54, 246, 192, 576, 384, 534, 480, 384, 330, 330, 672, 618, 342, 192, 288, 138, 288, 426, 96, 288, 234, 138, 84, 42], [0, -8, 5, 0, 0, 0]⟩
private theorem check_f16_21 : accepted factor16 f16_21 := by decide +kernel
def f16_22 : FaceWitness := ⟨⟨48, 24, 0⟩, [r0, r11, r15, r6], ⟨336, 240, 144, 48, -48, 144, 144, -1008⟩, ⟨8, 8, 18, -18, -8, -8, -8, 8⟩, [48, 144, 192, 48, 240, 96, 48, 240, 192, 576, 384, 528, 480, 384, 336, 336, 672, 624, 336, 192, 288, 144, 288, 432, 96, 288, 240, 144, 96, 48], [0, -8, 5, 0, 0, 0]⟩
private theorem check_f16_22 : accepted factor16 f16_22 := by decide +kernel
def f16_23 : FaceWitness := ⟨⟨48, 36, 12⟩, [r0, r11, r15, r6], ⟨336, 288, 144, 0, -48, 192, 96, -1008⟩, ⟨6, 10, 22, -22, -8, -8, -8, 8⟩, [24, 120, 192, 72, 216, 96, 24, 216, 192, 576, 384, 504, 480, 384, 360, 360, 672, 648, 312, 192, 288, 168, 288, 456, 96, 288, 264, 168, 144, 72], [-1, -8, 7, 0, 0, 0]⟩
private theorem check_f16_23 : accepted factor16 f16_23 := by decide +kernel
def f16_24 : FaceWitness := ⟨⟨48, 39, 21⟩, [r0, r11, r15, r6], ⟨336, 300, 144, -12, -48, 228, 60, -1008⟩, ⟨6, 10, 24, -24, -8, -8, -8, 8⟩, [18, 114, 192, 78, 210, 96, 18, 210, 192, 576, 384, 498, 480, 384, 366, 366, 672, 654, 306, 192, 288, 174, 288, 462, 96, 288, 270, 174, 156, 78], [-1, -8, 8, 0, 0, 0]⟩
private theorem check_f16_24 : accepted factor16 f16_24 := by decide +kernel
def f16_25 : FaceWitness := ⟨⟨48, 48, 48⟩, [r0, r11, r6], ⟨336, 336, 144, -48, -48, 336, -48, -1008⟩, ⟨5, 9, 23, -23, -7, -7, -7, 7⟩, [0, 96, 192, 96, 192, 96, 0, 192, 192, 576, 384, 480, 480, 384, 384, 384, 672, 672, 288, 192, 288, 192, 288, 480, 96, 288, 288, 192, 192, 96], [-1, -7, 8, 0, 0, 0]⟩
private theorem check_f16_25 : accepted factor16 f16_25 := by decide +kernel
def f16_26 : FaceWitness := ⟨⟨52, 28, 64⟩, [r0, r11, r15, r6], ⟨352, 256, 144, 32, -64, 400, -112, -1008⟩, ⟨4, 4, 10, -10, -4, -4, -4, 4⟩, [48, 128, 184, 56, 232, 104, 48, 232, 184, 576, 392, 520, 472, 392, 344, 344, 680, 632, 336, 208, 288, 160, 288, 448, 104, 288, 240, 160, 112, 56], [0, -4, 3, 0, 0, 0]⟩
private theorem check_f16_26 : accepted factor16 f16_26 := by decide +kernel
def f16_27 : FaceWitness := ⟨⟨52, 52, 64⟩, [r0, r11, r6], ⟨352, 352, 144, -64, -64, 400, -112, -1008⟩, ⟨4, 8, 22, -22, -6, -6, -6, 6⟩, [0, 80, 184, 104, 184, 104, 0, 184, 184, 576, 392, 472, 472, 392, 392, 392, 680, 680, 288, 208, 288, 208, 288, 496, 104, 288, 288, 208, 208, 104], [-1, -6, 8, 0, 0, 0]⟩
private theorem check_f16_27 : accepted factor16 f16_27 := by decide +kernel
def f16_28 : FaceWitness := ⟨⟨54, 9, 27⟩, [r0, r11, r15, r6], ⟨360, 180, 144, 108, -72, 252, 36, -1008⟩, ⟨2, 2, 4, -4, -2, -2, -2, 2⟩, [90, 162, 180, 18, 270, 108, 90, 270, 180, 576, 396, 558, 468, 396, 306, 306, 684, 594, 378, 216, 288, 126, 288, 414, 108, 288, 198, 126, 36, 18], [0, -2, 1, 0, 0, 0]⟩
private theorem check_f16_28 : accepted factor16 f16_28 := by decide +kernel
def f16_29 : FaceWitness := ⟨⟨54, 27, 9⟩, [r0, r11, r15, r6], ⟨360, 252, 144, 36, -72, 180, 108, -1008⟩, ⟨4, 4, 10, -10, -4, -4, -4, 4⟩, [54, 126, 180, 54, 234, 108, 54, 234, 180, 576, 396, 522, 468, 396, 342, 342, 684, 630, 342, 216, 288, 162, 288, 450, 108, 288, 234, 162, 108, 54], [0, -4, 3, 0, 0, 0]⟩
private theorem check_f16_29 : accepted factor16 f16_29 := by decide +kernel
def f16_30 : FaceWitness := ⟨⟨57, 39, 66⟩, [r0, r11, r15, r6], ⟨372, 300, 144, -12, -84, 408, -120, -1008⟩, ⟨5, 9, 23, -23, -7, -7, -7, 7⟩, [36, 96, 174, 78, 210, 114, 36, 210, 174, 576, 402, 498, 462, 402, 366, 366, 690, 654, 324, 228, 288, 192, 288, 480, 114, 288, 252, 192, 156, 78], [-1, -7, 8, 0, 0, 0]⟩
private theorem check_f16_30 : accepted factor16 f16_30 := by decide +kernel
def f16_31 : FaceWitness := ⟨⟨60, 24, 60⟩, [r0, r11, r15, r6], ⟨384, 240, 144, 48, -96, 384, -96, -1008⟩, ⟨4, 4, 10, -10, -4, -4, -4, 4⟩, [72, 120, 168, 48, 240, 120, 72, 240, 168, 576, 408, 528, 456, 408, 336, 336, 696, 624, 360, 240, 288, 168, 288, 456, 120, 288, 216, 168, 96, 48], [0, -4, 3, 0, 0, 0]⟩
private theorem check_f16_31 : accepted factor16 f16_31 := by decide +kernel
def f16_32 : FaceWitness := ⟨⟨60, 42, 42⟩, [r0, r11, r15, r6], ⟨384, 312, 144, -24, -96, 312, -24, -1008⟩, ⟨5, 9, 23, -23, -7, -7, -7, 7⟩, [36, 84, 168, 84, 204, 120, 36, 204, 168, 576, 408, 492, 456, 408, 372, 372, 696, 660, 324, 240, 288, 204, 288, 492, 120, 288, 252, 204, 168, 84], [-1, -7, 8, 0, 0, 0]⟩
private theorem check_f16_32 : accepted factor16 f16_32 := by decide +kernel
def f16_33 : FaceWitness := ⟨⟨60, 60, 24⟩, [r0, r11, r6], ⟨384, 384, 144, -96, -96, 240, 48, -1008⟩, ⟨2, 14, 40, -40, -8, -8, -8, 8⟩, [0, 48, 168, 120, 168, 120, 0, 168, 168, 576, 408, 456, 456, 408, 408, 408, 696, 696, 288, 240, 288, 240, 288, 528, 120, 288, 288, 240, 240, 120], [-3, -8, 16, 0, 0, 0]⟩
private theorem check_f16_33 : accepted factor16 f16_33 := by decide +kernel
def f16_34 : FaceWitness := ⟨⟨60, 60, 60⟩, [r0, r11, r6], ⟨384, 384, 144, -96, -96, 384, -96, -1008⟩, ⟨2, 14, 40, -40, -8, -8, -8, 8⟩, [0, 48, 168, 120, 168, 120, 0, 168, 168, 576, 408, 456, 456, 408, 408, 408, 696, 696, 288, 240, 288, 240, 288, 528, 120, 288, 288, 240, 240, 120], [-3, -8, 16, 0, 0, 0]⟩
private theorem check_f16_34 : accepted factor16 f16_34 := by decide +kernel
def f16_35 : FaceWitness := ⟨⟨64, 28, 52⟩, [r0, r11, r15, r6], ⟨400, 256, 144, 32, -112, 352, -64, -1008⟩, ⟨6, 10, 22, -22, -8, -8, -8, 8⟩, [72, 104, 160, 56, 232, 128, 72, 232, 160, 576, 416, 520, 448, 416, 344, 344, 704, 632, 360, 256, 288, 184, 288, 472, 128, 288, 216, 184, 112, 56], [-1, -8, 7, 0, 0, 0]⟩
private theorem check_f16_35 : accepted factor16 f16_35 := by decide +kernel
def f16_36 : FaceWitness := ⟨⟨64, 40, 64⟩, [r0, r11, r15, r6], ⟨400, 304, 144, -16, -112, 400, -112, -1008⟩, ⟨5, 9, 23, -23, -7, -7, -7, 7⟩, [48, 80, 160, 80, 208, 128, 48, 208, 160, 576, 416, 496, 448, 416, 368, 368, 704, 656, 336, 256, 288, 208, 288, 496, 128, 288, 240, 208, 160, 80], [-1, -7, 8, 0, 0, 0]⟩
private theorem check_f16_36 : accepted factor16 f16_36 := by decide +kernel
def f16_37 : FaceWitness := ⟨⟨64, 52, 28⟩, [r0, r11, r15, r6], ⟨400, 352, 144, -64, -112, 256, 32, -1008⟩, ⟨3, 15, 41, -41, -9, -9, -9, 9⟩, [24, 56, 160, 104, 184, 128, 24, 184, 160, 576, 416, 472, 448, 416, 392, 392, 704, 680, 312, 256, 288, 232, 288, 520, 128, 288, 264, 232, 208, 104], [-3, -9, 16, 0, 0, 0]⟩
private theorem check_f16_37 : accepted factor16 f16_37 := by decide +kernel
def f16_38 : FaceWitness := ⟨⟨64, 52, 52⟩, [r0, r11, r15, r6], ⟨400, 352, 144, -64, -112, 352, -64, -1008⟩, ⟨3, 15, 41, -41, -9, -9, -9, 9⟩, [24, 56, 160, 104, 184, 128, 24, 184, 160, 576, 416, 472, 448, 416, 392, 392, 704, 680, 312, 256, 288, 232, 288, 520, 128, 288, 264, 232, 208, 104], [-3, -9, 16, 0, 0, 0]⟩
private theorem check_f16_38 : accepted factor16 f16_38 := by decide +kernel
def f16_39 : FaceWitness := ⟨⟨64, 64, 40⟩, [r0, r11, r6], ⟨400, 400, 144, -112, -112, 304, -16, -1008⟩, ⟨1, 25, 77, -77, -13, -13, -13, 13⟩, [0, 32, 160, 128, 160, 128, 0, 160, 160, 576, 416, 448, 448, 416, 416, 416, 704, 704, 288, 256, 288, 256, 288, 544, 128, 288, 288, 256, 256, 128], [-6, -13, 32, 0, 0, 0]⟩
private theorem check_f16_39 : accepted factor16 f16_39 := by decide +kernel
def f16_40 : FaceWitness := ⟨⟨66, 39, 57⟩, [r0, r11, r15, r6], ⟨408, 300, 144, -12, -120, 372, -84, -1008⟩, ⟨5, 9, 23, -23, -7, -7, -7, 7⟩, [54, 78, 156, 78, 210, 132, 54, 210, 156, 576, 420, 498, 444, 420, 366, 366, 708, 654, 342, 264, 288, 210, 288, 498, 132, 288, 234, 210, 156, 78], [-1, -7, 8, 0, 0, 0]⟩
private theorem check_f16_40 : accepted factor16 f16_40 := by decide +kernel
def f16_41 : FaceWitness := ⟨⟨66, 57, 39⟩, [r0, r11, r15, r6], ⟨408, 372, 144, -84, -120, 300, -12, -1008⟩, ⟨2, 14, 40, -40, -8, -8, -8, 8⟩, [18, 42, 156, 114, 174, 132, 18, 174, 156, 576, 420, 462, 444, 420, 402, 402, 708, 690, 306, 264, 288, 246, 288, 534, 132, 288, 270, 246, 228, 114], [-3, -8, 16, 0, 0, 0]⟩
private theorem check_f16_41 : accepted factor16 f16_41 := by decide +kernel
def factor17 : Factor := ⟨[r56], [r56], [r56]⟩
def factor18 : Factor := ⟨[r0, r57, r58, r30, r19, r20, r15, r18, r17, r16, r29, r28, r27, r26, r25, r56, r46, r45, r44, r43, r42, r41, r36, r35, r34, r33, r32, r31, r6, r1], [r0, r20, r15, r18, r46, r6], [r0, r20, r15, r18, r20, r15, r18, r46, r0, r18, r20, r15, r18, r46, r0, r18, r20, r15, r18, r46, r6, r0, r46, r18, r20, r15, r18, r46, r0, r6]⟩
def f18_0 : FaceWitness := ⟨⟨0, 36, 0⟩, [r18, r20], ⟨144, 144, 144, 288, 144, 144, 0, -1008⟩, ⟨-16, 22, -6, 0, 0, 12, -12, 0⟩, [0, 72, 72, 144, 72, 72, 0, 360, 360, 360, 288, 288, 216, 576, 216, 360, 288, 288, 216, 216, 576, 576, 360, 360, 288, 288, 216, 216, 0, 0], [-8, 6, 0, 0, 0, 3]⟩
private theorem check_f18_0 : accepted factor18 f18_0 := by decide +kernel
def f18_1 : FaceWitness := ⟨⟨0, 48, 24⟩, [r18, r20], ⟨144, 144, 144, 336, 240, 48, -48, -1008⟩, ⟨-32, 42, -10, 0, 0, 26, -26, 0⟩, [0, 48, 48, 192, 144, 144, 96, 432, 432, 336, 288, 288, 240, 576, 144, 336, 288, 288, 240, 144, 576, 576, 432, 336, 288, 288, 240, 144, 0, 0], [-16, 13, 0, 0, 0, 5]⟩
private theorem check_f18_1 : accepted factor18 f18_1 := by decide +kernel
def f18_2 : FaceWitness := ⟨⟨9, 54, 27⟩, [r0, r18, r20], ⟨180, 144, 108, 360, 252, 36, -72, -1008⟩, ⟨-16, 22, -6, 0, 0, 12, -12, 0⟩, [18, 54, 54, 216, 162, 162, 108, 450, 432, 342, 288, 288, 234, 558, 126, 324, 270, 270, 216, 108, 594, 576, 468, 360, 306, 306, 252, 144, 36, 18], [-8, 6, 0, 0, 0, 3]⟩
private theorem check_f18_2 : accepted factor18 f18_2 := by decide +kernel
def f18_3 : FaceWitness := ⟨⟨12, 48, 12⟩, [r0, r18, r20], ⟨192, 144, 96, 336, 192, 96, -48, -1008⟩, ⟨-8, 12, -4, 0, 0, 6, -6, 0⟩, [24, 72, 72, 192, 120, 120, 48, 408, 384, 360, 288, 288, 216, 552, 168, 336, 264, 264, 192, 144, 600, 576, 432, 384, 312, 312, 240, 192, 48, 24], [-4, 3, 0, 0, 0, 2]⟩
private theorem check_f18_3 : accepted factor18 f18_3 := by decide +kernel
def f18_4 : FaceWitness := ⟨⟨16, 40, 40⟩, [r0, r18], ⟨208, 144, 80, 304, 304, -16, -16, -1008⟩, ⟨-12, 12, 0, 0, 64, -82, 18, 0⟩, [32, 0, 0, 160, 160, 160, 160, 448, 416, 288, 288, 288, 288, 544, 128, 256, 256, 256, 256, 96, 608, 576, 480, 320, 320, 320, 320, 160, 64, 32], [-6, -9, 0, 32, 0, 0]⟩
private theorem check_f18_4 : accepted factor18 f18_4 := by decide +kernel
def f18_5 : FaceWitness := ⟨⟨21, 48, 39⟩, [r0, r18, r20], ⟨228, 144, 60, 336, 300, -12, -48, -1008⟩, ⟨-2, 2, 0, 0, 16, -22, 6, 0⟩, [42, 18, 18, 192, 174, 174, 156, 462, 420, 306, 288, 288, 270, 534, 114, 264, 246, 246, 228, 72, 618, 576, 504, 348, 330, 330, 312, 156, 84, 42], [-1, -3, 0, 8, 0, 0]⟩
private theorem check_f18_5 : accepted factor18 f18_5 := by decide +kernel
def f18_6 : FaceWitness := ⟨⟨24, 24, 24⟩, [r0, r18], ⟨240, 144, 48, 240, 240, 48, 48, -1008⟩, ⟨-14, 14, 0, 0, 32, -42, 10, 0⟩, [48, 0, 0, 96, 96, 96, 96, 384, 336, 288, 288, 288, 288, 528, 192, 240, 240, 240, 240, 144, 624, 576, 432, 336, 336, 336, 336, 240, 96, 48], [-7, -5, 0, 16, 0, 0]⟩
private theorem check_f18_6 : accepted factor18 f18_6 := by decide +kernel
def f18_7 : FaceWitness := ⟨⟨24, 48, 0⟩, [r0, r18, r20], ⟨240, 144, 48, 336, 144, 144, -48, -1008⟩, ⟨-4, 6, -2, 0, 0, 2, -2, 0⟩, [48, 96, 96, 192, 96, 96, 0, 384, 336, 384, 288, 288, 192, 528, 192, 336, 240, 240, 144, 144, 624, 576, 432, 432, 336, 336, 240, 240, 96, 48], [-2, 1, 0, 0, 0, 1]⟩
private theorem check_f18_7 : accepted factor18 f18_7 := by decide +kernel
def f18_8 : FaceWitness := ⟨⟨24, 60, 60⟩, [r0, r18], ⟨240, 144, 48, 384, 384, -96, -96, -1008⟩, ⟨-2, 2, 0, 0, 128, -148, 20, 0⟩, [48, 0, 0, 240, 240, 240, 240, 528, 480, 288, 288, 288, 288, 528, 48, 240, 240, 240, 240, 0, 624, 576, 576, 336, 336, 336, 336, 96, 96, 48], [-1, -10, 0, 64, 0, 0]⟩
private theorem check_f18_8 : accepted factor18 f18_8 := by decide +kernel
def f18_9 : FaceWitness := ⟨⟨27, 54, 9⟩, [r0, r18, r20], ⟨252, 144, 36, 360, 180, 108, -72, -1008⟩, ⟨-4, 6, -2, 0, 0, 2, -2, 0⟩, [54, 90, 90, 216, 126, 126, 36, 414, 360, 378, 288, 288, 198, 522, 162, 324, 234, 234, 144, 108, 630, 576, 468, 432, 342, 342, 252, 216, 108, 54], [-2, 1, 0, 0, 0, 1]⟩
private theorem check_f18_9 : accepted factor18 f18_9 := by decide +kernel
def f18_10 : FaceWitness := ⟨⟨28, 40, 28⟩, [r0, r18, r20], ⟨256, 144, 32, 304, 256, 32, -16, -1008⟩, ⟨-8, 8, 0, 0, 32, -46, 14, 0⟩, [56, 24, 24, 160, 136, 136, 112, 424, 368, 312, 288, 288, 264, 520, 152, 256, 232, 232, 208, 96, 632, 576, 480, 368, 344, 344, 320, 208, 112, 56], [-4, -7, 0, 16, 0, 0]⟩
private theorem check_f18_10 : accepted factor18 f18_10 := by decide +kernel
def f18_11 : FaceWitness := ⟨⟨28, 64, 52⟩, [r0, r18, r20], ⟨256, 144, 32, 400, 352, -64, -112, -1008⟩, ⟨-2, 2, 0, 0, 128, -164, 36, 0⟩, [56, 24, 24, 256, 232, 232, 208, 520, 464, 312, 288, 288, 264, 520, 56, 256, 232, 232, 208, 0, 632, 576, 576, 368, 344, 344, 320, 112, 112, 56], [-1, -18, 0, 64, 0, 0]⟩
private theorem check_f18_11 : accepted factor18 f18_11 := by decide +kernel
def f18_12 : FaceWitness := ⟨⟨36, 0, 0⟩, [r0], ⟨288, 144, 0, 144, 144, 144, 144, -1008⟩, ⟨-32, 56, -24, 0, 0, 6, -6, 0⟩, [72, 0, 0, 0, 0, 0, 0, 288, 216, 288, 288, 288, 288, 504, 288, 216, 216, 216, 216, 216, 648, 576, 360, 360, 360, 360, 360, 360, 144, 72], [-16, 3, 0, 0, 0, 12]⟩
private theorem check_f18_12 : accepted factor18 f18_12 := by decide +kernel
def f18_13 : FaceWitness := ⟨⟨39, 48, 21⟩, [r0, r18, r20], ⟨300, 144, -12, 336, 228, 60, -48, -1008⟩, ⟨-6, 6, 0, 0, 32, -54, 22, 0⟩, [78, 54, 54, 192, 138, 138, 84, 426, 348, 342, 288, 288, 234, 498, 150, 264, 210, 210, 156, 72, 654, 576, 504, 420, 366, 366, 312, 228, 156, 78], [-3, -11, 0, 16, 0, 0]⟩
private theorem check_f18_13 : accepted factor18 f18_13 := by decide +kernel
def f18_14 : FaceWitness := ⟨⟨39, 66, 57⟩, [r0, r18, r20, r46], ⟨264, 180, 24, 372, 336, -48, -84, -1044⟩, ⟨-6, 6, 0, 0, 128, -168, 40, 0⟩, [42, 18, 18, 228, 210, 210, 192, 498, 456, 306, 288, 288, 270, 534, 78, 264, 246, 246, 228, 36, 654, 612, 576, 384, 366, 366, 348, 156, 120, 78], [-3, -20, 0, 64, 0, 0]⟩
private theorem check_f18_14 : accepted factor18 f18_14 := by decide +kernel
def f18_15 : FaceWitness := ⟨⟨40, 28, 28⟩, [r0, r18], ⟨304, 144, -16, 256, 256, 32, 32, -1008⟩, ⟨-6, 6, 0, 0, 16, -22, 6, 0⟩, [80, 0, 0, 112, 112, 112, 112, 400, 320, 288, 288, 288, 288, 496, 176, 208, 208, 208, 208, 96, 656, 576, 480, 368, 368, 368, 368, 256, 160, 80], [-3, -3, 0, 8, 0, 0]⟩
private theorem check_f18_15 : accepted factor18 f18_15 := by decide +kernel
def f18_16 : FaceWitness := ⟨⟨40, 40, 16⟩, [r0, r18, r20], ⟨304, 144, -16, 304, 208, 80, -16, -1008⟩, ⟨-10, 10, 0, 0, 32, -54, 22, 0⟩, [80, 48, 48, 160, 112, 112, 64, 400, 320, 336, 288, 288, 240, 496, 176, 256, 208, 208, 160, 96, 656, 576, 480, 416, 368, 368, 320, 256, 160, 80], [-5, -11, 0, 16, 0, 0]⟩
private theorem check_f18_16 : accepted factor18 f18_16 := by decide +kernel
def f18_17 : FaceWitness := ⟨⟨40, 64, 64⟩, [r0, r18, r46], ⟨256, 192, 32, 352, 352, -64, -64, -1056⟩, ⟨-4, 4, 0, 0, 64, -78, 14, 0⟩, [32, 0, 0, 208, 208, 208, 208, 496, 464, 288, 288, 288, 288, 544, 80, 256, 256, 256, 256, 48, 656, 624, 576, 368, 368, 368, 368, 160, 112, 80], [-2, -7, 0, 32, 0, 0]⟩
private theorem check_f18_17 : accepted factor18 f18_17 := by decide +kernel
def f18_18 : FaceWitness := ⟨⟨42, 60, 42⟩, [r0, r18, r20], ⟨312, 144, -24, 384, 312, -24, -96, -1008⟩, ⟨-2, 2, 0, 0, 32, -46, 14, 0⟩, [84, 36, 36, 240, 204, 204, 168, 492, 408, 324, 288, 288, 252, 492, 84, 240, 204, 204, 168, 0, 660, 576, 576, 408, 372, 372, 336, 168, 168, 84], [-1, -7, 0, 16, 0, 0]⟩
private theorem check_f18_18 : accepted factor18 f18_18 := by decide +kernel
def f18_19 : FaceWitness := ⟨⟨48, 12, 12⟩, [r0, r18], ⟨336, 144, -48, 192, 192, 96, 96, -1008⟩, ⟨-16, 28, -12, 0, 0, 2, -2, 0⟩, [96, 0, 0, 48, 48, 48, 48, 336, 240, 288, 288, 288, 288, 480, 240, 192, 192, 192, 192, 144, 672, 576, 432, 384, 384, 384, 384, 336, 192, 96], [-8, 1, 0, 0, 0, 6]⟩
private theorem check_f18_19 : accepted factor18 f18_19 := by decide +kernel
def f18_20 : FaceWitness := ⟨⟨48, 24, 0⟩, [r0, r18, r20], ⟨336, 144, -48, 240, 144, 144, 48, -1008⟩, ⟨-32, 58, -26, 0, 0, 6, -6, 0⟩, [96, 48, 48, 96, 48, 48, 0, 336, 240, 336, 288, 288, 240, 480, 240, 240, 192, 192, 144, 144, 672, 576, 432, 432, 384, 384, 336, 336, 192, 96], [-16, 3, 0, 0, 0, 13]⟩
private theorem check_f18_20 : accepted factor18 f18_20 := by decide +kernel
def f18_21 : FaceWitness := ⟨⟨48, 39, 21⟩, [r0, r18, r20], ⟨336, 144, -48, 300, 228, 60, -12, -1008⟩, ⟨-4, 4, 0, 0, 16, -26, 10, 0⟩, [96, 36, 36, 156, 120, 120, 84, 408, 312, 324, 288, 288, 252, 480, 168, 228, 192, 192, 156, 72, 672, 576, 504, 420, 384, 384, 348, 264, 192, 96], [-2, -5, 0, 8, 0, 0]⟩
private theorem check_f18_21 : accepted factor18 f18_21 := by decide +kernel
def f18_22 : FaceWitness := ⟨⟨48, 48, 48⟩, [r0, r18], ⟨336, 144, -48, 336, 336, -48, -48, -1008⟩, ⟨-2, 2, 0, 0, 32, -42, 10, 0⟩, [96, 0, 0, 192, 192, 192, 192, 480, 384, 288, 288, 288, 288, 480, 96, 192, 192, 192, 192, 0, 672, 576, 576, 384, 384, 384, 384, 192, 192, 96], [-1, -5, 0, 16, 0, 0]⟩
private theorem check_f18_22 : accepted factor18 f18_22 := by decide +kernel
def f18_23 : FaceWitness := ⟨⟨52, 64, 28⟩, [r0, r18, r20], ⟨352, 144, -64, 400, 256, 32, -112, -1008⟩, ⟨-2, 2, 0, 0, 32, -56, 24, 0⟩, [104, 72, 72, 256, 184, 184, 112, 472, 368, 360, 288, 288, 216, 472, 104, 256, 184, 184, 112, 0, 680, 576, 576, 464, 392, 392, 320, 208, 208, 104], [-1, -12, 0, 16, 0, 0]⟩
private theorem check_f18_23 : accepted factor18 f18_23 := by decide +kernel
def f18_24 : FaceWitness := ⟨⟨52, 64, 52⟩, [r0, r18, r20, r46], ⟨304, 192, -16, 352, 304, -16, -64, -1056⟩, ⟨-2, 2, 0, 0, 16, -22, 6, 0⟩, [56, 24, 24, 208, 184, 184, 160, 472, 416, 312, 288, 288, 264, 520, 104, 256, 232, 232, 208, 48, 680, 624, 576, 416, 392, 392, 368, 208, 160, 104], [-1, -3, 0, 8, 0, 0]⟩
private theorem check_f18_24 : accepted factor18 f18_24 := by decide +kernel
def f18_25 : FaceWitness := ⟨⟨54, 27, 9⟩, [r0, r18, r20], ⟨360, 144, -72, 252, 180, 108, 36, -1008⟩, ⟨-16, 30, -14, 0, 0, 2, -2, 0⟩, [108, 36, 36, 108, 72, 72, 36, 360, 252, 324, 288, 288, 252, 468, 216, 216, 180, 180, 144, 108, 684, 576, 468, 432, 396, 396, 360, 324, 216, 108], [-8, 1, 0, 0, 0, 7]⟩
private theorem check_f18_25 : accepted factor18 f18_25 := by decide +kernel
def f18_26 : FaceWitness := ⟨⟨57, 66, 39⟩, [r0, r18, r20, r46], ⟨336, 180, -48, 372, 264, 24, -84, -1044⟩, ⟨-2, 2, 0, 0, 16, -26, 10, 0⟩, [78, 54, 54, 228, 174, 174, 120, 462, 384, 342, 288, 288, 234, 498, 114, 264, 210, 210, 156, 36, 690, 612, 576, 456, 402, 402, 348, 228, 192, 114], [-1, -5, 0, 8, 0, 0]⟩
private theorem check_f18_26 : accepted factor18 f18_26 := by decide +kernel
def f18_27 : FaceWitness := ⟨⟨60, 42, 42⟩, [r0, r18], ⟨384, 144, -96, 312, 312, -24, -24, -1008⟩, ⟨-2, 2, 0, 0, 16, -22, 6, 0⟩, [120, 0, 0, 168, 168, 168, 168, 456, 336, 288, 288, 288, 288, 456, 120, 168, 168, 168, 168, 0, 696, 576, 576, 408, 408, 408, 408, 240, 240, 120], [-1, -3, 0, 8, 0, 0]⟩
private theorem check_f18_27 : accepted factor18 f18_27 := by decide +kernel
def f18_28 : FaceWitness := ⟨⟨60, 60, 24⟩, [r0, r18, r20], ⟨384, 144, -96, 384, 240, 48, -96, -1008⟩, ⟨-2, 2, 0, 0, 32, -58, 26, 0⟩, [120, 72, 72, 240, 168, 168, 96, 456, 336, 360, 288, 288, 216, 456, 120, 240, 168, 168, 96, 0, 696, 576, 576, 480, 408, 408, 336, 240, 240, 120], [-1, -13, 0, 16, 0, 0]⟩
private theorem check_f18_28 : accepted factor18 f18_28 := by decide +kernel
def f18_29 : FaceWitness := ⟨⟨60, 60, 60⟩, [r0, r18, r46], ⟨312, 216, -24, 312, 312, -24, -24, -1080⟩, ⟨-4, 4, 0, 0, 32, -42, 10, 0⟩, [48, 0, 0, 168, 168, 168, 168, 456, 408, 288, 288, 288, 288, 528, 120, 240, 240, 240, 240, 72, 696, 648, 576, 408, 408, 408, 408, 240, 168, 120], [-2, -5, 0, 16, 0, 0]⟩
private theorem check_f18_29 : accepted factor18 f18_29 := by decide +kernel
def f18_30 : FaceWitness := ⟨⟨64, 52, 28⟩, [r0, r18, r20], ⟨400, 144, -112, 352, 256, 32, -64, -1008⟩, ⟨-2, 2, 0, 0, 16, -26, 10, 0⟩, [128, 48, 48, 208, 160, 160, 112, 448, 320, 336, 288, 288, 240, 448, 128, 208, 160, 160, 112, 0, 704, 576, 576, 464, 416, 416, 368, 256, 256, 128], [-1, -5, 0, 8, 0, 0]⟩
private theorem check_f18_30 : accepted factor18 f18_30 := by decide +kernel
def f18_31 : FaceWitness := ⟨⟨64, 52, 52⟩, [r0, r18, r46], ⟨352, 192, -64, 304, 304, -16, -16, -1056⟩, ⟨-2, 2, 0, 0, 16, -22, 6, 0⟩, [80, 0, 0, 160, 160, 160, 160, 448, 368, 288, 288, 288, 288, 496, 128, 208, 208, 208, 208, 48, 704, 624, 576, 416, 416, 416, 416, 256, 208, 128], [-1, -3, 0, 8, 0, 0]⟩
private theorem check_f18_31 : accepted factor18 f18_31 := by decide +kernel
def f18_32 : FaceWitness := ⟨⟨64, 64, 40⟩, [r0, r18, r20, r46], ⟨352, 192, -64, 352, 256, 32, -64, -1056⟩, ⟨-2, 2, 0, 0, 16, -26, 10, 0⟩, [80, 48, 48, 208, 160, 160, 112, 448, 368, 336, 288, 288, 240, 496, 128, 256, 208, 208, 160, 48, 704, 624, 576, 464, 416, 416, 368, 256, 208, 128], [-1, -5, 0, 8, 0, 0]⟩
private theorem check_f18_32 : accepted factor18 f18_32 := by decide +kernel
def f18_33 : FaceWitness := ⟨⟨66, 57, 39⟩, [r0, r18, r20, r46], ⟨372, 180, -84, 336, 264, 24, -48, -1044⟩, ⟨-4, 4, 0, 0, 32, -50, 18, 0⟩, [96, 36, 36, 192, 156, 156, 120, 444, 348, 324, 288, 288, 252, 480, 132, 228, 192, 192, 156, 36, 708, 612, 576, 456, 420, 420, 384, 264, 228, 132], [-2, -9, 0, 16, 0, 0]⟩
private theorem check_f18_33 : accepted factor18 f18_33 := by decide +kernel
def factor19 : Factor := ⟨[r0, r57, r62, r55, r51, r13, r18, r15, r16, r12, r11, r54, r53, r52, r20, r19, r17, r14, r61, r60, r59, r58, r30, r29, r28, r27, r26, r25, r24, r23, r22, r21, r56, r50, r49, r48, r47, r46, r45, r44, r43, r42, r41, r40, r39, r38, r37, r36, r35, r34, r33, r32, r31, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1], [r0, r55, r18, r15, r11, r20, r6], [r0, r55, r18, r15, r18, r11, r55, r15, r18, r11, r15, r20, r18, r15, r11, r55, r6, r0, r11, r55, r15, r18, r11, r15, r20, r18, r6, r0, r11, r55, r15, r18, r11, r15, r20, r18, r6, r0, r11, r55, r15, r18, r11, r15, r20, r18, r6, r0, r11, r55, r15, r18, r11, r15, r20, r18, r6, r0, r11, r55, r15, r11, r6]⟩
def f19_0 : FaceWitness := ⟨⟨24, 24, 24⟩, [r0, r18, r11, r15, r6, r11], ⟨240, 240, 240, 144, 48, 48, 48, -1008⟩, ⟨102, 26, 64, -64, -38, -90, -64, 64⟩, [0, 144, 0, 48, 48, 240, 96, 240, 192, 96, 48, 240, 96, 48, 0, 0, 336, 336, 336, 336, 288, 240, 288, 240, 96, 96, 624, 288, 576, 528, 432, 336, 384, 288, 336, 288, 624, 336, 528, 384, 528, 240, 384, 96, 192, 48, 624, 288, 336, 336, 288, 240, 288, 240, 96, 96, 288, 0, 240, 192, 96, 48, 0], [19, -64, 13, 0, 0, 0, 0]⟩
private theorem check_f19_0 : accepted factor19 f19_0 := by decide +kernel
def f19_1 : FaceWitness := ⟨⟨36, 0, 0⟩, [r0, r11, r15, r18, r20], ⟨288, 144, 144, 144, 144, 144, 0, -1008⟩, ⟨522, 502, 760, -760, -512, -512, -512, 512⟩, [72, 216, 0, 0, 0, 216, 0, 216, 216, 0, 0, 288, 72, 72, 72, 72, 360, 288, 360, 288, 360, 360, 288, 288, 144, 72, 576, 288, 576, 576, 360, 288, 360, 288, 216, 216, 648, 360, 576, 360, 504, 288, 288, 72, 288, 72, 576, 216, 360, 288, 360, 288, 288, 216, 72, 0, 288, 72, 216, 216, 0, 0, 0], [5, -512, 0, 0, 124, 0, 0]⟩
private theorem check_f19_1 : accepted factor19 f19_1 := by decide +kernel
def f19_2 : FaceWitness := ⟨⟨40, 28, 28⟩, [r0, r18, r11, r15, r18, r20, r6, r11], ⟨304, 256, 256, 144, 32, 32, -16, -1008⟩, ⟨30, 2, 16, -16, -8, -24, -16, 16⟩, [24, 96, 0, 56, 56, 208, 112, 208, 152, 112, 56, 232, 136, 80, 24, 24, 368, 344, 368, 344, 312, 256, 288, 232, 160, 136, 632, 288, 576, 520, 480, 344, 424, 288, 320, 264, 656, 368, 520, 424, 496, 232, 400, 136, 176, 80, 632, 264, 368, 344, 312, 232, 288, 208, 136, 112, 288, 24, 208, 152, 112, 56, 0], [7, -16, 4, 0, 0, 0, 0]⟩
private theorem check_f19_2 : accepted factor19 f19_2 := by decide +kernel
def f19_3 : FaceWitness := ⟨⟨40, 40, 16⟩, [r0, r18, r11, r15, r20, r18, r6, r11], ⟨304, 304, 208, 144, 80, -16, -16, -1008⟩, ⟨118, 10, 64, -64, -26, -102, -64, 64⟩, [0, 96, 48, 80, 32, 208, 112, 160, 128, 64, 32, 208, 112, 80, 48, 0, 368, 368, 320, 320, 288, 256, 288, 256, 160, 160, 608, 240, 576, 544, 480, 320, 448, 288, 320, 288, 656, 416, 496, 400, 496, 208, 400, 112, 176, 80, 656, 240, 368, 368, 336, 256, 336, 256, 160, 160, 288, 48, 208, 176, 112, 80, 48], [27, -64, 19, 0, 0, 0, 0]⟩
private theorem check_f19_3 : accepted factor19 f19_3 := by decide +kernel
def f19_4 : FaceWitness := ⟨⟨48, 12, 12⟩, [r0, r18, r11, r15, r18, r20, r6, r11], ⟨336, 192, 192, 144, 96, 96, -48, -1008⟩, ⟨8, 46, -6, -16, -16, -16, -16, 16⟩, [72, 144, 0, 24, 24, 192, 48, 192, 168, 48, 24, 264, 120, 96, 72, 72, 384, 312, 384, 312, 360, 336, 288, 264, 192, 120, 600, 288, 576, 552, 432, 312, 408, 288, 240, 216, 672, 384, 552, 408, 480, 264, 336, 120, 240, 96, 600, 216, 384, 312, 360, 264, 288, 192, 120, 48, 288, 72, 192, 168, 48, 24, 0], [-4, -16, 0, 0, 0, 0, 11]⟩
private theorem check_f19_4 : accepted factor19 f19_4 := by decide +kernel
def f19_5 : FaceWitness := ⟨⟨48, 24, 0⟩, [r0, r18, r11, r15, r18, r20, r18, r6], ⟨336, 240, 144, 144, 144, 48, -48, -1008⟩, ⟨66, 406, -88, -128, -128, -128, -128, 128⟩, [48, 144, 48, 48, 0, 192, 48, 144, 144, 0, 0, 240, 96, 96, 96, 48, 384, 336, 336, 288, 336, 336, 288, 288, 192, 144, 576, 240, 576, 576, 432, 288, 432, 288, 240, 240, 672, 432, 528, 384, 480, 240, 336, 96, 240, 96, 624, 192, 384, 336, 384, 288, 336, 240, 144, 96, 288, 96, 192, 192, 48, 48, 48], [-31, -128, 0, 0, 0, 0, 108]⟩
private theorem check_f19_5 : accepted factor19 f19_5 := by decide +kernel
def f19_6 : FaceWitness := ⟨⟨48, 39, 21⟩, [r0, r18, r11, r15, r18, r20, r18, r6, r11], ⟨336, 300, 228, 144, 60, -12, -48, -1008⟩, ⟨32, 0, 16, -16, -6, -26, -16, 16⟩, [18, 72, 36, 78, 42, 192, 120, 156, 114, 84, 42, 210, 138, 96, 54, 18, 384, 366, 348, 330, 306, 264, 288, 246, 192, 174, 618, 252, 576, 534, 504, 330, 462, 288, 312, 270, 672, 420, 498, 426, 480, 210, 408, 138, 168, 96, 654, 234, 384, 366, 342, 246, 324, 228, 174, 156, 288, 54, 192, 150, 120, 78, 36], [8, -16, 5, 0, 0, 0, 0]⟩
private theorem check_f19_6 : accepted factor19 f19_6 := by decide +kernel
def f19_7 : FaceWitness := ⟨⟨48, 48, 48⟩, [r0, r18, r11, r15, r6, r11], ⟨336, 336, 336, 144, -48, -48, -48, -1008⟩, ⟨18, -2, 8, -8, -2, -14, -8, 8⟩, [0, 0, 0, 96, 96, 192, 192, 192, 96, 192, 96, 192, 192, 96, 0, 0, 384, 384, 384, 384, 288, 192, 288, 192, 192, 192, 672, 288, 576, 480, 576, 384, 480, 288, 384, 288, 672, 384, 480, 480, 480, 192, 480, 192, 96, 96, 672, 288, 384, 384, 288, 192, 288, 192, 192, 192, 288, 0, 192, 96, 192, 96, 0], [5, -8, 3, 0, 0, 0, 0]⟩
private theorem check_f19_7 : accepted factor19 f19_7 := by decide +kernel
def f19_8 : FaceWitness := ⟨⟨54, 27, 9⟩, [r0, r18, r11, r15, r18, r20, r18, r6, r11], ⟨360, 252, 180, 144, 108, 36, -72, -1008⟩, ⟨17, 233, -67, -61, -61, -61, -61, 61⟩, [54, 108, 36, 54, 18, 180, 72, 144, 126, 36, 18, 234, 126, 108, 90, 54, 396, 342, 360, 306, 342, 324, 288, 270, 216, 162, 594, 252, 576, 558, 468, 306, 450, 288, 252, 234, 684, 432, 522, 414, 468, 234, 360, 126, 216, 108, 630, 198, 396, 342, 378, 270, 324, 216, 162, 108, 288, 90, 180, 162, 72, 54, 36], [-22, -61, 0, 0, 0, 0, 64]⟩
private theorem check_f19_8 : accepted factor19 f19_8 := by decide +kernel
def f19_9 : FaceWitness := ⟨⟨60, 42, 42⟩, [r0, r18, r11, r15, r18, r20, r6, r11], ⟨384, 312, 312, 144, -24, -24, -96, -1008⟩, ⟨20, -4, 8, -8, -2, -14, -8, 8⟩, [36, 0, 0, 84, 84, 168, 168, 168, 84, 168, 84, 204, 204, 120, 36, 36, 408, 372, 408, 372, 324, 240, 288, 204, 240, 204, 660, 288, 576, 492, 576, 372, 492, 288, 336, 252, 696, 408, 492, 492, 456, 204, 456, 204, 120, 120, 660, 252, 408, 372, 324, 204, 288, 168, 204, 168, 288, 36, 168, 84, 168, 84, 0], [6, -8, 3, 0, 0, 0, 0]⟩
private theorem check_f19_9 : accepted factor19 f19_9 := by decide +kernel
def f19_10 : FaceWitness := ⟨⟨60, 60, 24⟩, [r0, r18, r11, r15, r20, r18, r6, r11], ⟨384, 384, 240, 144, 48, -96, -96, -1008⟩, ⟨18, -2, 8, -8, 0, -16, -8, 8⟩, [0, 0, 72, 120, 48, 168, 168, 96, 48, 96, 48, 168, 168, 120, 72, 0, 408, 408, 336, 336, 288, 240, 288, 240, 240, 240, 624, 216, 576, 528, 576, 336, 528, 288, 336, 288, 696, 480, 456, 456, 456, 168, 456, 168, 120, 120, 696, 216, 408, 408, 360, 240, 360, 240, 240, 240, 288, 72, 168, 120, 168, 120, 72], [5, -8, 4, 0, 0, 0, 0]⟩
private theorem check_f19_10 : accepted factor19 f19_10 := by decide +kernel
def f19_11 : FaceWitness := ⟨⟨60, 60, 60⟩, [r0, r18, r11, r15, r6, r11, r55], ⟨312, 312, 312, 216, -24, -24, -24, -1080⟩, ⟨8, 0, 4, -4, -2, -6, -4, 4⟩, [0, 72, 0, 120, 120, 240, 168, 240, 120, 168, 48, 240, 168, 120, 0, 0, 408, 408, 408, 408, 288, 240, 288, 240, 168, 168, 696, 288, 648, 528, 576, 408, 456, 288, 408, 288, 696, 408, 528, 456, 528, 240, 456, 168, 120, 48, 696, 288, 408, 408, 288, 240, 288, 240, 168, 168, 288, 0, 240, 120, 168, 48, 0], [2, -4, 1, 0, 0, 0, 0]⟩
private theorem check_f19_11 : accepted factor19 f19_11 := by decide +kernel
def f19_12 : FaceWitness := ⟨⟨64, 52, 28⟩, [r0, r18, r11, r15, r18, r20, r18, r6, r11], ⟨400, 352, 256, 144, 32, -64, -112, -1008⟩, ⟨20, -4, 8, -8, -2, -14, -8, 8⟩, [24, 0, 48, 104, 56, 160, 160, 112, 56, 112, 56, 184, 184, 128, 72, 24, 416, 392, 368, 344, 312, 256, 288, 232, 256, 232, 632, 240, 576, 520, 576, 344, 520, 288, 320, 264, 704, 464, 472, 472, 448, 184, 448, 184, 128, 128, 680, 216, 416, 392, 360, 232, 336, 208, 232, 208, 288, 72, 160, 104, 160, 104, 48], [6, -8, 3, 0, 0, 0, 0]⟩
private theorem check_f19_12 : accepted factor19 f19_12 := by decide +kernel
def f19_13 : FaceWitness := ⟨⟨64, 52, 52⟩, [r0, r18, r11, r15, r18, r20, r6, r11, r55], ⟨352, 304, 304, 192, -16, -16, -64, -1056⟩, ⟨18, -2, 8, -8, -4, -12, -8, 8⟩, [24, 48, 0, 104, 104, 208, 160, 208, 104, 160, 56, 232, 184, 128, 24, 24, 416, 392, 416, 392, 312, 256, 288, 232, 208, 184, 680, 288, 624, 520, 576, 392, 472, 288, 368, 264, 704, 416, 520, 472, 496, 232, 448, 184, 128, 80, 680, 264, 416, 392, 312, 232, 288, 208, 184, 160, 288, 24, 208, 104, 160, 56, 0], [5, -8, 2, 0, 0, 0, 0]⟩
private theorem check_f19_13 : accepted factor19 f19_13 := by decide +kernel
def f19_14 : FaceWitness := ⟨⟨64, 64, 40⟩, [r0, r18, r11, r15, r20, r18, r6, r11, r55], ⟨352, 352, 256, 192, 32, -64, -64, -1056⟩, ⟨16, 0, 8, -8, -2, -14, -8, 8⟩, [0, 48, 48, 128, 80, 208, 160, 160, 80, 112, 32, 208, 160, 128, 48, 0, 416, 416, 368, 368, 288, 256, 288, 256, 208, 208, 656, 240, 624, 544, 576, 368, 496, 288, 368, 288, 704, 464, 496, 448, 496, 208, 448, 160, 128, 80, 704, 240, 416, 416, 336, 256, 336, 256, 208, 208, 288, 48, 208, 128, 160, 80, 48], [4, -8, 3, 0, 0, 0, 0]⟩
private theorem check_f19_14 : accepted factor19 f19_14 := by decide +kernel
def f19_15 : FaceWitness := ⟨⟨66, 57, 39⟩, [r0, r18, r11, r15, r18, r20, r18, r6, r11, r55], ⟨372, 336, 264, 180, 24, -48, -84, -1044⟩, ⟨18, -2, 8, -8, -2, -14, -8, 8⟩, [18, 36, 36, 114, 78, 192, 156, 156, 78, 120, 42, 210, 174, 132, 54, 18, 420, 402, 384, 366, 306, 264, 288, 246, 228, 210, 654, 252, 612, 534, 576, 366, 498, 288, 348, 270, 708, 456, 498, 462, 480, 210, 444, 174, 132, 96, 690, 234, 420, 402, 342, 246, 324, 228, 210, 192, 288, 54, 192, 114, 156, 78, 36], [5, -8, 3, 0, 0, 0, 0]⟩
private theorem check_f19_15 : accepted factor19 f19_15 := by decide +kernel

structure Angles where
  /-- Four rows in units of 1/12: the constant and three formal coefficients. -/
  rat : Z8
  b : Z8
  c : Z8
  d : Z8
  deriving DecidableEq
def central (o : Angles) (r : Z8) : Bool :=
  dotI o.rat r % 24 == 0 && dotI o.b r == 0 && dotI o.c r == 0 && dotI o.d r == 0
def centralPos (o : Angles) := positive.filter (central o)
def sameAngle (o : Angles) (i j : Fin 7) : Bool :=
  let a := i.castSucc
  let b := j.castSucc
  (o.rat.atFin a - o.rat.atFin b) % 12 == 0 &&
  o.b.atFin a == o.b.atFin b && o.c.atFin a == o.c.atFin b && o.d.atFin a == o.d.atFin b
def angularGroups (o : Angles) : List (List (Fin 7)) :=
  let slots : List (Fin 7) := [0,1,2,3,4,5,6]
  (slots.map fun i => slots.filter (sameAngle o i)).eraseDups
def velocity (s : Triple) : Z8 := ⟨0,s.x,-s.x,s.y,-s.y,s.z,-s.z,0⟩
def hermitian (o : Angles) (s : Triple) : Bool :=
  (angularGroups o).all fun g =>
    let vals := g.map fun i => (velocity s).atFin i.castSucc
    decide (vals.Perm (vals.map (- ·)))
def g2Signs (o : Angles) : List (ℤ × ℤ) :=
  ([(1,1),(1,-1),(-1,1),(-1,-1)] : List (ℤ × ℤ)).filter fun (j,k) =>
    central o ⟨0,2,0,2*j,0,2*k,0,0⟩
def eligible (o : Angles) (s : Triple) : Bool :=
  (s.x.natAbs < 72 && s.y.natAbs < 72 && s.z.natAbs < 72) && hermitian o s &&
  !(g2Signs o).any (fun (j,k) => s.x + j*s.y + k*s.z == 0)

structure Lift where
  source : Triple
  swaps : List Z8
  deriving DecidableEq
structure Block where
  cert : FaceWitness
  lifts : List Lift
  deriving DecidableEq
def sources (bs : List Block) : List Triple := bs.flatMap fun b => b.lifts.map Lift.source
def angularSignature (o : Angles) (s : Triple) : List (List ℤ) :=
  (angularGroups o).map fun g =>
    (g.map (fun i => (velocity s).atFin i.castSucc)).insertionSort (· ≤ ·)
def liftsValid (o : Angles) (b : Block) : Prop :=
  eligible o b.cert.face ∧ ∀ l ∈ b.lifts, l.swaps ⊆ centralPos o ∧ l.swaps ⊆ gradeZero ∧
      angularSignature o l.source = angularSignature o b.cert.face ∧
      march l.swaps (raw l.source) = some (raw b.cert.face)
instance (o : Angles) (b : Block) : Decidable (liftsValid o b) := by unfold liftsValid; infer_instance

theorem weyl_append (a b : List Z8) (p : V ℚ) : weyl (a++b) p = weyl b (weyl a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons a as ih => exact ih _

private def cellChunk0 : List Triple := [⟨-72, -72, -72⟩, ⟨-36, -72, -72⟩, ⟨0, -72, -72⟩, ⟨36, -72, -72⟩, ⟨72, -72, -72⟩, ⟨-72, -36, -72⟩, ⟨-60, -36, -72⟩, ⟨-54, -18, -72⟩, ⟨-36, -12, -72⟩, ⟨-54, -54, -72⟩, ⟨-36, -36, -72⟩, ⟨-18, -18, -72⟩, ⟨-36, -60, -72⟩, ⟨-18, -54, -72⟩, ⟨-12, -36, -72⟩, ⟨0, -36, -72⟩, ⟨12, -36, -72⟩, ⟨18, -18, -72⟩, ⟨36, -12, -72⟩, ⟨18, -54, -72⟩, ⟨36, -36, -72⟩, ⟨54, -18, -72⟩, ⟨36, -60, -72⟩, ⟨54, -54, -72⟩]
private def cellChunk1 : List Triple := [⟨60, -36, -72⟩, ⟨72, -36, -72⟩, ⟨-72, 0, -72⟩, ⟨-36, 0, -72⟩, ⟨0, 0, -72⟩, ⟨36, 0, -72⟩, ⟨72, 0, -72⟩, ⟨-72, 36, -72⟩, ⟨-60, 36, -72⟩, ⟨-54, 54, -72⟩, ⟨-36, 60, -72⟩, ⟨-54, 18, -72⟩, ⟨-36, 36, -72⟩, ⟨-18, 54, -72⟩, ⟨-36, 12, -72⟩, ⟨-18, 18, -72⟩, ⟨-12, 36, -72⟩, ⟨0, 36, -72⟩, ⟨12, 36, -72⟩, ⟨18, 54, -72⟩, ⟨36, 60, -72⟩, ⟨18, 18, -72⟩, ⟨36, 36, -72⟩, ⟨54, 54, -72⟩]
private def cellChunk2 : List Triple := [⟨36, 12, -72⟩, ⟨54, 18, -72⟩, ⟨60, 36, -72⟩, ⟨72, 36, -72⟩, ⟨-72, 72, -72⟩, ⟨-36, 72, -72⟩, ⟨0, 72, -72⟩, ⟨36, 72, -72⟩, ⟨72, 72, -72⟩, ⟨-72, -72, -36⟩, ⟨-60, -72, -36⟩, ⟨-54, -72, -54⟩, ⟨-36, -72, -60⟩, ⟨-54, -72, -18⟩, ⟨-36, -72, -36⟩, ⟨-18, -72, -54⟩, ⟨-36, -72, -12⟩, ⟨-18, -72, -18⟩, ⟨-12, -72, -36⟩, ⟨0, -72, -36⟩, ⟨12, -72, -36⟩, ⟨18, -72, -18⟩, ⟨36, -72, -12⟩, ⟨18, -72, -54⟩]
private def cellChunk3 : List Triple := [⟨36, -72, -36⟩, ⟨54, -72, -18⟩, ⟨36, -72, -60⟩, ⟨54, -72, -54⟩, ⟨60, -72, -36⟩, ⟨72, -72, -36⟩, ⟨-72, -36, -12⟩, ⟨-54, -27, -9⟩, ⟨-72, -54, -18⟩, ⟨-48, -36, -12⟩, ⟨-72, -60, -36⟩, ⟨-66, -57, -39⟩, ⟨-64, -52, -28⟩, ⟨-48, -39, -21⟩, ⟨-64, -64, -40⟩, ⟨-60, -60, -24⟩, ⟨-40, -40, -16⟩, ⟨-57, -66, -39⟩, ⟨-52, -64, -28⟩, ⟨-39, -48, -21⟩, ⟨-52, -64, -52⟩, ⟨-42, -60, -42⟩, ⟨-28, -40, -28⟩, ⟨-39, -66, -57⟩]
private def cellChunk4 : List Triple := [⟨-28, -64, -52⟩, ⟨-21, -48, -39⟩, ⟨-36, -48, -12⟩, ⟨-18, -36, -18⟩, ⟨-12, -48, -36⟩, ⟨-27, -54, -9⟩, ⟨-12, -48, -12⟩, ⟨-9, -54, -27⟩, ⟨0, -48, -24⟩, ⟨9, -54, -27⟩, ⟨12, -48, -36⟩, ⟨21, -48, -39⟩, ⟨12, -48, -12⟩, ⟨18, -36, -18⟩, ⟨28, -40, -28⟩, ⟨27, -54, -9⟩, ⟨36, -48, -12⟩, ⟨39, -48, -21⟩, ⟨40, -40, -16⟩, ⟨48, -39, -21⟩, ⟨48, -36, -12⟩, ⟨54, -27, -9⟩, ⟨72, -36, -12⟩, ⟨28, -64, -52⟩]
private def cellChunk5 : List Triple := [⟨42, -60, -42⟩, ⟨52, -64, -28⟩, ⟨60, -60, -24⟩, ⟨64, -52, -28⟩, ⟨72, -54, -18⟩, ⟨39, -66, -57⟩, ⟨52, -64, -52⟩, ⟨57, -66, -39⟩, ⟨64, -64, -40⟩, ⟨66, -57, -39⟩, ⟨72, -60, -36⟩, ⟨-72, -18, -18⟩, ⟨-48, -12, -12⟩, ⟨-72, -36, -36⟩, ⟨-36, -18, -18⟩, ⟨-72, -54, -54⟩, ⟨-64, -52, -52⟩, ⟨-60, -42, -42⟩, ⟨-40, -28, -28⟩, ⟨-60, -60, -60⟩, ⟨-48, -48, -48⟩, ⟨-24, -24, -24⟩, ⟨-40, -64, -64⟩, ⟨-24, -60, -60⟩]
private def cellChunk6 : List Triple := [⟨-16, -40, -40⟩, ⟨0, -36, -36⟩, ⟨16, -40, -40⟩, ⟨24, -24, -24⟩, ⟨40, -28, -28⟩, ⟨36, -18, -18⟩, ⟨48, -12, -12⟩, ⟨72, -18, -18⟩, ⟨24, -60, -60⟩, ⟨48, -48, -48⟩, ⟨60, -42, -42⟩, ⟨72, -36, -36⟩, ⟨40, -64, -64⟩, ⟨60, -60, -60⟩, ⟨64, -52, -52⟩, ⟨72, -54, -54⟩, ⟨-72, -12, -36⟩, ⟨-54, -9, -27⟩, ⟨-72, -18, -54⟩, ⟨-48, -12, -36⟩, ⟨-72, -36, -60⟩, ⟨-66, -39, -57⟩, ⟨-64, -28, -52⟩, ⟨-48, -21, -39⟩]
private def cellChunk7 : List Triple := [⟨-64, -40, -64⟩, ⟨-60, -24, -60⟩, ⟨-40, -16, -40⟩, ⟨-57, -39, -66⟩, ⟨-52, -28, -64⟩, ⟨-39, -21, -48⟩, ⟨-36, -12, -48⟩, ⟨-27, -9, -54⟩, ⟨-52, -52, -64⟩, ⟨-42, -42, -60⟩, ⟨-28, -28, -40⟩, ⟨-18, -18, -36⟩, ⟨-12, -12, -48⟩, ⟨-39, -57, -66⟩, ⟨-28, -52, -64⟩, ⟨-21, -39, -48⟩, ⟨-12, -36, -48⟩, ⟨-9, -27, -54⟩, ⟨0, -24, -48⟩, ⟨9, -27, -54⟩, ⟨12, -12, -48⟩, ⟨27, -9, -54⟩, ⟨12, -36, -48⟩, ⟨18, -18, -36⟩]
private def cellChunk8 : List Triple := [⟨36, -12, -48⟩, ⟨21, -39, -48⟩, ⟨28, -28, -40⟩, ⟨39, -21, -48⟩, ⟨40, -16, -40⟩, ⟨48, -21, -39⟩, ⟨48, -12, -36⟩, ⟨54, -9, -27⟩, ⟨72, -12, -36⟩, ⟨28, -52, -64⟩, ⟨42, -42, -60⟩, ⟨52, -28, -64⟩, ⟨60, -24, -60⟩, ⟨64, -28, -52⟩, ⟨72, -18, -54⟩, ⟨39, -57, -66⟩, ⟨52, -52, -64⟩, ⟨57, -39, -66⟩, ⟨64, -40, -64⟩, ⟨66, -39, -57⟩, ⟨72, -36, -60⟩, ⟨-72, 0, -36⟩, ⟨-48, 0, -24⟩, ⟨-36, 0, -36⟩]
private def cellChunk9 : List Triple := [⟨-24, 0, -48⟩, ⟨0, 0, -36⟩, ⟨24, 0, -48⟩, ⟨36, 0, -36⟩, ⟨48, 0, -24⟩, ⟨72, 0, -36⟩, ⟨-72, 36, -60⟩, ⟨-66, 39, -57⟩, ⟨-64, 40, -64⟩, ⟨-57, 39, -66⟩, ⟨-52, 52, -64⟩, ⟨-39, 57, -66⟩, ⟨-72, 18, -54⟩, ⟨-64, 28, -52⟩, ⟨-60, 24, -60⟩, ⟨-52, 28, -64⟩, ⟨-42, 42, -60⟩, ⟨-28, 52, -64⟩, ⟨-72, 12, -36⟩, ⟨-54, 9, -27⟩, ⟨-48, 12, -36⟩, ⟨-48, 21, -39⟩, ⟨-40, 16, -40⟩, ⟨-39, 21, -48⟩]
private def cellChunk10 : List Triple := [⟨-28, 28, -40⟩, ⟨-21, 39, -48⟩, ⟨-36, 12, -48⟩, ⟨-18, 18, -36⟩, ⟨-12, 36, -48⟩, ⟨-27, 9, -54⟩, ⟨-12, 12, -48⟩, ⟨-9, 27, -54⟩, ⟨0, 24, -48⟩, ⟨9, 27, -54⟩, ⟨12, 36, -48⟩, ⟨21, 39, -48⟩, ⟨28, 52, -64⟩, ⟨39, 57, -66⟩, ⟨12, 12, -48⟩, ⟨18, 18, -36⟩, ⟨28, 28, -40⟩, ⟨42, 42, -60⟩, ⟨52, 52, -64⟩, ⟨27, 9, -54⟩, ⟨36, 12, -48⟩, ⟨39, 21, -48⟩, ⟨52, 28, -64⟩, ⟨57, 39, -66⟩]
private def cellChunk11 : List Triple := [⟨40, 16, -40⟩, ⟨60, 24, -60⟩, ⟨64, 40, -64⟩, ⟨48, 21, -39⟩, ⟨64, 28, -52⟩, ⟨66, 39, -57⟩, ⟨72, 36, -60⟩, ⟨48, 12, -36⟩, ⟨72, 18, -54⟩, ⟨54, 9, -27⟩, ⟨72, 12, -36⟩, ⟨-72, 54, -54⟩, ⟨-64, 52, -52⟩, ⟨-60, 60, -60⟩, ⟨-40, 64, -64⟩, ⟨-72, 36, -36⟩, ⟨-60, 42, -42⟩, ⟨-48, 48, -48⟩, ⟨-24, 60, -60⟩, ⟨-72, 18, -18⟩, ⟨-48, 12, -12⟩, ⟨-36, 18, -18⟩, ⟨-40, 28, -28⟩, ⟨-24, 24, -24⟩]
private def cellChunk12 : List Triple := [⟨-16, 40, -40⟩, ⟨0, 36, -36⟩, ⟨16, 40, -40⟩, ⟨24, 60, -60⟩, ⟨40, 64, -64⟩, ⟨24, 24, -24⟩, ⟨48, 48, -48⟩, ⟨60, 60, -60⟩, ⟨40, 28, -28⟩, ⟨60, 42, -42⟩, ⟨64, 52, -52⟩, ⟨72, 54, -54⟩, ⟨36, 18, -18⟩, ⟨72, 36, -36⟩, ⟨48, 12, -12⟩, ⟨72, 18, -18⟩, ⟨-72, 60, -36⟩, ⟨-66, 57, -39⟩, ⟨-64, 64, -40⟩, ⟨-57, 66, -39⟩, ⟨-52, 64, -52⟩, ⟨-39, 66, -57⟩, ⟨-72, 54, -18⟩, ⟨-64, 52, -28⟩]
private def cellChunk13 : List Triple := [⟨-60, 60, -24⟩, ⟨-52, 64, -28⟩, ⟨-42, 60, -42⟩, ⟨-28, 64, -52⟩, ⟨-72, 36, -12⟩, ⟨-54, 27, -9⟩, ⟨-48, 36, -12⟩, ⟨-48, 39, -21⟩, ⟨-40, 40, -16⟩, ⟨-39, 48, -21⟩, ⟨-36, 48, -12⟩, ⟨-27, 54, -9⟩, ⟨-28, 40, -28⟩, ⟨-18, 36, -18⟩, ⟨-12, 48, -12⟩, ⟨-21, 48, -39⟩, ⟨-12, 48, -36⟩, ⟨-9, 54, -27⟩, ⟨0, 48, -24⟩, ⟨9, 54, -27⟩, ⟨12, 48, -12⟩, ⟨27, 54, -9⟩, ⟨12, 48, -36⟩, ⟨18, 36, -18⟩]
private def cellChunk14 : List Triple := [⟨36, 48, -12⟩, ⟨21, 48, -39⟩, ⟨28, 64, -52⟩, ⟨39, 66, -57⟩, ⟨28, 40, -28⟩, ⟨42, 60, -42⟩, ⟨52, 64, -52⟩, ⟨39, 48, -21⟩, ⟨52, 64, -28⟩, ⟨57, 66, -39⟩, ⟨40, 40, -16⟩, ⟨60, 60, -24⟩, ⟨64, 64, -40⟩, ⟨48, 39, -21⟩, ⟨64, 52, -28⟩, ⟨66, 57, -39⟩, ⟨72, 60, -36⟩, ⟨48, 36, -12⟩, ⟨72, 54, -18⟩, ⟨54, 27, -9⟩, ⟨72, 36, -12⟩, ⟨-72, 72, -36⟩, ⟨-60, 72, -36⟩, ⟨-54, 72, -54⟩]
private def cellChunk15 : List Triple := [⟨-36, 72, -60⟩, ⟨-54, 72, -18⟩, ⟨-36, 72, -36⟩, ⟨-18, 72, -54⟩, ⟨-36, 72, -12⟩, ⟨-18, 72, -18⟩, ⟨-12, 72, -36⟩, ⟨0, 72, -36⟩, ⟨12, 72, -36⟩, ⟨18, 72, -18⟩, ⟨36, 72, -12⟩, ⟨18, 72, -54⟩, ⟨36, 72, -36⟩, ⟨54, 72, -18⟩, ⟨36, 72, -60⟩, ⟨54, 72, -54⟩, ⟨60, 72, -36⟩, ⟨72, 72, -36⟩, ⟨-72, -72, 0⟩, ⟨-36, -72, 0⟩, ⟨0, -72, 0⟩, ⟨36, -72, 0⟩, ⟨72, -72, 0⟩, ⟨-72, -36, 0⟩]
private def cellChunk16 : List Triple := [⟨-48, -24, 0⟩, ⟨-36, -36, 0⟩, ⟨-24, -48, 0⟩, ⟨0, -36, 0⟩, ⟨24, -48, 0⟩, ⟨36, -36, 0⟩, ⟨48, -24, 0⟩, ⟨72, -36, 0⟩, ⟨-72, 0, 0⟩, ⟨-36, 0, 0⟩, ⟨0, 0, 0⟩, ⟨36, 0, 0⟩, ⟨72, 0, 0⟩, ⟨-72, 36, 0⟩, ⟨-48, 24, 0⟩, ⟨-36, 36, 0⟩, ⟨-24, 48, 0⟩, ⟨0, 36, 0⟩, ⟨24, 48, 0⟩, ⟨36, 36, 0⟩, ⟨48, 24, 0⟩, ⟨72, 36, 0⟩, ⟨-72, 72, 0⟩, ⟨-36, 72, 0⟩]
private def cellChunk17 : List Triple := [⟨0, 72, 0⟩, ⟨36, 72, 0⟩, ⟨72, 72, 0⟩, ⟨-72, -72, 36⟩, ⟨-60, -72, 36⟩, ⟨-54, -72, 54⟩, ⟨-36, -72, 60⟩, ⟨-54, -72, 18⟩, ⟨-36, -72, 36⟩, ⟨-18, -72, 54⟩, ⟨-36, -72, 12⟩, ⟨-18, -72, 18⟩, ⟨-12, -72, 36⟩, ⟨0, -72, 36⟩, ⟨12, -72, 36⟩, ⟨18, -72, 18⟩, ⟨36, -72, 12⟩, ⟨18, -72, 54⟩, ⟨36, -72, 36⟩, ⟨54, -72, 18⟩, ⟨36, -72, 60⟩, ⟨54, -72, 54⟩, ⟨60, -72, 36⟩, ⟨72, -72, 36⟩]
private def cellChunk18 : List Triple := [⟨-72, -36, 12⟩, ⟨-54, -27, 9⟩, ⟨-72, -54, 18⟩, ⟨-48, -36, 12⟩, ⟨-72, -60, 36⟩, ⟨-66, -57, 39⟩, ⟨-64, -52, 28⟩, ⟨-48, -39, 21⟩, ⟨-64, -64, 40⟩, ⟨-60, -60, 24⟩, ⟨-40, -40, 16⟩, ⟨-57, -66, 39⟩, ⟨-52, -64, 28⟩, ⟨-39, -48, 21⟩, ⟨-52, -64, 52⟩, ⟨-42, -60, 42⟩, ⟨-28, -40, 28⟩, ⟨-39, -66, 57⟩, ⟨-28, -64, 52⟩, ⟨-21, -48, 39⟩, ⟨-36, -48, 12⟩, ⟨-18, -36, 18⟩, ⟨-12, -48, 36⟩, ⟨-27, -54, 9⟩]
private def cellChunk19 : List Triple := [⟨-12, -48, 12⟩, ⟨-9, -54, 27⟩, ⟨0, -48, 24⟩, ⟨9, -54, 27⟩, ⟨12, -48, 36⟩, ⟨21, -48, 39⟩, ⟨12, -48, 12⟩, ⟨18, -36, 18⟩, ⟨28, -40, 28⟩, ⟨27, -54, 9⟩, ⟨36, -48, 12⟩, ⟨39, -48, 21⟩, ⟨40, -40, 16⟩, ⟨48, -39, 21⟩, ⟨48, -36, 12⟩, ⟨54, -27, 9⟩, ⟨72, -36, 12⟩, ⟨28, -64, 52⟩, ⟨42, -60, 42⟩, ⟨52, -64, 28⟩, ⟨60, -60, 24⟩, ⟨64, -52, 28⟩, ⟨72, -54, 18⟩, ⟨39, -66, 57⟩]
private def cellChunk20 : List Triple := [⟨52, -64, 52⟩, ⟨57, -66, 39⟩, ⟨64, -64, 40⟩, ⟨66, -57, 39⟩, ⟨72, -60, 36⟩, ⟨-72, -18, 18⟩, ⟨-48, -12, 12⟩, ⟨-72, -36, 36⟩, ⟨-36, -18, 18⟩, ⟨-72, -54, 54⟩, ⟨-64, -52, 52⟩, ⟨-60, -42, 42⟩, ⟨-40, -28, 28⟩, ⟨-60, -60, 60⟩, ⟨-48, -48, 48⟩, ⟨-24, -24, 24⟩, ⟨-40, -64, 64⟩, ⟨-24, -60, 60⟩, ⟨-16, -40, 40⟩, ⟨0, -36, 36⟩, ⟨16, -40, 40⟩, ⟨24, -24, 24⟩, ⟨40, -28, 28⟩, ⟨36, -18, 18⟩]
private def cellChunk21 : List Triple := [⟨48, -12, 12⟩, ⟨72, -18, 18⟩, ⟨24, -60, 60⟩, ⟨48, -48, 48⟩, ⟨60, -42, 42⟩, ⟨72, -36, 36⟩, ⟨40, -64, 64⟩, ⟨60, -60, 60⟩, ⟨64, -52, 52⟩, ⟨72, -54, 54⟩, ⟨-72, -12, 36⟩, ⟨-54, -9, 27⟩, ⟨-72, -18, 54⟩, ⟨-48, -12, 36⟩, ⟨-72, -36, 60⟩, ⟨-66, -39, 57⟩, ⟨-64, -28, 52⟩, ⟨-48, -21, 39⟩, ⟨-64, -40, 64⟩, ⟨-60, -24, 60⟩, ⟨-40, -16, 40⟩, ⟨-57, -39, 66⟩, ⟨-52, -28, 64⟩, ⟨-39, -21, 48⟩]
private def cellChunk22 : List Triple := [⟨-36, -12, 48⟩, ⟨-27, -9, 54⟩, ⟨-52, -52, 64⟩, ⟨-42, -42, 60⟩, ⟨-28, -28, 40⟩, ⟨-18, -18, 36⟩, ⟨-12, -12, 48⟩, ⟨-39, -57, 66⟩, ⟨-28, -52, 64⟩, ⟨-21, -39, 48⟩, ⟨-12, -36, 48⟩, ⟨-9, -27, 54⟩, ⟨0, -24, 48⟩, ⟨9, -27, 54⟩, ⟨12, -12, 48⟩, ⟨27, -9, 54⟩, ⟨12, -36, 48⟩, ⟨18, -18, 36⟩, ⟨36, -12, 48⟩, ⟨21, -39, 48⟩, ⟨28, -28, 40⟩, ⟨39, -21, 48⟩, ⟨40, -16, 40⟩, ⟨48, -21, 39⟩]
private def cellChunk23 : List Triple := [⟨48, -12, 36⟩, ⟨54, -9, 27⟩, ⟨72, -12, 36⟩, ⟨28, -52, 64⟩, ⟨42, -42, 60⟩, ⟨52, -28, 64⟩, ⟨60, -24, 60⟩, ⟨64, -28, 52⟩, ⟨72, -18, 54⟩, ⟨39, -57, 66⟩, ⟨52, -52, 64⟩, ⟨57, -39, 66⟩, ⟨64, -40, 64⟩, ⟨66, -39, 57⟩, ⟨72, -36, 60⟩, ⟨-72, 0, 36⟩, ⟨-48, 0, 24⟩, ⟨-36, 0, 36⟩, ⟨-24, 0, 48⟩, ⟨0, 0, 36⟩, ⟨24, 0, 48⟩, ⟨36, 0, 36⟩, ⟨48, 0, 24⟩, ⟨72, 0, 36⟩]
private def cellChunk24 : List Triple := [⟨-72, 36, 60⟩, ⟨-66, 39, 57⟩, ⟨-64, 40, 64⟩, ⟨-57, 39, 66⟩, ⟨-52, 52, 64⟩, ⟨-39, 57, 66⟩, ⟨-72, 18, 54⟩, ⟨-64, 28, 52⟩, ⟨-60, 24, 60⟩, ⟨-52, 28, 64⟩, ⟨-42, 42, 60⟩, ⟨-28, 52, 64⟩, ⟨-72, 12, 36⟩, ⟨-54, 9, 27⟩, ⟨-48, 12, 36⟩, ⟨-48, 21, 39⟩, ⟨-40, 16, 40⟩, ⟨-39, 21, 48⟩, ⟨-28, 28, 40⟩, ⟨-21, 39, 48⟩, ⟨-36, 12, 48⟩, ⟨-18, 18, 36⟩, ⟨-12, 36, 48⟩, ⟨-27, 9, 54⟩]
private def cellChunk25 : List Triple := [⟨-12, 12, 48⟩, ⟨-9, 27, 54⟩, ⟨0, 24, 48⟩, ⟨9, 27, 54⟩, ⟨12, 36, 48⟩, ⟨21, 39, 48⟩, ⟨28, 52, 64⟩, ⟨39, 57, 66⟩, ⟨12, 12, 48⟩, ⟨18, 18, 36⟩, ⟨28, 28, 40⟩, ⟨42, 42, 60⟩, ⟨52, 52, 64⟩, ⟨27, 9, 54⟩, ⟨36, 12, 48⟩, ⟨39, 21, 48⟩, ⟨52, 28, 64⟩, ⟨57, 39, 66⟩, ⟨40, 16, 40⟩, ⟨60, 24, 60⟩, ⟨64, 40, 64⟩, ⟨48, 21, 39⟩, ⟨64, 28, 52⟩, ⟨66, 39, 57⟩]
private def cellChunk26 : List Triple := [⟨72, 36, 60⟩, ⟨48, 12, 36⟩, ⟨72, 18, 54⟩, ⟨54, 9, 27⟩, ⟨72, 12, 36⟩, ⟨-72, 54, 54⟩, ⟨-64, 52, 52⟩, ⟨-60, 60, 60⟩, ⟨-40, 64, 64⟩, ⟨-72, 36, 36⟩, ⟨-60, 42, 42⟩, ⟨-48, 48, 48⟩, ⟨-24, 60, 60⟩, ⟨-72, 18, 18⟩, ⟨-48, 12, 12⟩, ⟨-36, 18, 18⟩, ⟨-40, 28, 28⟩, ⟨-24, 24, 24⟩, ⟨-16, 40, 40⟩, ⟨0, 36, 36⟩, ⟨16, 40, 40⟩, ⟨24, 60, 60⟩, ⟨40, 64, 64⟩, ⟨24, 24, 24⟩]
private def cellChunk27 : List Triple := [⟨48, 48, 48⟩, ⟨60, 60, 60⟩, ⟨40, 28, 28⟩, ⟨60, 42, 42⟩, ⟨64, 52, 52⟩, ⟨72, 54, 54⟩, ⟨36, 18, 18⟩, ⟨72, 36, 36⟩, ⟨48, 12, 12⟩, ⟨72, 18, 18⟩, ⟨-72, 60, 36⟩, ⟨-66, 57, 39⟩, ⟨-64, 64, 40⟩, ⟨-57, 66, 39⟩, ⟨-52, 64, 52⟩, ⟨-39, 66, 57⟩, ⟨-72, 54, 18⟩, ⟨-64, 52, 28⟩, ⟨-60, 60, 24⟩, ⟨-52, 64, 28⟩, ⟨-42, 60, 42⟩, ⟨-28, 64, 52⟩, ⟨-72, 36, 12⟩, ⟨-54, 27, 9⟩]
private def cellChunk28 : List Triple := [⟨-48, 36, 12⟩, ⟨-48, 39, 21⟩, ⟨-40, 40, 16⟩, ⟨-39, 48, 21⟩, ⟨-36, 48, 12⟩, ⟨-27, 54, 9⟩, ⟨-28, 40, 28⟩, ⟨-18, 36, 18⟩, ⟨-12, 48, 12⟩, ⟨-21, 48, 39⟩, ⟨-12, 48, 36⟩, ⟨-9, 54, 27⟩, ⟨0, 48, 24⟩, ⟨9, 54, 27⟩, ⟨12, 48, 12⟩, ⟨27, 54, 9⟩, ⟨12, 48, 36⟩, ⟨18, 36, 18⟩, ⟨36, 48, 12⟩, ⟨21, 48, 39⟩, ⟨28, 64, 52⟩, ⟨39, 66, 57⟩, ⟨28, 40, 28⟩, ⟨42, 60, 42⟩]
private def cellChunk29 : List Triple := [⟨52, 64, 52⟩, ⟨39, 48, 21⟩, ⟨52, 64, 28⟩, ⟨57, 66, 39⟩, ⟨40, 40, 16⟩, ⟨60, 60, 24⟩, ⟨64, 64, 40⟩, ⟨48, 39, 21⟩, ⟨64, 52, 28⟩, ⟨66, 57, 39⟩, ⟨72, 60, 36⟩, ⟨48, 36, 12⟩, ⟨72, 54, 18⟩, ⟨54, 27, 9⟩, ⟨72, 36, 12⟩, ⟨-72, 72, 36⟩, ⟨-60, 72, 36⟩, ⟨-54, 72, 54⟩, ⟨-36, 72, 60⟩, ⟨-54, 72, 18⟩, ⟨-36, 72, 36⟩, ⟨-18, 72, 54⟩, ⟨-36, 72, 12⟩, ⟨-18, 72, 18⟩]
private def cellChunk30 : List Triple := [⟨-12, 72, 36⟩, ⟨0, 72, 36⟩, ⟨12, 72, 36⟩, ⟨18, 72, 18⟩, ⟨36, 72, 12⟩, ⟨18, 72, 54⟩, ⟨36, 72, 36⟩, ⟨54, 72, 18⟩, ⟨36, 72, 60⟩, ⟨54, 72, 54⟩, ⟨60, 72, 36⟩, ⟨72, 72, 36⟩, ⟨-72, -72, 72⟩, ⟨-36, -72, 72⟩, ⟨0, -72, 72⟩, ⟨36, -72, 72⟩, ⟨72, -72, 72⟩, ⟨-72, -36, 72⟩, ⟨-60, -36, 72⟩, ⟨-54, -18, 72⟩, ⟨-36, -12, 72⟩, ⟨-54, -54, 72⟩, ⟨-36, -36, 72⟩, ⟨-18, -18, 72⟩]
private def cellChunk31 : List Triple := [⟨-36, -60, 72⟩, ⟨-18, -54, 72⟩, ⟨-12, -36, 72⟩, ⟨0, -36, 72⟩, ⟨12, -36, 72⟩, ⟨18, -18, 72⟩, ⟨36, -12, 72⟩, ⟨18, -54, 72⟩, ⟨36, -36, 72⟩, ⟨54, -18, 72⟩, ⟨36, -60, 72⟩, ⟨54, -54, 72⟩, ⟨60, -36, 72⟩, ⟨72, -36, 72⟩, ⟨-72, 0, 72⟩, ⟨-36, 0, 72⟩, ⟨0, 0, 72⟩, ⟨36, 0, 72⟩, ⟨72, 0, 72⟩, ⟨-72, 36, 72⟩, ⟨-60, 36, 72⟩, ⟨-54, 54, 72⟩, ⟨-36, 60, 72⟩, ⟨-54, 18, 72⟩]
private def cellChunk32 : List Triple := [⟨-36, 36, 72⟩, ⟨-18, 54, 72⟩, ⟨-36, 12, 72⟩, ⟨-18, 18, 72⟩, ⟨-12, 36, 72⟩, ⟨0, 36, 72⟩, ⟨12, 36, 72⟩, ⟨18, 54, 72⟩, ⟨36, 60, 72⟩, ⟨18, 18, 72⟩, ⟨36, 36, 72⟩, ⟨54, 54, 72⟩, ⟨36, 12, 72⟩, ⟨54, 18, 72⟩, ⟨60, 36, 72⟩, ⟨72, 36, 72⟩, ⟨-72, 72, 72⟩, ⟨-36, 72, 72⟩, ⟨0, 72, 72⟩, ⟨36, 72, 72⟩, ⟨72, 72, 72⟩]
def closedFaces : List Triple := (((((cellChunk0 ++ cellChunk1) ++ (cellChunk2 ++ cellChunk3)) ++ ((cellChunk4 ++ cellChunk5) ++ (cellChunk6 ++ cellChunk7))) ++ (((cellChunk8 ++ cellChunk9) ++ (cellChunk10 ++ cellChunk11)) ++ ((cellChunk12 ++ cellChunk13) ++ (cellChunk14 ++ cellChunk15)))) ++ ((((cellChunk16 ++ cellChunk17) ++ (cellChunk18 ++ cellChunk19)) ++ ((cellChunk20 ++ cellChunk21) ++ (cellChunk22 ++ cellChunk23))) ++ (((cellChunk24 ++ cellChunk25) ++ (cellChunk26 ++ cellChunk27)) ++ ((cellChunk28 ++ cellChunk29) ++ (cellChunk30 ++ (cellChunk31 ++ cellChunk32))))))
def openFaces := closedFaces.filter fun s => s.x.natAbs < 72 && s.y.natAbs < 72 && s.z.natAbs < 72

structure Plane where
  a : ℤ
  b : ℤ
  c : ℤ
  rhs : ℤ
  deriving DecidableEq, Inhabited
def Plane.valueAt (h : Plane) (s : Triple) := h.a*s.x + h.b*s.y + h.c*s.z - h.rhs
def Plane.cross (h k : Plane) : Triple := ⟨h.b*k.c-h.c*k.b, h.c*k.a-h.a*k.c, h.a*k.b-h.b*k.a⟩
def dimAt (hs : List Plane) (s : Triple) : Nat :=
  let zeros := hs.filter fun h => h.valueAt s == 0
  if zeros.isEmpty then 3 else
  let a := zeros.head!
  match zeros.find? (fun b => a.cross b != ⟨0,0,0⟩) with
  | none => 2
  | some b =>
    let n := a.cross b
    if zeros.any (fun h => h.a*n.x+h.b*n.y+h.c*n.z != 0) then 0 else 1

def planes : List Plane := [⟨0, 0, 1, -72⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 72⟩, ⟨0, 1, -1, 0⟩, ⟨0, 1, 0, -72⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 72⟩, ⟨0, 1, 1, 0⟩, ⟨1, -1, -1, -144⟩, ⟨1, -1, -1, 0⟩, ⟨1, -1, -1, 144⟩, ⟨1, -1, 0, 0⟩, ⟨1, -1, 1, -144⟩, ⟨1, -1, 1, 0⟩, ⟨1, -1, 1, 144⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, 0, -72⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 72⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, -1, -144⟩, ⟨1, 1, -1, 0⟩, ⟨1, 1, -1, 144⟩, ⟨1, 1, 0, 0⟩, ⟨1, 1, 1, -144⟩, ⟨1, 1, 1, 0⟩, ⟨1, 1, 1, 144⟩]

def faceSign (s : Triple) := planes.map fun h => (h.valueAt s).sign
def encode (v : List ℤ) : ℤ := v.foldl (fun a s => 3*a+s+1) 0
def dimensionVector := closedFaces.map (dimAt planes)
def dimensionCounts := (List.range 4).map fun d => dimensionVector.count d

private theorem mapAppend {α β : Type} (f : α → β) {l r : List α} {a b : List β} (h : l.map f = a) (k : r.map f = b) : (l++r).map f = a++b := by rw [List.map_append,h,k]
private def signsData0 : List ℤ := [2668447340568, 2668461925671, 2668506586650, 2668551247629, 2668551256404, 2793957230097, 2793957466293, 2793957466545, 2793957466797, 2793971815200, 2793971815452, 2793971815704, 2793986164107, 2793986164359, 2793986164611, 2793986184294, 2793986203977, 2793986204004, 2793986204031, 2794030845021, 2794030845048, 2794030845075, 2794075486065, 2794075486092]
private theorem signs0 : cellChunk0.map (encode ∘ faceSign) = signsData0 := by decide +kernel
private def dimsData0 : List Nat := [0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1]
private theorem dims0 : cellChunk0.map (dimAt planes) = dimsData0 := by decide +kernel
private def signsData1 : List ℤ := [2794075486119, 2794075494867, 2804283660420, 2804417820000, 2804432188617, 2804446557234, 2804491207110, 2814610090743, 2814610326939, 2814610326966, 2814610326993, 2814744250071, 2814744250098, 2814744250125, 2814878173203, 2814878173230, 2814878173257, 2814878192940, 2814878212623, 2814878212707, 2814878212791, 2814892561530, 2814892561614, 2814892561698]
private theorem signs1 : cellChunk1.map (encode ∘ faceSign) = signsData1 := by decide +kernel
private def dimsData1 : List Nat := [2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1]
private theorem dims1 : cellChunk1.map (dimAt planes) = dimsData1 := by decide +kernel
private def signsData2 : List ℤ := [2814906910437, 2814906910521, 2814906910605, 2814906919353, 2819259136638, 2819259372861, 2819393315760, 2819527258659, 2819541616314, 5116169812923, 5116184220879, 5116184398026, 5116184575173, 5116185815211, 5116185992358, 5116186169505, 5116187409543, 5116187586690, 5116187763837, 5116187783520, 5116187803203, 5116187805390, 5116187807577, 5116230850167]
private theorem signs2 : cellChunk2.map (encode ∘ faceSign) = signsData2 := by decide +kernel
private def dimsData2 : List Nat := [2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1]
private theorem dims2 : cellChunk2.map (dimAt planes) = dimsData2 := by decide +kernel
private def signsData3 : List ℤ := [5116230852354, 5116230854541, 5116273897131, 5116273899318, 5116273901505, 5116273908093, 5147278243317, 5147278302366, 5147407383471, 5147407442529, 5147536523625, 5147536582674, 5147536582683, 5147536582692, 5147550931581, 5147550931590, 5147550931599, 5147565280488, 5147565280497, 5147565280506, 5147565457635, 5147565457644, 5147565457653, 5147565634782]
private theorem signs3 : cellChunk3.map (encode ∘ faceSign) = signsData3 := by decide +kernel
private def dimsData3 : List Nat := [0, 1, 2, 1, 2, 1, 2, 3, 1, 2, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3]
private theorem dims3 : cellChunk3.map (dimAt planes) = dimsData3 := by decide +kernel
private def signsData4 : List ℤ := [5147565634791, 5147565634800, 5147566874829, 5147567051976, 5147567229123, 5147568469152, 5147568646299, 5147568823446, 5147568843129, 5147568862812, 5147568863055, 5147568863298, 5147568864999, 5147568865242, 5147568865485, 5147568867186, 5147568867429, 5147568867672, 5147568867699, 5147568867726, 5147568867729, 5147568867732, 5147568874293, 5147611910019]
private theorem signs4 : cellChunk4.map (encode ∘ faceSign) = signsData4 := by decide +kernel
private def dimsData4 : List Nat := [2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 2]
private theorem dims4 : cellChunk4.map (dimAt planes) = dimsData4 := by decide +kernel
private def signsData5 : List ℤ := [5147611912206, 5147611914393, 5147611914420, 5147611914447, 5147611921011, 5147654956740, 5147654958927, 5147654961114, 5147654961141, 5147654961168, 5147654967729, 5241421422144, 5241421481193, 5241550562298, 5241550621356, 5241679702452, 5241679761501, 5241679761510, 5241679761519, 5241694287555, 5241694287564, 5241694287573, 5241708813609, 5241708813618]
private theorem signs5 : cellChunk5.map (encode ∘ faceSign) = signsData5 := by decide +kernel
private def dimsData5 : List Nat := [1, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 1, 2, 0, 1, 1, 2, 1, 2, 1, 0, 1, 2, 1]
private theorem dims5 : cellChunk5.map (dimAt planes) = dimsData5 := by decide +kernel
private def signsData6 : List ℤ := [5241708813627, 5241710427876, 5241712042125, 5241712044339, 5241712046553, 5241712046556, 5241712046559, 5241712053120, 5241755088846, 5241755091060, 5241755093274, 5241755099838, 5241798135567, 5241798137781, 5241798139995, 5241798146556, 5335564600971, 5335564660020, 5335693741125, 5335693800183, 5335822881279, 5335822940328, 5335822940337, 5335822940346]
private theorem signs6 : cellChunk6.map (encode ∘ faceSign) = signsData6 := by decide +kernel
private def dimsData6 : List Nat := [2, 1, 2, 1, 2, 1, 2, 1, 1, 0, 1, 0, 2, 1, 2, 1, 2, 3, 1, 2, 2, 3, 2, 3]
private theorem dims6 : cellChunk6.map (dimAt planes) = dimsData6 := by decide +kernel
private def signsData7 : List ℤ := [5335823117475, 5335823117484, 5335823117493, 5335823294622, 5335823294631, 5335823294640, 5335823294883, 5335823295126, 5335837643529, 5335837643538, 5335837643547, 5335837643790, 5335837644033, 5335851992436, 5335851992445, 5335851992454, 5335851992697, 5335851992940, 5335852012623, 5335852032306, 5335852032333, 5335852032360, 5335853626629, 5335853626656]
private theorem signs7 : cellChunk7.map (encode ∘ faceSign) = signsData7 := by decide +kernel
private def dimsData7 : List Nat := [2, 1, 2, 3, 2, 3, 2, 3, 2, 1, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1]
private theorem dims7 : cellChunk7.map (dimAt planes) = dimsData7 := by decide +kernel
private def signsData8 : List ℤ := [5335853626683, 5335855220952, 5335855220979, 5335855221006, 5335855223193, 5335855225380, 5335855225383, 5335855225386, 5335855231947, 5335898267673, 5335898267700, 5335898267727, 5335898269914, 5335898272101, 5335898278665, 5335941314394, 5335941314421, 5335941314448, 5335941316635, 5335941318822, 5335941325383, 5346024954174, 5346025013223, 5346154330776]
private theorem signs8 : cellChunk8.map (encode ∘ faceSign) = signsData8 := by decide +kernel
private def dimsData8 : List Nat := [2, 3, 2, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 1, 2, 1]
private theorem dims8 : cellChunk8.map (dimAt planes) = dimsData8 := by decide +kernel
private def signsData9 : List ℤ := [5346283648329, 5346298016946, 5346312385563, 5346313982076, 5346315578589, 5346315585150, 5356475741925, 5356475800974, 5356475978121, 5356476155268, 5356476155295, 5356476155322, 5356480524651, 5356480583943, 5356480761090, 5356480938237, 5356480938264, 5356480938291, 5356485307377, 5356485366426, 5356485366669, 5356485366912, 5356485544059, 5356485721206]
private theorem signs9 : cellChunk9.map (encode ∘ faceSign) = signsData9 := by decide +kernel
private def dimsData9 : List Nat := [2, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 3, 1, 2, 1, 2, 1, 2, 2, 3, 2, 3, 2, 3]
private theorem dims9 : cellChunk9.map (dimAt planes) = dimsData9 := by decide +kernel
private def signsData10 : List ℤ := [5356485721233, 5356485721260, 5356614861369, 5356614861396, 5356614861423, 5356744001532, 5356744001559, 5356744001586, 5356744021269, 5356744040952, 5356744040955, 5356744040958, 5356744041039, 5356744041120, 5356758389859, 5356758389862, 5356758389865, 5356758389946, 5356758390027, 5356772738766, 5356772738769, 5356772738772, 5356772738853, 5356772738934]
private theorem signs10 : cellChunk10.map (encode ∘ faceSign) = signsData10 := by decide +kernel
private def dimsData10 : List Nat := [2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 1, 2, 3, 2, 3, 2, 3]
private theorem dims10 : cellChunk10.map (dimAt planes) = dimsData10 := by decide +kernel
private def signsData11 : List ℤ := [5356772740959, 5356772741040, 5356772741121, 5356772743146, 5356772743227, 5356772743308, 5356772749869, 5356774337469, 5356774344111, 5356775931792, 5356775938353, 5357638003392, 5357638062441, 5357638239615, 5357638416789, 5357642786118, 5357642845410, 5357643022584, 5357643199758, 5357647568844, 5357647627893, 5357647628136, 5357647628379, 5357647805553]
private theorem signs11 : cellChunk11.map (encode ∘ faceSign) = signsData11 := by decide +kernel
private def dimsData11 : List Nat := [2, 1, 2, 3, 2, 3, 2, 2, 1, 3, 2, 1, 2, 1, 2, 0, 1, 0, 1, 1, 2, 1, 2, 1]
private theorem dims11 : cellChunk11.map (dimAt planes) = dimsData11 := by decide +kernel
private def signsData12 : List ℤ := [5357647982727, 5357777142576, 5357906302425, 5357906302506, 5357906302587, 5357920653519, 5357920653600, 5357920653681, 5357935004613, 5357935004694, 5357935004775, 5357935011336, 5357936598936, 5357936605578, 5357938193259, 5357938199820, 5358800264859, 5358800323908, 5358800323935, 5358800323962, 5358800501109, 5358800678256, 5358805047585, 5358805106877]
private theorem signs12 : cellChunk12.map (encode ∘ faceSign) = signsData12 := by decide +kernel
private def dimsData12 : List Nat := [2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 1, 0, 2, 1, 2, 3, 2, 3, 2, 3, 1, 2]
private theorem dims12 : cellChunk12.map (dimAt planes) = dimsData12 := by decide +kernel
private def signsData13 : List ℤ := [5358805106904, 5358805106931, 5358805284078, 5358805461225, 5358809830311, 5358809889360, 5358809889603, 5358809889846, 5358809889873, 5358809889900, 5358809889903, 5358809889906, 5358810067047, 5358810067050, 5358810067053, 5358810244194, 5358810244197, 5358810244200, 5358810263883, 5358810283566, 5358810285753, 5358810287940, 5358939423729, 5358939425916]
private theorem signs13 : cellChunk13.map (encode ∘ faceSign) = signsData13 := by decide +kernel
private def dimsData13 : List Nat := [1, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1]
private theorem dims13 : cellChunk13.map (dimAt planes) = dimsData13 := by decide +kernel
private def signsData14 : List ℤ := [5358939428103, 5359068563892, 5359068563973, 5359068564054, 5359068566079, 5359068566160, 5359068566241, 5359068568266, 5359068568347, 5359068568428, 5359082917173, 5359082917254, 5359082917335, 5359097266080, 5359097266161, 5359097266242, 5359097272803, 5359098860403, 5359098867045, 5359100454726, 5359100461287, 5362287049287, 5362287108363, 5362287285510]
private theorem signs14 : cellChunk14.map (encode ∘ faceSign) = signsData14 := by decide +kernel
private def dimsData14 : List Nat := [2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 2, 1, 3, 2, 1, 2, 1]
private theorem dims14 : cellChunk14.map (dimAt planes) = dimsData14 := by decide +kernel
private def signsData15 : List ℤ := [5362287462657, 5362291891335, 5362292068482, 5362292245629, 5362296674307, 5362296851454, 5362297028601, 5362297048284, 5362297067967, 5362297070154, 5362297072341, 5362426208211, 5362426210398, 5362426212585, 5362555348455, 5362555350642, 5362555352829, 5362569708297, 5963330875806, 5963476018986, 5963476218003, 5963476417020, 5963520002016, 5994566852760]
private theorem signs15 : cellChunk15.map (encode ∘ faceSign) = signsData15 := by decide +kernel
private def dimsData15 : List Nat := [2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1]
private theorem dims15 : cellChunk15.map (dimAt planes) = dimsData15 := by decide +kernel
private def signsData16 : List ℤ := [5994566911809, 5994711995202, 5994857078595, 5994857277612, 5994857476629, 5994857476902, 5994857477175, 5994857483736, 6100332646257, 6100332705306, 6100477987989, 6100623270672, 6100623277233, 6206098439754, 6206098498803, 6206098499076, 6206098499349, 6206098698366, 6206098897383, 6206243980776, 6206389064169, 6206389070730, 6209193020970, 6209585283750]
private theorem signs16 : cellChunk16.map (encode ∘ faceSign) = signsData16 := by decide +kernel
private def dimsData16 : List Nat := [2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1]
private theorem dims16 : cellChunk16.map (dimAt planes) = dimsData16 := by decide +kernel
private def signsData17 : List ℤ := [6209585482767, 6209585681784, 6209730771820, 6810491938689, 6810506346645, 6810506348832, 6810506351019, 6810635487537, 6810635489724, 6810635491911, 6810764628429, 6810764630616, 6810764632803, 6810764652486, 6810764672169, 6810764849316, 6810765026463, 6810765203613, 6810765380760, 6810765557907, 6810765735057, 6810765912204, 6810766089351, 6810766095939]
private theorem signs17 : cellChunk17.map (encode ∘ faceSign) = signsData17 := by decide +kernel
private def dimsData17 : List Nat := [0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1]
private theorem dims17 : cellChunk17.map (dimAt planes) = dimsData17 := by decide +kernel
private def signsData18 : List ℤ := [6841855462203, 6841855521252, 6841857055797, 6841857115575, 6841858649391, 6841858708440, 6841858709169, 6841858709898, 6841873057347, 6841873058076, 6841873058805, 6841887406254, 6841887406983, 6841887407712, 6841887408441, 6841887409170, 6841887409899, 6841887410628, 6841887411357, 6841887412086, 6842016547875, 6842016550062, 6842016552249, 6842145688038]
private theorem signs18 : cellChunk18.map (encode ∘ faceSign) = signsData18 := by decide +kernel
private def dimsData18 : List Nat := [2, 3, 1, 2, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 1, 2, 3]
private theorem dims18 : cellChunk18.map (dimAt planes) = dimsData18 := by decide +kernel
private def signsData19 : List ℤ := [6842145690225, 6842145692412, 6842145712095, 6842145731778, 6842145731781, 6842145731784, 6842145908925, 6842145908928, 6842145908931, 6842146086072, 6842146086075, 6842146086078, 6842146086105, 6842146086132, 6842146086375, 6842146086618, 6842146093179, 6842146263225, 6842146440372, 6842146617519, 6842146617546, 6842146617573, 6842146624377, 6842146794666]
private theorem signs19 : cellChunk19.map (encode ∘ faceSign) = signsData19 := by decide +kernel
private def dimsData19 : List Nat := [2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 2, 1, 3]
private theorem dims19 : cellChunk19.map (dimAt planes) = dimsData19 := by decide +kernel
private def signsData20 : List ℤ := [6842146971813, 6842147148960, 6842147148987, 6842147149014, 6842147155575, 6843017723670, 6843017782719, 6843019317264, 6843019377042, 6843020910858, 6843020969907, 6843020970636, 6843020971365, 6843035321001, 6843035321730, 6843035322459, 6843049672095, 6843049672824, 6843049673553, 6843178833402, 6843307993251, 6843308170425, 6843308347599, 6843308347842]
private theorem signs20 : cellChunk20.map (encode ∘ faceSign) = signsData20 := by decide +kernel
private def dimsData20 : List Nat := [2, 3, 2, 3, 2, 1, 2, 0, 1, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 2, 1, 2, 1]
private theorem dims20 : cellChunk20.map (dimAt planes) = dimsData20 := by decide +kernel
private def signsData21 : List ℤ := [6843308348085, 6843308354646, 6843308524692, 6843308701866, 6843308879040, 6843308885844, 6843309056133, 6843309233307, 6843309410481, 6843309417042, 6844179985137, 6844180044186, 6844181578731, 6844181638509, 6844183172325, 6844183231374, 6844183232103, 6844183232832, 6844183233561, 6844183234290, 6844183235019, 6844183235748, 6844183236477, 6844183237206]
private theorem signs21 : cellChunk21.map (encode ∘ faceSign) = signsData21 := by decide +kernel
private def dimsData21 : List Nat := [2, 1, 1, 0, 1, 0, 2, 1, 2, 1, 2, 3, 1, 2, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3]
private theorem dims21 : cellChunk21.map (dimAt planes) = dimsData21 := by decide +kernel
private def signsData22 : List ℤ := [6844183237209, 6844183237212, 6844197584655, 6844197585384, 6844197586113, 6844197586116, 6844197586119, 6844211933562, 6844211934291, 6844211935020, 6844211935023, 6844211935026, 6844211954709, 6844211974392, 6844211974419, 6844211974446, 6844341114555, 6844341114582, 6844341114609, 6844470254718, 6844470254745, 6844470254772, 6844470431919, 6844470609066]
private theorem signs22 : cellChunk22.map (encode ∘ faceSign) = signsData22 := by decide +kernel
private def dimsData22 : List Nat := [2, 3, 2, 1, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3]
private theorem dims22 : cellChunk22.map (dimAt planes) = dimsData22 := by decide +kernel
private def signsData23 : List ℤ := [6844470609309, 6844470609552, 6844470616113, 6844470786159, 6844470786186, 6844470786213, 6844470963360, 6844471140507, 6844471147311, 6844471317600, 6844471317627, 6844471317654, 6844471494801, 6844471671948, 6844471678509, 6854640338340, 6854640397389, 6854641993902, 6854643590415, 6854657959032, 6854672327649, 6854801645202, 6854930962755, 6854930969316]
private theorem signs23 : cellChunk23.map (encode ∘ faceSign) = signsData23 := by decide +kernel
private def dimsData23 : List Nat := [2, 3, 2, 2, 1, 2, 1, 2, 1, 3, 2, 3, 2, 3, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
private theorem dims23 : cellChunk23.map (dimAt planes) = dimsData23 := by decide +kernel
private def signsData24 : List ℤ := [6864325850571, 6864325909620, 6864325911807, 6864325913994, 6864325914021, 6864325914048, 6864713271057, 6864713330109, 6864713332296, 6864713334483, 6864713334510, 6864713334537, 6865100691543, 6865100750592, 6865100750595, 6865100750598, 6865100752785, 6865100754972, 6865100754999, 6865100755026, 6865102349295, 6865102349322, 6865102349349, 6865103943618]
private theorem signs24 : cellChunk24.map (encode ∘ faceSign) = signsData24 := by decide +kernel
private def dimsData24 : List Nat := [2, 3, 2, 3, 2, 3, 1, 2, 1, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3]
private theorem dims24 : cellChunk24.map (dimAt planes) = dimsData24 := by decide +kernel
private def signsData25 : List ℤ := [6865103943645, 6865103943672, 6865103963355, 6865103983038, 6865103983281, 6865103983524, 6865103983525, 6865103983526, 6865118331945, 6865118332188, 6865118332431, 6865118332432, 6865118332433, 6865132680852, 6865132681095, 6865132681338, 6865132681339, 6865132681340, 6865132858485, 6865132858486, 6865132858487, 6865133035632, 6865133035633, 6865133035634]
private theorem signs25 : cellChunk25.map (encode ∘ faceSign) = signsData25 := by decide +kernel
private def dimsData25 : List Nat := [2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 1, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3]
private theorem dims25 : cellChunk25.map (dimAt planes) = dimsData25 := by decide +kernel
private def signsData26 : List ℤ := [6865133042195, 6865262175795, 6865262182357, 6865391315958, 6865391322519, 6958469029398, 6958469088447, 6958469090661, 6958469092875, 6958856449884, 6958856508936, 6958856511150, 6958856513364, 6959243870370, 6959243929419, 6959243929422, 6959243929425, 6959243931639, 6959243933853, 6959245548102, 6959247162351, 6959247162352, 6959247162353, 6959261688405]
private theorem signs26 : cellChunk26.map (encode ∘ faceSign) = signsData26 := by decide +kernel
private def dimsData26 : List Nat := [2, 2, 1, 3, 2, 1, 2, 1, 2, 0, 1, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
private theorem dims26 : cellChunk26.map (dimAt planes) = dimsData26 := by decide +kernel
private def signsData27 : List ℤ := [6959261688406, 6959261688407, 6959276214459, 6959276214460, 6959276214461, 6959276221022, 6959405354622, 6959405361184, 6959534494785, 6959534501346, 7052612208225, 7052612267274, 7052612267301, 7052612267328, 7052612269515, 7052612271702, 7052999628711, 7052999687763, 7052999687790, 7052999687817, 7052999690004, 7052999692191, 7053387049197, 7053387108246]
private theorem signs27 : cellChunk27.map (encode ∘ faceSign) = signsData27 := by decide +kernel
private def dimsData27 : List Nat := [0, 1, 2, 1, 2, 1, 1, 0, 2, 1, 2, 3, 2, 3, 2, 3, 1, 2, 1, 2, 1, 2, 2, 3]
private theorem dims27 : cellChunk27.map (dimAt planes) = dimsData27 := by decide +kernel
private def signsData28 : List ℤ := [7053387108249, 7053387108252, 7053387108279, 7053387108306, 7053387108549, 7053387108792, 7053387110493, 7053387110736, 7053387110979, 7053387112680, 7053387112923, 7053387113166, 7053387132849, 7053387152532, 7053387329679, 7053387506826, 7053388746855, 7053388924002, 7053389101149, 7053390341178, 7053390341179, 7053390341180, 7053390518325, 7053390518326]
private theorem signs28 : cellChunk28.map (encode ∘ faceSign) = signsData28 := by decide +kernel
private def dimsData28 : List Nat := [2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 1]
private theorem dims28 : cellChunk28.map (dimAt planes) = dimsData28 := by decide +kernel
private def signsData29 : List ℤ := [7053390518327, 7053390695472, 7053390695473, 7053390695474, 7053405044379, 7053405044380, 7053405044381, 7053419393286, 7053419393287, 7053419393288, 7053419399849, 7053548533449, 7053548540011, 7053677673612, 7053677680173, 7056098992653, 7056099051729, 7056099053916, 7056099056103, 7056486472461, 7056486474648, 7056486476835, 7056873893193, 7056873895380]
private theorem signs29 : cellChunk29.map (encode ∘ faceSign) = signsData29 := by decide +kernel
private def dimsData29 : List Nat := [2, 3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 2, 1, 3, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1]
private theorem dims29 : cellChunk29.map (dimAt planes) = dimsData29 := by decide +kernel
private def signsData30 : List ℤ := [7056873897567, 7056873917250, 7056873936933, 7056874114080, 7056874291227, 7056875531257, 7056875708404, 7056875885551, 7056877125581, 7056877302728, 7056877479875, 7056891835343, 7094083738824, 7094098148967, 7094227840986, 7094357533005, 7094357716740, 7126612710993, 7126612772229, 7126612772961, 7126612773693, 7126627121136, 7126627121868, 7126627122600]
private theorem signs30 : cellChunk30.map (encode ∘ faceSign) = signsData30 := by decide +kernel
private def dimsData30 : List Nat := [2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 0, 1]
private theorem dims30 : cellChunk30.map (dimAt planes) = dimsData30 := by decide +kernel
private def signsData31 : List ℤ := [7126641470043, 7126641470775, 7126641471507, 7126641491190, 7126641510873, 7126641510900, 7126641510927, 7126771182477, 7126771182504, 7126771182531, 7126900854081, 7126900854108, 7126900854135, 7126901037843, 7136684050116, 7137073126896, 7137087495513, 7137101864130, 7137231719686, 7146755389239, 7146755450475, 7146755450502, 7146755450529, 7147144465287]
private theorem signs31 : cellChunk31.map (encode ∘ faceSign) = signsData31 := by decide +kernel
private def dimsData31 : List Nat := [2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1]
private theorem dims31 : cellChunk31.map (dimAt planes) = dimsData31 := by decide +kernel
private def signsData32 : List ℤ := [7147144465314, 7147144465341, 7147533480099, 7147533480126, 7147533480153, 7147533499836, 7147533519519, 7147533519763, 7147533520007, 7147547868426, 7147547868670, 7147547868914, 7147562217333, 7147562217577, 7147562217821, 7147562401529, 7244385352494, 7244385413757, 7244774448496, 7245163483235, 7245178015850]
private theorem signs32 : cellChunk32.map (encode ∘ faceSign) = signsData32 := by decide +kernel
private def dimsData32 : List Nat := [0, 1, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0]
private theorem dims32 : cellChunk32.map (dimAt planes) = dimsData32 := by decide +kernel
private def signsData := (((((signsData0 ++ signsData1) ++ (signsData2 ++ signsData3)) ++ ((signsData4 ++ signsData5) ++ (signsData6 ++ signsData7))) ++ (((signsData8 ++ signsData9) ++ (signsData10 ++ signsData11)) ++ ((signsData12 ++ signsData13) ++ (signsData14 ++ signsData15)))) ++ ((((signsData16 ++ signsData17) ++ (signsData18 ++ signsData19)) ++ ((signsData20 ++ signsData21) ++ (signsData22 ++ signsData23))) ++ (((signsData24 ++ signsData25) ++ (signsData26 ++ signsData27)) ++ ((signsData28 ++ signsData29) ++ (signsData30 ++ (signsData31 ++ signsData32))))))
private theorem signsMap : closedFaces.map (encode ∘ faceSign) = signsData := (mapAppend _ (mapAppend _ (mapAppend _ (mapAppend _ (mapAppend _ signs0 signs1) (mapAppend _ signs2 signs3)) (mapAppend _ (mapAppend _ signs4 signs5) (mapAppend _ signs6 signs7))) (mapAppend _ (mapAppend _ (mapAppend _ signs8 signs9) (mapAppend _ signs10 signs11)) (mapAppend _ (mapAppend _ signs12 signs13) (mapAppend _ signs14 signs15)))) (mapAppend _ (mapAppend _ (mapAppend _ (mapAppend _ signs16 signs17) (mapAppend _ signs18 signs19)) (mapAppend _ (mapAppend _ signs20 signs21) (mapAppend _ signs22 signs23))) (mapAppend _ (mapAppend _ (mapAppend _ signs24 signs25) (mapAppend _ signs26 signs27)) (mapAppend _ (mapAppend _ signs28 signs29) (mapAppend _ signs30 (mapAppend _ signs31 signs32))))))
private def dimsData := (((((dimsData0 ++ dimsData1) ++ (dimsData2 ++ dimsData3)) ++ ((dimsData4 ++ dimsData5) ++ (dimsData6 ++ dimsData7))) ++ (((dimsData8 ++ dimsData9) ++ (dimsData10 ++ dimsData11)) ++ ((dimsData12 ++ dimsData13) ++ (dimsData14 ++ dimsData15)))) ++ ((((dimsData16 ++ dimsData17) ++ (dimsData18 ++ dimsData19)) ++ ((dimsData20 ++ dimsData21) ++ (dimsData22 ++ dimsData23))) ++ (((dimsData24 ++ dimsData25) ++ (dimsData26 ++ dimsData27)) ++ ((dimsData28 ++ dimsData29) ++ (dimsData30 ++ (dimsData31 ++ dimsData32))))))
private theorem dimsMap : closedFaces.map (dimAt planes) = dimsData := (mapAppend _ (mapAppend _ (mapAppend _ (mapAppend _ (mapAppend _ dims0 dims1) (mapAppend _ dims2 dims3)) (mapAppend _ (mapAppend _ dims4 dims5) (mapAppend _ dims6 dims7))) (mapAppend _ (mapAppend _ (mapAppend _ dims8 dims9) (mapAppend _ dims10 dims11)) (mapAppend _ (mapAppend _ dims12 dims13) (mapAppend _ dims14 dims15)))) (mapAppend _ (mapAppend _ (mapAppend _ (mapAppend _ dims16 dims17) (mapAppend _ dims18 dims19)) (mapAppend _ (mapAppend _ dims20 dims21) (mapAppend _ dims22 dims23))) (mapAppend _ (mapAppend _ (mapAppend _ dims24 dims25) (mapAppend _ dims26 dims27)) (mapAppend _ (mapAppend _ dims28 dims29) (mapAppend _ dims30 (mapAppend _ dims31 dims32))))))
theorem face_census : closedFaces.length = 789 ∧ openFaces.length = 499 ∧
    (closedFaces.map faceSign).Nodup ∧ dimensionCounts = [59,250,336,144] ∧
    (59 - 250 + 336 - 144 : ℤ) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide⟩
  · apply List.Nodup.of_map encode
    rw [List.map_map, signsMap]
    have hc : signsData.IsChain (· < ·) := by decide +kernel
    exact (List.isChain_iff_pairwise.mp hc).imp ne_of_lt
  · unfold dimensionCounts dimensionVector
    rw [dimsMap]
    decide +kernel

structure Packet where
  angles : Angles
  factor : Factor
  blocks : List Block
def finiteCoverage (u : Packet) : Prop :=
  (openFaces.filter (eligible u.angles)).Perm (sources u.blocks)
instance (u : Packet) : Decidable (finiteCoverage u) := by unfold finiteCoverage; infer_instance
def faceTheorem (u : Packet) : Prop :=
  ∀ s ∈ openFaces, eligible u.angles s → ∃ b ∈ u.blocks, ∃ w : List Z8,
    w ⊆ centralPos u.angles ∧ weyl w (param (raw s)) = param b.cert.dom ∧
    eligible u.angles b.cert.face ∧ excluded u.factor b.cert
theorem coverage_sound (u : Packet) (hc : finiteCoverage u)
    (hs : u.factor.simple ⊆ centralPos u.angles)
    (hb : ∀ b ∈ u.blocks, liftsValid u.angles b ∧ accepted u.factor b.cert) : faceTheorem u := by
  intro s h he
  have hp : (openFaces.filter (eligible u.angles)).Perm (sources u.blocks) := hc
  have hmem := hp.mem_iff.mp (List.mem_filter.mpr ⟨h,he⟩)
  obtain ⟨b,hb',hl⟩ := List.mem_flatMap.mp hmem
  obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
  obtain ⟨⟨he',hlifts⟩,ha⟩ := hb b hb'
  obtain ⟨hw,_,_,hq⟩ := hlifts l hl'
  have hx := accepted_excludes _ _ ha
  refine ⟨b,hb',l.swaps++b.cert.moves,?_,?_,he',hx⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (fun h => hw h) (fun h => hs (hx.1 h))
  · rw [weyl_append, march_sound _ _ _ hq, hx.2.1]

def subtract (a b : Z8) := combine 1 a (-1) b
def minus (a : Z8) := combine 0 a (-1) a
def indecomposable (pos : List Z8) := pos.filter fun a => !pos.any (fun b => pos.contains (subtract a b))
def closedComponent (o : Angles) (f : Factor) : Prop :=
  f.pos ⊆ centralPos o ∧ r56 ∈ f.pos ∧ f.pos.Nodup ∧
  (∀ a ∈ f.pos, ∀ b ∈ centralPos o, dotI a b = 0 ∨ b ∈ f.pos) ∧
  (f.simple.Perm (indecomposable f.pos)) ∧ f.word ⊆ f.simple ∧
  f.word.length = f.pos.length ∧
  (∀ a ∈ f.pos, march f.word a ∈ (f.pos.map (fun b => some (minus b))))

def o1 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 12, -12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 12, -12, 0⟩⟩
def o2 : Angles := ⟨⟨0, 0, 0, 0, 0, 6, -6, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 12, -12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def o3 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 12, -12, 12, -12, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def o4 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 12, -12, 0, 0, 0⟩, ⟨0, 12, -12, 0, 0, 12, -12, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def packet4 : Packet := ⟨o4,factor4,[]⟩
private theorem count4 : finiteCoverage packet4 := by decide +kernel
private theorem valid4 : ∀ b ∈ packet4.blocks, liftsValid o4 b ∧ accepted factor4 b.cert := by
  simp [packet4]
theorem orbit4_exclusion : faceTheorem packet4 := coverage_sound _ count4 (by decide +kernel) valid4
def o5 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 12, -12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b5_0 : Block := ⟨f5_0, [⟨⟨0, 0, 0⟩, []⟩]⟩
private theorem lifts_b5_0 : liftsValid o5 b5_0 := by decide +kernel
private def b5_1 : Block := ⟨f5_1, [⟨⟨0, 0, -36⟩, [r20]⟩, ⟨⟨0, 0, 36⟩, []⟩]⟩
private theorem lifts_b5_1 : liftsValid o5 b5_1 := by decide +kernel
def packet5 : Packet := ⟨o5,factor5,[b5_0, b5_1]⟩
private theorem count5 : finiteCoverage packet5 := by decide +kernel
private theorem valid5 : ∀ b ∈ packet5.blocks, liftsValid o5 b ∧ accepted factor5 b.cert := by
  intro b hb
  change b ∈ [b5_0, b5_1] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  exact ⟨lifts_b5_0,check_f5_0⟩
  exact ⟨lifts_b5_1,check_f5_1⟩
theorem orbit5_exclusion : faceTheorem packet5 := coverage_sound _ count5 (by decide +kernel) valid5
def o6 : Angles := ⟨⟨0, 0, 0, 0, 0, 6, -6, 0⟩, ⟨0, 12, -12, 12, -12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def o7 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 6, -6, 6, -6, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def packet7 : Packet := ⟨o7,factor7,[]⟩
private theorem count7 : finiteCoverage packet7 := by decide +kernel
private theorem valid7 : ∀ b ∈ packet7.blocks, liftsValid o7 b ∧ accepted factor7 b.cert := by
  simp [packet7]
theorem orbit7_exclusion : faceTheorem packet7 := coverage_sound _ count7 (by decide +kernel) valid7
def o8 : Angles := ⟨⟨0, 0, 0, 6, -6, 0, 0, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b8_0 : Block := ⟨f8_0, [⟨⟨0, 0, 0⟩, []⟩]⟩
private theorem lifts_b8_0 : liftsValid o8 b8_0 := by decide +kernel
private def b8_1 : Block := ⟨f8_1, [⟨⟨0, 0, -36⟩, [r20]⟩, ⟨⟨0, 0, 36⟩, []⟩]⟩
private theorem lifts_b8_1 : liftsValid o8 b8_1 := by decide +kernel
private def b8_2 : Block := ⟨f8_2, [⟨⟨0, -24, -48⟩, [r15, r20]⟩, ⟨⟨0, -24, 48⟩, [r15]⟩, ⟨⟨0, 24, -48⟩, [r20]⟩, ⟨⟨0, 24, 48⟩, []⟩]⟩
private theorem lifts_b8_2 : liftsValid o8 b8_2 := by decide +kernel
private def b8_3 : Block := ⟨f8_3, [⟨⟨0, -36, 0⟩, [r15]⟩, ⟨⟨0, 36, 0⟩, []⟩]⟩
private theorem lifts_b8_3 : liftsValid o8 b8_3 := by decide +kernel
private def b8_4 : Block := ⟨f8_4, [⟨⟨0, -36, -36⟩, [r15, r20]⟩, ⟨⟨0, -36, 36⟩, [r15]⟩, ⟨⟨0, 36, -36⟩, [r20]⟩, ⟨⟨0, 36, 36⟩, []⟩]⟩
private theorem lifts_b8_4 : liftsValid o8 b8_4 := by decide +kernel
private def b8_5 : Block := ⟨f8_5, [⟨⟨0, -48, -24⟩, [r15, r20]⟩, ⟨⟨0, -48, 24⟩, [r15]⟩, ⟨⟨0, 48, -24⟩, [r20]⟩, ⟨⟨0, 48, 24⟩, []⟩]⟩
private theorem lifts_b8_5 : liftsValid o8 b8_5 := by decide +kernel
def packet8 : Packet := ⟨o8,factor8,[b8_0, b8_1, b8_2, b8_3, b8_4, b8_5]⟩
private theorem count8 : finiteCoverage packet8 := by decide +kernel
private theorem valid8 : ∀ b ∈ packet8.blocks, liftsValid o8 b ∧ accepted factor8 b.cert := by
  intro b hb
  change b ∈ [b8_0, b8_1, b8_2, b8_3, b8_4, b8_5] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨lifts_b8_0,check_f8_0⟩
  exact ⟨lifts_b8_1,check_f8_1⟩
  exact ⟨lifts_b8_2,check_f8_2⟩
  exact ⟨lifts_b8_3,check_f8_3⟩
  exact ⟨lifts_b8_4,check_f8_4⟩
  exact ⟨lifts_b8_5,check_f8_5⟩
theorem orbit8_exclusion : faceTheorem packet8 := coverage_sound _ count8 (by decide +kernel) valid8
def o9 : Angles := ⟨⟨0, 0, 0, 6, -6, 6, -6, 0⟩, ⟨0, 12, -12, 12, -12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b9_0 : Block := ⟨f9_0, [⟨⟨0, 0, -36⟩, [r20]⟩, ⟨⟨0, 0, 36⟩, []⟩]⟩
private theorem lifts_b9_0 : liftsValid o9 b9_0 := by decide +kernel
def packet9 : Packet := ⟨o9,factor9,[b9_0]⟩
private theorem count9 : finiteCoverage packet9 := by decide +kernel
private theorem valid9 : ∀ b ∈ packet9.blocks, liftsValid o9 b ∧ accepted factor9 b.cert := by
  intro b hb
  change b ∈ [b9_0] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  exact ⟨lifts_b9_0,check_f9_0⟩
theorem orbit9_exclusion : faceTheorem packet9 := coverage_sound _ count9 (by decide +kernel) valid9
def o10 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 12, -12, 12, -12, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def o11 : Angles := ⟨⟨0, 0, 0, 6, -6, 6, -6, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def o12 : Angles := ⟨⟨0, 3, -3, 3, -3, 6, -6, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b12_0 : Block := ⟨f12_0, [⟨⟨0, 0, -36⟩, [r20]⟩, ⟨⟨0, 0, 36⟩, []⟩]⟩
private theorem lifts_b12_0 : liftsValid o12 b12_0 := by decide +kernel
private def b12_1 : Block := ⟨f12_1, [⟨⟨-12, 12, -48⟩, [r7, r12, r20]⟩, ⟨⟨-12, 12, 48⟩, [r7, r12]⟩, ⟨⟨12, -12, -48⟩, [r20]⟩, ⟨⟨12, -12, 48⟩, []⟩]⟩
private theorem lifts_b12_1 : liftsValid o12 b12_1 := by decide +kernel
private def b12_2 : Block := ⟨f12_2, [⟨⟨-18, 18, -36⟩, [r7, r12, r20]⟩, ⟨⟨-18, 18, 36⟩, [r7, r12]⟩, ⟨⟨18, -18, -36⟩, [r20]⟩, ⟨⟨18, -18, 36⟩, []⟩]⟩
private theorem lifts_b12_2 : liftsValid o12 b12_2 := by decide +kernel
private def b12_3 : Block := ⟨f12_3, [⟨⟨-24, 24, -24⟩, [r7, r12, r20]⟩, ⟨⟨-24, 24, 24⟩, [r7, r12]⟩, ⟨⟨24, -24, -24⟩, [r20]⟩, ⟨⟨24, -24, 24⟩, []⟩]⟩
private theorem lifts_b12_3 : liftsValid o12 b12_3 := by decide +kernel
private def b12_4 : Block := ⟨f12_4, [⟨⟨-28, 28, -40⟩, [r7, r12, r20]⟩, ⟨⟨-28, 28, 40⟩, [r7, r12]⟩, ⟨⟨28, -28, -40⟩, [r20]⟩, ⟨⟨28, -28, 40⟩, []⟩]⟩
private theorem lifts_b12_4 : liftsValid o12 b12_4 := by decide +kernel
private def b12_5 : Block := ⟨f12_5, [⟨⟨-40, 40, -16⟩, [r7, r12, r20]⟩, ⟨⟨-40, 40, 16⟩, [r7, r12]⟩, ⟨⟨40, -40, -16⟩, [r20]⟩, ⟨⟨40, -40, 16⟩, []⟩]⟩
private theorem lifts_b12_5 : liftsValid o12 b12_5 := by decide +kernel
private def b12_6 : Block := ⟨f12_6, [⟨⟨-42, 42, -60⟩, [r7, r12, r20]⟩, ⟨⟨-42, 42, 60⟩, [r7, r12]⟩, ⟨⟨42, -42, -60⟩, [r20]⟩, ⟨⟨42, -42, 60⟩, []⟩]⟩
private theorem lifts_b12_6 : liftsValid o12 b12_6 := by decide +kernel
private def b12_7 : Block := ⟨f12_7, [⟨⟨-48, 48, -48⟩, [r7, r12, r20]⟩, ⟨⟨-48, 48, 48⟩, [r7, r12]⟩, ⟨⟨48, -48, -48⟩, [r20]⟩, ⟨⟨48, -48, 48⟩, []⟩]⟩
private theorem lifts_b12_7 : liftsValid o12 b12_7 := by decide +kernel
private def b12_8 : Block := ⟨f12_8, [⟨⟨-52, 52, -64⟩, [r7, r12, r20]⟩, ⟨⟨-52, 52, 64⟩, [r7, r12]⟩, ⟨⟨52, -52, -64⟩, [r20]⟩, ⟨⟨52, -52, 64⟩, []⟩]⟩
private theorem lifts_b12_8 : liftsValid o12 b12_8 := by decide +kernel
private def b12_9 : Block := ⟨f12_9, [⟨⟨-60, 60, -24⟩, [r7, r12, r20]⟩, ⟨⟨-60, 60, 24⟩, [r7, r12]⟩, ⟨⟨60, -60, -24⟩, [r20]⟩, ⟨⟨60, -60, 24⟩, []⟩]⟩
private theorem lifts_b12_9 : liftsValid o12 b12_9 := by decide +kernel
private def b12_10 : Block := ⟨f12_10, [⟨⟨-60, 60, -60⟩, [r7, r12, r20]⟩, ⟨⟨-60, 60, 60⟩, [r7, r12]⟩, ⟨⟨60, -60, -60⟩, [r20]⟩, ⟨⟨60, -60, 60⟩, []⟩]⟩
private theorem lifts_b12_10 : liftsValid o12 b12_10 := by decide +kernel
private def b12_11 : Block := ⟨f12_11, [⟨⟨-64, 64, -40⟩, [r7, r12, r20]⟩, ⟨⟨-64, 64, 40⟩, [r7, r12]⟩, ⟨⟨64, -64, -40⟩, [r20]⟩, ⟨⟨64, -64, 40⟩, []⟩]⟩
private theorem lifts_b12_11 : liftsValid o12 b12_11 := by decide +kernel
def packet12 : Packet := ⟨o12,factor12,[b12_0, b12_1, b12_2, b12_3, b12_4, b12_5, b12_6, b12_7, b12_8, b12_9, b12_10, b12_11]⟩
private theorem count12 : finiteCoverage packet12 := by decide +kernel
private theorem valid12 : ∀ b ∈ packet12.blocks, liftsValid o12 b ∧ accepted factor12 b.cert := by
  intro b hb
  change b ∈ [b12_0, b12_1, b12_2, b12_3, b12_4, b12_5, b12_6, b12_7, b12_8, b12_9, b12_10, b12_11] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨lifts_b12_0,check_f12_0⟩
  exact ⟨lifts_b12_1,check_f12_1⟩
  exact ⟨lifts_b12_2,check_f12_2⟩
  exact ⟨lifts_b12_3,check_f12_3⟩
  exact ⟨lifts_b12_4,check_f12_4⟩
  exact ⟨lifts_b12_5,check_f12_5⟩
  exact ⟨lifts_b12_6,check_f12_6⟩
  exact ⟨lifts_b12_7,check_f12_7⟩
  exact ⟨lifts_b12_8,check_f12_8⟩
  exact ⟨lifts_b12_9,check_f12_9⟩
  exact ⟨lifts_b12_10,check_f12_10⟩
  exact ⟨lifts_b12_11,check_f12_11⟩
theorem orbit12_exclusion : faceTheorem packet12 := coverage_sound _ count12 (by decide +kernel) valid12
def o13 : Angles := ⟨⟨0, 4, -4, 4, -4, 4, -4, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def packet13 : Packet := ⟨o13,factor13,[]⟩
private theorem count13 : finiteCoverage packet13 := by decide +kernel
private theorem valid13 : ∀ b ∈ packet13.blocks, liftsValid o13 b ∧ accepted factor13 b.cert := by
  simp [packet13]
theorem orbit13_exclusion : faceTheorem packet13 := coverage_sound _ count13 (by decide +kernel) valid13
def o14 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 12, -12, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b14_0 : Block := ⟨f14_0, [⟨⟨0, 0, -36⟩, [r20]⟩, ⟨⟨0, 0, 36⟩, []⟩]⟩
private theorem lifts_b14_0 : liftsValid o14 b14_0 := by decide +kernel
private def b14_1 : Block := ⟨f14_1, [⟨⟨-12, 12, -48⟩, [r7, r12, r20]⟩, ⟨⟨-12, 12, 48⟩, [r7, r12]⟩, ⟨⟨12, -12, -48⟩, [r20]⟩, ⟨⟨12, -12, 48⟩, []⟩]⟩
private theorem lifts_b14_1 : liftsValid o14 b14_1 := by decide +kernel
private def b14_2 : Block := ⟨f14_2, [⟨⟨-24, 24, -24⟩, [r7, r12, r20]⟩, ⟨⟨-24, 24, 24⟩, [r7, r12]⟩, ⟨⟨24, -24, -24⟩, [r20]⟩, ⟨⟨24, -24, 24⟩, []⟩]⟩
private theorem lifts_b14_2 : liftsValid o14 b14_2 := by decide +kernel
private def b14_3 : Block := ⟨f14_3, [⟨⟨-28, 28, -40⟩, [r7, r12, r20]⟩, ⟨⟨-28, 28, 40⟩, [r7, r12]⟩, ⟨⟨28, -28, -40⟩, [r20]⟩, ⟨⟨28, -28, 40⟩, []⟩]⟩
private theorem lifts_b14_3 : liftsValid o14 b14_3 := by decide +kernel
private def b14_4 : Block := ⟨f14_4, [⟨⟨-36, 36, 0⟩, [r7, r12]⟩, ⟨⟨36, -36, 0⟩, []⟩]⟩
private theorem lifts_b14_4 : liftsValid o14 b14_4 := by decide +kernel
private def b14_5 : Block := ⟨f14_5, [⟨⟨-40, 40, -16⟩, [r7, r12, r20]⟩, ⟨⟨-40, 40, 16⟩, [r7, r12]⟩, ⟨⟨40, -40, -16⟩, [r20]⟩, ⟨⟨40, -40, 16⟩, []⟩]⟩
private theorem lifts_b14_5 : liftsValid o14 b14_5 := by decide +kernel
private def b14_6 : Block := ⟨f14_6, [⟨⟨-42, 42, -60⟩, [r7, r12, r20]⟩, ⟨⟨-42, 42, 60⟩, [r7, r12]⟩, ⟨⟨42, -42, -60⟩, [r20]⟩, ⟨⟨42, -42, 60⟩, []⟩]⟩
private theorem lifts_b14_6 : liftsValid o14 b14_6 := by decide +kernel
private def b14_7 : Block := ⟨f14_7, [⟨⟨-48, 48, -48⟩, [r7, r12, r20]⟩, ⟨⟨-48, 48, 48⟩, [r7, r12]⟩, ⟨⟨48, -48, -48⟩, [r20]⟩, ⟨⟨48, -48, 48⟩, []⟩]⟩
private theorem lifts_b14_7 : liftsValid o14 b14_7 := by decide +kernel
private def b14_8 : Block := ⟨f14_8, [⟨⟨-52, 52, -64⟩, [r7, r12, r20]⟩, ⟨⟨-52, 52, 64⟩, [r7, r12]⟩, ⟨⟨52, -52, -64⟩, [r20]⟩, ⟨⟨52, -52, 64⟩, []⟩]⟩
private theorem lifts_b14_8 : liftsValid o14 b14_8 := by decide +kernel
private def b14_9 : Block := ⟨f14_9, [⟨⟨-60, 60, -24⟩, [r7, r12, r20]⟩, ⟨⟨-60, 60, 24⟩, [r7, r12]⟩, ⟨⟨60, -60, -24⟩, [r20]⟩, ⟨⟨60, -60, 24⟩, []⟩]⟩
private theorem lifts_b14_9 : liftsValid o14 b14_9 := by decide +kernel
private def b14_10 : Block := ⟨f14_10, [⟨⟨-60, 60, -60⟩, [r7, r12, r20]⟩, ⟨⟨-60, 60, 60⟩, [r7, r12]⟩, ⟨⟨60, -60, -60⟩, [r20]⟩, ⟨⟨60, -60, 60⟩, []⟩]⟩
private theorem lifts_b14_10 : liftsValid o14 b14_10 := by decide +kernel
private def b14_11 : Block := ⟨f14_11, [⟨⟨-64, 64, -40⟩, [r7, r12, r20]⟩, ⟨⟨-64, 64, 40⟩, [r7, r12]⟩, ⟨⟨64, -64, -40⟩, [r20]⟩, ⟨⟨64, -64, 40⟩, []⟩]⟩
private theorem lifts_b14_11 : liftsValid o14 b14_11 := by decide +kernel
def packet14 : Packet := ⟨o14,factor14,[b14_0, b14_1, b14_2, b14_3, b14_4, b14_5, b14_6, b14_7, b14_8, b14_9, b14_10, b14_11]⟩
private theorem count14 : finiteCoverage packet14 := by decide +kernel
private theorem valid14 : ∀ b ∈ packet14.blocks, liftsValid o14 b ∧ accepted factor14 b.cert := by
  intro b hb
  change b ∈ [b14_0, b14_1, b14_2, b14_3, b14_4, b14_5, b14_6, b14_7, b14_8, b14_9, b14_10, b14_11] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨lifts_b14_0,check_f14_0⟩
  exact ⟨lifts_b14_1,check_f14_1⟩
  exact ⟨lifts_b14_2,check_f14_2⟩
  exact ⟨lifts_b14_3,check_f14_3⟩
  exact ⟨lifts_b14_4,check_f14_4⟩
  exact ⟨lifts_b14_5,check_f14_5⟩
  exact ⟨lifts_b14_6,check_f14_6⟩
  exact ⟨lifts_b14_7,check_f14_7⟩
  exact ⟨lifts_b14_8,check_f14_8⟩
  exact ⟨lifts_b14_9,check_f14_9⟩
  exact ⟨lifts_b14_10,check_f14_10⟩
  exact ⟨lifts_b14_11,check_f14_11⟩
theorem orbit14_exclusion : faceTheorem packet14 := coverage_sound _ count14 (by decide +kernel) valid14
def o15 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 12, -12, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b15_0 : Block := ⟨f15_0, [⟨⟨0, 0, 0⟩, []⟩]⟩
private theorem lifts_b15_0 : liftsValid o15 b15_0 := by decide +kernel
private def b15_1 : Block := ⟨f15_1, [⟨⟨0, -36, 0⟩, [r15]⟩, ⟨⟨0, 0, -36⟩, [r17, r18, r20]⟩, ⟨⟨0, 0, 36⟩, [r16, r19]⟩, ⟨⟨0, 36, 0⟩, []⟩]⟩
private theorem lifts_b15_1 : liftsValid o15 b15_1 := by decide +kernel
private def b15_2 : Block := ⟨f15_2, [⟨⟨0, -36, -36⟩, [r15, r20]⟩, ⟨⟨0, -36, 36⟩, [r15]⟩, ⟨⟨0, 36, -36⟩, [r20]⟩, ⟨⟨0, 36, 36⟩, []⟩]⟩
private theorem lifts_b15_2 : liftsValid o15 b15_2 := by decide +kernel
private def b15_3 : Block := ⟨f15_3, [⟨⟨0, -48, -24⟩, [r15, r20]⟩, ⟨⟨0, -48, 24⟩, [r15]⟩, ⟨⟨0, -24, -48⟩, [r17, r18]⟩, ⟨⟨0, -24, 48⟩, [r16, r19, r20]⟩, ⟨⟨0, 24, -48⟩, [r17, r18, r20]⟩, ⟨⟨0, 24, 48⟩, [r16, r19]⟩, ⟨⟨0, 48, -24⟩, [r20]⟩, ⟨⟨0, 48, 24⟩, []⟩]⟩
private theorem lifts_b15_3 : liftsValid o15 b15_3 := by decide +kernel
def packet15 : Packet := ⟨o15,factor15,[b15_0, b15_1, b15_2, b15_3]⟩
private theorem count15 : finiteCoverage packet15 := by decide +kernel
private theorem valid15 : ∀ b ∈ packet15.blocks, liftsValid o15 b ∧ accepted factor15 b.cert := by
  intro b hb
  change b ∈ [b15_0, b15_1, b15_2, b15_3] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  exact ⟨lifts_b15_0,check_f15_0⟩
  exact ⟨lifts_b15_1,check_f15_1⟩
  exact ⟨lifts_b15_2,check_f15_2⟩
  exact ⟨lifts_b15_3,check_f15_3⟩
theorem orbit15_exclusion : faceTheorem packet15 := coverage_sound _ count15 (by decide +kernel) valid15
def o16 : Angles := ⟨⟨0, 0, 0, 0, 0, 6, -6, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b16_0 : Block := ⟨f16_0, [⟨⟨0, 0, 0⟩, []⟩]⟩
private theorem lifts_b16_0 : liftsValid o16 b16_0 := by decide +kernel
private def b16_1 : Block := ⟨f16_1, [⟨⟨0, 0, -36⟩, [r20]⟩, ⟨⟨0, 0, 36⟩, []⟩]⟩
private theorem lifts_b16_1 : liftsValid o16 b16_1 := by decide +kernel
private def b16_2 : Block := ⟨f16_2, [⟨⟨-12, -12, -48⟩, [r6, r15, r20]⟩, ⟨⟨-12, -12, 48⟩, [r6, r15]⟩, ⟨⟨-12, 12, -48⟩, [r6, r20]⟩, ⟨⟨-12, 12, 48⟩, [r6]⟩, ⟨⟨12, -12, -48⟩, [r15, r20]⟩, ⟨⟨12, -12, 48⟩, [r15]⟩, ⟨⟨12, 12, -48⟩, [r20]⟩, ⟨⟨12, 12, 48⟩, []⟩]⟩
private theorem lifts_b16_2 : liftsValid o16 b16_2 := by decide +kernel
private def b16_3 : Block := ⟨f16_3, [⟨⟨-18, -18, -36⟩, [r6, r15, r20]⟩, ⟨⟨-18, -18, 36⟩, [r6, r15]⟩, ⟨⟨-18, 18, -36⟩, [r6, r20]⟩, ⟨⟨-18, 18, 36⟩, [r6]⟩, ⟨⟨18, -18, -36⟩, [r15, r20]⟩, ⟨⟨18, -18, 36⟩, [r15]⟩, ⟨⟨18, 18, -36⟩, [r20]⟩, ⟨⟨18, 18, 36⟩, []⟩]⟩
private theorem lifts_b16_3 : liftsValid o16 b16_3 := by decide +kernel
private def b16_4 : Block := ⟨f16_4, [⟨⟨-24, 0, -48⟩, [r6, r20]⟩, ⟨⟨-24, 0, 48⟩, [r6]⟩, ⟨⟨0, -24, -48⟩, [r8, r11, r15, r20]⟩, ⟨⟨0, -24, 48⟩, [r8, r11, r15]⟩, ⟨⟨0, 24, -48⟩, [r7, r12, r20]⟩, ⟨⟨0, 24, 48⟩, [r7, r12]⟩, ⟨⟨24, 0, -48⟩, [r20]⟩, ⟨⟨24, 0, 48⟩, []⟩]⟩
private theorem lifts_b16_4 : liftsValid o16 b16_4 := by decide +kernel
private def b16_5 : Block := ⟨f16_5, [⟨⟨-24, -24, -24⟩, [r6, r15, r20]⟩, ⟨⟨-24, -24, 24⟩, [r6, r15]⟩, ⟨⟨-24, 24, -24⟩, [r6, r20]⟩, ⟨⟨-24, 24, 24⟩, [r6]⟩, ⟨⟨24, -24, -24⟩, [r15, r20]⟩, ⟨⟨24, -24, 24⟩, [r15]⟩, ⟨⟨24, 24, -24⟩, [r20]⟩, ⟨⟨24, 24, 24⟩, []⟩]⟩
private theorem lifts_b16_5 : liftsValid o16 b16_5 := by decide +kernel
private def b16_6 : Block := ⟨f16_6, [⟨⟨-27, -9, -54⟩, [r6, r15, r20]⟩, ⟨⟨-27, -9, 54⟩, [r6, r15]⟩, ⟨⟨-27, 9, -54⟩, [r6, r20]⟩, ⟨⟨-27, 9, 54⟩, [r6]⟩, ⟨⟨-9, -27, -54⟩, [r8, r11, r20]⟩, ⟨⟨-9, -27, 54⟩, [r8, r11]⟩, ⟨⟨-9, 27, -54⟩, [r7, r12, r15, r20]⟩, ⟨⟨-9, 27, 54⟩, [r7, r12, r15]⟩, ⟨⟨9, -27, -54⟩, [r8, r11, r15, r20]⟩, ⟨⟨9, -27, 54⟩, [r8, r11, r15]⟩, ⟨⟨9, 27, -54⟩, [r7, r12, r20]⟩, ⟨⟨9, 27, 54⟩, [r7, r12]⟩, ⟨⟨27, -9, -54⟩, [r15, r20]⟩, ⟨⟨27, -9, 54⟩, [r15]⟩, ⟨⟨27, 9, -54⟩, [r20]⟩, ⟨⟨27, 9, 54⟩, []⟩]⟩
private theorem lifts_b16_6 : liftsValid o16 b16_6 := by decide +kernel
private def b16_7 : Block := ⟨f16_7, [⟨⟨-28, -28, -40⟩, [r6, r15, r20]⟩, ⟨⟨-28, -28, 40⟩, [r6, r15]⟩, ⟨⟨-28, 28, -40⟩, [r6, r20]⟩, ⟨⟨-28, 28, 40⟩, [r6]⟩, ⟨⟨28, -28, -40⟩, [r15, r20]⟩, ⟨⟨28, -28, 40⟩, [r15]⟩, ⟨⟨28, 28, -40⟩, [r20]⟩, ⟨⟨28, 28, 40⟩, []⟩]⟩
private theorem lifts_b16_7 : liftsValid o16 b16_7 := by decide +kernel
private def b16_8 : Block := ⟨f16_8, [⟨⟨-36, 0, 0⟩, [r6]⟩, ⟨⟨0, -36, 0⟩, [r8, r11, r15]⟩, ⟨⟨0, 36, 0⟩, [r7, r12]⟩, ⟨⟨36, 0, 0⟩, []⟩]⟩
private theorem lifts_b16_8 : liftsValid o16 b16_8 := by decide +kernel
private def b16_9 : Block := ⟨f16_9, [⟨⟨-36, 0, -36⟩, [r6, r20]⟩, ⟨⟨-36, 0, 36⟩, [r6]⟩, ⟨⟨0, -36, -36⟩, [r8, r11, r15, r20]⟩, ⟨⟨0, -36, 36⟩, [r8, r11, r15]⟩, ⟨⟨0, 36, -36⟩, [r7, r12, r20]⟩, ⟨⟨0, 36, 36⟩, [r7, r12]⟩, ⟨⟨36, 0, -36⟩, [r20]⟩, ⟨⟨36, 0, 36⟩, []⟩]⟩
private theorem lifts_b16_9 : liftsValid o16 b16_9 := by decide +kernel
private def b16_10 : Block := ⟨f16_10, [⟨⟨-36, -12, -48⟩, [r6, r15, r20]⟩, ⟨⟨-36, -12, 48⟩, [r6, r15]⟩, ⟨⟨-36, 12, -48⟩, [r6, r20]⟩, ⟨⟨-36, 12, 48⟩, [r6]⟩, ⟨⟨-12, -36, -48⟩, [r8, r11, r20]⟩, ⟨⟨-12, -36, 48⟩, [r8, r11]⟩, ⟨⟨-12, 36, -48⟩, [r7, r12, r15, r20]⟩, ⟨⟨-12, 36, 48⟩, [r7, r12, r15]⟩, ⟨⟨12, -36, -48⟩, [r8, r11, r15, r20]⟩, ⟨⟨12, -36, 48⟩, [r8, r11, r15]⟩, ⟨⟨12, 36, -48⟩, [r7, r12, r20]⟩, ⟨⟨12, 36, 48⟩, [r7, r12]⟩, ⟨⟨36, -12, -48⟩, [r15, r20]⟩, ⟨⟨36, -12, 48⟩, [r15]⟩, ⟨⟨36, 12, -48⟩, [r20]⟩, ⟨⟨36, 12, 48⟩, []⟩]⟩
private theorem lifts_b16_10 : liftsValid o16 b16_10 := by decide +kernel
private def b16_11 : Block := ⟨f16_11, [⟨⟨-36, -18, -18⟩, [r6, r15, r20]⟩, ⟨⟨-36, -18, 18⟩, [r6, r15]⟩, ⟨⟨-36, 18, -18⟩, [r6, r20]⟩, ⟨⟨-36, 18, 18⟩, [r6]⟩, ⟨⟨-18, -36, -18⟩, [r8, r11, r20]⟩, ⟨⟨-18, -36, 18⟩, [r8, r11]⟩, ⟨⟨-18, 36, -18⟩, [r7, r12, r15, r20]⟩, ⟨⟨-18, 36, 18⟩, [r7, r12, r15]⟩, ⟨⟨18, -36, -18⟩, [r8, r11, r15, r20]⟩, ⟨⟨18, -36, 18⟩, [r8, r11, r15]⟩, ⟨⟨18, 36, -18⟩, [r7, r12, r20]⟩, ⟨⟨18, 36, 18⟩, [r7, r12]⟩, ⟨⟨36, -18, -18⟩, [r15, r20]⟩, ⟨⟨36, -18, 18⟩, [r15]⟩, ⟨⟨36, 18, -18⟩, [r20]⟩, ⟨⟨36, 18, 18⟩, []⟩]⟩
private theorem lifts_b16_11 : liftsValid o16 b16_11 := by decide +kernel
private def b16_12 : Block := ⟨f16_12, [⟨⟨-36, -36, 0⟩, [r6, r15]⟩, ⟨⟨-36, 36, 0⟩, [r6]⟩, ⟨⟨36, -36, 0⟩, [r15]⟩, ⟨⟨36, 36, 0⟩, []⟩]⟩
private theorem lifts_b16_12 : liftsValid o16 b16_12 := by decide +kernel
private def b16_13 : Block := ⟨f16_13, [⟨⟨-39, -21, -48⟩, [r6, r15, r20]⟩, ⟨⟨-39, -21, 48⟩, [r6, r15]⟩, ⟨⟨-39, 21, -48⟩, [r6, r20]⟩, ⟨⟨-39, 21, 48⟩, [r6]⟩, ⟨⟨-21, -39, -48⟩, [r8, r11, r20]⟩, ⟨⟨-21, -39, 48⟩, [r8, r11]⟩, ⟨⟨-21, 39, -48⟩, [r7, r12, r15, r20]⟩, ⟨⟨-21, 39, 48⟩, [r7, r12, r15]⟩, ⟨⟨21, -39, -48⟩, [r8, r11, r15, r20]⟩, ⟨⟨21, -39, 48⟩, [r8, r11, r15]⟩, ⟨⟨21, 39, -48⟩, [r7, r12, r20]⟩, ⟨⟨21, 39, 48⟩, [r7, r12]⟩, ⟨⟨39, -21, -48⟩, [r15, r20]⟩, ⟨⟨39, -21, 48⟩, [r15]⟩, ⟨⟨39, 21, -48⟩, [r20]⟩, ⟨⟨39, 21, 48⟩, []⟩]⟩
private theorem lifts_b16_13 : liftsValid o16 b16_13 := by decide +kernel
private def b16_14 : Block := ⟨f16_14, [⟨⟨-40, -16, -40⟩, [r6, r15, r20]⟩, ⟨⟨-40, -16, 40⟩, [r6, r15]⟩, ⟨⟨-40, 16, -40⟩, [r6, r20]⟩, ⟨⟨-40, 16, 40⟩, [r6]⟩, ⟨⟨-16, -40, -40⟩, [r8, r11, r20]⟩, ⟨⟨-16, -40, 40⟩, [r8, r11]⟩, ⟨⟨-16, 40, -40⟩, [r7, r12, r15, r20]⟩, ⟨⟨-16, 40, 40⟩, [r7, r12, r15]⟩, ⟨⟨16, -40, -40⟩, [r8, r11, r15, r20]⟩, ⟨⟨16, -40, 40⟩, [r8, r11, r15]⟩, ⟨⟨16, 40, -40⟩, [r7, r12, r20]⟩, ⟨⟨16, 40, 40⟩, [r7, r12]⟩, ⟨⟨40, -16, -40⟩, [r15, r20]⟩, ⟨⟨40, -16, 40⟩, [r15]⟩, ⟨⟨40, 16, -40⟩, [r20]⟩, ⟨⟨40, 16, 40⟩, []⟩]⟩
private theorem lifts_b16_14 : liftsValid o16 b16_14 := by decide +kernel
private def b16_15 : Block := ⟨f16_15, [⟨⟨-40, -28, -28⟩, [r6, r15, r20]⟩, ⟨⟨-40, -28, 28⟩, [r6, r15]⟩, ⟨⟨-40, 28, -28⟩, [r6, r20]⟩, ⟨⟨-40, 28, 28⟩, [r6]⟩, ⟨⟨-28, -40, -28⟩, [r8, r11, r20]⟩, ⟨⟨-28, -40, 28⟩, [r8, r11]⟩, ⟨⟨-28, 40, -28⟩, [r7, r12, r15, r20]⟩, ⟨⟨-28, 40, 28⟩, [r7, r12, r15]⟩, ⟨⟨28, -40, -28⟩, [r8, r11, r15, r20]⟩, ⟨⟨28, -40, 28⟩, [r8, r11, r15]⟩, ⟨⟨28, 40, -28⟩, [r7, r12, r20]⟩, ⟨⟨28, 40, 28⟩, [r7, r12]⟩, ⟨⟨40, -28, -28⟩, [r15, r20]⟩, ⟨⟨40, -28, 28⟩, [r15]⟩, ⟨⟨40, 28, -28⟩, [r20]⟩, ⟨⟨40, 28, 28⟩, []⟩]⟩
private theorem lifts_b16_15 : liftsValid o16 b16_15 := by decide +kernel
private def b16_16 : Block := ⟨f16_16, [⟨⟨-40, -40, -16⟩, [r6, r15, r20]⟩, ⟨⟨-40, -40, 16⟩, [r6, r15]⟩, ⟨⟨-40, 40, -16⟩, [r6, r20]⟩, ⟨⟨-40, 40, 16⟩, [r6]⟩, ⟨⟨40, -40, -16⟩, [r15, r20]⟩, ⟨⟨40, -40, 16⟩, [r15]⟩, ⟨⟨40, 40, -16⟩, [r20]⟩, ⟨⟨40, 40, 16⟩, []⟩]⟩
private theorem lifts_b16_16 : liftsValid o16 b16_16 := by decide +kernel
private def b16_17 : Block := ⟨f16_17, [⟨⟨-42, -42, -60⟩, [r6, r15, r20]⟩, ⟨⟨-42, -42, 60⟩, [r6, r15]⟩, ⟨⟨-42, 42, -60⟩, [r6, r20]⟩, ⟨⟨-42, 42, 60⟩, [r6]⟩, ⟨⟨42, -42, -60⟩, [r15, r20]⟩, ⟨⟨42, -42, 60⟩, [r15]⟩, ⟨⟨42, 42, -60⟩, [r20]⟩, ⟨⟨42, 42, 60⟩, []⟩]⟩
private theorem lifts_b16_17 : liftsValid o16 b16_17 := by decide +kernel
private def b16_18 : Block := ⟨f16_18, [⟨⟨-48, 0, -24⟩, [r6, r20]⟩, ⟨⟨-48, 0, 24⟩, [r6]⟩, ⟨⟨0, -48, -24⟩, [r8, r11, r15, r20]⟩, ⟨⟨0, -48, 24⟩, [r8, r11, r15]⟩, ⟨⟨0, 48, -24⟩, [r7, r12, r20]⟩, ⟨⟨0, 48, 24⟩, [r7, r12]⟩, ⟨⟨48, 0, -24⟩, [r20]⟩, ⟨⟨48, 0, 24⟩, []⟩]⟩
private theorem lifts_b16_18 : liftsValid o16 b16_18 := by decide +kernel
private def b16_19 : Block := ⟨f16_19, [⟨⟨-48, -12, -12⟩, [r6, r15, r20]⟩, ⟨⟨-48, -12, 12⟩, [r6, r15]⟩, ⟨⟨-48, 12, -12⟩, [r6, r20]⟩, ⟨⟨-48, 12, 12⟩, [r6]⟩, ⟨⟨-12, -48, -12⟩, [r8, r11, r20]⟩, ⟨⟨-12, -48, 12⟩, [r8, r11]⟩, ⟨⟨-12, 48, -12⟩, [r7, r12, r15, r20]⟩, ⟨⟨-12, 48, 12⟩, [r7, r12, r15]⟩, ⟨⟨12, -48, -12⟩, [r8, r11, r15, r20]⟩, ⟨⟨12, -48, 12⟩, [r8, r11, r15]⟩, ⟨⟨12, 48, -12⟩, [r7, r12, r20]⟩, ⟨⟨12, 48, 12⟩, [r7, r12]⟩, ⟨⟨48, -12, -12⟩, [r15, r20]⟩, ⟨⟨48, -12, 12⟩, [r15]⟩, ⟨⟨48, 12, -12⟩, [r20]⟩, ⟨⟨48, 12, 12⟩, []⟩]⟩
private theorem lifts_b16_19 : liftsValid o16 b16_19 := by decide +kernel
private def b16_20 : Block := ⟨f16_20, [⟨⟨-48, -12, -36⟩, [r6, r15, r20]⟩, ⟨⟨-48, -12, 36⟩, [r6, r15]⟩, ⟨⟨-48, 12, -36⟩, [r6, r20]⟩, ⟨⟨-48, 12, 36⟩, [r6]⟩, ⟨⟨-12, -48, -36⟩, [r8, r11, r20]⟩, ⟨⟨-12, -48, 36⟩, [r8, r11]⟩, ⟨⟨-12, 48, -36⟩, [r7, r12, r15, r20]⟩, ⟨⟨-12, 48, 36⟩, [r7, r12, r15]⟩, ⟨⟨12, -48, -36⟩, [r8, r11, r15, r20]⟩, ⟨⟨12, -48, 36⟩, [r8, r11, r15]⟩, ⟨⟨12, 48, -36⟩, [r7, r12, r20]⟩, ⟨⟨12, 48, 36⟩, [r7, r12]⟩, ⟨⟨48, -12, -36⟩, [r15, r20]⟩, ⟨⟨48, -12, 36⟩, [r15]⟩, ⟨⟨48, 12, -36⟩, [r20]⟩, ⟨⟨48, 12, 36⟩, []⟩]⟩
private theorem lifts_b16_20 : liftsValid o16 b16_20 := by decide +kernel
private def b16_21 : Block := ⟨f16_21, [⟨⟨-48, -21, -39⟩, [r6, r15, r20]⟩, ⟨⟨-48, -21, 39⟩, [r6, r15]⟩, ⟨⟨-48, 21, -39⟩, [r6, r20]⟩, ⟨⟨-48, 21, 39⟩, [r6]⟩, ⟨⟨-21, -48, -39⟩, [r8, r11, r20]⟩, ⟨⟨-21, -48, 39⟩, [r8, r11]⟩, ⟨⟨-21, 48, -39⟩, [r7, r12, r15, r20]⟩, ⟨⟨-21, 48, 39⟩, [r7, r12, r15]⟩, ⟨⟨21, -48, -39⟩, [r8, r11, r15, r20]⟩, ⟨⟨21, -48, 39⟩, [r8, r11, r15]⟩, ⟨⟨21, 48, -39⟩, [r7, r12, r20]⟩, ⟨⟨21, 48, 39⟩, [r7, r12]⟩, ⟨⟨48, -21, -39⟩, [r15, r20]⟩, ⟨⟨48, -21, 39⟩, [r15]⟩, ⟨⟨48, 21, -39⟩, [r20]⟩, ⟨⟨48, 21, 39⟩, []⟩]⟩
private theorem lifts_b16_21 : liftsValid o16 b16_21 := by decide +kernel
private def b16_22 : Block := ⟨f16_22, [⟨⟨-48, -24, 0⟩, [r6, r15]⟩, ⟨⟨-48, 24, 0⟩, [r6]⟩, ⟨⟨-24, -48, 0⟩, [r8, r11]⟩, ⟨⟨-24, 48, 0⟩, [r7, r12, r15]⟩, ⟨⟨24, -48, 0⟩, [r8, r11, r15]⟩, ⟨⟨24, 48, 0⟩, [r7, r12]⟩, ⟨⟨48, -24, 0⟩, [r15]⟩, ⟨⟨48, 24, 0⟩, []⟩]⟩
private theorem lifts_b16_22 : liftsValid o16 b16_22 := by decide +kernel
private def b16_23 : Block := ⟨f16_23, [⟨⟨-48, -36, -12⟩, [r6, r15, r20]⟩, ⟨⟨-48, -36, 12⟩, [r6, r15]⟩, ⟨⟨-48, 36, -12⟩, [r6, r20]⟩, ⟨⟨-48, 36, 12⟩, [r6]⟩, ⟨⟨-36, -48, -12⟩, [r8, r11, r20]⟩, ⟨⟨-36, -48, 12⟩, [r8, r11]⟩, ⟨⟨-36, 48, -12⟩, [r7, r12, r15, r20]⟩, ⟨⟨-36, 48, 12⟩, [r7, r12, r15]⟩, ⟨⟨36, -48, -12⟩, [r8, r11, r15, r20]⟩, ⟨⟨36, -48, 12⟩, [r8, r11, r15]⟩, ⟨⟨36, 48, -12⟩, [r7, r12, r20]⟩, ⟨⟨36, 48, 12⟩, [r7, r12]⟩, ⟨⟨48, -36, -12⟩, [r15, r20]⟩, ⟨⟨48, -36, 12⟩, [r15]⟩, ⟨⟨48, 36, -12⟩, [r20]⟩, ⟨⟨48, 36, 12⟩, []⟩]⟩
private theorem lifts_b16_23 : liftsValid o16 b16_23 := by decide +kernel
private def b16_24 : Block := ⟨f16_24, [⟨⟨-48, -39, -21⟩, [r6, r15, r20]⟩, ⟨⟨-48, -39, 21⟩, [r6, r15]⟩, ⟨⟨-48, 39, -21⟩, [r6, r20]⟩, ⟨⟨-48, 39, 21⟩, [r6]⟩, ⟨⟨-39, -48, -21⟩, [r8, r11, r20]⟩, ⟨⟨-39, -48, 21⟩, [r8, r11]⟩, ⟨⟨-39, 48, -21⟩, [r7, r12, r15, r20]⟩, ⟨⟨-39, 48, 21⟩, [r7, r12, r15]⟩, ⟨⟨39, -48, -21⟩, [r8, r11, r15, r20]⟩, ⟨⟨39, -48, 21⟩, [r8, r11, r15]⟩, ⟨⟨39, 48, -21⟩, [r7, r12, r20]⟩, ⟨⟨39, 48, 21⟩, [r7, r12]⟩, ⟨⟨48, -39, -21⟩, [r15, r20]⟩, ⟨⟨48, -39, 21⟩, [r15]⟩, ⟨⟨48, 39, -21⟩, [r20]⟩, ⟨⟨48, 39, 21⟩, []⟩]⟩
private theorem lifts_b16_24 : liftsValid o16 b16_24 := by decide +kernel
private def b16_25 : Block := ⟨f16_25, [⟨⟨-48, -48, -48⟩, [r6, r15, r20]⟩, ⟨⟨-48, -48, 48⟩, [r6, r15]⟩, ⟨⟨-48, 48, -48⟩, [r6, r20]⟩, ⟨⟨-48, 48, 48⟩, [r6]⟩, ⟨⟨48, -48, -48⟩, [r15, r20]⟩, ⟨⟨48, -48, 48⟩, [r15]⟩, ⟨⟨48, 48, -48⟩, [r20]⟩, ⟨⟨48, 48, 48⟩, []⟩]⟩
private theorem lifts_b16_25 : liftsValid o16 b16_25 := by decide +kernel
private def b16_26 : Block := ⟨f16_26, [⟨⟨-52, -28, -64⟩, [r6, r15, r20]⟩, ⟨⟨-52, -28, 64⟩, [r6, r15]⟩, ⟨⟨-52, 28, -64⟩, [r6, r20]⟩, ⟨⟨-52, 28, 64⟩, [r6]⟩, ⟨⟨-28, -52, -64⟩, [r8, r11, r20]⟩, ⟨⟨-28, -52, 64⟩, [r8, r11]⟩, ⟨⟨-28, 52, -64⟩, [r7, r12, r15, r20]⟩, ⟨⟨-28, 52, 64⟩, [r7, r12, r15]⟩, ⟨⟨28, -52, -64⟩, [r8, r11, r15, r20]⟩, ⟨⟨28, -52, 64⟩, [r8, r11, r15]⟩, ⟨⟨28, 52, -64⟩, [r7, r12, r20]⟩, ⟨⟨28, 52, 64⟩, [r7, r12]⟩, ⟨⟨52, -28, -64⟩, [r15, r20]⟩, ⟨⟨52, -28, 64⟩, [r15]⟩, ⟨⟨52, 28, -64⟩, [r20]⟩, ⟨⟨52, 28, 64⟩, []⟩]⟩
private theorem lifts_b16_26 : liftsValid o16 b16_26 := by decide +kernel
private def b16_27 : Block := ⟨f16_27, [⟨⟨-52, -52, -64⟩, [r6, r15, r20]⟩, ⟨⟨-52, -52, 64⟩, [r6, r15]⟩, ⟨⟨-52, 52, -64⟩, [r6, r20]⟩, ⟨⟨-52, 52, 64⟩, [r6]⟩, ⟨⟨52, -52, -64⟩, [r15, r20]⟩, ⟨⟨52, -52, 64⟩, [r15]⟩, ⟨⟨52, 52, -64⟩, [r20]⟩, ⟨⟨52, 52, 64⟩, []⟩]⟩
private theorem lifts_b16_27 : liftsValid o16 b16_27 := by decide +kernel
private def b16_28 : Block := ⟨f16_28, [⟨⟨-54, -9, -27⟩, [r6, r15, r20]⟩, ⟨⟨-54, -9, 27⟩, [r6, r15]⟩, ⟨⟨-54, 9, -27⟩, [r6, r20]⟩, ⟨⟨-54, 9, 27⟩, [r6]⟩, ⟨⟨-9, -54, -27⟩, [r8, r11, r20]⟩, ⟨⟨-9, -54, 27⟩, [r8, r11]⟩, ⟨⟨-9, 54, -27⟩, [r7, r12, r15, r20]⟩, ⟨⟨-9, 54, 27⟩, [r7, r12, r15]⟩, ⟨⟨9, -54, -27⟩, [r8, r11, r15, r20]⟩, ⟨⟨9, -54, 27⟩, [r8, r11, r15]⟩, ⟨⟨9, 54, -27⟩, [r7, r12, r20]⟩, ⟨⟨9, 54, 27⟩, [r7, r12]⟩, ⟨⟨54, -9, -27⟩, [r15, r20]⟩, ⟨⟨54, -9, 27⟩, [r15]⟩, ⟨⟨54, 9, -27⟩, [r20]⟩, ⟨⟨54, 9, 27⟩, []⟩]⟩
private theorem lifts_b16_28 : liftsValid o16 b16_28 := by decide +kernel
private def b16_29 : Block := ⟨f16_29, [⟨⟨-54, -27, -9⟩, [r6, r15, r20]⟩, ⟨⟨-54, -27, 9⟩, [r6, r15]⟩, ⟨⟨-54, 27, -9⟩, [r6, r20]⟩, ⟨⟨-54, 27, 9⟩, [r6]⟩, ⟨⟨-27, -54, -9⟩, [r8, r11, r20]⟩, ⟨⟨-27, -54, 9⟩, [r8, r11]⟩, ⟨⟨-27, 54, -9⟩, [r7, r12, r15, r20]⟩, ⟨⟨-27, 54, 9⟩, [r7, r12, r15]⟩, ⟨⟨27, -54, -9⟩, [r8, r11, r15, r20]⟩, ⟨⟨27, -54, 9⟩, [r8, r11, r15]⟩, ⟨⟨27, 54, -9⟩, [r7, r12, r20]⟩, ⟨⟨27, 54, 9⟩, [r7, r12]⟩, ⟨⟨54, -27, -9⟩, [r15, r20]⟩, ⟨⟨54, -27, 9⟩, [r15]⟩, ⟨⟨54, 27, -9⟩, [r20]⟩, ⟨⟨54, 27, 9⟩, []⟩]⟩
private theorem lifts_b16_29 : liftsValid o16 b16_29 := by decide +kernel
private def b16_30 : Block := ⟨f16_30, [⟨⟨-57, -39, -66⟩, [r6, r15, r20]⟩, ⟨⟨-57, -39, 66⟩, [r6, r15]⟩, ⟨⟨-57, 39, -66⟩, [r6, r20]⟩, ⟨⟨-57, 39, 66⟩, [r6]⟩, ⟨⟨-39, -57, -66⟩, [r8, r11, r20]⟩, ⟨⟨-39, -57, 66⟩, [r8, r11]⟩, ⟨⟨-39, 57, -66⟩, [r7, r12, r15, r20]⟩, ⟨⟨-39, 57, 66⟩, [r7, r12, r15]⟩, ⟨⟨39, -57, -66⟩, [r8, r11, r15, r20]⟩, ⟨⟨39, -57, 66⟩, [r8, r11, r15]⟩, ⟨⟨39, 57, -66⟩, [r7, r12, r20]⟩, ⟨⟨39, 57, 66⟩, [r7, r12]⟩, ⟨⟨57, -39, -66⟩, [r15, r20]⟩, ⟨⟨57, -39, 66⟩, [r15]⟩, ⟨⟨57, 39, -66⟩, [r20]⟩, ⟨⟨57, 39, 66⟩, []⟩]⟩
private theorem lifts_b16_30 : liftsValid o16 b16_30 := by decide +kernel
private def b16_31 : Block := ⟨f16_31, [⟨⟨-60, -24, -60⟩, [r6, r15, r20]⟩, ⟨⟨-60, -24, 60⟩, [r6, r15]⟩, ⟨⟨-60, 24, -60⟩, [r6, r20]⟩, ⟨⟨-60, 24, 60⟩, [r6]⟩, ⟨⟨-24, -60, -60⟩, [r8, r11, r20]⟩, ⟨⟨-24, -60, 60⟩, [r8, r11]⟩, ⟨⟨-24, 60, -60⟩, [r7, r12, r15, r20]⟩, ⟨⟨-24, 60, 60⟩, [r7, r12, r15]⟩, ⟨⟨24, -60, -60⟩, [r8, r11, r15, r20]⟩, ⟨⟨24, -60, 60⟩, [r8, r11, r15]⟩, ⟨⟨24, 60, -60⟩, [r7, r12, r20]⟩, ⟨⟨24, 60, 60⟩, [r7, r12]⟩, ⟨⟨60, -24, -60⟩, [r15, r20]⟩, ⟨⟨60, -24, 60⟩, [r15]⟩, ⟨⟨60, 24, -60⟩, [r20]⟩, ⟨⟨60, 24, 60⟩, []⟩]⟩
private theorem lifts_b16_31 : liftsValid o16 b16_31 := by decide +kernel
private def b16_32 : Block := ⟨f16_32, [⟨⟨-60, -42, -42⟩, [r6, r15, r20]⟩, ⟨⟨-60, -42, 42⟩, [r6, r15]⟩, ⟨⟨-60, 42, -42⟩, [r6, r20]⟩, ⟨⟨-60, 42, 42⟩, [r6]⟩, ⟨⟨-42, -60, -42⟩, [r8, r11, r20]⟩, ⟨⟨-42, -60, 42⟩, [r8, r11]⟩, ⟨⟨-42, 60, -42⟩, [r7, r12, r15, r20]⟩, ⟨⟨-42, 60, 42⟩, [r7, r12, r15]⟩, ⟨⟨42, -60, -42⟩, [r8, r11, r15, r20]⟩, ⟨⟨42, -60, 42⟩, [r8, r11, r15]⟩, ⟨⟨42, 60, -42⟩, [r7, r12, r20]⟩, ⟨⟨42, 60, 42⟩, [r7, r12]⟩, ⟨⟨60, -42, -42⟩, [r15, r20]⟩, ⟨⟨60, -42, 42⟩, [r15]⟩, ⟨⟨60, 42, -42⟩, [r20]⟩, ⟨⟨60, 42, 42⟩, []⟩]⟩
private theorem lifts_b16_32 : liftsValid o16 b16_32 := by decide +kernel
private def b16_33 : Block := ⟨f16_33, [⟨⟨-60, -60, -24⟩, [r6, r15, r20]⟩, ⟨⟨-60, -60, 24⟩, [r6, r15]⟩, ⟨⟨-60, 60, -24⟩, [r6, r20]⟩, ⟨⟨-60, 60, 24⟩, [r6]⟩, ⟨⟨60, -60, -24⟩, [r15, r20]⟩, ⟨⟨60, -60, 24⟩, [r15]⟩, ⟨⟨60, 60, -24⟩, [r20]⟩, ⟨⟨60, 60, 24⟩, []⟩]⟩
private theorem lifts_b16_33 : liftsValid o16 b16_33 := by decide +kernel
private def b16_34 : Block := ⟨f16_34, [⟨⟨-60, -60, -60⟩, [r6, r15, r20]⟩, ⟨⟨-60, -60, 60⟩, [r6, r15]⟩, ⟨⟨-60, 60, -60⟩, [r6, r20]⟩, ⟨⟨-60, 60, 60⟩, [r6]⟩, ⟨⟨60, -60, -60⟩, [r15, r20]⟩, ⟨⟨60, -60, 60⟩, [r15]⟩, ⟨⟨60, 60, -60⟩, [r20]⟩, ⟨⟨60, 60, 60⟩, []⟩]⟩
private theorem lifts_b16_34 : liftsValid o16 b16_34 := by decide +kernel
private def b16_35 : Block := ⟨f16_35, [⟨⟨-64, -28, -52⟩, [r6, r15, r20]⟩, ⟨⟨-64, -28, 52⟩, [r6, r15]⟩, ⟨⟨-64, 28, -52⟩, [r6, r20]⟩, ⟨⟨-64, 28, 52⟩, [r6]⟩, ⟨⟨-28, -64, -52⟩, [r8, r11, r20]⟩, ⟨⟨-28, -64, 52⟩, [r8, r11]⟩, ⟨⟨-28, 64, -52⟩, [r7, r12, r15, r20]⟩, ⟨⟨-28, 64, 52⟩, [r7, r12, r15]⟩, ⟨⟨28, -64, -52⟩, [r8, r11, r15, r20]⟩, ⟨⟨28, -64, 52⟩, [r8, r11, r15]⟩, ⟨⟨28, 64, -52⟩, [r7, r12, r20]⟩, ⟨⟨28, 64, 52⟩, [r7, r12]⟩, ⟨⟨64, -28, -52⟩, [r15, r20]⟩, ⟨⟨64, -28, 52⟩, [r15]⟩, ⟨⟨64, 28, -52⟩, [r20]⟩, ⟨⟨64, 28, 52⟩, []⟩]⟩
private theorem lifts_b16_35 : liftsValid o16 b16_35 := by decide +kernel
private def b16_36 : Block := ⟨f16_36, [⟨⟨-64, -40, -64⟩, [r6, r15, r20]⟩, ⟨⟨-64, -40, 64⟩, [r6, r15]⟩, ⟨⟨-64, 40, -64⟩, [r6, r20]⟩, ⟨⟨-64, 40, 64⟩, [r6]⟩, ⟨⟨-40, -64, -64⟩, [r8, r11, r20]⟩, ⟨⟨-40, -64, 64⟩, [r8, r11]⟩, ⟨⟨-40, 64, -64⟩, [r7, r12, r15, r20]⟩, ⟨⟨-40, 64, 64⟩, [r7, r12, r15]⟩, ⟨⟨40, -64, -64⟩, [r8, r11, r15, r20]⟩, ⟨⟨40, -64, 64⟩, [r8, r11, r15]⟩, ⟨⟨40, 64, -64⟩, [r7, r12, r20]⟩, ⟨⟨40, 64, 64⟩, [r7, r12]⟩, ⟨⟨64, -40, -64⟩, [r15, r20]⟩, ⟨⟨64, -40, 64⟩, [r15]⟩, ⟨⟨64, 40, -64⟩, [r20]⟩, ⟨⟨64, 40, 64⟩, []⟩]⟩
private theorem lifts_b16_36 : liftsValid o16 b16_36 := by decide +kernel
private def b16_37 : Block := ⟨f16_37, [⟨⟨-64, -52, -28⟩, [r6, r15, r20]⟩, ⟨⟨-64, -52, 28⟩, [r6, r15]⟩, ⟨⟨-64, 52, -28⟩, [r6, r20]⟩, ⟨⟨-64, 52, 28⟩, [r6]⟩, ⟨⟨-52, -64, -28⟩, [r8, r11, r20]⟩, ⟨⟨-52, -64, 28⟩, [r8, r11]⟩, ⟨⟨-52, 64, -28⟩, [r7, r12, r15, r20]⟩, ⟨⟨-52, 64, 28⟩, [r7, r12, r15]⟩, ⟨⟨52, -64, -28⟩, [r8, r11, r15, r20]⟩, ⟨⟨52, -64, 28⟩, [r8, r11, r15]⟩, ⟨⟨52, 64, -28⟩, [r7, r12, r20]⟩, ⟨⟨52, 64, 28⟩, [r7, r12]⟩, ⟨⟨64, -52, -28⟩, [r15, r20]⟩, ⟨⟨64, -52, 28⟩, [r15]⟩, ⟨⟨64, 52, -28⟩, [r20]⟩, ⟨⟨64, 52, 28⟩, []⟩]⟩
private theorem lifts_b16_37 : liftsValid o16 b16_37 := by decide +kernel
private def b16_38 : Block := ⟨f16_38, [⟨⟨-64, -52, -52⟩, [r6, r15, r20]⟩, ⟨⟨-64, -52, 52⟩, [r6, r15]⟩, ⟨⟨-64, 52, -52⟩, [r6, r20]⟩, ⟨⟨-64, 52, 52⟩, [r6]⟩, ⟨⟨-52, -64, -52⟩, [r8, r11, r20]⟩, ⟨⟨-52, -64, 52⟩, [r8, r11]⟩, ⟨⟨-52, 64, -52⟩, [r7, r12, r15, r20]⟩, ⟨⟨-52, 64, 52⟩, [r7, r12, r15]⟩, ⟨⟨52, -64, -52⟩, [r8, r11, r15, r20]⟩, ⟨⟨52, -64, 52⟩, [r8, r11, r15]⟩, ⟨⟨52, 64, -52⟩, [r7, r12, r20]⟩, ⟨⟨52, 64, 52⟩, [r7, r12]⟩, ⟨⟨64, -52, -52⟩, [r15, r20]⟩, ⟨⟨64, -52, 52⟩, [r15]⟩, ⟨⟨64, 52, -52⟩, [r20]⟩, ⟨⟨64, 52, 52⟩, []⟩]⟩
private theorem lifts_b16_38 : liftsValid o16 b16_38 := by decide +kernel
private def b16_39 : Block := ⟨f16_39, [⟨⟨-64, -64, -40⟩, [r6, r15, r20]⟩, ⟨⟨-64, -64, 40⟩, [r6, r15]⟩, ⟨⟨-64, 64, -40⟩, [r6, r20]⟩, ⟨⟨-64, 64, 40⟩, [r6]⟩, ⟨⟨64, -64, -40⟩, [r15, r20]⟩, ⟨⟨64, -64, 40⟩, [r15]⟩, ⟨⟨64, 64, -40⟩, [r20]⟩, ⟨⟨64, 64, 40⟩, []⟩]⟩
private theorem lifts_b16_39 : liftsValid o16 b16_39 := by decide +kernel
private def b16_40 : Block := ⟨f16_40, [⟨⟨-66, -39, -57⟩, [r6, r15, r20]⟩, ⟨⟨-66, -39, 57⟩, [r6, r15]⟩, ⟨⟨-66, 39, -57⟩, [r6, r20]⟩, ⟨⟨-66, 39, 57⟩, [r6]⟩, ⟨⟨-39, -66, -57⟩, [r8, r11, r20]⟩, ⟨⟨-39, -66, 57⟩, [r8, r11]⟩, ⟨⟨-39, 66, -57⟩, [r7, r12, r15, r20]⟩, ⟨⟨-39, 66, 57⟩, [r7, r12, r15]⟩, ⟨⟨39, -66, -57⟩, [r8, r11, r15, r20]⟩, ⟨⟨39, -66, 57⟩, [r8, r11, r15]⟩, ⟨⟨39, 66, -57⟩, [r7, r12, r20]⟩, ⟨⟨39, 66, 57⟩, [r7, r12]⟩, ⟨⟨66, -39, -57⟩, [r15, r20]⟩, ⟨⟨66, -39, 57⟩, [r15]⟩, ⟨⟨66, 39, -57⟩, [r20]⟩, ⟨⟨66, 39, 57⟩, []⟩]⟩
private theorem lifts_b16_40 : liftsValid o16 b16_40 := by decide +kernel
private def b16_41 : Block := ⟨f16_41, [⟨⟨-66, -57, -39⟩, [r6, r15, r20]⟩, ⟨⟨-66, -57, 39⟩, [r6, r15]⟩, ⟨⟨-66, 57, -39⟩, [r6, r20]⟩, ⟨⟨-66, 57, 39⟩, [r6]⟩, ⟨⟨-57, -66, -39⟩, [r8, r11, r20]⟩, ⟨⟨-57, -66, 39⟩, [r8, r11]⟩, ⟨⟨-57, 66, -39⟩, [r7, r12, r15, r20]⟩, ⟨⟨-57, 66, 39⟩, [r7, r12, r15]⟩, ⟨⟨57, -66, -39⟩, [r8, r11, r15, r20]⟩, ⟨⟨57, -66, 39⟩, [r8, r11, r15]⟩, ⟨⟨57, 66, -39⟩, [r7, r12, r20]⟩, ⟨⟨57, 66, 39⟩, [r7, r12]⟩, ⟨⟨66, -57, -39⟩, [r15, r20]⟩, ⟨⟨66, -57, 39⟩, [r15]⟩, ⟨⟨66, 57, -39⟩, [r20]⟩, ⟨⟨66, 57, 39⟩, []⟩]⟩
private theorem lifts_b16_41 : liftsValid o16 b16_41 := by decide +kernel
def packet16 : Packet := ⟨o16,factor16,[b16_0, b16_1, b16_2, b16_3, b16_4, b16_5, b16_6, b16_7, b16_8, b16_9, b16_10, b16_11, b16_12, b16_13, b16_14, b16_15, b16_16, b16_17, b16_18, b16_19, b16_20, b16_21, b16_22, b16_23, b16_24, b16_25, b16_26, b16_27, b16_28, b16_29, b16_30, b16_31, b16_32, b16_33, b16_34, b16_35, b16_36, b16_37, b16_38, b16_39, b16_40, b16_41]⟩
private theorem count16 : finiteCoverage packet16 := by decide +kernel
private theorem valid16 : ∀ b ∈ packet16.blocks, liftsValid o16 b ∧ accepted factor16 b.cert := by
  intro b hb
  change b ∈ [b16_0, b16_1, b16_2, b16_3, b16_4, b16_5, b16_6, b16_7, b16_8, b16_9, b16_10, b16_11, b16_12, b16_13, b16_14, b16_15, b16_16, b16_17, b16_18, b16_19, b16_20, b16_21, b16_22, b16_23, b16_24, b16_25, b16_26, b16_27, b16_28, b16_29, b16_30, b16_31, b16_32, b16_33, b16_34, b16_35, b16_36, b16_37, b16_38, b16_39, b16_40, b16_41] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨lifts_b16_0,check_f16_0⟩
  exact ⟨lifts_b16_1,check_f16_1⟩
  exact ⟨lifts_b16_2,check_f16_2⟩
  exact ⟨lifts_b16_3,check_f16_3⟩
  exact ⟨lifts_b16_4,check_f16_4⟩
  exact ⟨lifts_b16_5,check_f16_5⟩
  exact ⟨lifts_b16_6,check_f16_6⟩
  exact ⟨lifts_b16_7,check_f16_7⟩
  exact ⟨lifts_b16_8,check_f16_8⟩
  exact ⟨lifts_b16_9,check_f16_9⟩
  exact ⟨lifts_b16_10,check_f16_10⟩
  exact ⟨lifts_b16_11,check_f16_11⟩
  exact ⟨lifts_b16_12,check_f16_12⟩
  exact ⟨lifts_b16_13,check_f16_13⟩
  exact ⟨lifts_b16_14,check_f16_14⟩
  exact ⟨lifts_b16_15,check_f16_15⟩
  exact ⟨lifts_b16_16,check_f16_16⟩
  exact ⟨lifts_b16_17,check_f16_17⟩
  exact ⟨lifts_b16_18,check_f16_18⟩
  exact ⟨lifts_b16_19,check_f16_19⟩
  exact ⟨lifts_b16_20,check_f16_20⟩
  exact ⟨lifts_b16_21,check_f16_21⟩
  exact ⟨lifts_b16_22,check_f16_22⟩
  exact ⟨lifts_b16_23,check_f16_23⟩
  exact ⟨lifts_b16_24,check_f16_24⟩
  exact ⟨lifts_b16_25,check_f16_25⟩
  exact ⟨lifts_b16_26,check_f16_26⟩
  exact ⟨lifts_b16_27,check_f16_27⟩
  exact ⟨lifts_b16_28,check_f16_28⟩
  exact ⟨lifts_b16_29,check_f16_29⟩
  exact ⟨lifts_b16_30,check_f16_30⟩
  exact ⟨lifts_b16_31,check_f16_31⟩
  exact ⟨lifts_b16_32,check_f16_32⟩
  exact ⟨lifts_b16_33,check_f16_33⟩
  exact ⟨lifts_b16_34,check_f16_34⟩
  exact ⟨lifts_b16_35,check_f16_35⟩
  exact ⟨lifts_b16_36,check_f16_36⟩
  exact ⟨lifts_b16_37,check_f16_37⟩
  exact ⟨lifts_b16_38,check_f16_38⟩
  exact ⟨lifts_b16_39,check_f16_39⟩
  exact ⟨lifts_b16_40,check_f16_40⟩
  exact ⟨lifts_b16_41,check_f16_41⟩
theorem orbit16_exclusion : faceTheorem packet16 := coverage_sound _ count16 (by decide +kernel) valid16
def o17 : Angles := ⟨⟨0, 6, -6, 6, -6, 6, -6, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
def o18 : Angles := ⟨⟨0, 0, 0, 6, -6, 6, -6, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b18_0 : Block := ⟨f18_0, [⟨⟨0, -36, 0⟩, [r15]⟩, ⟨⟨0, 0, -36⟩, [r17, r18, r20]⟩, ⟨⟨0, 0, 36⟩, [r16, r19]⟩, ⟨⟨0, 36, 0⟩, []⟩]⟩
private theorem lifts_b18_0 : liftsValid o18 b18_0 := by decide +kernel
private def b18_1 : Block := ⟨f18_1, [⟨⟨0, -48, -24⟩, [r15, r20]⟩, ⟨⟨0, -48, 24⟩, [r15]⟩, ⟨⟨0, -24, -48⟩, [r17, r18]⟩, ⟨⟨0, -24, 48⟩, [r16, r19, r20]⟩, ⟨⟨0, 24, -48⟩, [r17, r18, r20]⟩, ⟨⟨0, 24, 48⟩, [r16, r19]⟩, ⟨⟨0, 48, -24⟩, [r20]⟩, ⟨⟨0, 48, 24⟩, []⟩]⟩
private theorem lifts_b18_1 : liftsValid o18 b18_1 := by decide +kernel
private def b18_2 : Block := ⟨f18_2, [⟨⟨-9, -54, -27⟩, [r6, r15, r20]⟩, ⟨⟨-9, -54, 27⟩, [r6, r15]⟩, ⟨⟨-9, -27, -54⟩, [r6, r17, r18]⟩, ⟨⟨-9, -27, 54⟩, [r6, r16, r19, r20]⟩, ⟨⟨-9, 27, -54⟩, [r6, r17, r18, r20]⟩, ⟨⟨-9, 27, 54⟩, [r6, r16, r19]⟩, ⟨⟨-9, 54, -27⟩, [r6, r20]⟩, ⟨⟨-9, 54, 27⟩, [r6]⟩, ⟨⟨9, -54, -27⟩, [r15, r20]⟩, ⟨⟨9, -54, 27⟩, [r15]⟩, ⟨⟨9, -27, -54⟩, [r17, r18]⟩, ⟨⟨9, -27, 54⟩, [r16, r19, r20]⟩, ⟨⟨9, 27, -54⟩, [r17, r18, r20]⟩, ⟨⟨9, 27, 54⟩, [r16, r19]⟩, ⟨⟨9, 54, -27⟩, [r20]⟩, ⟨⟨9, 54, 27⟩, []⟩]⟩
private theorem lifts_b18_2 : liftsValid o18 b18_2 := by decide +kernel
private def b18_3 : Block := ⟨f18_3, [⟨⟨-12, -48, -12⟩, [r6, r15, r20]⟩, ⟨⟨-12, -48, 12⟩, [r6, r15]⟩, ⟨⟨-12, -12, -48⟩, [r6, r17, r18]⟩, ⟨⟨-12, -12, 48⟩, [r6, r16, r19, r20]⟩, ⟨⟨-12, 12, -48⟩, [r6, r17, r18, r20]⟩, ⟨⟨-12, 12, 48⟩, [r6, r16, r19]⟩, ⟨⟨-12, 48, -12⟩, [r6, r20]⟩, ⟨⟨-12, 48, 12⟩, [r6]⟩, ⟨⟨12, -48, -12⟩, [r15, r20]⟩, ⟨⟨12, -48, 12⟩, [r15]⟩, ⟨⟨12, -12, -48⟩, [r17, r18]⟩, ⟨⟨12, -12, 48⟩, [r16, r19, r20]⟩, ⟨⟨12, 12, -48⟩, [r17, r18, r20]⟩, ⟨⟨12, 12, 48⟩, [r16, r19]⟩, ⟨⟨12, 48, -12⟩, [r20]⟩, ⟨⟨12, 48, 12⟩, []⟩]⟩
private theorem lifts_b18_3 : liftsValid o18 b18_3 := by decide +kernel
private def b18_4 : Block := ⟨f18_4, [⟨⟨-16, -40, -40⟩, [r6, r15, r20]⟩, ⟨⟨-16, -40, 40⟩, [r6, r15]⟩, ⟨⟨-16, 40, -40⟩, [r6, r20]⟩, ⟨⟨-16, 40, 40⟩, [r6]⟩, ⟨⟨16, -40, -40⟩, [r15, r20]⟩, ⟨⟨16, -40, 40⟩, [r15]⟩, ⟨⟨16, 40, -40⟩, [r20]⟩, ⟨⟨16, 40, 40⟩, []⟩]⟩
private theorem lifts_b18_4 : liftsValid o18 b18_4 := by decide +kernel
private def b18_5 : Block := ⟨f18_5, [⟨⟨-21, -48, -39⟩, [r6, r15, r20]⟩, ⟨⟨-21, -48, 39⟩, [r6, r15]⟩, ⟨⟨-21, -39, -48⟩, [r6, r17, r18]⟩, ⟨⟨-21, -39, 48⟩, [r6, r16, r19, r20]⟩, ⟨⟨-21, 39, -48⟩, [r6, r17, r18, r20]⟩, ⟨⟨-21, 39, 48⟩, [r6, r16, r19]⟩, ⟨⟨-21, 48, -39⟩, [r6, r20]⟩, ⟨⟨-21, 48, 39⟩, [r6]⟩, ⟨⟨21, -48, -39⟩, [r15, r20]⟩, ⟨⟨21, -48, 39⟩, [r15]⟩, ⟨⟨21, -39, -48⟩, [r17, r18]⟩, ⟨⟨21, -39, 48⟩, [r16, r19, r20]⟩, ⟨⟨21, 39, -48⟩, [r17, r18, r20]⟩, ⟨⟨21, 39, 48⟩, [r16, r19]⟩, ⟨⟨21, 48, -39⟩, [r20]⟩, ⟨⟨21, 48, 39⟩, []⟩]⟩
private theorem lifts_b18_5 : liftsValid o18 b18_5 := by decide +kernel
private def b18_6 : Block := ⟨f18_6, [⟨⟨-24, -24, -24⟩, [r6, r15, r20]⟩, ⟨⟨-24, -24, 24⟩, [r6, r15]⟩, ⟨⟨-24, 24, -24⟩, [r6, r20]⟩, ⟨⟨-24, 24, 24⟩, [r6]⟩, ⟨⟨24, -24, -24⟩, [r15, r20]⟩, ⟨⟨24, -24, 24⟩, [r15]⟩, ⟨⟨24, 24, -24⟩, [r20]⟩, ⟨⟨24, 24, 24⟩, []⟩]⟩
private theorem lifts_b18_6 : liftsValid o18 b18_6 := by decide +kernel
private def b18_7 : Block := ⟨f18_7, [⟨⟨-24, -48, 0⟩, [r6, r15]⟩, ⟨⟨-24, 0, -48⟩, [r6, r17, r18, r20]⟩, ⟨⟨-24, 0, 48⟩, [r6, r16, r19]⟩, ⟨⟨-24, 48, 0⟩, [r6]⟩, ⟨⟨24, -48, 0⟩, [r15]⟩, ⟨⟨24, 0, -48⟩, [r17, r18, r20]⟩, ⟨⟨24, 0, 48⟩, [r16, r19]⟩, ⟨⟨24, 48, 0⟩, []⟩]⟩
private theorem lifts_b18_7 : liftsValid o18 b18_7 := by decide +kernel
private def b18_8 : Block := ⟨f18_8, [⟨⟨-24, -60, -60⟩, [r6, r15, r20]⟩, ⟨⟨-24, -60, 60⟩, [r6, r15]⟩, ⟨⟨-24, 60, -60⟩, [r6, r20]⟩, ⟨⟨-24, 60, 60⟩, [r6]⟩, ⟨⟨24, -60, -60⟩, [r15, r20]⟩, ⟨⟨24, -60, 60⟩, [r15]⟩, ⟨⟨24, 60, -60⟩, [r20]⟩, ⟨⟨24, 60, 60⟩, []⟩]⟩
private theorem lifts_b18_8 : liftsValid o18 b18_8 := by decide +kernel
private def b18_9 : Block := ⟨f18_9, [⟨⟨-27, -54, -9⟩, [r6, r15, r20]⟩, ⟨⟨-27, -54, 9⟩, [r6, r15]⟩, ⟨⟨-27, -9, -54⟩, [r6, r17, r18]⟩, ⟨⟨-27, -9, 54⟩, [r6, r16, r19, r20]⟩, ⟨⟨-27, 9, -54⟩, [r6, r17, r18, r20]⟩, ⟨⟨-27, 9, 54⟩, [r6, r16, r19]⟩, ⟨⟨-27, 54, -9⟩, [r6, r20]⟩, ⟨⟨-27, 54, 9⟩, [r6]⟩, ⟨⟨27, -54, -9⟩, [r15, r20]⟩, ⟨⟨27, -54, 9⟩, [r15]⟩, ⟨⟨27, -9, -54⟩, [r17, r18]⟩, ⟨⟨27, -9, 54⟩, [r16, r19, r20]⟩, ⟨⟨27, 9, -54⟩, [r17, r18, r20]⟩, ⟨⟨27, 9, 54⟩, [r16, r19]⟩, ⟨⟨27, 54, -9⟩, [r20]⟩, ⟨⟨27, 54, 9⟩, []⟩]⟩
private theorem lifts_b18_9 : liftsValid o18 b18_9 := by decide +kernel
private def b18_10 : Block := ⟨f18_10, [⟨⟨-28, -40, -28⟩, [r6, r15, r20]⟩, ⟨⟨-28, -40, 28⟩, [r6, r15]⟩, ⟨⟨-28, -28, -40⟩, [r6, r17, r18]⟩, ⟨⟨-28, -28, 40⟩, [r6, r16, r19, r20]⟩, ⟨⟨-28, 28, -40⟩, [r6, r17, r18, r20]⟩, ⟨⟨-28, 28, 40⟩, [r6, r16, r19]⟩, ⟨⟨-28, 40, -28⟩, [r6, r20]⟩, ⟨⟨-28, 40, 28⟩, [r6]⟩, ⟨⟨28, -40, -28⟩, [r15, r20]⟩, ⟨⟨28, -40, 28⟩, [r15]⟩, ⟨⟨28, -28, -40⟩, [r17, r18]⟩, ⟨⟨28, -28, 40⟩, [r16, r19, r20]⟩, ⟨⟨28, 28, -40⟩, [r17, r18, r20]⟩, ⟨⟨28, 28, 40⟩, [r16, r19]⟩, ⟨⟨28, 40, -28⟩, [r20]⟩, ⟨⟨28, 40, 28⟩, []⟩]⟩
private theorem lifts_b18_10 : liftsValid o18 b18_10 := by decide +kernel
private def b18_11 : Block := ⟨f18_11, [⟨⟨-28, -64, -52⟩, [r6, r15, r20]⟩, ⟨⟨-28, -64, 52⟩, [r6, r15]⟩, ⟨⟨-28, -52, -64⟩, [r6, r17, r18]⟩, ⟨⟨-28, -52, 64⟩, [r6, r16, r19, r20]⟩, ⟨⟨-28, 52, -64⟩, [r6, r17, r18, r20]⟩, ⟨⟨-28, 52, 64⟩, [r6, r16, r19]⟩, ⟨⟨-28, 64, -52⟩, [r6, r20]⟩, ⟨⟨-28, 64, 52⟩, [r6]⟩, ⟨⟨28, -64, -52⟩, [r15, r20]⟩, ⟨⟨28, -64, 52⟩, [r15]⟩, ⟨⟨28, -52, -64⟩, [r17, r18]⟩, ⟨⟨28, -52, 64⟩, [r16, r19, r20]⟩, ⟨⟨28, 52, -64⟩, [r17, r18, r20]⟩, ⟨⟨28, 52, 64⟩, [r16, r19]⟩, ⟨⟨28, 64, -52⟩, [r20]⟩, ⟨⟨28, 64, 52⟩, []⟩]⟩
private theorem lifts_b18_11 : liftsValid o18 b18_11 := by decide +kernel
private def b18_12 : Block := ⟨f18_12, [⟨⟨-36, 0, 0⟩, [r6]⟩, ⟨⟨36, 0, 0⟩, []⟩]⟩
private theorem lifts_b18_12 : liftsValid o18 b18_12 := by decide +kernel
private def b18_13 : Block := ⟨f18_13, [⟨⟨-39, -48, -21⟩, [r6, r15, r20]⟩, ⟨⟨-39, -48, 21⟩, [r6, r15]⟩, ⟨⟨-39, -21, -48⟩, [r6, r17, r18]⟩, ⟨⟨-39, -21, 48⟩, [r6, r16, r19, r20]⟩, ⟨⟨-39, 21, -48⟩, [r6, r17, r18, r20]⟩, ⟨⟨-39, 21, 48⟩, [r6, r16, r19]⟩, ⟨⟨-39, 48, -21⟩, [r6, r20]⟩, ⟨⟨-39, 48, 21⟩, [r6]⟩, ⟨⟨39, -48, -21⟩, [r15, r20]⟩, ⟨⟨39, -48, 21⟩, [r15]⟩, ⟨⟨39, -21, -48⟩, [r17, r18]⟩, ⟨⟨39, -21, 48⟩, [r16, r19, r20]⟩, ⟨⟨39, 21, -48⟩, [r17, r18, r20]⟩, ⟨⟨39, 21, 48⟩, [r16, r19]⟩, ⟨⟨39, 48, -21⟩, [r20]⟩, ⟨⟨39, 48, 21⟩, []⟩]⟩
private theorem lifts_b18_13 : liftsValid o18 b18_13 := by decide +kernel
private def b18_14 : Block := ⟨f18_14, [⟨⟨-39, -66, -57⟩, [r6, r15, r20]⟩, ⟨⟨-39, -66, 57⟩, [r6, r15]⟩, ⟨⟨-39, -57, -66⟩, [r6, r17, r18]⟩, ⟨⟨-39, -57, 66⟩, [r6, r16, r19, r20]⟩, ⟨⟨-39, 57, -66⟩, [r6, r17, r18, r20]⟩, ⟨⟨-39, 57, 66⟩, [r6, r16, r19]⟩, ⟨⟨-39, 66, -57⟩, [r6, r20]⟩, ⟨⟨-39, 66, 57⟩, [r6]⟩, ⟨⟨39, -66, -57⟩, [r15, r20]⟩, ⟨⟨39, -66, 57⟩, [r15]⟩, ⟨⟨39, -57, -66⟩, [r17, r18]⟩, ⟨⟨39, -57, 66⟩, [r16, r19, r20]⟩, ⟨⟨39, 57, -66⟩, [r17, r18, r20]⟩, ⟨⟨39, 57, 66⟩, [r16, r19]⟩, ⟨⟨39, 66, -57⟩, [r20]⟩, ⟨⟨39, 66, 57⟩, []⟩]⟩
private theorem lifts_b18_14 : liftsValid o18 b18_14 := by decide +kernel
private def b18_15 : Block := ⟨f18_15, [⟨⟨-40, -28, -28⟩, [r6, r15, r20]⟩, ⟨⟨-40, -28, 28⟩, [r6, r15]⟩, ⟨⟨-40, 28, -28⟩, [r6, r20]⟩, ⟨⟨-40, 28, 28⟩, [r6]⟩, ⟨⟨40, -28, -28⟩, [r15, r20]⟩, ⟨⟨40, -28, 28⟩, [r15]⟩, ⟨⟨40, 28, -28⟩, [r20]⟩, ⟨⟨40, 28, 28⟩, []⟩]⟩
private theorem lifts_b18_15 : liftsValid o18 b18_15 := by decide +kernel
private def b18_16 : Block := ⟨f18_16, [⟨⟨-40, -40, -16⟩, [r6, r15, r20]⟩, ⟨⟨-40, -40, 16⟩, [r6, r15]⟩, ⟨⟨-40, -16, -40⟩, [r6, r17, r18]⟩, ⟨⟨-40, -16, 40⟩, [r6, r16, r19, r20]⟩, ⟨⟨-40, 16, -40⟩, [r6, r17, r18, r20]⟩, ⟨⟨-40, 16, 40⟩, [r6, r16, r19]⟩, ⟨⟨-40, 40, -16⟩, [r6, r20]⟩, ⟨⟨-40, 40, 16⟩, [r6]⟩, ⟨⟨40, -40, -16⟩, [r15, r20]⟩, ⟨⟨40, -40, 16⟩, [r15]⟩, ⟨⟨40, -16, -40⟩, [r17, r18]⟩, ⟨⟨40, -16, 40⟩, [r16, r19, r20]⟩, ⟨⟨40, 16, -40⟩, [r17, r18, r20]⟩, ⟨⟨40, 16, 40⟩, [r16, r19]⟩, ⟨⟨40, 40, -16⟩, [r20]⟩, ⟨⟨40, 40, 16⟩, []⟩]⟩
private theorem lifts_b18_16 : liftsValid o18 b18_16 := by decide +kernel
private def b18_17 : Block := ⟨f18_17, [⟨⟨-40, -64, -64⟩, [r6, r15, r20]⟩, ⟨⟨-40, -64, 64⟩, [r6, r15]⟩, ⟨⟨-40, 64, -64⟩, [r6, r20]⟩, ⟨⟨-40, 64, 64⟩, [r6]⟩, ⟨⟨40, -64, -64⟩, [r15, r20]⟩, ⟨⟨40, -64, 64⟩, [r15]⟩, ⟨⟨40, 64, -64⟩, [r20]⟩, ⟨⟨40, 64, 64⟩, []⟩]⟩
private theorem lifts_b18_17 : liftsValid o18 b18_17 := by decide +kernel
private def b18_18 : Block := ⟨f18_18, [⟨⟨-42, -60, -42⟩, [r6, r15, r20]⟩, ⟨⟨-42, -60, 42⟩, [r6, r15]⟩, ⟨⟨-42, -42, -60⟩, [r6, r17, r18]⟩, ⟨⟨-42, -42, 60⟩, [r6, r16, r19, r20]⟩, ⟨⟨-42, 42, -60⟩, [r6, r17, r18, r20]⟩, ⟨⟨-42, 42, 60⟩, [r6, r16, r19]⟩, ⟨⟨-42, 60, -42⟩, [r6, r20]⟩, ⟨⟨-42, 60, 42⟩, [r6]⟩, ⟨⟨42, -60, -42⟩, [r15, r20]⟩, ⟨⟨42, -60, 42⟩, [r15]⟩, ⟨⟨42, -42, -60⟩, [r17, r18]⟩, ⟨⟨42, -42, 60⟩, [r16, r19, r20]⟩, ⟨⟨42, 42, -60⟩, [r17, r18, r20]⟩, ⟨⟨42, 42, 60⟩, [r16, r19]⟩, ⟨⟨42, 60, -42⟩, [r20]⟩, ⟨⟨42, 60, 42⟩, []⟩]⟩
private theorem lifts_b18_18 : liftsValid o18 b18_18 := by decide +kernel
private def b18_19 : Block := ⟨f18_19, [⟨⟨-48, -12, -12⟩, [r6, r15, r20]⟩, ⟨⟨-48, -12, 12⟩, [r6, r15]⟩, ⟨⟨-48, 12, -12⟩, [r6, r20]⟩, ⟨⟨-48, 12, 12⟩, [r6]⟩, ⟨⟨48, -12, -12⟩, [r15, r20]⟩, ⟨⟨48, -12, 12⟩, [r15]⟩, ⟨⟨48, 12, -12⟩, [r20]⟩, ⟨⟨48, 12, 12⟩, []⟩]⟩
private theorem lifts_b18_19 : liftsValid o18 b18_19 := by decide +kernel
private def b18_20 : Block := ⟨f18_20, [⟨⟨-48, -24, 0⟩, [r6, r15]⟩, ⟨⟨-48, 0, -24⟩, [r6, r17, r18, r20]⟩, ⟨⟨-48, 0, 24⟩, [r6, r16, r19]⟩, ⟨⟨-48, 24, 0⟩, [r6]⟩, ⟨⟨48, -24, 0⟩, [r15]⟩, ⟨⟨48, 0, -24⟩, [r17, r18, r20]⟩, ⟨⟨48, 0, 24⟩, [r16, r19]⟩, ⟨⟨48, 24, 0⟩, []⟩]⟩
private theorem lifts_b18_20 : liftsValid o18 b18_20 := by decide +kernel
private def b18_21 : Block := ⟨f18_21, [⟨⟨-48, -39, -21⟩, [r6, r15, r20]⟩, ⟨⟨-48, -39, 21⟩, [r6, r15]⟩, ⟨⟨-48, -21, -39⟩, [r6, r17, r18]⟩, ⟨⟨-48, -21, 39⟩, [r6, r16, r19, r20]⟩, ⟨⟨-48, 21, -39⟩, [r6, r17, r18, r20]⟩, ⟨⟨-48, 21, 39⟩, [r6, r16, r19]⟩, ⟨⟨-48, 39, -21⟩, [r6, r20]⟩, ⟨⟨-48, 39, 21⟩, [r6]⟩, ⟨⟨48, -39, -21⟩, [r15, r20]⟩, ⟨⟨48, -39, 21⟩, [r15]⟩, ⟨⟨48, -21, -39⟩, [r17, r18]⟩, ⟨⟨48, -21, 39⟩, [r16, r19, r20]⟩, ⟨⟨48, 21, -39⟩, [r17, r18, r20]⟩, ⟨⟨48, 21, 39⟩, [r16, r19]⟩, ⟨⟨48, 39, -21⟩, [r20]⟩, ⟨⟨48, 39, 21⟩, []⟩]⟩
private theorem lifts_b18_21 : liftsValid o18 b18_21 := by decide +kernel
private def b18_22 : Block := ⟨f18_22, [⟨⟨-48, -48, -48⟩, [r6, r15, r20]⟩, ⟨⟨-48, -48, 48⟩, [r6, r15]⟩, ⟨⟨-48, 48, -48⟩, [r6, r20]⟩, ⟨⟨-48, 48, 48⟩, [r6]⟩, ⟨⟨48, -48, -48⟩, [r15, r20]⟩, ⟨⟨48, -48, 48⟩, [r15]⟩, ⟨⟨48, 48, -48⟩, [r20]⟩, ⟨⟨48, 48, 48⟩, []⟩]⟩
private theorem lifts_b18_22 : liftsValid o18 b18_22 := by decide +kernel
private def b18_23 : Block := ⟨f18_23, [⟨⟨-52, -64, -28⟩, [r6, r15, r20]⟩, ⟨⟨-52, -64, 28⟩, [r6, r15]⟩, ⟨⟨-52, -28, -64⟩, [r6, r17, r18]⟩, ⟨⟨-52, -28, 64⟩, [r6, r16, r19, r20]⟩, ⟨⟨-52, 28, -64⟩, [r6, r17, r18, r20]⟩, ⟨⟨-52, 28, 64⟩, [r6, r16, r19]⟩, ⟨⟨-52, 64, -28⟩, [r6, r20]⟩, ⟨⟨-52, 64, 28⟩, [r6]⟩, ⟨⟨52, -64, -28⟩, [r15, r20]⟩, ⟨⟨52, -64, 28⟩, [r15]⟩, ⟨⟨52, -28, -64⟩, [r17, r18]⟩, ⟨⟨52, -28, 64⟩, [r16, r19, r20]⟩, ⟨⟨52, 28, -64⟩, [r17, r18, r20]⟩, ⟨⟨52, 28, 64⟩, [r16, r19]⟩, ⟨⟨52, 64, -28⟩, [r20]⟩, ⟨⟨52, 64, 28⟩, []⟩]⟩
private theorem lifts_b18_23 : liftsValid o18 b18_23 := by decide +kernel
private def b18_24 : Block := ⟨f18_24, [⟨⟨-52, -64, -52⟩, [r6, r15, r20]⟩, ⟨⟨-52, -64, 52⟩, [r6, r15]⟩, ⟨⟨-52, -52, -64⟩, [r6, r17, r18]⟩, ⟨⟨-52, -52, 64⟩, [r6, r16, r19, r20]⟩, ⟨⟨-52, 52, -64⟩, [r6, r17, r18, r20]⟩, ⟨⟨-52, 52, 64⟩, [r6, r16, r19]⟩, ⟨⟨-52, 64, -52⟩, [r6, r20]⟩, ⟨⟨-52, 64, 52⟩, [r6]⟩, ⟨⟨52, -64, -52⟩, [r15, r20]⟩, ⟨⟨52, -64, 52⟩, [r15]⟩, ⟨⟨52, -52, -64⟩, [r17, r18]⟩, ⟨⟨52, -52, 64⟩, [r16, r19, r20]⟩, ⟨⟨52, 52, -64⟩, [r17, r18, r20]⟩, ⟨⟨52, 52, 64⟩, [r16, r19]⟩, ⟨⟨52, 64, -52⟩, [r20]⟩, ⟨⟨52, 64, 52⟩, []⟩]⟩
private theorem lifts_b18_24 : liftsValid o18 b18_24 := by decide +kernel
private def b18_25 : Block := ⟨f18_25, [⟨⟨-54, -27, -9⟩, [r6, r15, r20]⟩, ⟨⟨-54, -27, 9⟩, [r6, r15]⟩, ⟨⟨-54, -9, -27⟩, [r6, r17, r18]⟩, ⟨⟨-54, -9, 27⟩, [r6, r16, r19, r20]⟩, ⟨⟨-54, 9, -27⟩, [r6, r17, r18, r20]⟩, ⟨⟨-54, 9, 27⟩, [r6, r16, r19]⟩, ⟨⟨-54, 27, -9⟩, [r6, r20]⟩, ⟨⟨-54, 27, 9⟩, [r6]⟩, ⟨⟨54, -27, -9⟩, [r15, r20]⟩, ⟨⟨54, -27, 9⟩, [r15]⟩, ⟨⟨54, -9, -27⟩, [r17, r18]⟩, ⟨⟨54, -9, 27⟩, [r16, r19, r20]⟩, ⟨⟨54, 9, -27⟩, [r17, r18, r20]⟩, ⟨⟨54, 9, 27⟩, [r16, r19]⟩, ⟨⟨54, 27, -9⟩, [r20]⟩, ⟨⟨54, 27, 9⟩, []⟩]⟩
private theorem lifts_b18_25 : liftsValid o18 b18_25 := by decide +kernel
private def b18_26 : Block := ⟨f18_26, [⟨⟨-57, -66, -39⟩, [r6, r15, r20]⟩, ⟨⟨-57, -66, 39⟩, [r6, r15]⟩, ⟨⟨-57, -39, -66⟩, [r6, r17, r18]⟩, ⟨⟨-57, -39, 66⟩, [r6, r16, r19, r20]⟩, ⟨⟨-57, 39, -66⟩, [r6, r17, r18, r20]⟩, ⟨⟨-57, 39, 66⟩, [r6, r16, r19]⟩, ⟨⟨-57, 66, -39⟩, [r6, r20]⟩, ⟨⟨-57, 66, 39⟩, [r6]⟩, ⟨⟨57, -66, -39⟩, [r15, r20]⟩, ⟨⟨57, -66, 39⟩, [r15]⟩, ⟨⟨57, -39, -66⟩, [r17, r18]⟩, ⟨⟨57, -39, 66⟩, [r16, r19, r20]⟩, ⟨⟨57, 39, -66⟩, [r17, r18, r20]⟩, ⟨⟨57, 39, 66⟩, [r16, r19]⟩, ⟨⟨57, 66, -39⟩, [r20]⟩, ⟨⟨57, 66, 39⟩, []⟩]⟩
private theorem lifts_b18_26 : liftsValid o18 b18_26 := by decide +kernel
private def b18_27 : Block := ⟨f18_27, [⟨⟨-60, -42, -42⟩, [r6, r15, r20]⟩, ⟨⟨-60, -42, 42⟩, [r6, r15]⟩, ⟨⟨-60, 42, -42⟩, [r6, r20]⟩, ⟨⟨-60, 42, 42⟩, [r6]⟩, ⟨⟨60, -42, -42⟩, [r15, r20]⟩, ⟨⟨60, -42, 42⟩, [r15]⟩, ⟨⟨60, 42, -42⟩, [r20]⟩, ⟨⟨60, 42, 42⟩, []⟩]⟩
private theorem lifts_b18_27 : liftsValid o18 b18_27 := by decide +kernel
private def b18_28 : Block := ⟨f18_28, [⟨⟨-60, -60, -24⟩, [r6, r15, r20]⟩, ⟨⟨-60, -60, 24⟩, [r6, r15]⟩, ⟨⟨-60, -24, -60⟩, [r6, r17, r18]⟩, ⟨⟨-60, -24, 60⟩, [r6, r16, r19, r20]⟩, ⟨⟨-60, 24, -60⟩, [r6, r17, r18, r20]⟩, ⟨⟨-60, 24, 60⟩, [r6, r16, r19]⟩, ⟨⟨-60, 60, -24⟩, [r6, r20]⟩, ⟨⟨-60, 60, 24⟩, [r6]⟩, ⟨⟨60, -60, -24⟩, [r15, r20]⟩, ⟨⟨60, -60, 24⟩, [r15]⟩, ⟨⟨60, -24, -60⟩, [r17, r18]⟩, ⟨⟨60, -24, 60⟩, [r16, r19, r20]⟩, ⟨⟨60, 24, -60⟩, [r17, r18, r20]⟩, ⟨⟨60, 24, 60⟩, [r16, r19]⟩, ⟨⟨60, 60, -24⟩, [r20]⟩, ⟨⟨60, 60, 24⟩, []⟩]⟩
private theorem lifts_b18_28 : liftsValid o18 b18_28 := by decide +kernel
private def b18_29 : Block := ⟨f18_29, [⟨⟨-60, -60, -60⟩, [r6, r15, r20]⟩, ⟨⟨-60, -60, 60⟩, [r6, r15]⟩, ⟨⟨-60, 60, -60⟩, [r6, r20]⟩, ⟨⟨-60, 60, 60⟩, [r6]⟩, ⟨⟨60, -60, -60⟩, [r15, r20]⟩, ⟨⟨60, -60, 60⟩, [r15]⟩, ⟨⟨60, 60, -60⟩, [r20]⟩, ⟨⟨60, 60, 60⟩, []⟩]⟩
private theorem lifts_b18_29 : liftsValid o18 b18_29 := by decide +kernel
private def b18_30 : Block := ⟨f18_30, [⟨⟨-64, -52, -28⟩, [r6, r15, r20]⟩, ⟨⟨-64, -52, 28⟩, [r6, r15]⟩, ⟨⟨-64, -28, -52⟩, [r6, r17, r18]⟩, ⟨⟨-64, -28, 52⟩, [r6, r16, r19, r20]⟩, ⟨⟨-64, 28, -52⟩, [r6, r17, r18, r20]⟩, ⟨⟨-64, 28, 52⟩, [r6, r16, r19]⟩, ⟨⟨-64, 52, -28⟩, [r6, r20]⟩, ⟨⟨-64, 52, 28⟩, [r6]⟩, ⟨⟨64, -52, -28⟩, [r15, r20]⟩, ⟨⟨64, -52, 28⟩, [r15]⟩, ⟨⟨64, -28, -52⟩, [r17, r18]⟩, ⟨⟨64, -28, 52⟩, [r16, r19, r20]⟩, ⟨⟨64, 28, -52⟩, [r17, r18, r20]⟩, ⟨⟨64, 28, 52⟩, [r16, r19]⟩, ⟨⟨64, 52, -28⟩, [r20]⟩, ⟨⟨64, 52, 28⟩, []⟩]⟩
private theorem lifts_b18_30 : liftsValid o18 b18_30 := by decide +kernel
private def b18_31 : Block := ⟨f18_31, [⟨⟨-64, -52, -52⟩, [r6, r15, r20]⟩, ⟨⟨-64, -52, 52⟩, [r6, r15]⟩, ⟨⟨-64, 52, -52⟩, [r6, r20]⟩, ⟨⟨-64, 52, 52⟩, [r6]⟩, ⟨⟨64, -52, -52⟩, [r15, r20]⟩, ⟨⟨64, -52, 52⟩, [r15]⟩, ⟨⟨64, 52, -52⟩, [r20]⟩, ⟨⟨64, 52, 52⟩, []⟩]⟩
private theorem lifts_b18_31 : liftsValid o18 b18_31 := by decide +kernel
private def b18_32 : Block := ⟨f18_32, [⟨⟨-64, -64, -40⟩, [r6, r15, r20]⟩, ⟨⟨-64, -64, 40⟩, [r6, r15]⟩, ⟨⟨-64, -40, -64⟩, [r6, r17, r18]⟩, ⟨⟨-64, -40, 64⟩, [r6, r16, r19, r20]⟩, ⟨⟨-64, 40, -64⟩, [r6, r17, r18, r20]⟩, ⟨⟨-64, 40, 64⟩, [r6, r16, r19]⟩, ⟨⟨-64, 64, -40⟩, [r6, r20]⟩, ⟨⟨-64, 64, 40⟩, [r6]⟩, ⟨⟨64, -64, -40⟩, [r15, r20]⟩, ⟨⟨64, -64, 40⟩, [r15]⟩, ⟨⟨64, -40, -64⟩, [r17, r18]⟩, ⟨⟨64, -40, 64⟩, [r16, r19, r20]⟩, ⟨⟨64, 40, -64⟩, [r17, r18, r20]⟩, ⟨⟨64, 40, 64⟩, [r16, r19]⟩, ⟨⟨64, 64, -40⟩, [r20]⟩, ⟨⟨64, 64, 40⟩, []⟩]⟩
private theorem lifts_b18_32 : liftsValid o18 b18_32 := by decide +kernel
private def b18_33 : Block := ⟨f18_33, [⟨⟨-66, -57, -39⟩, [r6, r15, r20]⟩, ⟨⟨-66, -57, 39⟩, [r6, r15]⟩, ⟨⟨-66, -39, -57⟩, [r6, r17, r18]⟩, ⟨⟨-66, -39, 57⟩, [r6, r16, r19, r20]⟩, ⟨⟨-66, 39, -57⟩, [r6, r17, r18, r20]⟩, ⟨⟨-66, 39, 57⟩, [r6, r16, r19]⟩, ⟨⟨-66, 57, -39⟩, [r6, r20]⟩, ⟨⟨-66, 57, 39⟩, [r6]⟩, ⟨⟨66, -57, -39⟩, [r15, r20]⟩, ⟨⟨66, -57, 39⟩, [r15]⟩, ⟨⟨66, -39, -57⟩, [r17, r18]⟩, ⟨⟨66, -39, 57⟩, [r16, r19, r20]⟩, ⟨⟨66, 39, -57⟩, [r17, r18, r20]⟩, ⟨⟨66, 39, 57⟩, [r16, r19]⟩, ⟨⟨66, 57, -39⟩, [r20]⟩, ⟨⟨66, 57, 39⟩, []⟩]⟩
private theorem lifts_b18_33 : liftsValid o18 b18_33 := by decide +kernel
def packet18 : Packet := ⟨o18,factor18,[b18_0, b18_1, b18_2, b18_3, b18_4, b18_5, b18_6, b18_7, b18_8, b18_9, b18_10, b18_11, b18_12, b18_13, b18_14, b18_15, b18_16, b18_17, b18_18, b18_19, b18_20, b18_21, b18_22, b18_23, b18_24, b18_25, b18_26, b18_27, b18_28, b18_29, b18_30, b18_31, b18_32, b18_33]⟩
private theorem count18 : finiteCoverage packet18 := by decide +kernel
private theorem valid18 : ∀ b ∈ packet18.blocks, liftsValid o18 b ∧ accepted factor18 b.cert := by
  intro b hb
  change b ∈ [b18_0, b18_1, b18_2, b18_3, b18_4, b18_5, b18_6, b18_7, b18_8, b18_9, b18_10, b18_11, b18_12, b18_13, b18_14, b18_15, b18_16, b18_17, b18_18, b18_19, b18_20, b18_21, b18_22, b18_23, b18_24, b18_25, b18_26, b18_27, b18_28, b18_29, b18_30, b18_31, b18_32, b18_33] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨lifts_b18_0,check_f18_0⟩
  exact ⟨lifts_b18_1,check_f18_1⟩
  exact ⟨lifts_b18_2,check_f18_2⟩
  exact ⟨lifts_b18_3,check_f18_3⟩
  exact ⟨lifts_b18_4,check_f18_4⟩
  exact ⟨lifts_b18_5,check_f18_5⟩
  exact ⟨lifts_b18_6,check_f18_6⟩
  exact ⟨lifts_b18_7,check_f18_7⟩
  exact ⟨lifts_b18_8,check_f18_8⟩
  exact ⟨lifts_b18_9,check_f18_9⟩
  exact ⟨lifts_b18_10,check_f18_10⟩
  exact ⟨lifts_b18_11,check_f18_11⟩
  exact ⟨lifts_b18_12,check_f18_12⟩
  exact ⟨lifts_b18_13,check_f18_13⟩
  exact ⟨lifts_b18_14,check_f18_14⟩
  exact ⟨lifts_b18_15,check_f18_15⟩
  exact ⟨lifts_b18_16,check_f18_16⟩
  exact ⟨lifts_b18_17,check_f18_17⟩
  exact ⟨lifts_b18_18,check_f18_18⟩
  exact ⟨lifts_b18_19,check_f18_19⟩
  exact ⟨lifts_b18_20,check_f18_20⟩
  exact ⟨lifts_b18_21,check_f18_21⟩
  exact ⟨lifts_b18_22,check_f18_22⟩
  exact ⟨lifts_b18_23,check_f18_23⟩
  exact ⟨lifts_b18_24,check_f18_24⟩
  exact ⟨lifts_b18_25,check_f18_25⟩
  exact ⟨lifts_b18_26,check_f18_26⟩
  exact ⟨lifts_b18_27,check_f18_27⟩
  exact ⟨lifts_b18_28,check_f18_28⟩
  exact ⟨lifts_b18_29,check_f18_29⟩
  exact ⟨lifts_b18_30,check_f18_30⟩
  exact ⟨lifts_b18_31,check_f18_31⟩
  exact ⟨lifts_b18_32,check_f18_32⟩
  exact ⟨lifts_b18_33,check_f18_33⟩
theorem orbit18_exclusion : faceTheorem packet18 := coverage_sound _ count18 (by decide +kernel) valid18
def o19 : Angles := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
private def b19_0 : Block := ⟨f19_0, [⟨⟨-24, -24, -24⟩, [r6, r15, r20]⟩, ⟨⟨-24, -24, 24⟩, [r6, r15]⟩, ⟨⟨-24, 24, -24⟩, [r6, r20]⟩, ⟨⟨-24, 24, 24⟩, [r6]⟩, ⟨⟨24, -24, -24⟩, [r15, r20]⟩, ⟨⟨24, -24, 24⟩, [r15]⟩, ⟨⟨24, 24, -24⟩, [r20]⟩, ⟨⟨24, 24, 24⟩, []⟩]⟩
private theorem lifts_b19_0 : liftsValid o19 b19_0 := by decide +kernel
private def b19_1 : Block := ⟨f19_1, [⟨⟨-36, 0, 0⟩, [r6]⟩, ⟨⟨0, -36, 0⟩, [r8, r11, r15]⟩, ⟨⟨0, 0, -36⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨0, 0, 36⟩, [r9, r14, r16, r19]⟩, ⟨⟨0, 36, 0⟩, [r7, r12]⟩, ⟨⟨36, 0, 0⟩, []⟩]⟩
private theorem lifts_b19_1 : liftsValid o19 b19_1 := by decide +kernel
private def b19_2 : Block := ⟨f19_2, [⟨⟨-40, -28, -28⟩, [r6, r15, r20]⟩, ⟨⟨-40, -28, 28⟩, [r6, r15]⟩, ⟨⟨-40, 28, -28⟩, [r6, r20]⟩, ⟨⟨-40, 28, 28⟩, [r6]⟩, ⟨⟨-28, -40, -28⟩, [r8, r11, r20]⟩, ⟨⟨-28, -40, 28⟩, [r8, r11]⟩, ⟨⟨-28, -28, -40⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-28, -28, 40⟩, [r9, r14, r17, r18]⟩, ⟨⟨-28, 28, -40⟩, [r10, r13, r16, r19]⟩, ⟨⟨-28, 28, 40⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-28, 40, -28⟩, [r7, r12, r15, r20]⟩, ⟨⟨-28, 40, 28⟩, [r7, r12, r15]⟩, ⟨⟨28, -40, -28⟩, [r8, r11, r15, r20]⟩, ⟨⟨28, -40, 28⟩, [r8, r11, r15]⟩, ⟨⟨28, -28, -40⟩, [r10, r13, r17, r18]⟩, ⟨⟨28, -28, 40⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨28, 28, -40⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨28, 28, 40⟩, [r9, r14, r16, r19]⟩, ⟨⟨28, 40, -28⟩, [r7, r12, r20]⟩, ⟨⟨28, 40, 28⟩, [r7, r12]⟩, ⟨⟨40, -28, -28⟩, [r15, r20]⟩, ⟨⟨40, -28, 28⟩, [r15]⟩, ⟨⟨40, 28, -28⟩, [r20]⟩, ⟨⟨40, 28, 28⟩, []⟩]⟩
private theorem lifts_b19_2 : liftsValid o19 b19_2 := by decide +kernel
private def b19_3 : Block := ⟨f19_3, [⟨⟨-40, -40, -16⟩, [r6, r15, r20]⟩, ⟨⟨-40, -40, 16⟩, [r6, r15]⟩, ⟨⟨-40, -16, -40⟩, [r6, r17, r18]⟩, ⟨⟨-40, -16, 40⟩, [r6, r16, r19, r20]⟩, ⟨⟨-40, 16, -40⟩, [r6, r17, r18, r20]⟩, ⟨⟨-40, 16, 40⟩, [r6, r16, r19]⟩, ⟨⟨-40, 40, -16⟩, [r6, r20]⟩, ⟨⟨-40, 40, 16⟩, [r6]⟩, ⟨⟨-16, -40, -40⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-16, -40, 40⟩, [r8, r11, r16, r19]⟩, ⟨⟨-16, 40, -40⟩, [r7, r12, r17, r18]⟩, ⟨⟨-16, 40, 40⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨16, -40, -40⟩, [r8, r11, r17, r18]⟩, ⟨⟨16, -40, 40⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨16, 40, -40⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨16, 40, 40⟩, [r7, r12, r16, r19]⟩, ⟨⟨40, -40, -16⟩, [r15, r20]⟩, ⟨⟨40, -40, 16⟩, [r15]⟩, ⟨⟨40, -16, -40⟩, [r17, r18]⟩, ⟨⟨40, -16, 40⟩, [r16, r19, r20]⟩, ⟨⟨40, 16, -40⟩, [r17, r18, r20]⟩, ⟨⟨40, 16, 40⟩, [r16, r19]⟩, ⟨⟨40, 40, -16⟩, [r20]⟩, ⟨⟨40, 40, 16⟩, []⟩]⟩
private theorem lifts_b19_3 : liftsValid o19 b19_3 := by decide +kernel
private def b19_4 : Block := ⟨f19_4, [⟨⟨-48, -12, -12⟩, [r6, r15, r20]⟩, ⟨⟨-48, -12, 12⟩, [r6, r15]⟩, ⟨⟨-48, 12, -12⟩, [r6, r20]⟩, ⟨⟨-48, 12, 12⟩, [r6]⟩, ⟨⟨-12, -48, -12⟩, [r8, r11, r20]⟩, ⟨⟨-12, -48, 12⟩, [r8, r11]⟩, ⟨⟨-12, -12, -48⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-12, -12, 48⟩, [r9, r14, r17, r18]⟩, ⟨⟨-12, 12, -48⟩, [r10, r13, r16, r19]⟩, ⟨⟨-12, 12, 48⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-12, 48, -12⟩, [r7, r12, r15, r20]⟩, ⟨⟨-12, 48, 12⟩, [r7, r12, r15]⟩, ⟨⟨12, -48, -12⟩, [r8, r11, r15, r20]⟩, ⟨⟨12, -48, 12⟩, [r8, r11, r15]⟩, ⟨⟨12, -12, -48⟩, [r10, r13, r17, r18]⟩, ⟨⟨12, -12, 48⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨12, 12, -48⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨12, 12, 48⟩, [r9, r14, r16, r19]⟩, ⟨⟨12, 48, -12⟩, [r7, r12, r20]⟩, ⟨⟨12, 48, 12⟩, [r7, r12]⟩, ⟨⟨48, -12, -12⟩, [r15, r20]⟩, ⟨⟨48, -12, 12⟩, [r15]⟩, ⟨⟨48, 12, -12⟩, [r20]⟩, ⟨⟨48, 12, 12⟩, []⟩]⟩
private theorem lifts_b19_4 : liftsValid o19 b19_4 := by decide +kernel
private def b19_5 : Block := ⟨f19_5, [⟨⟨-48, -24, 0⟩, [r6, r15]⟩, ⟨⟨-48, 0, -24⟩, [r6, r17, r18, r20]⟩, ⟨⟨-48, 0, 24⟩, [r6, r16, r19]⟩, ⟨⟨-48, 24, 0⟩, [r6]⟩, ⟨⟨-24, -48, 0⟩, [r8, r11]⟩, ⟨⟨-24, 0, -48⟩, [r10, r13, r16, r19]⟩, ⟨⟨-24, 0, 48⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-24, 48, 0⟩, [r7, r12, r15]⟩, ⟨⟨0, -48, -24⟩, [r8, r11, r17, r18]⟩, ⟨⟨0, -48, 24⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨0, -24, -48⟩, [r10, r13, r15, r20]⟩, ⟨⟨0, -24, 48⟩, [r9, r14, r15]⟩, ⟨⟨0, 24, -48⟩, [r10, r13, r20]⟩, ⟨⟨0, 24, 48⟩, [r9, r14]⟩, ⟨⟨0, 48, -24⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨0, 48, 24⟩, [r7, r12, r16, r19]⟩, ⟨⟨24, -48, 0⟩, [r8, r11, r15]⟩, ⟨⟨24, 0, -48⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨24, 0, 48⟩, [r9, r14, r16, r19]⟩, ⟨⟨24, 48, 0⟩, [r7, r12]⟩, ⟨⟨48, -24, 0⟩, [r15]⟩, ⟨⟨48, 0, -24⟩, [r17, r18, r20]⟩, ⟨⟨48, 0, 24⟩, [r16, r19]⟩, ⟨⟨48, 24, 0⟩, []⟩]⟩
private theorem lifts_b19_5 : liftsValid o19 b19_5 := by decide +kernel
private def b19_6 : Block := ⟨f19_6, [⟨⟨-48, -39, -21⟩, [r6, r15, r20]⟩, ⟨⟨-48, -39, 21⟩, [r6, r15]⟩, ⟨⟨-48, -21, -39⟩, [r6, r17, r18]⟩, ⟨⟨-48, -21, 39⟩, [r6, r16, r19, r20]⟩, ⟨⟨-48, 21, -39⟩, [r6, r17, r18, r20]⟩, ⟨⟨-48, 21, 39⟩, [r6, r16, r19]⟩, ⟨⟨-48, 39, -21⟩, [r6, r20]⟩, ⟨⟨-48, 39, 21⟩, [r6]⟩, ⟨⟨-39, -48, -21⟩, [r8, r11, r20]⟩, ⟨⟨-39, -48, 21⟩, [r8, r11]⟩, ⟨⟨-39, -21, -48⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-39, -21, 48⟩, [r9, r14, r17, r18]⟩, ⟨⟨-39, 21, -48⟩, [r10, r13, r16, r19]⟩, ⟨⟨-39, 21, 48⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-39, 48, -21⟩, [r7, r12, r15, r20]⟩, ⟨⟨-39, 48, 21⟩, [r7, r12, r15]⟩, ⟨⟨-21, -48, -39⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-21, -48, 39⟩, [r8, r11, r16, r19]⟩, ⟨⟨-21, -39, -48⟩, [r10, r13, r15]⟩, ⟨⟨-21, -39, 48⟩, [r9, r14, r15, r20]⟩, ⟨⟨-21, 39, -48⟩, [r10, r13]⟩, ⟨⟨-21, 39, 48⟩, [r9, r14, r20]⟩, ⟨⟨-21, 48, -39⟩, [r7, r12, r17, r18]⟩, ⟨⟨-21, 48, 39⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨21, -48, -39⟩, [r8, r11, r17, r18]⟩, ⟨⟨21, -48, 39⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨21, -39, -48⟩, [r10, r13, r15, r20]⟩, ⟨⟨21, -39, 48⟩, [r9, r14, r15]⟩, ⟨⟨21, 39, -48⟩, [r10, r13, r20]⟩, ⟨⟨21, 39, 48⟩, [r9, r14]⟩, ⟨⟨21, 48, -39⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨21, 48, 39⟩, [r7, r12, r16, r19]⟩, ⟨⟨39, -48, -21⟩, [r8, r11, r15, r20]⟩, ⟨⟨39, -48, 21⟩, [r8, r11, r15]⟩, ⟨⟨39, -21, -48⟩, [r10, r13, r17, r18]⟩, ⟨⟨39, -21, 48⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨39, 21, -48⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨39, 21, 48⟩, [r9, r14, r16, r19]⟩, ⟨⟨39, 48, -21⟩, [r7, r12, r20]⟩, ⟨⟨39, 48, 21⟩, [r7, r12]⟩, ⟨⟨48, -39, -21⟩, [r15, r20]⟩, ⟨⟨48, -39, 21⟩, [r15]⟩, ⟨⟨48, -21, -39⟩, [r17, r18]⟩, ⟨⟨48, -21, 39⟩, [r16, r19, r20]⟩, ⟨⟨48, 21, -39⟩, [r17, r18, r20]⟩, ⟨⟨48, 21, 39⟩, [r16, r19]⟩, ⟨⟨48, 39, -21⟩, [r20]⟩, ⟨⟨48, 39, 21⟩, []⟩]⟩
private theorem lifts_b19_6 : liftsValid o19 b19_6 := by decide +kernel
private def b19_7 : Block := ⟨f19_7, [⟨⟨-48, -48, -48⟩, [r6, r15, r20]⟩, ⟨⟨-48, -48, 48⟩, [r6, r15]⟩, ⟨⟨-48, 48, -48⟩, [r6, r20]⟩, ⟨⟨-48, 48, 48⟩, [r6]⟩, ⟨⟨48, -48, -48⟩, [r15, r20]⟩, ⟨⟨48, -48, 48⟩, [r15]⟩, ⟨⟨48, 48, -48⟩, [r20]⟩, ⟨⟨48, 48, 48⟩, []⟩]⟩
private theorem lifts_b19_7 : liftsValid o19 b19_7 := by decide +kernel
private def b19_8 : Block := ⟨f19_8, [⟨⟨-54, -27, -9⟩, [r6, r15, r20]⟩, ⟨⟨-54, -27, 9⟩, [r6, r15]⟩, ⟨⟨-54, -9, -27⟩, [r6, r17, r18]⟩, ⟨⟨-54, -9, 27⟩, [r6, r16, r19, r20]⟩, ⟨⟨-54, 9, -27⟩, [r6, r17, r18, r20]⟩, ⟨⟨-54, 9, 27⟩, [r6, r16, r19]⟩, ⟨⟨-54, 27, -9⟩, [r6, r20]⟩, ⟨⟨-54, 27, 9⟩, [r6]⟩, ⟨⟨-27, -54, -9⟩, [r8, r11, r20]⟩, ⟨⟨-27, -54, 9⟩, [r8, r11]⟩, ⟨⟨-27, -9, -54⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-27, -9, 54⟩, [r9, r14, r17, r18]⟩, ⟨⟨-27, 9, -54⟩, [r10, r13, r16, r19]⟩, ⟨⟨-27, 9, 54⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-27, 54, -9⟩, [r7, r12, r15, r20]⟩, ⟨⟨-27, 54, 9⟩, [r7, r12, r15]⟩, ⟨⟨-9, -54, -27⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-9, -54, 27⟩, [r8, r11, r16, r19]⟩, ⟨⟨-9, -27, -54⟩, [r10, r13, r15]⟩, ⟨⟨-9, -27, 54⟩, [r9, r14, r15, r20]⟩, ⟨⟨-9, 27, -54⟩, [r10, r13]⟩, ⟨⟨-9, 27, 54⟩, [r9, r14, r20]⟩, ⟨⟨-9, 54, -27⟩, [r7, r12, r17, r18]⟩, ⟨⟨-9, 54, 27⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨9, -54, -27⟩, [r8, r11, r17, r18]⟩, ⟨⟨9, -54, 27⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨9, -27, -54⟩, [r10, r13, r15, r20]⟩, ⟨⟨9, -27, 54⟩, [r9, r14, r15]⟩, ⟨⟨9, 27, -54⟩, [r10, r13, r20]⟩, ⟨⟨9, 27, 54⟩, [r9, r14]⟩, ⟨⟨9, 54, -27⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨9, 54, 27⟩, [r7, r12, r16, r19]⟩, ⟨⟨27, -54, -9⟩, [r8, r11, r15, r20]⟩, ⟨⟨27, -54, 9⟩, [r8, r11, r15]⟩, ⟨⟨27, -9, -54⟩, [r10, r13, r17, r18]⟩, ⟨⟨27, -9, 54⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨27, 9, -54⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨27, 9, 54⟩, [r9, r14, r16, r19]⟩, ⟨⟨27, 54, -9⟩, [r7, r12, r20]⟩, ⟨⟨27, 54, 9⟩, [r7, r12]⟩, ⟨⟨54, -27, -9⟩, [r15, r20]⟩, ⟨⟨54, -27, 9⟩, [r15]⟩, ⟨⟨54, -9, -27⟩, [r17, r18]⟩, ⟨⟨54, -9, 27⟩, [r16, r19, r20]⟩, ⟨⟨54, 9, -27⟩, [r17, r18, r20]⟩, ⟨⟨54, 9, 27⟩, [r16, r19]⟩, ⟨⟨54, 27, -9⟩, [r20]⟩, ⟨⟨54, 27, 9⟩, []⟩]⟩
private theorem lifts_b19_8 : liftsValid o19 b19_8 := by decide +kernel
private def b19_9 : Block := ⟨f19_9, [⟨⟨-60, -42, -42⟩, [r6, r15, r20]⟩, ⟨⟨-60, -42, 42⟩, [r6, r15]⟩, ⟨⟨-60, 42, -42⟩, [r6, r20]⟩, ⟨⟨-60, 42, 42⟩, [r6]⟩, ⟨⟨-42, -60, -42⟩, [r8, r11, r20]⟩, ⟨⟨-42, -60, 42⟩, [r8, r11]⟩, ⟨⟨-42, -42, -60⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-42, -42, 60⟩, [r9, r14, r17, r18]⟩, ⟨⟨-42, 42, -60⟩, [r10, r13, r16, r19]⟩, ⟨⟨-42, 42, 60⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-42, 60, -42⟩, [r7, r12, r15, r20]⟩, ⟨⟨-42, 60, 42⟩, [r7, r12, r15]⟩, ⟨⟨42, -60, -42⟩, [r8, r11, r15, r20]⟩, ⟨⟨42, -60, 42⟩, [r8, r11, r15]⟩, ⟨⟨42, -42, -60⟩, [r10, r13, r17, r18]⟩, ⟨⟨42, -42, 60⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨42, 42, -60⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨42, 42, 60⟩, [r9, r14, r16, r19]⟩, ⟨⟨42, 60, -42⟩, [r7, r12, r20]⟩, ⟨⟨42, 60, 42⟩, [r7, r12]⟩, ⟨⟨60, -42, -42⟩, [r15, r20]⟩, ⟨⟨60, -42, 42⟩, [r15]⟩, ⟨⟨60, 42, -42⟩, [r20]⟩, ⟨⟨60, 42, 42⟩, []⟩]⟩
private theorem lifts_b19_9 : liftsValid o19 b19_9 := by decide +kernel
private def b19_10 : Block := ⟨f19_10, [⟨⟨-60, -60, -24⟩, [r6, r15, r20]⟩, ⟨⟨-60, -60, 24⟩, [r6, r15]⟩, ⟨⟨-60, -24, -60⟩, [r6, r17, r18]⟩, ⟨⟨-60, -24, 60⟩, [r6, r16, r19, r20]⟩, ⟨⟨-60, 24, -60⟩, [r6, r17, r18, r20]⟩, ⟨⟨-60, 24, 60⟩, [r6, r16, r19]⟩, ⟨⟨-60, 60, -24⟩, [r6, r20]⟩, ⟨⟨-60, 60, 24⟩, [r6]⟩, ⟨⟨-24, -60, -60⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-24, -60, 60⟩, [r8, r11, r16, r19]⟩, ⟨⟨-24, 60, -60⟩, [r7, r12, r17, r18]⟩, ⟨⟨-24, 60, 60⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨24, -60, -60⟩, [r8, r11, r17, r18]⟩, ⟨⟨24, -60, 60⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨24, 60, -60⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨24, 60, 60⟩, [r7, r12, r16, r19]⟩, ⟨⟨60, -60, -24⟩, [r15, r20]⟩, ⟨⟨60, -60, 24⟩, [r15]⟩, ⟨⟨60, -24, -60⟩, [r17, r18]⟩, ⟨⟨60, -24, 60⟩, [r16, r19, r20]⟩, ⟨⟨60, 24, -60⟩, [r17, r18, r20]⟩, ⟨⟨60, 24, 60⟩, [r16, r19]⟩, ⟨⟨60, 60, -24⟩, [r20]⟩, ⟨⟨60, 60, 24⟩, []⟩]⟩
private theorem lifts_b19_10 : liftsValid o19 b19_10 := by decide +kernel
private def b19_11 : Block := ⟨f19_11, [⟨⟨-60, -60, -60⟩, [r6, r15, r20]⟩, ⟨⟨-60, -60, 60⟩, [r6, r15]⟩, ⟨⟨-60, 60, -60⟩, [r6, r20]⟩, ⟨⟨-60, 60, 60⟩, [r6]⟩, ⟨⟨60, -60, -60⟩, [r15, r20]⟩, ⟨⟨60, -60, 60⟩, [r15]⟩, ⟨⟨60, 60, -60⟩, [r20]⟩, ⟨⟨60, 60, 60⟩, []⟩]⟩
private theorem lifts_b19_11 : liftsValid o19 b19_11 := by decide +kernel
private def b19_12 : Block := ⟨f19_12, [⟨⟨-64, -52, -28⟩, [r6, r15, r20]⟩, ⟨⟨-64, -52, 28⟩, [r6, r15]⟩, ⟨⟨-64, -28, -52⟩, [r6, r17, r18]⟩, ⟨⟨-64, -28, 52⟩, [r6, r16, r19, r20]⟩, ⟨⟨-64, 28, -52⟩, [r6, r17, r18, r20]⟩, ⟨⟨-64, 28, 52⟩, [r6, r16, r19]⟩, ⟨⟨-64, 52, -28⟩, [r6, r20]⟩, ⟨⟨-64, 52, 28⟩, [r6]⟩, ⟨⟨-52, -64, -28⟩, [r8, r11, r20]⟩, ⟨⟨-52, -64, 28⟩, [r8, r11]⟩, ⟨⟨-52, -28, -64⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-52, -28, 64⟩, [r9, r14, r17, r18]⟩, ⟨⟨-52, 28, -64⟩, [r10, r13, r16, r19]⟩, ⟨⟨-52, 28, 64⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-52, 64, -28⟩, [r7, r12, r15, r20]⟩, ⟨⟨-52, 64, 28⟩, [r7, r12, r15]⟩, ⟨⟨-28, -64, -52⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-28, -64, 52⟩, [r8, r11, r16, r19]⟩, ⟨⟨-28, -52, -64⟩, [r10, r13, r15]⟩, ⟨⟨-28, -52, 64⟩, [r9, r14, r15, r20]⟩, ⟨⟨-28, 52, -64⟩, [r10, r13]⟩, ⟨⟨-28, 52, 64⟩, [r9, r14, r20]⟩, ⟨⟨-28, 64, -52⟩, [r7, r12, r17, r18]⟩, ⟨⟨-28, 64, 52⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨28, -64, -52⟩, [r8, r11, r17, r18]⟩, ⟨⟨28, -64, 52⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨28, -52, -64⟩, [r10, r13, r15, r20]⟩, ⟨⟨28, -52, 64⟩, [r9, r14, r15]⟩, ⟨⟨28, 52, -64⟩, [r10, r13, r20]⟩, ⟨⟨28, 52, 64⟩, [r9, r14]⟩, ⟨⟨28, 64, -52⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨28, 64, 52⟩, [r7, r12, r16, r19]⟩, ⟨⟨52, -64, -28⟩, [r8, r11, r15, r20]⟩, ⟨⟨52, -64, 28⟩, [r8, r11, r15]⟩, ⟨⟨52, -28, -64⟩, [r10, r13, r17, r18]⟩, ⟨⟨52, -28, 64⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨52, 28, -64⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨52, 28, 64⟩, [r9, r14, r16, r19]⟩, ⟨⟨52, 64, -28⟩, [r7, r12, r20]⟩, ⟨⟨52, 64, 28⟩, [r7, r12]⟩, ⟨⟨64, -52, -28⟩, [r15, r20]⟩, ⟨⟨64, -52, 28⟩, [r15]⟩, ⟨⟨64, -28, -52⟩, [r17, r18]⟩, ⟨⟨64, -28, 52⟩, [r16, r19, r20]⟩, ⟨⟨64, 28, -52⟩, [r17, r18, r20]⟩, ⟨⟨64, 28, 52⟩, [r16, r19]⟩, ⟨⟨64, 52, -28⟩, [r20]⟩, ⟨⟨64, 52, 28⟩, []⟩]⟩
private theorem lifts_b19_12 : liftsValid o19 b19_12 := by decide +kernel
private def b19_13 : Block := ⟨f19_13, [⟨⟨-64, -52, -52⟩, [r6, r15, r20]⟩, ⟨⟨-64, -52, 52⟩, [r6, r15]⟩, ⟨⟨-64, 52, -52⟩, [r6, r20]⟩, ⟨⟨-64, 52, 52⟩, [r6]⟩, ⟨⟨-52, -64, -52⟩, [r8, r11, r20]⟩, ⟨⟨-52, -64, 52⟩, [r8, r11]⟩, ⟨⟨-52, -52, -64⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-52, -52, 64⟩, [r9, r14, r17, r18]⟩, ⟨⟨-52, 52, -64⟩, [r10, r13, r16, r19]⟩, ⟨⟨-52, 52, 64⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-52, 64, -52⟩, [r7, r12, r15, r20]⟩, ⟨⟨-52, 64, 52⟩, [r7, r12, r15]⟩, ⟨⟨52, -64, -52⟩, [r8, r11, r15, r20]⟩, ⟨⟨52, -64, 52⟩, [r8, r11, r15]⟩, ⟨⟨52, -52, -64⟩, [r10, r13, r17, r18]⟩, ⟨⟨52, -52, 64⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨52, 52, -64⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨52, 52, 64⟩, [r9, r14, r16, r19]⟩, ⟨⟨52, 64, -52⟩, [r7, r12, r20]⟩, ⟨⟨52, 64, 52⟩, [r7, r12]⟩, ⟨⟨64, -52, -52⟩, [r15, r20]⟩, ⟨⟨64, -52, 52⟩, [r15]⟩, ⟨⟨64, 52, -52⟩, [r20]⟩, ⟨⟨64, 52, 52⟩, []⟩]⟩
private theorem lifts_b19_13 : liftsValid o19 b19_13 := by decide +kernel
private def b19_14 : Block := ⟨f19_14, [⟨⟨-64, -64, -40⟩, [r6, r15, r20]⟩, ⟨⟨-64, -64, 40⟩, [r6, r15]⟩, ⟨⟨-64, -40, -64⟩, [r6, r17, r18]⟩, ⟨⟨-64, -40, 64⟩, [r6, r16, r19, r20]⟩, ⟨⟨-64, 40, -64⟩, [r6, r17, r18, r20]⟩, ⟨⟨-64, 40, 64⟩, [r6, r16, r19]⟩, ⟨⟨-64, 64, -40⟩, [r6, r20]⟩, ⟨⟨-64, 64, 40⟩, [r6]⟩, ⟨⟨-40, -64, -64⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-40, -64, 64⟩, [r8, r11, r16, r19]⟩, ⟨⟨-40, 64, -64⟩, [r7, r12, r17, r18]⟩, ⟨⟨-40, 64, 64⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨40, -64, -64⟩, [r8, r11, r17, r18]⟩, ⟨⟨40, -64, 64⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨40, 64, -64⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨40, 64, 64⟩, [r7, r12, r16, r19]⟩, ⟨⟨64, -64, -40⟩, [r15, r20]⟩, ⟨⟨64, -64, 40⟩, [r15]⟩, ⟨⟨64, -40, -64⟩, [r17, r18]⟩, ⟨⟨64, -40, 64⟩, [r16, r19, r20]⟩, ⟨⟨64, 40, -64⟩, [r17, r18, r20]⟩, ⟨⟨64, 40, 64⟩, [r16, r19]⟩, ⟨⟨64, 64, -40⟩, [r20]⟩, ⟨⟨64, 64, 40⟩, []⟩]⟩
private theorem lifts_b19_14 : liftsValid o19 b19_14 := by decide +kernel
private def b19_15 : Block := ⟨f19_15, [⟨⟨-66, -57, -39⟩, [r6, r15, r20]⟩, ⟨⟨-66, -57, 39⟩, [r6, r15]⟩, ⟨⟨-66, -39, -57⟩, [r6, r17, r18]⟩, ⟨⟨-66, -39, 57⟩, [r6, r16, r19, r20]⟩, ⟨⟨-66, 39, -57⟩, [r6, r17, r18, r20]⟩, ⟨⟨-66, 39, 57⟩, [r6, r16, r19]⟩, ⟨⟨-66, 57, -39⟩, [r6, r20]⟩, ⟨⟨-66, 57, 39⟩, [r6]⟩, ⟨⟨-57, -66, -39⟩, [r8, r11, r20]⟩, ⟨⟨-57, -66, 39⟩, [r8, r11]⟩, ⟨⟨-57, -39, -66⟩, [r10, r13, r16, r19, r20]⟩, ⟨⟨-57, -39, 66⟩, [r9, r14, r17, r18]⟩, ⟨⟨-57, 39, -66⟩, [r10, r13, r16, r19]⟩, ⟨⟨-57, 39, 66⟩, [r9, r14, r17, r18, r20]⟩, ⟨⟨-57, 66, -39⟩, [r7, r12, r15, r20]⟩, ⟨⟨-57, 66, 39⟩, [r7, r12, r15]⟩, ⟨⟨-39, -66, -57⟩, [r8, r11, r17, r18, r20]⟩, ⟨⟨-39, -66, 57⟩, [r8, r11, r16, r19]⟩, ⟨⟨-39, -57, -66⟩, [r10, r13, r15]⟩, ⟨⟨-39, -57, 66⟩, [r9, r14, r15, r20]⟩, ⟨⟨-39, 57, -66⟩, [r10, r13]⟩, ⟨⟨-39, 57, 66⟩, [r9, r14, r20]⟩, ⟨⟨-39, 66, -57⟩, [r7, r12, r17, r18]⟩, ⟨⟨-39, 66, 57⟩, [r7, r12, r16, r19, r20]⟩, ⟨⟨39, -66, -57⟩, [r8, r11, r17, r18]⟩, ⟨⟨39, -66, 57⟩, [r8, r11, r16, r19, r20]⟩, ⟨⟨39, -57, -66⟩, [r10, r13, r15, r20]⟩, ⟨⟨39, -57, 66⟩, [r9, r14, r15]⟩, ⟨⟨39, 57, -66⟩, [r10, r13, r20]⟩, ⟨⟨39, 57, 66⟩, [r9, r14]⟩, ⟨⟨39, 66, -57⟩, [r7, r12, r17, r18, r20]⟩, ⟨⟨39, 66, 57⟩, [r7, r12, r16, r19]⟩, ⟨⟨57, -66, -39⟩, [r8, r11, r15, r20]⟩, ⟨⟨57, -66, 39⟩, [r8, r11, r15]⟩, ⟨⟨57, -39, -66⟩, [r10, r13, r17, r18]⟩, ⟨⟨57, -39, 66⟩, [r9, r14, r16, r19, r20]⟩, ⟨⟨57, 39, -66⟩, [r10, r13, r17, r18, r20]⟩, ⟨⟨57, 39, 66⟩, [r9, r14, r16, r19]⟩, ⟨⟨57, 66, -39⟩, [r7, r12, r20]⟩, ⟨⟨57, 66, 39⟩, [r7, r12]⟩, ⟨⟨66, -57, -39⟩, [r15, r20]⟩, ⟨⟨66, -57, 39⟩, [r15]⟩, ⟨⟨66, -39, -57⟩, [r17, r18]⟩, ⟨⟨66, -39, 57⟩, [r16, r19, r20]⟩, ⟨⟨66, 39, -57⟩, [r17, r18, r20]⟩, ⟨⟨66, 39, 57⟩, [r16, r19]⟩, ⟨⟨66, 57, -39⟩, [r20]⟩, ⟨⟨66, 57, 39⟩, []⟩]⟩
private theorem lifts_b19_15 : liftsValid o19 b19_15 := by decide +kernel
def packet19 : Packet := ⟨o19,factor19,[b19_0, b19_1, b19_2, b19_3, b19_4, b19_5, b19_6, b19_7, b19_8, b19_9, b19_10, b19_11, b19_12, b19_13, b19_14, b19_15]⟩
private theorem count19 : finiteCoverage packet19 := by decide +kernel
private theorem valid19 : ∀ b ∈ packet19.blocks, liftsValid o19 b ∧ accepted factor19 b.cert := by
  intro b hb
  change b ∈ [b19_0, b19_1, b19_2, b19_3, b19_4, b19_5, b19_6, b19_7, b19_8, b19_9, b19_10, b19_11, b19_12, b19_13, b19_14, b19_15] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨lifts_b19_0,check_f19_0⟩
  exact ⟨lifts_b19_1,check_f19_1⟩
  exact ⟨lifts_b19_2,check_f19_2⟩
  exact ⟨lifts_b19_3,check_f19_3⟩
  exact ⟨lifts_b19_4,check_f19_4⟩
  exact ⟨lifts_b19_5,check_f19_5⟩
  exact ⟨lifts_b19_6,check_f19_6⟩
  exact ⟨lifts_b19_7,check_f19_7⟩
  exact ⟨lifts_b19_8,check_f19_8⟩
  exact ⟨lifts_b19_9,check_f19_9⟩
  exact ⟨lifts_b19_10,check_f19_10⟩
  exact ⟨lifts_b19_11,check_f19_11⟩
  exact ⟨lifts_b19_12,check_f19_12⟩
  exact ⟨lifts_b19_13,check_f19_13⟩
  exact ⟨lifts_b19_14,check_f19_14⟩
  exact ⟨lifts_b19_15,check_f19_15⟩
theorem orbit19_exclusion : faceTheorem packet19 := coverage_sound _ count19 (by decide +kernel) valid19
def isolatedAngles : List Angles := [o1, o2, o3, o6, o10, o11, o17]
def packets : List Packet := [packet4, packet5, packet7, packet8, packet9, packet12, packet13, packet14, packet15, packet16, packet18, packet19]

theorem isolated_orbits : isolatedAngles.length = 7 ∧ ∀ o ∈ isolatedAngles,
    (gradeTwo.filter (central o)).length = 1 ∧ r56 ∈ centralPos o ∧ ∀ a ∈ centralPos o, a = r56 ∨ dotI r56 a = 0 := by decide +kernel
theorem ambient_opposition_counterexample :
    eligible o5 f5_0.face ∧ weyl factor5.word (param f5_0.dom) ≠ fun i => -param f5_0.dom i := by
  constructor
  · decide +kernel
  · let q : Z8 := ⟨-432, 144, 144, 144, 144, -432, -432, 720⟩
    have hq : march factor5.word f5_0.dom = some q := by decide +kernel
    rw [march_sound _ _ _ hq]
    intro h
    have h0 := congrFun h 1
    exact (by decide +kernel : param q 1 ≠ -param f5_0.dom 1) h0


/-- Each simple reflection replaces exactly its own positive root by its negative. -/
def onRoot (a b : Z8) := nextP a b (dotI a b / 4)
def simpleAction (f : Factor) : Prop :=
  ∀ a ∈ f.simple, (∀ b ∈ f.pos, dotI a b = 4*(dotI a b/4)) ∧
    (f.pos.map (onRoot a)).Perm (minus a :: f.pos.erase a)
instance (f : Factor) : Decidable (simpleAction f) := by unfold simpleAction; infer_instance
instance (o : Angles) (f : Factor) : Decidable (closedComponent o f) := by
  unfold closedComponent
  infer_instance
private theorem stepBound (f : Factor) (h : simpleAction f) (a : Z8) (ha : a ∈ f.simple)
    (P : V ℚ → Bool) :
    f.pos.countP (fun b => P (reflect (root a) (param b))) ≤ f.pos.countP (P ∘ param) + 1 := by
  obtain ⟨hex,hperm⟩ := h a ha
  calc
    _ = (f.pos.map (onRoot a)).countP (P ∘ param) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro b hb
      rw [nextP_exact a b _ (hex b hb)]
      rfl
    _ = (minus a :: f.pos.erase a).countP (P ∘ param) := hperm.countP_eq _
    _ ≤ _ := by rw [List.countP_cons, List.countP_erase]; split <;> split <;> omega
private theorem wordBound (f : Factor) (h : simpleAction f) (w : List Z8)
    (hw : w ⊆ f.simple) (P : V ℚ → Bool) :
    f.pos.countP (fun b => P (weyl w (param b))) ≤ f.pos.countP (P ∘ param) + w.length := by
  induction w with
  | nil => simp [weyl,Function.comp_def]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hw
    exact (stepBound f h a ha (P ∘ weyl w)).trans (by
      have h' := ih hw
      change f.pos.countP (fun b => P (weyl w (param b))) + 1 ≤ _ + (w.length + 1)
      omega)

def negSide (v : V ℚ) : Bool :=
  decide (dotK (coords ⟨31,30,29,28,27,26,25,-196⟩) v < 0)
private theorem sideSigns : ∀ a ∈ positive, negSide (param a) = false ∧ negSide (param (minus a)) = true := by
  decide +kernel
def ReducedLongest (f : Factor) : Prop :=
  (∀ a ∈ f.pos, ∃ b ∈ f.pos, weyl f.word (param a) = param (minus b)) ∧
  ∀ w : List Z8, w ⊆ f.simple → (∀ a ∈ f.pos, weyl w (param a) = weyl f.word (param a)) →
    f.word.length ≤ w.length
theorem reduced_longest_of_certificate (o : Angles) (f : Factor) (hc : closedComponent o f)
    (ha : simpleAction f) : ReducedLongest f := by
  obtain ⟨hsub,_,_,_,_,_,hlen,hneg⟩ := hc
  have hp : f.pos ⊆ positive := fun _ h => (List.mem_filter.mp (hsub h)).1
  have hall : ∀ a ∈ f.pos, ∃ b ∈ f.pos, weyl f.word (param a) = param (minus b) := by
    intro a h
    obtain ⟨b,hb,hq⟩ := List.mem_map.mp (hneg a h)
    exact ⟨b,hb,march_sound _ _ _ hq.symm⟩
  refine ⟨hall,?_⟩
  intro w hw he
  have hz : f.pos.countP (negSide ∘ param) = 0 := List.countP_eq_zero.mpr (by
    intro a h
    simp [(sideSigns _ (hp h)).1])
  have hn : f.pos.countP (fun b => negSide (weyl w (param b))) = f.pos.length :=
    List.countP_eq_length.mpr (by
      intro a h
      obtain ⟨b,hb,hh⟩ := hall a h
      rw [he a h, hh]
      exact (sideSigns _ (hp hb)).2)
  have bound := wordBound f ha w hw negSide
  rwa [hn,hz,zero_add,← hlen] at bound

/-- Successive orthogonal differences put the indicated projection in the root span. -/
def rootSpan (f : Factor) := Submodule.span ℚ {v | ∃ a ∈ f.simple, v = root a}
private theorem difference_mem (f : Factor) (w : List Z8) (hw : w ⊆ f.simple) (p : V ℚ) :
    p - weyl w p ∈ rootSpan f := by
  induction w generalizing p with
  | nil => simp [weyl]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hw
    have hx : root a ∈ rootSpan f := Submodule.subset_span ⟨a,ha,rfl⟩
    have hy := (rootSpan f).smul_mem (dotK (root a) p) hx
    have hz := (rootSpan f).add_mem hy (ih hw (reflect (root a) p))
    convert hz using 1
    ext i
    simp [weyl,reflect]
    ring
private theorem translate_orthogonal (w : List Z8) (p z : V ℚ)
    (hz : ∀ a ∈ w, dotK (root a) z = 0) :
    weyl w (p+z) = weyl w p + z ∧ long w (p+z) = long w p ∧
    (NonnegativeSteps w (p+z) ↔ NonnegativeSteps w p) := by
  induction w generalizing p with
  | nil => exact ⟨rfl,rfl,Iff.rfl⟩
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.forall_mem_cons.mp hz
    have hd : dotK (root a) (p+z) = dotK (root a) p := by
      have h := dot_scalars (root a) p z 1 1
      change dotK (root a) (fun i => p i + z i) = _
      simpa [ha] using h
    have he : reflect (root a) (p+z) = reflect (root a) p + z := by
      ext i
      simp [reflect,hd]
      ring
    obtain ⟨hh,hm,hn⟩ := ih (reflect (root a) p) hw
    refine ⟨?_,?_,?_⟩
    · simpa only [weyl,he] using hh
    · funext v
      simp only [long,he,hd,hm]
    · simp only [NonnegativeSteps,hd,he,hn]

def componentDom (f : Factor) (p : V ℚ) : V ℚ := (1/2 : ℚ) • (p - weyl f.word p)
theorem component_opposition (f : Factor) (t : FaceWitness) (hw : f.word ⊆ f.simple)
    (ht : excluded f t) :
    let p := param t.dom
    let d := componentDom f p
    d ∈ rootSpan f ∧ weyl f.word d = -d ∧ long f.word d = long f.word p ∧
    NonnegativeSteps f.word d ∧ (∀ a ∈ f.simple, 0 ≤ dotK (root a) d) ∧
    quadForm (long f.word d) (coords t.v) < 0 ∧ ¬ ∀ v, 0 ≤ quadForm (long f.word d) v := by
  let p := param t.dom
  let d := componentDom f p
  let z : V ℚ := fun i => -(1/2 : ℚ)*p i + -(1/2 : ℚ)*weyl f.word p i
  have hd : d = p+z := by ext i; simp [d,componentDom,z]; ring
  have hz (a) (ha : a ∈ f.simple) : dotK (root a) z = 0 := by
    rw [show dotK (root a) z = _ from dot_scalars (root a) p (weyl f.word p) _ _,
      ht.2.2.2.1 a ha]
    ring
  obtain ⟨he,hl,hn⟩ := translate_orthogonal f.word p z (fun a ha => hz a (hw ha))
  change d ∈ _ ∧ weyl _ d = -d ∧ long _ d = long _ p ∧ NonnegativeSteps _ d ∧ _
  refine ⟨(rootSpan f).smul_mem _ (difference_mem f f.word hw p), ?_, hd ▸ hl,
    hd ▸ hn.mpr ht.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hd,he]
    ext i
    simp [z]
    ring
  · intro a ha
    change 0 ≤ dotK (root a) d
    rw [hd]
    have h := dot_scalars (root a) p z 1 1
    have h' : dotK (root a) (p+z) = dotK (root a) p := by
      change dotK (root a) (fun i => p i + z i) = _
      simpa [hz a ha] using h
    rw [h']
    exact ht.2.2.1 a ha
  · change quadForm (long f.word d) (coords t.v) < 0
    rw [hd,hl]
    exact ht.2.2.2.2.2.1
  · change ¬ ∀ v, 0 ≤ quadForm (long f.word d) v
    rw [hd,hl]
    exact ht.2.2.2.2.2.2


def grows : List Z8 → List Z8 → Bool
  | _, [] => true
  | seen, a :: as => seen.any (fun b => dotI a b != 0) && grows (a::seen) as
def linked (f : Factor) : Prop :=
  ∃ chain : List Z8, chain.Perm f.pos ∧ grows [r56] chain = true

private theorem data1 : closedComponent o1 factor1 ∧ simpleAction factor1 := by decide +kernel
private theorem linked1 : linked factor1 := ⟨[r56], by decide +kernel⟩
private theorem data2 : closedComponent o2 factor2 ∧ simpleAction factor2 := by decide +kernel
private theorem linked2 : linked factor2 := ⟨[r56], by decide +kernel⟩
private theorem data3 : closedComponent o3 factor3 ∧ simpleAction factor3 := by decide +kernel
private theorem linked3 : linked factor3 := ⟨[r56], by decide +kernel⟩
private theorem data4 : closedComponent o4 factor4 ∧ simpleAction factor4 := by decide +kernel
private theorem linked4 : linked factor4 := ⟨[r56, r29, r32], by decide +kernel⟩
private theorem data5 : closedComponent o5 factor5 ∧ simpleAction factor5 := by decide +kernel
private theorem linked5 : linked factor5 := ⟨[r56, r4, r61, r62, r37, r23, r55, r46, r38, r24, r20, r5], by decide +kernel⟩
private theorem data6 : closedComponent o6 factor6 ∧ simpleAction factor6 := by decide +kernel
private theorem linked6 : linked factor6 := ⟨[r56], by decide +kernel⟩
private theorem data7 : closedComponent o7 factor7 ∧ simpleAction factor7 := by decide +kernel
private theorem linked7 : linked factor7 := ⟨[r56, r29, r32], by decide +kernel⟩
private theorem data8 : closedComponent o8 factor8 ∧ simpleAction factor8 := by decide +kernel
private theorem linked8 : linked factor8 := ⟨[r56, r4, r61, r62, r37, r23, r55, r46, r38, r24, r20, r5], by decide +kernel⟩
private theorem data9 : closedComponent o9 factor9 ∧ simpleAction factor9 := by decide +kernel
private theorem linked9 : linked factor9 := ⟨[r56, r33, r20, r32, r29, r28], by decide +kernel⟩
private theorem data10 : closedComponent o10 factor10 ∧ simpleAction factor10 := by decide +kernel
private theorem linked10 : linked factor10 := ⟨[r56], by decide +kernel⟩
private theorem data11 : closedComponent o11 factor11 ∧ simpleAction factor11 := by decide +kernel
private theorem linked11 : linked factor11 := ⟨[r56], by decide +kernel⟩
private theorem data12 : closedComponent o12 factor12 ∧ simpleAction factor12 := by decide +kernel
private theorem linked12 : linked factor12 := ⟨[r56, r35, r20, r34, r27, r26], by decide +kernel⟩
private theorem data13 : closedComponent o13 factor13 ∧ simpleAction factor13 := by decide +kernel
private theorem linked13 : linked factor13 := ⟨[r56, r26, r35], by decide +kernel⟩
private theorem data14 : closedComponent o14 factor14 ∧ simpleAction factor14 := by decide +kernel
private theorem linked14 : linked factor14 := ⟨[r56, r4, r61, r62, r37, r12, r7, r32, r28, r23, r55, r53, r50, r46, r38, r33, r29, r24, r20, r5], by decide +kernel⟩
private theorem data15 : closedComponent o15 factor15 ∧ simpleAction factor15 := by decide +kernel
private theorem linked15 : linked factor15 := ⟨[r56, r2, r59, r62, r46, r44, r18, r45, r20, r19, r61, r60, r39, r38, r37, r21, r55, r43, r42, r41, r40, r24, r23, r22, r17, r16, r15, r5, r4, r3], by decide +kernel⟩
private theorem data16 : closedComponent o16 factor16 ∧ simpleAction factor16 := by decide +kernel
private theorem linked16 : linked factor16 := ⟨[r56, r0, r57, r60, r55, r53, r11, r54, r15, r12, r59, r58, r30, r25, r22, r21, r50, r49, r46, r41, r40, r39, r36, r31, r8, r7, r6, r3, r2, r1], by decide +kernel⟩
private theorem data17 : closedComponent o17 factor17 ∧ simpleAction factor17 := by decide +kernel
private theorem linked17 : linked factor17 := ⟨[r56], by decide +kernel⟩
private theorem data18 : closedComponent o18 factor18 ∧ simpleAction factor18 := by decide +kernel
private theorem linked18 : linked factor18 := ⟨[r56, r0, r57, r58, r30, r19, r20, r15, r18, r17, r16, r29, r28, r27, r26, r25, r46, r45, r44, r43, r42, r41, r36, r35, r34, r33, r32, r31, r6, r1], by decide +kernel⟩
private theorem data19 : closedComponent o19 factor19 ∧ simpleAction factor19 := by decide +kernel
private theorem linked19 : linked factor19 := ⟨[r56, r0, r57, r62, r55, r51, r13, r18, r15, r16, r12, r11, r54, r53, r52, r20, r19, r17, r14, r61, r60, r59, r58, r30, r29, r28, r27, r26, r25, r24, r23, r22, r21, r50, r49, r48, r47, r46, r45, r44, r43, r42, r41, r40, r39, r38, r37, r36, r35, r34, r33, r32, r31, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1], by decide +kernel⟩
def factors : List (Angles × Factor) := [(o1,factor1), (o2,factor2), (o3,factor3), (o4,factor4), (o5,factor5), (o6,factor6), (o7,factor7), (o8,factor8), (o9,factor9), (o10,factor10), (o11,factor11), (o12,factor12), (o13,factor13), (o14,factor14), (o15,factor15), (o16,factor16), (o17,factor17), (o18,factor18), (o19,factor19)]
theorem all_reduced_longest : ∀ e ∈ factors, closedComponent e.1 e.2 ∧ linked e.2 ∧ ReducedLongest e.2 := by
  intro e he
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact ⟨data1.1,linked1,reduced_longest_of_certificate _ _ data1.1 data1.2⟩
  exact ⟨data2.1,linked2,reduced_longest_of_certificate _ _ data2.1 data2.2⟩
  exact ⟨data3.1,linked3,reduced_longest_of_certificate _ _ data3.1 data3.2⟩
  exact ⟨data4.1,linked4,reduced_longest_of_certificate _ _ data4.1 data4.2⟩
  exact ⟨data5.1,linked5,reduced_longest_of_certificate _ _ data5.1 data5.2⟩
  exact ⟨data6.1,linked6,reduced_longest_of_certificate _ _ data6.1 data6.2⟩
  exact ⟨data7.1,linked7,reduced_longest_of_certificate _ _ data7.1 data7.2⟩
  exact ⟨data8.1,linked8,reduced_longest_of_certificate _ _ data8.1 data8.2⟩
  exact ⟨data9.1,linked9,reduced_longest_of_certificate _ _ data9.1 data9.2⟩
  exact ⟨data10.1,linked10,reduced_longest_of_certificate _ _ data10.1 data10.2⟩
  exact ⟨data11.1,linked11,reduced_longest_of_certificate _ _ data11.1 data11.2⟩
  exact ⟨data12.1,linked12,reduced_longest_of_certificate _ _ data12.1 data12.2⟩
  exact ⟨data13.1,linked13,reduced_longest_of_certificate _ _ data13.1 data13.2⟩
  exact ⟨data14.1,linked14,reduced_longest_of_certificate _ _ data14.1 data14.2⟩
  exact ⟨data15.1,linked15,reduced_longest_of_certificate _ _ data15.1 data15.2⟩
  exact ⟨data16.1,linked16,reduced_longest_of_certificate _ _ data16.1 data16.2⟩
  exact ⟨data17.1,linked17,reduced_longest_of_certificate _ _ data17.1 data17.2⟩
  exact ⟨data18.1,linked18,reduced_longest_of_certificate _ _ data18.1 data18.2⟩
  exact ⟨data19.1,linked19,reduced_longest_of_certificate _ _ data19.1 data19.2⟩
theorem all_packet_exclusions : ∀ e ∈ packets, faceTheorem e := by
  intro e he
  simp only [packets, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact orbit4_exclusion
  exact orbit5_exclusion
  exact orbit7_exclusion
  exact orbit8_exclusion
  exact orbit9_exclusion
  exact orbit12_exclusion
  exact orbit13_exclusion
  exact orbit14_exclusion
  exact orbit15_exclusion
  exact orbit16_exclusion
  exact orbit18_exclusion
  exact orbit19_exclusion
theorem coverage_counts :
    (packets.map (fun u => u.blocks.length)) = [0,2,0,6,1,12,0,12,4,42,34,16] ∧
    (packets.map (fun u => (sources u.blocks).length)) = [0,3,0,17,2,46,0,44,17,499,414,414] ∧
    (isolatedAngles.map (fun o => (openFaces.filter (eligible o)).length)) = [1,3,3,49,7,17,499] ∧
    (packets.map (fun u => u.blocks.length)).sum = 129 ∧
    (packets.map (fun u => (sources u.blocks).length)).sum +
    (isolatedAngles.map (fun o => (openFaces.filter (eligible o)).length)).sum = 2035 := by
  decide +kernel

/-! Geometric completeness. Work in coordinates multiplied by 144. Sorting absolute
coordinates gives the closed signed-permutation chamber 72 ≥ x ≥ y ≥ z ≥ 0.
There are two additional cutting planes in this chamber. All 27 original
plane signs are recovered at every leaf, including the boundary. -/
structure R3 where
  x : ℝ
  y : ℝ
  z : ℝ
def Plane.realAt (h : Plane) (p : R3) : ℝ := h.a*p.x + h.b*p.y + h.c*p.z - h.rhs
def side (i : ℤ) (v : ℝ) : Prop := if i < 0 then v < 0 else if i = 0 then v = 0 else 0 < v
def realizes (s : Triple) (p : R3) : Prop := ∀ h ∈ planes, side (h.valueAt s) (h.realAt p)
def represented (p : R3) : Prop := ∃ t ∈ closedFaces, realizes t p

private theorem chamber0 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : (y-z) = 0) (_h3 : (z) = 0) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨0, 0, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber1 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨24, 24, 24⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber2 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : (z) = 0) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨36, 0, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber3 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨36, 18, 18⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber4 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : 0 < (y-z)) (_h3 : (z) = 0) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨36, 36, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber5 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨40, 28, 28⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber6 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨40, 40, 16⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber7 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨48, 12, 12⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber8 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : (z) = 0) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨48, 24, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber9 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨48, 36, 12⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber10 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨48, 39, 21⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber11 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨48, 48, 48⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber12 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨54, 27, 9⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber13 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨60, 42, 42⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber14 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨60, 60, 24⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber15 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨60, 60, 60⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber16 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨64, 52, 28⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber17 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨64, 52, 52⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber18 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : (x-y) = 0) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨64, 64, 40⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber19 (x y z : ℝ) (_h0 : 0 < (72-x)) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨66, 57, 39⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber20 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : (z) = 0) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 0, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber21 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 18, 18⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber22 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : (z) = 0) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 36, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber23 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : 0 < (x-y-z)) (_h5 : (x+y+z-144) < 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 36, 12⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber24 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 36, 36⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber25 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 54, 18⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber26 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 54, 54⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber27 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : 0 < (x-y)) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 60, 36⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber28 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : (x-y) = 0) (_h2 : 0 < (y-z)) (_h3 : (z) = 0) (_h4 : (x-y-z) = 0) (_h5 : (x+y+z-144) = 0) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 72, 0⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber29 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : (x-y) = 0) (_h2 : 0 < (y-z)) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 72, 36⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber30 (x y z : ℝ) (_h0 : (72-x) = 0) (_h1 : (x-y) = 0) (_h2 : (y-z) = 0) (_h3 : 0 < (z)) (_h4 : (x-y-z) < 0) (_h5 : 0 < (x+y+z-144)) : represented ⟨x,y,z⟩ := by
  refine ⟨⟨72, 72, 72⟩,by decide +kernel,?_⟩
  intro h hh
  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [side,Plane.valueAt,Plane.realAt]
  all_goals linarith
private theorem chamber_complete (x y z : ℝ) (hx : x ≤ 72) (hy : y ≤ x) (hz : z ≤ y) (hn : 0 ≤ z) : represented ⟨x,y,z⟩ := by
  by_cases h0 : 72-x = 0
  ·
    by_cases h1 : x-y = 0
    ·
      by_cases h2 : y-z = 0
      ·
        by_cases h3 : z = 0
        ·
          exfalso
          linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
            ·
              exact chamber30 x y z h0 h1 h2 h3 h4 h5
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
      · have h2 : 0 < y-z := lt_of_le_of_ne (by linarith) (Ne.symm h2)
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exact chamber28 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
          ·
            exfalso
            linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
            ·
              exact chamber29 x y z h0 h1 h2 h3 h4 h5
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
    · have h1 : 0 < x-y := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      by_cases h2 : y-z = 0
      ·
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber20 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
            ·
              exact chamber26 x y z h0 h1 h2 h3 h4 h5
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exact chamber24 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber21 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
      · have h2 : 0 < y-z := lt_of_le_of_ne (by linarith) (Ne.symm h2)
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber22 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
            ·
              exact chamber27 x y z h0 h1 h2 h3 h4 h5
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exfalso
              linarith
            ·
              exact chamber25 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber23 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
  · have h0 : 0 < 72-x := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    by_cases h1 : x-y = 0
    ·
      by_cases h2 : y-z = 0
      ·
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber0 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
          ·
            exfalso
            linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber1 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber11 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber15 x y z h0 h1 h2 h3 h4 h5
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
      · have h2 : 0 < y-z := lt_of_le_of_ne (by linarith) (Ne.symm h2)
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber4 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
          ·
            exfalso
            linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber6 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber14 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber18 x y z h0 h1 h2 h3 h4 h5
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
    · have h1 : 0 < x-y := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      by_cases h2 : y-z = 0
      ·
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber2 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber5 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber13 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber17 x y z h0 h1 h2 h3 h4 h5
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber3 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber7 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
      · have h2 : 0 < y-z := lt_of_le_of_ne (by linarith) (Ne.symm h2)
        by_cases h3 : z = 0
        ·
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            exfalso
            linarith
          ·
            exfalso
            linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber8 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
        · have h3 : 0 < z := lt_of_le_of_ne (by linarith) (Ne.symm h3)
          rcases lt_trichotomy (x-y-z) 0 with h4 | h4 | h4
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber10 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber16 x y z h0 h1 h2 h3 h4 h5
            ·
              exact chamber19 x y z h0 h1 h2 h3 h4 h5
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber9 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith
          ·
            rcases lt_trichotomy (x+y+z-144) 0 with h5 | h5 | h5
            ·
              exact chamber12 x y z h0 h1 h2 h3 h4 h5
            ·
              exfalso
              linarith
            ·
              exfalso
              linarith

def Plane.negate (h : Plane) : Plane := ⟨-h.a,-h.b,-h.c,-h.rhs⟩
private theorem sideNeg (i : ℤ) (v : ℝ) : side (-i) (-v) ↔ side i v := by
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · simp [side,hi,not_lt.mpr hi.le,ne_of_lt hi]
  · simp [side]
  · simp [side,hi,not_lt.mpr hi.le,ne_of_gt hi]
private theorem realize_neg (h : Plane) (s : Triple) (p : R3) :
    side (h.negate.valueAt s) (h.negate.realAt p) ↔ side (h.valueAt s) (h.realAt p) := by
  have h1 : h.negate.valueAt s = -h.valueAt s := by unfold Plane.valueAt Plane.negate; ring
  have h2 : h.negate.realAt p = -h.realAt p := by simp [Plane.realAt,Plane.negate]; ring
  rw [h1,h2,sideNeg]

private def tFX (p : Triple) : Triple := ⟨-p.x, p.y, p.z⟩
private def hFX (h : Plane) : Plane := ⟨-h.a, h.b, h.c, h.rhs⟩
private theorem planesFX : ∀ h ∈ planes, hFX h ∈ planes ∨ (hFX h).negate ∈ planes := by decide +kernel
private def ixFX : List Nat := [4, 3, 2, 1, 0, 25, 24, 21, 18, 23, 20, 17, 22, 19, 16, 15, 14, 11, 8, 13, 10, 7, 12, 9, 6, 5, 30, 29, 28, 27, 26, 51, 50, 47, 44, 49, 46, 43, 48, 45, 42, 41, 40, 37, 34, 39, 36, 33, 38, 35, 32, 31, 56, 55, 54, 53, 52, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 118, 117, 124, 116, 130, 129, 123, 115, 128, 122, 114, 127, 121, 113, 126, 120, 110, 125, 119, 107, 112, 109, 106, 111, 108, 105, 104, 103, 100, 97, 102, 99, 94, 101, 98, 91, 88, 85, 81, 79, 78, 96, 93, 90, 87, 84, 80, 95, 92, 89, 86, 83, 82, 151, 150, 155, 149, 159, 158, 154, 148, 157, 153, 147, 156, 152, 146, 145, 144, 141, 138, 134, 132, 131, 143, 140, 137, 133, 142, 139, 136, 135, 200, 199, 206, 198, 212, 211, 205, 197, 210, 204, 196, 209, 203, 195, 192, 189, 208, 202, 194, 191, 188, 207, 201, 193, 190, 187, 186, 185, 180, 175, 184, 179, 174, 183, 178, 173, 170, 167, 163, 161, 160, 182, 177, 172, 169, 166, 162, 181, 176, 171, 168, 165, 164, 221, 220, 219, 218, 217, 216, 215, 214, 213, 270, 269, 266, 263, 258, 253, 272, 268, 265, 262, 257, 252, 274, 273, 271, 267, 264, 261, 256, 251, 260, 255, 250, 259, 254, 249, 248, 247, 244, 241, 233, 227, 246, 243, 240, 232, 226, 245, 242, 239, 231, 225, 238, 230, 224, 237, 229, 223, 222, 236, 228, 235, 234, 299, 298, 295, 292, 301, 297, 294, 291, 303, 302, 300, 296, 293, 290, 289, 288, 282, 278, 287, 281, 277, 286, 280, 276, 275, 285, 279, 284, 283, 352, 351, 348, 345, 342, 339, 354, 350, 347, 344, 341, 338, 356, 355, 353, 349, 346, 343, 336, 333, 340, 335, 332, 337, 334, 331, 330, 329, 326, 323, 328, 325, 322, 327, 315, 309, 324, 314, 308, 321, 313, 307, 320, 312, 306, 319, 311, 305, 304, 318, 310, 317, 316, 377, 376, 375, 374, 373, 372, 371, 370, 369, 368, 367, 366, 365, 364, 363, 362, 361, 360, 359, 358, 357, 382, 381, 380, 379, 378, 391, 390, 389, 388, 387, 386, 385, 384, 383, 396, 395, 394, 393, 392, 405, 404, 403, 402, 401, 400, 399, 398, 397, 410, 409, 408, 407, 406, 431, 430, 429, 428, 427, 426, 425, 424, 423, 422, 421, 420, 419, 418, 417, 416, 415, 414, 413, 412, 411, 472, 471, 478, 470, 484, 483, 477, 469, 482, 476, 468, 481, 475, 467, 480, 474, 464, 479, 473, 461, 466, 463, 460, 465, 462, 459, 458, 457, 454, 451, 456, 453, 448, 455, 452, 445, 442, 439, 435, 433, 432, 450, 447, 444, 441, 438, 434, 449, 446, 443, 440, 437, 436, 505, 504, 509, 503, 513, 512, 508, 502, 511, 507, 501, 510, 506, 500, 499, 498, 495, 492, 488, 486, 485, 497, 494, 491, 487, 496, 493, 490, 489, 554, 553, 560, 552, 566, 565, 559, 551, 564, 558, 550, 563, 557, 549, 546, 543, 562, 556, 548, 545, 542, 561, 555, 547, 544, 541, 540, 539, 534, 529, 538, 533, 528, 537, 532, 527, 524, 521, 517, 515, 514, 536, 531, 526, 523, 520, 516, 535, 530, 525, 522, 519, 518, 575, 574, 573, 572, 571, 570, 569, 568, 567, 624, 623, 620, 617, 612, 607, 626, 622, 619, 616, 611, 606, 628, 627, 625, 621, 618, 615, 610, 605, 614, 609, 604, 613, 608, 603, 602, 601, 598, 595, 587, 581, 600, 597, 594, 586, 580, 599, 596, 593, 585, 579, 592, 584, 578, 591, 583, 577, 576, 590, 582, 589, 588, 653, 652, 649, 646, 655, 651, 648, 645, 657, 656, 654, 650, 647, 644, 643, 642, 636, 632, 641, 635, 631, 640, 634, 630, 629, 639, 633, 638, 637, 706, 705, 702, 699, 696, 693, 708, 704, 701, 698, 695, 692, 710, 709, 707, 703, 700, 697, 690, 687, 694, 689, 686, 691, 688, 685, 684, 683, 680, 677, 682, 679, 676, 681, 669, 663, 678, 668, 662, 675, 667, 661, 674, 666, 660, 673, 665, 659, 658, 672, 664, 671, 670, 731, 730, 729, 728, 727, 726, 725, 724, 723, 722, 721, 720, 719, 718, 717, 716, 715, 714, 713, 712, 711, 736, 735, 734, 733, 732, 757, 756, 753, 750, 755, 752, 749, 754, 751, 748, 747, 746, 743, 740, 745, 742, 739, 744, 741, 738, 737, 762, 761, 760, 759, 758, 783, 782, 779, 776, 781, 778, 775, 780, 777, 774, 773, 772, 769, 766, 771, 768, 765, 770, 767, 764, 763, 788, 787, 786, 785, 784]
private theorem tableFX : closedFaces.map tFX = ixFX.map (closedFaces[·]!) := by decide +kernel
private theorem boundFX : ∀ i ∈ ixFX, i < closedFaces.length := by decide +kernel
private theorem restoreFX (p : R3) (hp : represented p) : represented ⟨-p.x, p.y, p.z⟩ := by
  obtain ⟨s,hs,hp⟩ := hp
  refine ⟨tFX s,?_,?_⟩
  · have hm : tFX s ∈ closedFaces.map tFX := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [tableFX] at hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    rw [← he, getElem!_pos closedFaces i (boundFX _ hi)]
    exact List.getElem_mem _
  · intro h hm
    have hi : h.valueAt (tFX s) = (hFX h).valueAt s := by simp [Plane.valueAt,tFX,hFX]
    have hr : h.realAt ⟨-p.x, p.y, p.z⟩ = (hFX h).realAt p := by simp [Plane.realAt,hFX]
    rw [hi,hr]
    rcases planesFX h hm with h1 | h2
    · exact hp _ h1
    · exact (realize_neg _ _ _).mp (hp _ h2)
private def tFY (p : Triple) : Triple := ⟨p.x, -p.y, p.z⟩
private def hFY (h : Plane) : Plane := ⟨h.a, -h.b, h.c, h.rhs⟩
private theorem planesFY : ∀ h ∈ planes, hFY h ∈ planes ∨ (hFY h).negate ∈ planes := by decide +kernel
private def ixFY : List Nat := [52, 53, 54, 55, 56, 31, 32, 35, 38, 33, 36, 39, 34, 37, 40, 41, 42, 45, 48, 43, 46, 49, 44, 47, 50, 51, 26, 27, 28, 29, 30, 5, 6, 9, 12, 7, 10, 13, 8, 11, 14, 15, 16, 19, 22, 17, 20, 23, 18, 21, 24, 25, 0, 1, 2, 3, 4, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 316, 317, 310, 318, 304, 305, 311, 319, 306, 312, 320, 307, 313, 321, 308, 314, 324, 309, 315, 327, 322, 325, 328, 323, 326, 329, 330, 331, 334, 337, 332, 335, 340, 333, 336, 343, 346, 349, 353, 355, 356, 338, 341, 344, 347, 350, 354, 339, 342, 345, 348, 351, 352, 283, 284, 279, 285, 275, 276, 280, 286, 277, 281, 287, 278, 282, 288, 289, 290, 293, 296, 300, 302, 303, 291, 294, 297, 301, 292, 295, 298, 299, 234, 235, 228, 236, 222, 223, 229, 237, 224, 230, 238, 225, 231, 239, 242, 245, 226, 232, 240, 243, 246, 227, 233, 241, 244, 247, 248, 249, 254, 259, 250, 255, 260, 251, 256, 261, 264, 267, 271, 273, 274, 252, 257, 262, 265, 268, 272, 253, 258, 263, 266, 269, 270, 213, 214, 215, 216, 217, 218, 219, 220, 221, 164, 165, 168, 171, 176, 181, 162, 166, 169, 172, 177, 182, 160, 161, 163, 167, 170, 173, 178, 183, 174, 179, 184, 175, 180, 185, 186, 187, 190, 193, 201, 207, 188, 191, 194, 202, 208, 189, 192, 195, 203, 209, 196, 204, 210, 197, 205, 211, 212, 198, 206, 199, 200, 135, 136, 139, 142, 133, 137, 140, 143, 131, 132, 134, 138, 141, 144, 145, 146, 152, 156, 147, 153, 157, 148, 154, 158, 159, 149, 155, 150, 151, 82, 83, 86, 89, 92, 95, 80, 84, 87, 90, 93, 96, 78, 79, 81, 85, 88, 91, 98, 101, 94, 99, 102, 97, 100, 103, 104, 105, 108, 111, 106, 109, 112, 107, 119, 125, 110, 120, 126, 113, 121, 127, 114, 122, 128, 115, 123, 129, 130, 116, 124, 117, 118, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 406, 407, 408, 409, 410, 397, 398, 399, 400, 401, 402, 403, 404, 405, 392, 393, 394, 395, 396, 383, 384, 385, 386, 387, 388, 389, 390, 391, 378, 379, 380, 381, 382, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 670, 671, 664, 672, 658, 659, 665, 673, 660, 666, 674, 661, 667, 675, 662, 668, 678, 663, 669, 681, 676, 679, 682, 677, 680, 683, 684, 685, 688, 691, 686, 689, 694, 687, 690, 697, 700, 703, 707, 709, 710, 692, 695, 698, 701, 704, 708, 693, 696, 699, 702, 705, 706, 637, 638, 633, 639, 629, 630, 634, 640, 631, 635, 641, 632, 636, 642, 643, 644, 647, 650, 654, 656, 657, 645, 648, 651, 655, 646, 649, 652, 653, 588, 589, 582, 590, 576, 577, 583, 591, 578, 584, 592, 579, 585, 593, 596, 599, 580, 586, 594, 597, 600, 581, 587, 595, 598, 601, 602, 603, 608, 613, 604, 609, 614, 605, 610, 615, 618, 621, 625, 627, 628, 606, 611, 616, 619, 622, 626, 607, 612, 617, 620, 623, 624, 567, 568, 569, 570, 571, 572, 573, 574, 575, 518, 519, 522, 525, 530, 535, 516, 520, 523, 526, 531, 536, 514, 515, 517, 521, 524, 527, 532, 537, 528, 533, 538, 529, 534, 539, 540, 541, 544, 547, 555, 561, 542, 545, 548, 556, 562, 543, 546, 549, 557, 563, 550, 558, 564, 551, 559, 565, 566, 552, 560, 553, 554, 489, 490, 493, 496, 487, 491, 494, 497, 485, 486, 488, 492, 495, 498, 499, 500, 506, 510, 501, 507, 511, 502, 508, 512, 513, 503, 509, 504, 505, 436, 437, 440, 443, 446, 449, 434, 438, 441, 444, 447, 450, 432, 433, 435, 439, 442, 445, 452, 455, 448, 453, 456, 451, 454, 457, 458, 459, 462, 465, 460, 463, 466, 461, 473, 479, 464, 474, 480, 467, 475, 481, 468, 476, 482, 469, 477, 483, 484, 470, 478, 471, 472, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 784, 785, 786, 787, 788, 763, 764, 767, 770, 765, 768, 771, 766, 769, 772, 773, 774, 777, 780, 775, 778, 781, 776, 779, 782, 783, 758, 759, 760, 761, 762, 737, 738, 741, 744, 739, 742, 745, 740, 743, 746, 747, 748, 751, 754, 749, 752, 755, 750, 753, 756, 757, 732, 733, 734, 735, 736]
private theorem tableFY : closedFaces.map tFY = ixFY.map (closedFaces[·]!) := by decide +kernel
private theorem boundFY : ∀ i ∈ ixFY, i < closedFaces.length := by decide +kernel
private theorem restoreFY (p : R3) (hp : represented p) : represented ⟨p.x, -p.y, p.z⟩ := by
  obtain ⟨s,hs,hp⟩ := hp
  refine ⟨tFY s,?_,?_⟩
  · have hm : tFY s ∈ closedFaces.map tFY := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [tableFY] at hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    rw [← he, getElem!_pos closedFaces i (boundFY _ hi)]
    exact List.getElem_mem _
  · intro h hm
    have hi : h.valueAt (tFY s) = (hFY h).valueAt s := by simp [Plane.valueAt,tFY,hFY]
    have hr : h.realAt ⟨p.x, -p.y, p.z⟩ = (hFY h).realAt p := by simp [Plane.realAt,hFY]
    rw [hi,hr]
    rcases planesFY h hm with h1 | h2
    · exact hp _ h1
    · exact (realize_neg _ _ _).mp (hp _ h2)
private def tFZ (p : Triple) : Triple := ⟨p.x, p.y, -p.z⟩
private def hFZ (h : Plane) : Plane := ⟨h.a, h.b, -h.c, h.rhs⟩
private theorem planesFZ : ∀ h ∈ planes, hFZ h ∈ planes ∨ (hFZ h).negate ∈ planes := by decide +kernel
private def ixFZ : List Nat := [732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
private theorem tableFZ : closedFaces.map tFZ = ixFZ.map (closedFaces[·]!) := by decide +kernel
private theorem boundFZ : ∀ i ∈ ixFZ, i < closedFaces.length := by decide +kernel
private theorem restoreFZ (p : R3) (hp : represented p) : represented ⟨p.x, p.y, -p.z⟩ := by
  obtain ⟨s,hs,hp⟩ := hp
  refine ⟨tFZ s,?_,?_⟩
  · have hm : tFZ s ∈ closedFaces.map tFZ := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [tableFZ] at hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    rw [← he, getElem!_pos closedFaces i (boundFZ _ hi)]
    exact List.getElem_mem _
  · intro h hm
    have hi : h.valueAt (tFZ s) = (hFZ h).valueAt s := by simp [Plane.valueAt,tFZ,hFZ]
    have hr : h.realAt ⟨p.x, p.y, -p.z⟩ = (hFZ h).realAt p := by simp [Plane.realAt,hFZ]
    rw [hi,hr]
    rcases planesFZ h hm with h1 | h2
    · exact hp _ h1
    · exact (realize_neg _ _ _).mp (hp _ h2)
private def tXY (p : Triple) : Triple := ⟨p.y, p.x, p.z⟩
private def hXY (h : Plane) : Plane := ⟨h.b, h.a, h.c, h.rhs⟩
private theorem planesXY : ∀ h ∈ planes, hXY h ∈ planes ∨ (hXY h).negate ∈ planes := by decide +kernel
private def ixXY : List Nat := [0, 5, 26, 31, 52, 1, 12, 13, 14, 9, 10, 11, 6, 7, 8, 27, 38, 39, 40, 35, 36, 37, 32, 33, 34, 53, 2, 15, 28, 41, 54, 3, 22, 23, 24, 19, 20, 21, 16, 17, 18, 29, 48, 49, 50, 45, 46, 47, 42, 43, 44, 55, 4, 25, 30, 51, 56, 57, 82, 135, 164, 80, 133, 162, 78, 131, 160, 213, 234, 283, 316, 228, 279, 310, 222, 275, 304, 357, 64, 101, 61, 98, 58, 89, 90, 91, 86, 87, 88, 83, 84, 85, 136, 137, 138, 165, 166, 167, 81, 134, 163, 79, 132, 161, 214, 235, 236, 237, 284, 285, 286, 317, 318, 319, 320, 321, 322, 323, 364, 229, 280, 311, 312, 313, 361, 223, 276, 305, 306, 307, 358, 65, 102, 62, 99, 59, 92, 93, 94, 139, 140, 141, 168, 169, 170, 215, 238, 287, 324, 325, 326, 365, 230, 281, 314, 362, 224, 277, 308, 359, 66, 103, 63, 100, 60, 95, 96, 97, 142, 143, 144, 181, 182, 183, 184, 185, 176, 177, 178, 179, 180, 171, 172, 173, 174, 175, 216, 245, 246, 247, 242, 243, 244, 239, 240, 241, 288, 327, 328, 329, 366, 231, 232, 233, 282, 315, 363, 225, 226, 227, 278, 309, 360, 67, 104, 145, 186, 217, 248, 289, 330, 367, 74, 125, 156, 207, 208, 209, 71, 119, 152, 201, 202, 203, 68, 105, 106, 107, 146, 193, 194, 195, 190, 191, 192, 187, 188, 189, 218, 259, 260, 261, 262, 263, 254, 255, 256, 257, 258, 249, 250, 251, 252, 253, 290, 291, 292, 337, 338, 339, 374, 334, 371, 331, 368, 75, 126, 157, 210, 72, 120, 153, 204, 69, 108, 109, 110, 147, 196, 219, 264, 265, 266, 293, 294, 295, 340, 341, 342, 375, 335, 372, 332, 369, 76, 127, 128, 129, 158, 211, 73, 121, 122, 123, 154, 205, 70, 111, 112, 113, 114, 115, 116, 117, 148, 149, 150, 197, 198, 199, 220, 273, 302, 355, 271, 300, 353, 267, 268, 269, 296, 297, 298, 349, 350, 351, 346, 347, 348, 343, 344, 345, 376, 336, 373, 333, 370, 77, 130, 159, 212, 124, 155, 206, 118, 151, 200, 221, 274, 303, 356, 272, 301, 354, 270, 299, 352, 377, 378, 383, 392, 397, 406, 379, 386, 385, 384, 393, 398, 399, 400, 407, 380, 387, 394, 401, 408, 381, 388, 389, 390, 395, 404, 403, 402, 409, 382, 391, 396, 405, 410, 411, 436, 489, 518, 434, 487, 516, 432, 485, 514, 567, 588, 637, 670, 582, 633, 664, 576, 629, 658, 711, 418, 455, 415, 452, 412, 443, 444, 445, 440, 441, 442, 437, 438, 439, 490, 491, 492, 519, 520, 521, 435, 488, 517, 433, 486, 515, 568, 589, 590, 591, 638, 639, 640, 671, 672, 673, 674, 675, 676, 677, 718, 583, 634, 665, 666, 667, 715, 577, 630, 659, 660, 661, 712, 419, 456, 416, 453, 413, 446, 447, 448, 493, 494, 495, 522, 523, 524, 569, 592, 641, 678, 679, 680, 719, 584, 635, 668, 716, 578, 631, 662, 713, 420, 457, 417, 454, 414, 449, 450, 451, 496, 497, 498, 535, 536, 537, 538, 539, 530, 531, 532, 533, 534, 525, 526, 527, 528, 529, 570, 599, 600, 601, 596, 597, 598, 593, 594, 595, 642, 681, 682, 683, 720, 585, 586, 587, 636, 669, 717, 579, 580, 581, 632, 663, 714, 421, 458, 499, 540, 571, 602, 643, 684, 721, 428, 479, 510, 561, 562, 563, 425, 473, 506, 555, 556, 557, 422, 459, 460, 461, 500, 547, 548, 549, 544, 545, 546, 541, 542, 543, 572, 613, 614, 615, 616, 617, 608, 609, 610, 611, 612, 603, 604, 605, 606, 607, 644, 645, 646, 691, 692, 693, 728, 688, 725, 685, 722, 429, 480, 511, 564, 426, 474, 507, 558, 423, 462, 463, 464, 501, 550, 573, 618, 619, 620, 647, 648, 649, 694, 695, 696, 729, 689, 726, 686, 723, 430, 481, 482, 483, 512, 565, 427, 475, 476, 477, 508, 559, 424, 465, 466, 467, 468, 469, 470, 471, 502, 503, 504, 551, 552, 553, 574, 627, 656, 709, 625, 654, 707, 621, 622, 623, 650, 651, 652, 703, 704, 705, 700, 701, 702, 697, 698, 699, 730, 690, 727, 687, 724, 431, 484, 513, 566, 478, 509, 560, 472, 505, 554, 575, 628, 657, 710, 626, 655, 708, 624, 653, 706, 731, 732, 737, 758, 763, 784, 733, 744, 745, 746, 741, 742, 743, 738, 739, 740, 759, 770, 771, 772, 767, 768, 769, 764, 765, 766, 785, 734, 747, 760, 773, 786, 735, 754, 755, 756, 751, 752, 753, 748, 749, 750, 761, 780, 781, 782, 777, 778, 779, 774, 775, 776, 787, 736, 757, 762, 783, 788]
private theorem tableXY : closedFaces.map tXY = ixXY.map (closedFaces[·]!) := by decide +kernel
private theorem boundXY : ∀ i ∈ ixXY, i < closedFaces.length := by decide +kernel
private theorem restoreXY (p : R3) (hp : represented p) : represented ⟨p.y, p.x, p.z⟩ := by
  obtain ⟨s,hs,hp⟩ := hp
  refine ⟨tXY s,?_,?_⟩
  · have hm : tXY s ∈ closedFaces.map tXY := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [tableXY] at hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    rw [← he, getElem!_pos closedFaces i (boundXY _ hi)]
    exact List.getElem_mem _
  · intro h hm
    have hi : h.valueAt (tXY s) = (hXY h).valueAt s := by simp [Plane.valueAt,tXY,hXY]; ring
    have hr : h.realAt ⟨p.y, p.x, p.z⟩ = (hXY h).realAt p := by simp [Plane.realAt,hXY]; ring
    rw [hi,hr]
    rcases planesXY h hm with h1 | h2
    · exact hp _ h1
    · exact (realize_neg _ _ _).mp (hp _ h2)
private def tYZ (p : Triple) : Triple := ⟨p.x, p.z, p.y⟩
private def hYZ (h : Plane) : Plane := ⟨h.a, h.c, h.b, h.rhs⟩
private theorem planesYZ : ∀ h ∈ planes, hYZ h ∈ planes ∨ (hYZ h).negate ∈ planes := by decide +kernel
private def ixYZ : List Nat := [0, 1, 2, 3, 4, 57, 58, 61, 64, 59, 62, 65, 60, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 378, 379, 380, 381, 382, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 425, 428, 423, 426, 429, 424, 427, 430, 431, 732, 733, 734, 735, 736, 5, 6, 9, 12, 7, 10, 13, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 176, 177, 178, 181, 182, 183, 174, 179, 184, 175, 180, 185, 186, 187, 190, 193, 188, 191, 194, 189, 192, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 98, 101, 92, 93, 94, 99, 102, 95, 96, 97, 100, 103, 104, 105, 108, 111, 106, 109, 112, 107, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 383, 384, 385, 386, 387, 388, 389, 390, 391, 436, 437, 440, 443, 446, 449, 434, 438, 441, 444, 447, 450, 432, 433, 435, 439, 442, 445, 448, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 473, 479, 462, 463, 464, 474, 480, 465, 466, 467, 475, 481, 468, 476, 482, 469, 477, 483, 484, 470, 478, 471, 472, 489, 490, 493, 496, 487, 491, 494, 497, 485, 486, 488, 492, 495, 498, 499, 500, 506, 510, 501, 507, 511, 502, 508, 512, 513, 503, 509, 504, 505, 518, 519, 522, 525, 530, 535, 516, 520, 523, 526, 531, 536, 514, 515, 517, 521, 524, 527, 528, 529, 532, 533, 534, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 555, 561, 548, 556, 562, 549, 557, 563, 550, 558, 564, 551, 559, 565, 566, 552, 560, 553, 554, 737, 738, 741, 744, 739, 742, 745, 740, 743, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 26, 27, 28, 29, 30, 213, 214, 215, 216, 217, 218, 219, 220, 221, 392, 393, 394, 395, 396, 567, 568, 569, 570, 571, 572, 573, 574, 575, 758, 759, 760, 761, 762, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 48, 43, 46, 49, 44, 47, 50, 51, 234, 235, 228, 236, 222, 223, 229, 237, 224, 230, 238, 225, 231, 239, 226, 232, 240, 227, 233, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 254, 255, 256, 259, 260, 261, 264, 267, 271, 273, 274, 252, 257, 262, 265, 268, 272, 253, 258, 263, 266, 269, 270, 283, 284, 279, 285, 275, 276, 280, 286, 277, 281, 287, 278, 282, 288, 289, 290, 293, 296, 300, 302, 303, 291, 294, 297, 301, 292, 295, 298, 299, 316, 317, 310, 318, 304, 305, 311, 319, 306, 312, 320, 307, 313, 321, 322, 323, 308, 314, 324, 325, 326, 309, 315, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 340, 343, 346, 349, 353, 355, 356, 338, 341, 344, 347, 350, 354, 339, 342, 345, 348, 351, 352, 397, 398, 399, 400, 401, 402, 403, 404, 405, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 678, 681, 676, 679, 682, 677, 680, 683, 684, 685, 688, 691, 692, 693, 686, 689, 694, 695, 696, 687, 690, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 596, 599, 594, 597, 600, 595, 598, 601, 602, 603, 608, 613, 604, 609, 614, 605, 606, 607, 610, 611, 612, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 777, 780, 775, 778, 781, 776, 779, 782, 783, 52, 53, 54, 55, 56, 357, 358, 361, 364, 359, 362, 365, 360, 363, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 406, 407, 408, 409, 410, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 725, 728, 723, 726, 729, 724, 727, 730, 731, 784, 785, 786, 787, 788]
private theorem tableYZ : closedFaces.map tYZ = ixYZ.map (closedFaces[·]!) := by decide +kernel
private theorem boundYZ : ∀ i ∈ ixYZ, i < closedFaces.length := by decide +kernel
private theorem restoreYZ (p : R3) (hp : represented p) : represented ⟨p.x, p.z, p.y⟩ := by
  obtain ⟨s,hs,hp⟩ := hp
  refine ⟨tYZ s,?_,?_⟩
  · have hm : tYZ s ∈ closedFaces.map tYZ := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [tableYZ] at hm
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
    rw [← he, getElem!_pos closedFaces i (boundYZ _ hi)]
    exact List.getElem_mem _
  · intro h hm
    have hi : h.valueAt (tYZ s) = (hYZ h).valueAt s := by simp [Plane.valueAt,tYZ,hYZ]; ring
    have hr : h.realAt ⟨p.x, p.z, p.y⟩ = (hYZ h).realAt p := by simp [Plane.realAt,hYZ]; ring
    rw [hi,hr]
    rcases planesYZ h hm with h1 | h2
    · exact hp _ h1
    · exact (realize_neg _ _ _).mp (hp _ h2)
private theorem positive_octant (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (bx : x ≤ 72) (by' : y ≤ 72) (bz : z ≤ 72) :
    represented ⟨x,y,z⟩ := by
  rcases le_total y x with h | h
  · rcases le_total z y with h1 | h1
    ·
      exact (chamber_complete x y z (by linarith) (by linarith) (by linarith) (by linarith))
    · rcases le_total z x with h2 | h2
      ·
        exact (restoreYZ _ (chamber_complete x z y (by linarith) (by linarith) (by linarith) (by linarith)))
      ·
        exact (restoreYZ _ (restoreXY _ (chamber_complete z x y (by linarith) (by linarith) (by linarith) (by linarith))))
  · rcases le_total z x with h1 | h1
    ·
      exact (restoreXY _ (chamber_complete y x z (by linarith) (by linarith) (by linarith) (by linarith)))
    · rcases le_total z y with h2 | h2
      ·
        exact (restoreXY _ (restoreYZ _ (chamber_complete y z x (by linarith) (by linarith) (by linarith) (by linarith))))
      ·
        exact (restoreYZ _ (restoreXY _ (restoreYZ _ (chamber_complete z y x (by linarith) (by linarith) (by linarith) (by linarith)))))
theorem closed_cube_face_coverage (x y z : ℝ) (hx : |x| ≤ 72) (hy : |y| ≤ 72) (hz : |z| ≤ 72) :
    represented ⟨x,y,z⟩ := by
  have hp := positive_octant |x| |y| |z| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hx hy hz
  have hp : represented ⟨x, |y|, |z|⟩ := by
    by_cases h : 0 ≤ x
    · simpa [abs_of_nonneg h] using hp
    · simpa [abs_of_neg (lt_of_not_ge h)] using restoreFX _ hp
  have hp : represented ⟨x, y, |z|⟩ := by
    by_cases h : 0 ≤ y
    · simpa [abs_of_nonneg h] using hp
    · simpa [abs_of_neg (lt_of_not_ge h)] using restoreFY _ hp
  have hp : represented ⟨x, y, z⟩ := by
    by_cases h : 0 ≤ z
    · simpa [abs_of_nonneg h] using hp
    · simpa [abs_of_neg (lt_of_not_ge h)] using restoreFZ _ hp
  exact hp

def levelPlane (a : Z8) (level : ℤ) : Plane :=
  ⟨a.a1-a.a2,a.a3-a.a4,a.a5-a.a6,
    288*level - 36*dotI a ⟨1,1,1,1,1,1,1,-7⟩⟩
def Plane.unitNormal (h : Plane) : Plane :=
  let g := if h.a ≠ 0 then h.a else if h.b ≠ 0 then h.b else h.c
  ⟨h.a/g,h.b/g,h.c/g,h.rhs/g⟩
def internalPlanes :=
  (((positive.flatMap (fun a => ([-1,0,1] : List ℤ).map (levelPlane a))).filter
    (fun h => h.rhs.natAbs < 72*(h.a.natAbs+h.b.natAbs+h.c.natAbs))).map Plane.unitNormal).eraseDups
def boxPlanes : List Plane :=
  [⟨1,0,0,-72⟩,⟨1,0,0,72⟩,⟨0,1,0,-72⟩,⟨0,1,0,72⟩,⟨0,0,1,-72⟩,⟨0,0,1,72⟩]
theorem arrangement_from_roots : internalPlanes.length = 21 ∧ (boxPlanes++internalPlanes).Perm planes ∧
    ∀ a ∈ positive, ∀ l ∈ ([-1,0,1] : List ℤ),
      let h := levelPlane a l
      let g := if h.a ≠ 0 then h.a else if h.b ≠ 0 then h.b else h.c
      g ≠ 0 → h = ⟨g*h.unitNormal.a,g*h.unitNormal.b,g*h.unitNormal.c,g*h.unitNormal.rhs⟩ := by
  decide +kernel
theorem root_level_identity (a : Z8) (l : ℤ) (p : R3) :
    (levelPlane a l).realAt p =
    288 * (dotK (fun i => (a.atFin i : ℝ)/2)
      (fun i => grade i + shift (p.x/144) (p.y/144) (p.z/144) i) - l) := by
  simp [levelPlane,Plane.realAt,dotI,dotK,grade,shift,Z8.atFin]
  ring
private theorem neg_of_side (i : ℤ) (v : ℝ) (h : side i v) (hv : v < 0) : i < 0 := by
  unfold side at h
  split at h
  · assumption
  · split at h <;> linarith
private theorem pos_of_side (i : ℤ) (v : ℝ) (h : side i v) (hv : 0 < v) : 0 < i := by
  unfold side at h
  split at h
  · linarith
  · split at h
    · linarith
    · omega
theorem open_cube_face_coverage (x y z : ℝ) (hx : |x| < 1/2) (hy : |y| < 1/2) (hz : |z| < 1/2) :
    ∃ s ∈ openFaces, realizes s ⟨144*x,144*y,144*z⟩ := by
  have bounds (v : ℝ) (h : |v| < 1/2) : |144*v| ≤ 72 := by rw [abs_mul]; norm_num; linarith
  obtain ⟨s,hs,hr⟩ := closed_cube_face_coverage _ _ _ (bounds _ hx) (bounds _ hy) (bounds _ hz)
  refine ⟨s,List.mem_filter.mpr ⟨hs,?_⟩,hr⟩
  have axis (k : ℤ) (h1 : -72 < k) (h2 : k < 72) : k.natAbs < 72 := by omega

  have xlo := pos_of_side _ _ (hr (⟨1, 0, 0, -72⟩ : Plane) (by decide +kernel)) (by simp [Plane.realAt]; have := (abs_lt.mp hx); linarith)
  have xhi := neg_of_side _ _ (hr (⟨1, 0, 0, 72⟩ : Plane) (by decide +kernel)) (by simp [Plane.realAt]; have := (abs_lt.mp hx); linarith)
  have ylo := pos_of_side _ _ (hr (⟨0, 1, 0, -72⟩ : Plane) (by decide +kernel)) (by simp [Plane.realAt]; have := (abs_lt.mp hy); linarith)
  have yhi := neg_of_side _ _ (hr (⟨0, 1, 0, 72⟩ : Plane) (by decide +kernel)) (by simp [Plane.realAt]; have := (abs_lt.mp hy); linarith)
  have zlo := pos_of_side _ _ (hr (⟨0, 0, 1, -72⟩ : Plane) (by decide +kernel)) (by simp [Plane.realAt]; have := (abs_lt.mp hz); linarith)
  have zhi := neg_of_side _ _ (hr (⟨0, 0, 1, 72⟩ : Plane) (by decide +kernel)) (by simp [Plane.realAt]; have := (abs_lt.mp hz); linarith)
  simp [Plane.valueAt] at xlo xhi ylo yhi zlo zhi
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨axis _ (by omega) (by omega),axis _ (by omega) (by omega)⟩,axis _ (by omega) (by omega)⟩
def canonicalStatement (u : Packet) : Prop :=
  ∀ b ∈ u.blocks, eligible u.angles b.cert.face ∧ excluded u.factor b.cert ∧
    let d := componentDom u.factor (param b.cert.dom)
    d ∈ rootSpan u.factor ∧ weyl u.factor.word d = -d ∧
    quadForm (long u.factor.word d) (coords b.cert.v) < 0 ∧
    ¬ ∀ v, 0 ≤ quadForm (long u.factor.word d) v
private theorem canonical_of_valid (u : Packet)
    (hw : u.factor.word ⊆ u.factor.simple)
    (hv : ∀ b ∈ u.blocks, liftsValid u.angles b ∧ accepted u.factor b.cert) : canonicalStatement u := by
  intro b h
  obtain ⟨hl,ha⟩ := hv b h
  have he := accepted_excludes _ _ ha
  obtain ⟨hm,ho,_,_,_,hq,hps⟩ := component_opposition _ _ hw he
  exact ⟨hl.1,he,hm,ho,hq,hps⟩

theorem canonical_face_witnesses : ∀ e ∈ packets, canonicalStatement e := by
  intro e he
  simp only [packets, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact canonical_of_valid _ (by decide +kernel) valid4
  exact canonical_of_valid _ (by decide +kernel) valid5
  exact canonical_of_valid _ (by decide +kernel) valid7
  exact canonical_of_valid _ (by decide +kernel) valid8
  exact canonical_of_valid _ (by decide +kernel) valid9
  exact canonical_of_valid _ (by decide +kernel) valid12
  exact canonical_of_valid _ (by decide +kernel) valid13
  exact canonical_of_valid _ (by decide +kernel) valid14
  exact canonical_of_valid _ (by decide +kernel) valid15
  exact canonical_of_valid _ (by decide +kernel) valid16
  exact canonical_of_valid _ (by decide +kernel) valid18
  exact canonical_of_valid _ (by decide +kernel) valid19
theorem distinct_canonical_faces : ∀ e ∈ packets, (e.blocks.map (fun b => angularSignature e.angles b.cert.face)).Nodup := by
  intro e he
  simp only [packets, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
  exact by decide +kernel
theorem isolated_exclusion (o : Angles) (ho : o ∈ isolatedAngles) (x y z : ℝ) :
    (gradeTwo.filter (central o)).length = 1 ∧ r56 ∈ centralPos o ∧
    (∀ a ∈ centralPos o, a = r56 ∨ dotI r56 a = 0) ∧
    let c := dotK γ (fun i => (grade : V ℝ) i + shift x y z i)
    c = 2 ∧ quadForm (rankOne γ c) γ = -2/3 ∧ ¬ ∀ v, 0 ≤ quadForm (rankOne γ c) v := by
  obtain ⟨hc,hr,hi⟩ := isolated_orbits.2 o ho
  obtain ⟨h,hq,hn⟩ := isolated_all_real_shifts x y z
  refine ⟨hc,hr,hi,h,?_,?_⟩
  · simpa only [h] using hq
  · rw [h]
    intro hp
    have hx := hp γ
    linarith
theorem closed_table_in_cube : ∀ t ∈ closedFaces, t.x.natAbs ≤ 72 ∧ t.y.natAbs ≤ 72 ∧ t.z.natAbs ≤ 72 := by
  decide +kernel


/-- Simultaneous Weyl conjugation also preserves the quadratic value in the
transported basis. This holds for arbitrary rational parameters and words. -/
private theorem dot_add (a u v : V ℚ) : dotK a (u+v) = dotK a u + dotK a v := by
  change dotK a (fun i => u i + v i) = _
  simpa using dot_scalars a u v 1 1
private theorem dot_smul (a u : V ℚ) (k : ℚ) : dotK a (k • u) = k * dotK a u := by
  simp [dotK]
  ring
private def reflectionMap (a : V ℚ) : V ℚ →ₗ[ℚ] V ℚ where
  toFun := reflect a
  map_add' := by intro x y; ext i; simp [reflect,dot_add]; ring
  map_smul' := by intro k x; ext i; simp [reflect,dot_smul]; ring
private theorem isometricReflection (a : V ℚ) (ha : dotK a a = 2) (u v : V ℚ) :
    dotK (reflect a u) (reflect a v) = dotK u v := by
  have h (v : V ℚ) : reflect a v = fun i => 1 * v i + -(dotK a v) * a i := by
    ext i
    simp [reflect,sub_eq_add_neg]
  rw [h v,dot_scalars,dot_swap (reflect a u) v,dot_swap (reflect a u) a,h u,
    dot_scalars,dot_scalars,ha,dot_swap v u,dot_swap v a]
  ring
private def weylLinear : List Z8 → V ℚ →ₗ[ℚ] V ℚ
  | [] => LinearMap.id
  | a::w => (weylLinear w).comp (reflectionMap (root a))
private theorem weylLinear_apply (w : List Z8) (x : V ℚ) : weylLinear w x = weyl w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _
private theorem weyl_isometry (w : List Z8) (hw : w ⊆ positive) (x y : V ℚ) :
    dotK (weyl w x) (weyl w y) = dotK x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp hw
    rw [weyl,weyl,ih hw]
    exact isometricReflection _ (positive_roots_certificate.2.2.2.2.2.1 a ha) _ _

def rationalLong : List (V ℚ) → V ℚ → V ℚ → V ℚ
  | [], _, x => x
  | a::as, p, x => rationalLong as (reflect a p) (rankOne a (dotK a p) x)
private theorem long_from_roots (w : List Z8) (p v : V ℚ) :
    rationalLong (w.map root) p v = long w p v := by
  induction w generalizing p v with
  | nil => rfl
  | cons a w ih => exact ih _ _
private theorem transport_product (U : V ℚ →ₗ[ℚ] V ℚ)
    (hu : ∀ x y, dotK (U x) (U y) = dotK x y) (w : List (V ℚ)) (p v : V ℚ) :
    rationalLong (w.map U) (U p) (U v) = U (rationalLong w p v) := by
  have hr (a x : V ℚ) : reflect (U a) (U x) = U (reflect a x) := by
    change U x - dotK (U a) (U x) • U a = U (x - dotK a x • a)
    rw [hu,map_sub,map_smul]
  have hm (a x : V ℚ) (c : ℚ) : rankOne (U a) c (U x) = U (rankOne a c x) := by
    have form (a x : V ℚ) : rankOne a c x = (1+c)⁻¹ • (x + c • reflect a x) := by
      ext i
      simp [rankOne,div_eq_inv_mul]
    rw [form,form,map_smul,map_add,map_smul,hr]
  induction w generalizing p v with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,rationalLong,hr,hu,hm,ih]
theorem weyl_conjugation_preserves_quad (g w : List Z8) (hg : g ⊆ positive) (p v : V ℚ) :
    quadForm (rationalLong ((w.map root).map (weyl g)) (weyl g p)) (weyl g v) =
      quadForm (long w p) v := by
  have hu (x y : V ℚ) : dotK (weylLinear g x) (weylLinear g y) = dotK x y := by
    simpa only [weylLinear_apply] using weyl_isometry g hg x y
  have h := transport_product (weylLinear g) hu (w.map root) p v
  have he : (weylLinear g : V ℚ → V ℚ) = weyl g := funext (weylLinear_apply g)
  simp only [he,long_from_roots] at h
  unfold quadForm
  rw [h,weyl_isometry g hg]
theorem root_vectors_distinct : (positive.map root).Nodup := by
  have inj : Function.Injective root := by
    intro x y h
    have hc (i : Fin 8) : x.atFin i = y.atFin i := by
      have hh : (x.atFin i : ℚ)/2 = (y.atFin i : ℚ)/2 := congrFun h i
      exact_mod_cast (div_left_inj' (by decide : (2 : ℚ) ≠ 0)).mp hh
    have recon (z : Z8) : Z8.ofFn z.atFin = z := by cases z; rfl
    simpa only [recon] using congrArg Z8.ofFn (funext hc)
  exact positive_roots_certificate.2.1.map inj


private def rootCombination : List Z8 → List ℤ → Z8
  | a::as, k::ks => combine k a 1 (rootCombination as ks)
  | [], _ => ⟨0,0,0,0,0,0,0,0⟩
  | _::_, [] => ⟨0,0,0,0,0,0,0,0⟩
private theorem combination_mem (f : Factor) (rs : List Z8) (hr : rs ⊆ f.simple) (cs : List ℤ) :
    coords (rootCombination rs cs) ∈ rootSpan f := by
  have hz : coords ⟨0,0,0,0,0,0,0,0⟩ = 0 := by funext i; fin_cases i <;> rfl
  induction rs generalizing cs with
  | nil => rw [rootCombination,hz]; exact (rootSpan f).zero_mem
  | cons a rs ih =>
    cases cs with
    | nil => rw [rootCombination,hz]; exact (rootSpan f).zero_mem
    | cons c cs =>
      obtain ⟨ha,hs⟩ := List.cons_subset.mp hr
      have he : coords (rootCombination (a::rs) (c::cs)) =
          (2*(c:ℚ)) • root a + coords (rootCombination rs cs) := by
        funext i
        simp [rootCombination,coords_combine,root]
        ring
      rw [he]
      exact (rootSpan f).add_mem ((rootSpan f).smul_mem _ (Submodule.subset_span ⟨a,ha,rfl⟩)) (ih hs cs)
def inReflectionSpace (u : Packet) : Prop := ∀ b ∈ u.blocks,
    coords b.cert.v ∈ rootSpan u.factor ∧
    quadForm (long u.factor.word (componentDom u.factor (param b.cert.dom))) (coords b.cert.v) < 0
private theorem inReflectionSpace_of (u : Packet) (h : canonicalStatement u)
    (hk : ∀ b ∈ u.blocks, rootCombination u.factor.simple b.cert.coefficients = b.cert.v) :
    inReflectionSpace u := by
  intro b hb
  refine ⟨?_,(h b hb).2.2.2.2.1⟩
  rw [← hk b hb]
  exact combination_mem u.factor _ (fun _ h => h) _

private theorem reflectionSpace4 : inReflectionSpace packet4 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace5 : inReflectionSpace packet5 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace7 : inReflectionSpace packet7 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace8 : inReflectionSpace packet8 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace9 : inReflectionSpace packet9 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace12 : inReflectionSpace packet12 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace13 : inReflectionSpace packet13 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace14 : inReflectionSpace packet14 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace15 : inReflectionSpace packet15 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace16 : inReflectionSpace packet16 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace18 : inReflectionSpace packet18 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
private theorem reflectionSpace19 : inReflectionSpace packet19 := inReflectionSpace_of _ (canonical_face_witnesses _ (by simp [packets])) (by decide +kernel)
theorem reflection_space_witnesses : ∀ e ∈ packets, inReflectionSpace e := by
  intro e he
  simp only [packets, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact reflectionSpace4
  exact reflectionSpace5
  exact reflectionSpace7
  exact reflectionSpace8
  exact reflectionSpace9
  exact reflectionSpace12
  exact reflectionSpace13
  exact reflectionSpace14
  exact reflectionSpace15
  exact reflectionSpace16
  exact reflectionSpace18
  exact reflectionSpace19
theorem gamma_coordinates : root r56 = (γ : V ℚ) := by
  exact funext (by decide +kernel : ∀ i : Fin 8, root r56 i = γ i)
end DleenMath.E7Unitarity
