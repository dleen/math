import Langlands.DyadicSpinAcceptability.Engine

/-! The explicit polynomials of §4, and the hypotheses used in §§2–3. -/

namespace DyadicSpinAcceptability.Polynomial
open scoped BigOperators

/-- Coefficients of the primitive integer multiple of the norm polynomial, in ascending order. -/
def primitiveCoeffs : List ℤ :=
  [385935897, 1092267144, 8766148176, 22054190436, 43478902356, 39395674488,
   35815756162, 6197247936, -9646540020, -12501840800, -11806698732, -4789082784,
   -217726789, 410187792, 499048116, 442842928, 127190736, 30531024, 59299418, 21296112,
   12324540, 2825908, 1481544, 0, 130321]

theorem primitive_content : (primitiveCoeffs.map Int.natAbs).foldl Nat.gcd 0 = 1 := by
  decide +kernel

variable {R : Type*} [Field R] [CharZero R]

def tetrahedralQuartic (z X : R) : R :=
  X^4 + (126 + 144*z)/19 * X^2 - 8*X + (-75 + 240*z)/361

def normQuartic (t b c X : R) : R := (X-t)^4 - 2*(b+c)*(X-t)^2 + (b-c)^2

def quadraticTwist (X : R) : R := X^2 + 2

def primitiveEval (X : R) : R :=
  primitiveCoeffs.foldr (fun (a : ℤ) p => (a : R) + X*p) 0

def witnessEval (X : R) : R := primitiveEval X / 130321

noncomputable def q2Primitive : _root_.Polynomial ℚ_[2] :=
  primitiveCoeffs.foldr (fun (a : ℤ) p => _root_.Polynomial.C (a : ℚ_[2]) + _root_.Polynomial.X*p) 0

noncomputable def q2Witness : _root_.Polynomial ℚ_[2] :=
  q2Primitive * _root_.Polynomial.C (130321 : ℚ_[2])⁻¹

noncomputable def q2Twist : _root_.Polynomial ℚ_[2] :=
  _root_.Polynomial.X^2 + _root_.Polynomial.C 2

theorem q2_primitive_eval (x : ℚ_[2]) : q2Primitive.eval x = primitiveEval x := by
  unfold q2Primitive primitiveEval
  induction primitiveCoeffs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, ih]

theorem q2_witness_eval (x : ℚ_[2]) : q2Witness.eval x = witnessEval x := by
  simp [q2Witness, witnessEval, q2_primitive_eval, div_eq_mul_inv]

omit [CharZero R] in
/-- The squareclass of the twisting quadratic is −2. -/
theorem twist_root (u : R) : quadraticTwist u = 0 ↔ u^2 = -2 := by
  unfold quadraticTwist
  constructor <;> intro h <;> linear_combination h

theorem twist_discriminant : (0 : ℤ)^2 - 4*1*2 = -8 := by norm_num

theorem unramified_quadratic_discriminant : (1 : ℤ)^2 - 4*1*1 = -3 := by norm_num

theorem twist_hilbert_norm : (1 : ℤ)^2 - 3 * 1^2 = -2 := by norm_num

omit [CharZero R] in
theorem quadratic_unramified_root (z : R) (h : z^2 + z + 1 = 0) :
    (2*z + 1)^2 = -3 := by linear_combination 4*h

omit [CharZero R] in
theorem cyclotomic_ninth_root (t : R) (h : t^6 + t^3 + 1 = 0) : t^9 = 1 := by
  linear_combination (t^3 - 1)*h

omit [CharZero R] in
theorem shift_quartic_factor (t s₀ s₁ X : R) :
    normQuartic t (s₀^2) (s₁^2) X =
      (X-t-s₀-s₁)*(X-t-s₀+s₁)*(X-t+s₀-s₁)*(X-t+s₀+s₁) := by
  unfold normQuartic
  ring

omit [CharZero R] in
theorem even_sign_quartic_factor (a b c X : R) (h : a*b*c = 1) :
    X^4 - 2*(a^2+b^2+c^2)*X^2 - 8*X +
      (a^2+b^2+c^2)^2 - 4*(a^2*b^2+b^2*c^2+c^2*a^2) =
      (X-a-b-c)*(X-a+b+c)*(X+a-b+c)*(X+a+b-c) := by
  linear_combination 8*X*h

/-- Numerator of the inverse of 1+2s in the paper's formula. -/
def inverseNumerator (s z : R) : R := (1-2*s+4*s^2)*(1+8*z^2)

omit [CharZero R] in
theorem inverse_denominator (s z : R) (hs : s^3 = z) (hz : z^2 + z + 1 = 0) :
    (1+2*s) * inverseNumerator s z = 57 := by
  unfold inverseNumerator
  calc
    _ = (1+8*s^3)*(1+8*z^2) := by ring
    _ = 57 := by rw [hs]; linear_combination (64*z-56)*hz

def kummerRatio (t : R) (j : ℕ) : R :=
  (1+2*t^j)*inverseNumerator (t^(4*j % 9)) (t^(3*j % 9)) / 57

/-- The norm factors use the six substitutions on a primitive ninth root. -/
def normFactors (t X : R) : List R :=
  [1, 2, 4, 5, 7, 8].map fun j =>
    normQuartic (t^j) (kummerRatio t j) (kummerRatio t (4*j % 9)) X

/-! ### Exact computation in the six-dimensional rational power basis -/

private abbrev Coeff := Fin 6 → ℚ
private def scalar (q : ℚ) : Coeff := fun i => if i = 0 then q else 0

private def reducePower (n : ℕ) : Coeff := fun k =>
  if n % 9 < 6 then (if (k : ℕ) = n % 9 then 1 else 0)
  else if (k : ℕ) + 6 = n % 9 ∨ (k : ℕ) + 3 = n % 9 then -1 else 0

private def cmul (a b : Coeff) : Coeff := fun k =>
  ∑ i : Fin 6, ∑ j : Fin 6, (a i * b j) * reducePower (i.val+j.val) k

private def ceval (t : R) (a : Coeff) : R := ∑ k : Fin 6, (a k : R) * t^k.val

omit [CharZero R] in
private theorem ceval_scalar (t : R) (q : ℚ) :
    ceval t (scalar q) = (q : R) := by simp [ceval, scalar, apply_ite]

private theorem ceval_add (t : R) (a b : Coeff) :
    ceval t (a+b) = ceval t a + ceval t b := by
  simp [ceval, add_mul, Finset.sum_add_distrib]

omit [CharZero R] in
private theorem ceval_reduce (t : R) (ht : t^6 + t^3 + 1 = 0) (n : ℕ) :
    ceval t (reducePower n) = t^n := by
  have h9 := cyclotomic_ninth_root t ht
  have hmod : t^(n % 9) = t^n := by
    conv_rhs => rw [← Nat.mod_add_div n 9, pow_add, pow_mul, h9, one_pow, mul_one]
  rw [← hmod]
  have hb : n % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases hn : n % 9 <;>
    norm_num [ceval, reducePower, hn, Fin.sum_univ_succ] <;>
    first | linear_combination -ht | linear_combination -t*ht |
      linear_combination -t^2*ht

private theorem ceval_mul (t : R) (ht : t^6 + t^3 + 1 = 0) (a b : Coeff) :
    ceval t (cmul a b) = ceval t a * ceval t b := by
  simp only [ceval, cmul, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ k : Fin 6, ((reducePower (i.val+j.val) k : ℚ) : R) * t^k.val) =
    t^(i.val+j.val) from ceval_reduce t ht _]
  rw [pow_add]
  ring

private def cscale (q : ℚ) (a : Coeff) : Coeff := fun i => q * a i

private theorem ceval_scale (t : R) (q : ℚ) (a : Coeff) :
    ceval t (cscale q a) = (q : R) * ceval t a := by
  simp [ceval, cscale, mul_assoc, Finset.mul_sum]

private def cu (j : ℕ) : Coeff := scalar 1 + cscale 2 (reducePower j)
private def cb (j : ℕ) : Coeff :=
  cscale (1/57) <| cmul (cu j) <|
    cmul (scalar 1 + cscale (-2) (reducePower (4*j % 9)) +
      cscale 4 (reducePower (2*(4*j % 9))))
      (scalar 1 + cscale 8 (reducePower (2*(3*j % 9))))

private theorem ceval_b (t : R) (ht : t^6+t^3+1 = 0) (j : ℕ) :
    ceval t (cb j) = kummerRatio t j := by
  simp [cb, cu, ceval_scale, ceval_mul t ht, ceval_add, ceval_scalar, ceval_reduce t ht,
    kummerRatio, inverseNumerator, pow_mul]
  ring

private def psum : List Coeff → List Coeff → List Coeff
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: psum as bs

private def pmul (a b : List Coeff) : List Coeff :=
  a.foldr (fun c p => psum (b.map (cmul c)) (0::p)) []

private def peval (t X : R) (a : List Coeff) : R :=
  a.foldr (fun c p => ceval t c + X*p) 0

omit [CharZero R] in
private theorem ceval_zero (t : R) : ceval t 0 = 0 := by simp [ceval]

private theorem peval_sum (t X : R) (a b : List Coeff) :
    peval t X (psum a b) = peval t X a + peval t X b := by
  induction a generalizing b with
  | nil => simp [psum, peval]
  | cons a as ih =>
    cases b with
    | nil => simp [psum, peval]
    | cons b bs =>
      change ceval t (a+b) + X * peval t X (psum as bs) =
        (ceval t a + X * peval t X as) + (ceval t b + X * peval t X bs)
      rw [ceval_add, ih]
      ring

private theorem peval_mul (t X : R) (ht : t^6+t^3+1 = 0) (a b : List Coeff) :
    peval t X (pmul a b) = peval t X a * peval t X b := by
  have hs (c : Coeff) (p : List Coeff) :
      peval t X (p.map (cmul c)) = ceval t c * peval t X p := by
    induction p with
    | nil => simp [peval]
    | cons a as ih =>
      change ceval t (cmul c a) + X * peval t X (as.map (cmul c)) =
        ceval t c * (ceval t a + X * peval t X as)
      rw [ceval_mul t ht, ih]
      ring
  induction a with
  | nil => simp [pmul, peval]
  | cons a as ih =>
    change peval t X (psum (b.map (cmul a)) (0::pmul as b)) =
      (ceval t a + X * peval t X as) * peval t X b
    rw [peval_sum, hs]
    change _ + (ceval t 0 + X * peval t X (pmul as b)) = _
    rw [ceval_zero, ih]
    ring

private def normFactor (j : ℕ) : List Coeff :=
  let s := [-reducePower j, scalar 1]
  let s₂ := pmul s s
  let b := cb j
  let c := cb (4*j % 9)
  psum (psum (pmul s₂ s₂) (pmul [cscale (-2) (b+c)] s₂)) [cmul (b-c) (b-c)]

private theorem peval_factor (t X : R) (ht : t^6+t^3+1 = 0) (j : ℕ) :
    peval t X (normFactor j) = normQuartic (t^j) (kummerRatio t j)
      (kummerRatio t (4*j % 9)) X := by
  have hneg (a : Coeff) : ceval t (-a) = -ceval t a := by simp [ceval, ← Finset.sum_neg_distrib]
  have hsub (a b : Coeff) : ceval t (a-b) = ceval t a - ceval t b := by
    simp [sub_eq_add_neg, ceval_add, hneg]
  simp only [normFactor, peval_sum, peval_mul t X ht]
  simp [peval, hneg, hsub, ceval_scalar, ceval_reduce t ht, ceval_mul t ht, ceval_scale,
    ceval_add, ceval_b t ht, normQuartic]
  ring

private def normCoeffs : List Coeff :=
  [1, 2, 4, 5, 7, 8].foldr (fun j p => pmul (normFactor j) p) [scalar 1]

private def expectedNormCoeffs : List Coeff :=
  primitiveCoeffs.map fun a => scalar ((a : ℚ)/130321)

/-- A literal in the basis 1, t, …, t⁵. -/
private def coeff (xs : List ℚ) : Coeff := fun i => xs.getD i.val 0

private theorem checkCoeffs {a b : List Coeff} (h : a.map List.ofFn = b.map List.ofFn) :
    a = b := List.map_injective_iff.mpr List.ofFn_injective h

private def factor1 : List Coeff :=
  [coeff [(-620/361), (520/361), (1848/361), (540/361), (1585/361), (1884/361)],
   coeff [(-80/19), (-168/19), (-16/19), (-124/19), (-192/19), (-40/19)],
   coeff [(84/19), (8/19), (98/19), (96/19), (20/19), (-40/19)],
   coeff [0, -4, 0, 0, 0, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem factor1_eq : normFactor 1 = factor1 :=
  checkCoeffs (by decide +kernel)

private def factor2 : List Coeff :=
  [coeff [(-1160/361), (1884/361), (-1065/361), (-540/361), (1848/361), (-1585/361)],
   coeff [(44/19), (-40/19), (24/19), (124/19), (-16/19), (192/19)],
   coeff [(-12/19), (-40/19), (-12/19), (-96/19), (98/19), (-20/19)],
   coeff [0, 0, -4, 0, 0, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem factor2_eq : normFactor 2 = factor2 :=
  checkCoeffs (by decide +kernel)

private def factor4 : List Coeff :=
  [coeff [(-620/361), (-1585/361), (36/361), (540/361), (-1065/361), (-1848/361)],
   coeff [(-80/19), (192/19), (-24/19), (-124/19), (24/19), (16/19)],
   coeff [(84/19), (-20/19), (-138/19), (96/19), (-12/19), (-98/19)],
   coeff [0, 0, 0, 0, -4, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem factor4_eq : normFactor 4 = factor4 :=
  checkCoeffs (by decide +kernel)

private def factor5 : List Coeff :=
  [coeff [(-1160/361), (-36/361), (1585/361), (-540/361), (-1884/361), (520/361)],
   coeff [(44/19), (24/19), (-192/19), (124/19), (40/19), (-168/19)],
   coeff [(-12/19), (138/19), (20/19), (-96/19), (40/19), (8/19)],
   coeff [0, 0, 0, 0, 0, -4],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem factor5_eq : normFactor 5 = factor5 :=
  checkCoeffs (by decide +kernel)

private def factor7 : List Coeff :=
  [coeff [(-620/361), (1065/361), (-1884/361), (540/361), (-520/361), (-36/361)],
   coeff [(-80/19), (-24/19), (40/19), (-124/19), (168/19), (24/19)],
   coeff [(84/19), (12/19), (40/19), (96/19), (-8/19), (138/19)],
   coeff [0, 4, 0, 0, 4, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem factor7_eq : normFactor 7 = factor7 :=
  checkCoeffs (by decide +kernel)

private def factor8 : List Coeff :=
  [coeff [(-1160/361), (-1848/361), (-520/361), (-540/361), (36/361), (1065/361)],
   coeff [(44/19), (16/19), (168/19), (124/19), (-24/19), (-24/19)],
   coeff [(-12/19), (-98/19), (-8/19), (-96/19), (-138/19), (12/19)],
   coeff [0, 0, 4, 0, 0, 4],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem factor8_eq : normFactor 8 = factor8 :=
  checkCoeffs (by decide +kernel)

/- Partial products are in reverse substitution order, so each certificate
   checks one quartic times the preceding partial product. -/
private def partial8 : List Coeff :=
  [coeff [(-1160/361), (-1848/361), (-520/361), (-540/361), (36/361), (1065/361)],
   coeff [(44/19), (16/19), (168/19), (124/19), (-24/19), (-24/19)],
   coeff [(-12/19), (-98/19), (-8/19), (-96/19), (-138/19), (12/19)],
   coeff [0, 0, 4, 0, 0, 4],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem partial8_eq : pmul factor8 [scalar 1] = partial8 :=
  checkCoeffs (by decide +kernel)

private def partial7 : List Coeff :=
  [coeff [(-2625/361), (4320/361), (-100/361), (4223/361), (4640/361), (1500/361)],
   coeff [(18360/361), (18020/361), (708/361), (16392/361), (-2996/361), (-21108/361)],
   coeff [(-22816/361), (-24862/361), (-1562/19), (-28872/361), (-24880/361), (-20106/361)],
   coeff [(-15860/361), (-8168/361), (18376/361), (6636/361), (5840/361), (9584/361)],
   coeff [(-4820/361), (-3519/361), (12644/361), (204/19), (-8236/361), (1029/361)],
   coeff [(-52/19), (168/19), (320/19), (-16/19), -24, (-56/19)],
   coeff [(-232/19), (-86/19), (32/19), -16, (-146/19), (150/19)],
   coeff [0, 4, 4, 0, 4, 4],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem partial7_eq : pmul factor7 partial8 = partial7 :=
  checkCoeffs (by decide +kernel)

private def partial5 : List Coeff :=
  [coeff [(-4822980/130321), (3999532/130321), (3155655/130321), (-4085160/130321), (5056004/130321), (2692335/130321)],
   coeff [(26009268/130321), (18450388/130321), (19945712/130321), (6110756/130321), (27403024/130321), (6033384/130321)],
   coeff [(61341508/130321), (6408292/130321), (11522876/130321), (2843566/130321), (2197734/130321), (-15917948/130321)],
   coeff [(73564392/130321), (-20086712/130321), (9217200/130321), (10516440/130321), (-26957104/130321), (33991804/130321)],
   coeff [(28233663/130321), (-5833141/130321), (-32331436/130321), (24854016/130321), (-42412301/130321), (-1621616/130321)],
   coeff [(-1315952/6859), (-274128/6859), (-2302700/6859), (-337232/6859), (-441224/6859), (-770068/6859)],
   coeff [(-1397216/6859), (-7032/6859), (127440/6859), (-553346/6859), (1400702/6859), (-123482/6859)],
   coeff [(3372/361), (5144/361), (50144/361), (17360/361), (21208/361), (2720/361)],
   coeff [(14272/361), (-1363/361), (11497/361), (6892/361), (-15384/361), (-4271/361)],
   coeff [(-400/19), (-24/19), (-360/19), (-428/19), (-368/19), (-8/19)],
   coeff [(-244/19), (52/19), (52/19), (-96/19), (198/19), (158/19)],
   coeff [0, 4, 4, 0, 4, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem partial5_eq : pmul factor5 partial7 = partial5 :=
  checkCoeffs (by decide +kernel)

private def partial4 : List Coeff :=
  [coeff [(21669375/130321), (-3204800/130321), (-33484720/130321), (33556479/130321), (26049500/130321), (-19643360/130321)],
   coeff [(-61708880/130321), (-122639096/130321), (38275528/130321), (131264672/130321), (-102346324/130321), (-144771700/130321)],
   coeff [(-149507032/130321), (235580100/130321), (85558190/130321), (-7051984/130321), (-90559802/130321), (-51349744/130321)],
   coeff [(111600512/130321), (231901496/130321), (-248725096/130321), (266672672/130321), (-47659408/130321), (-426933232/130321)],
   coeff [(-239144872/130321), (577141965/130321), (-191274937/130321), (-369199968/130321), (-105358319/130321), (-405605956/130321)],
   coeff [(201239976/130321), (115775560/130321), (-454756976/130321), (-186217684/130321), (22100888/130321), (-463362544/130321)],
   coeff [(-18649038/130321), (-147929354/130321), (-222922852/130321), (-230543430/130321), (-204105930/130321), (-164512570/130321)],
   coeff [(-3992352/6859), (-137205028/130321), (-135201132/130321), (-91225904/130321), (-69291544/130321), (72711292/130321)],
   coeff [(-53912112/130321), (-81147057/130321), (38905371/130321), (3150651/6859), (59374427/130321), (96566519/130321)],
   coeff [(581760/6859), (1235428/6859), (5912296/6859), (4055496/6859), (2178484/6859), (4072348/6859)],
   coeff [(1679754/6859), (1380394/6859), (2409362/6859), (100424/361), (-87396/6859), (533498/6859)],
   coeff [(43504/361), (17376/361), (-8048/361), (-4604/361), (2368/361), (2496/361)],
   coeff [(-9476/361), (-32844/361), (5053/361), (-140/19), (-1661/361), (1545/361)],
   coeff [-16, (128/19), (712/19), (16/19), (424/19), (896/19)],
   coeff [(144/19), (32/19), (218/19), 16, (186/19), (60/19)],
   coeff [0, 4, 4, 0, 0, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem partial4_eq : pmul factor4 partial5 = partial4 :=
  checkCoeffs (by decide +kernel)

private def partial2 : List Coeff :=
  [coeff [(102342380/130321), (-128148772/130321), (11542040/130321), (81363940/130321), (-31853996/130321), (23211505/130321)],
   coeff [(-137003128/130321), (-406545840/130321), (70333816/130321), (144137848/130321), (-9783588/6859), (-230372440/130321)],
   coeff [(557465480/130321), (-2341503132/130321), (1368382632/130321), (745377298/130321), (-1657115952/130321), (979010628/130321)],
   coeff [(-1559917136/130321), (-153347408/6859), (2420791188/130321), (-1048976256/130321), (-1047467664/130321), (687310756/130321)],
   coeff [(-1931056688/130321), (-2775464965/130321), (1729892776/130321), (792048936/130321), (-126673904/6859), (4077162100/130321)],
   coeff [(-4356866856/130321), (-1509262440/130321), (2781213072/130321), (-2547875288/130321), (2091984480/130321), (2663319720/130321)],
   coeff [(-3106346816/130321), (561023328/130321), (469013020/130321), (252276264/130321), (1907611352/130321), (4019560782/130321)],
   coeff [(-1239579920/130321), (243928372/130321), (981248800/130321), (-88015104/130321), (7868464/361), (2485402528/130321)],
   coeff [(-634969093/130321), (868840536/130321), (-570586476/130321), (462315031/130321), (1855168908/130321), (124358064/130321)],
   coeff [(606646008/130321), (-267751328/130321), (-350471192/130321), (409770336/130321), (-24663912/130321), (-47211940/130321)],
   coeff [(108687924/130321), (-245362242/130321), (-440134260/130321), (-114378636/130321), (-327715162/130321), (-611131788/130321)],
   coeff [(130936668/130321), (-172189872/130321), (-7668864/6859), (-86025832/130321), (-424968720/130321), (-18383856/6859)],
   coeff [(79528432/130321), (36417864/130321), (-58073089/130321), (-126896816/130321), (-237144772/130321), (-175651797/130321)],
   coeff [(5783344/6859), (445808/6859), (-945888/6859), (-1455008/6859), (-6108884/6859), (-2610656/6859)],
   coeff [(1558242/6859), (2226960/6859), (-1128768/6859), (-607372/6859), (607488/6859), (-3529176/6859)],
   coeff [(92704/361), (27760/361), (16456/361), (77440/361), (-62544/361), (-20648/361)],
   coeff [(1144/19), (11688/361), (15384/361), (-8780/361), (-1997/361), (-31916/361)],
   coeff [(172/19), (360/19), (-48/19), (236/19), (-576/19), (-120/19)],
   coeff [(132/19), (-8/19), (206/19), (-96/19), (-20/19), (40/19)],
   coeff [0, 4, 0, 0, 0, 0],
   coeff [1, 0, 0, 0, 0, 0]]

private theorem partial2_eq : pmul factor2 partial4 = partial2 :=
  checkCoeffs (by decide +kernel)

private theorem partial1_eq : pmul factor1 partial2 = expectedNormCoeffs :=
  checkCoeffs (by decide +kernel)

private theorem norm_computation : normCoeffs = expectedNormCoeffs := by
  change pmul (normFactor 1) (pmul (normFactor 2) (pmul (normFactor 4)
    (pmul (normFactor 5) (pmul (normFactor 7) (pmul (normFactor 8) [scalar 1]))))) = _
  rw [factor1_eq, factor2_eq, factor4_eq, factor5_eq, factor7_eq, factor8_eq,
    partial8_eq, partial7_eq, partial5_eq, partial4_eq, partial2_eq, partial1_eq]

theorem degree24_norm_identity (t X : R) (ht : t^6+t^3+1 = 0) :
    (normFactors t X).prod = witnessEval X := by
  have hEval (js : List ℕ) :
      peval t X (js.foldr (fun j p => pmul (normFactor j) p) [scalar 1]) =
        (js.map fun j => normQuartic (t^j) (kummerRatio t j)
          (kummerRatio t (4*j % 9)) X).prod := by
    induction js with
    | nil => simp [peval, ceval_scalar]
    | cons j js ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, peval_mul t X ht, peval_factor t X ht, ih]
  have hCoeffs (cs : List ℤ) :
      peval t X (cs.map fun a => scalar ((a : ℚ)/130321)) =
        cs.foldr (fun (a : ℤ) p => (a : R) + X*p) 0 / 130321 := by
    induction cs with
    | nil => simp [peval]
    | cons a as ih =>
      change ceval t (scalar ((a : ℚ)/130321)) +
        X * peval t X (as.map fun a => scalar ((a : ℚ)/130321)) = _
      rw [ceval_scalar, ih]
      push_cast
      simp only [List.foldr_cons]
      ring
  calc
    _ = peval t X normCoeffs := (hEval _).symm
    _ = witnessEval X := by rw [norm_computation]; exact hCoeffs _


private def cB : Coeff := cb 1 + cb 4 + cb 7
private def cC : Coeff := cmul (cb 1) (cb 4) + cmul (cb 4) (cb 7) + cmul (cb 7) (cb 1)

private theorem quartic_computation :
    cscale (-2) cB = scalar (126/19) + cscale (144/19) (reducePower 3) ∧
    cmul cB cB + cscale (-4) cC = scalar (-75/361) + cscale (240/361) (reducePower 3) ∧
    cmul (cmul (cb 1) (cb 4)) (cb 7) = scalar 1 := by decide +kernel

theorem exact_quartic (t X : R) (ht : t^6+t^3+1 = 0) :
    let a := kummerRatio t 1
    let b := kummerRatio t 4
    let c := kummerRatio t 7
    a*b*c = 1 ∧ tetrahedralQuartic (t^3) X =
      X^4 - 2*(a+b+c)*X^2 - 8*X + (a+b+c)^2 - 4*(a*b+b*c+c*a) := by
  obtain ⟨hB, hC, hP⟩ := quartic_computation
  have hB := congrArg (ceval t) hB
  have hC := congrArg (ceval t) hC
  have hP := congrArg (ceval t) hP
  simp [cB, cC, ceval_add, ceval_scale, ceval_mul t ht, ceval_scalar, ceval_reduce t ht,
    ceval_b t ht] at hB hC hP
  refine ⟨hP, ?_⟩
  unfold tetrahedralQuartic
  linear_combination -X^2 * hB - hC

theorem tetrahedral_root (t a b c : R) (ht : t^6+t^3+1 = 0)
    (ha : a^2 = kummerRatio t 1) (hb : b^2 = kummerRatio t 4)
    (hc : c^2 = kummerRatio t 7) (hprod : a*b*c = 1) :
    tetrahedralQuartic (t^3) (a+b+c) = 0 := by
  rw [(exact_quartic t (a+b+c) ht).2, ← ha, ← hb, ← hc,
    even_sign_quartic_factor a b c _ hprod]
  ring

theorem degree24_root (t a b : R) (ht : t^6+t^3+1 = 0)
    (ha : a^2 = kummerRatio t 1) (hb : b^2 = kummerRatio t 4) :
    witnessEval (t+a+b) = 0 := by
  rw [← degree24_norm_identity t _ ht]
  change normQuartic (t^1) (kummerRatio t 1) (kummerRatio t 4) (t+a+b) * _ = 0
  rw [pow_one, ← ha, ← hb, shift_quartic_factor]
  ring

omit [CharZero R] in
/-- The discriminant as the squared Vandermonde product of the even-sign roots. -/
theorem tetrahedral_discriminant (a b c : R) :
    let r₀ := a+b+c
    let r₁ := a-b-c
    let r₂ := -a+b-c
    let r₃ := -a-b+c
    (r₀-r₁)^2*(r₀-r₂)^2*(r₀-r₃)^2*(r₁-r₂)^2*(r₁-r₃)^2*(r₂-r₃)^2 =
      4096*(a^2-b^2)^2*(a^2-c^2)^2*(b^2-c^2)^2 := by
  dsimp
  ring

/-- The depressed-quartic discriminant evaluated at the exact coefficients of §4. -/
theorem exact_quartic_discriminant (z : R) (hz : z^2+z+1 = 0) :
    let p := (126+144*z)/19
    let q : R := -8
    let r := (-75+240*z)/361
    256*r^3 - 128*p^2*r^2 + 144*p*q^2*r - 27*q^4 + 16*p^4*r - 4*p^3*q^2 =
      (-3928227840+4904976384*z)/130321 := by
  dsimp
  linear_combination
    ((-8208630153216 - 4742694567936*z + 3458963865600*z^2 + 1651129712640*z^3)/47045881)*hz

theorem q2_twist_eval (x : ℚ_[2]) : q2Twist.eval x = quadraticTwist x := by
  simp [q2Twist, quadraticTwist]

private def leading (j : ℕ) : Coeff := cscale (1/2) (cb j - scalar 1)

private def residueBits (a : Coeff) : ℕ :=
  ((List.finRange 6).map fun i => ((a i).num % 2).toNat * 2^i.val).sum

theorem residue_certificate :
    ([1,4,7].map fun j => residueBits (leading j)) = [18,2,16] ∧
    ([8,5,2].map fun j => residueBits (leading j)) = [4,36,32] ∧
    ([1,4,7,8,5,2].all fun j =>
      (List.ofFn (leading j)).all fun a => a.den % 2 == 1) = true := by
  decide +kernel

/-- Two explicit, disjoint nonzero parts of the residue planes in §4. -/
theorem independent_residue_planes :
    ([18,2,16] : List ℕ).Nodup ∧ ([4,36,32] : List ℕ).Nodup ∧
      ∀ a ∈ ([18,2,16] : List ℕ), a ∉ ([4,36,32] : List ℕ) := by
  decide +kernel

private def residuePower (n : ℕ) : ℕ :=
  let k := n % 9
  if k < 6 then 2^k else (2^(k-6)).xor (2^(k-3))

private def residueMul (a b : ℕ) : ℕ :=
  (List.range 6).foldl (fun r i => (List.range 6).foldl (fun r j =>
    if a.testBit i && b.testBit j then r.xor (residuePower (i+j)) else r) r) 0

private def residueTrace (a : ℕ) : ℕ :=
  ([1,2,4,8,7,5] : List ℕ).foldl (fun r k => (List.range 6).foldl (fun r i =>
    if a.testBit i then r.xor (residuePower (k*i)) else r) r) 0

theorem nine_residue_traces :
    ([18,2,16] : List ℕ).all (fun i => ([18,2,16] : List ℕ).all fun j =>
      residueTrace (residueMul i j) == 0) = true := by
  decide +kernel

end DyadicSpinAcceptability.Polynomial

namespace DyadicSpinAcceptability.Structure

variable {Γ G V C : Type*} [Group Γ] [Group G]

def Discrete (r : Γ →* G) : Prop := Set.Finite (Subgroup.centralizer (Set.range r) : Set G)
def Stable (r : Γ →* G) : Prop := Subgroup.centralizer (Set.range r) = Subgroup.center G
def LocallyConjugate (r s : Γ →* G) : Prop := ∀ g, ∃ b : G, b * r g = s g * b
def GloballyConjugate (r s : Γ →* G) : Prop := ∃ b : G, ∀ g, b * r g = s g * b
def Unacceptable (r : Γ →* G) : Prop :=
  ∃ s : Γ →* G, LocallyConjugate r s ∧ ¬ GloballyConjugate r s

inductive CGType
  | I | II | IIIa | IIIb
  deriving DecidableEq

/-- Inputs from the classification, the connected-lift argument, and the
determinant-one invariant-subspace obstruction. -/
structure Classification (Γ G : Type*) [Group Γ] [Group G] where
  type : (Γ →* G) → CGType → Prop
  properDetOne : (Γ →* G) → Prop
  exhaustive : ∀ r, Unacceptable r → ∃ t, type r t
  typeI_not_discrete : ∀ r, type r .I → ¬ Discrete r
  typeII_reflection : ∀ r, type r .II → Discrete r → properDetOne r
  typeIIIa_detOne : ∀ r, type r .IIIa → properDetOne r
  detOne_obstructs_stability : ∀ r, properDetOne r → ¬ Stable r

theorem discrete_stable_typeIIIb (H : Classification Γ G) (r : Γ →* G)
    (hu : Unacceptable r) (hd : Discrete r) (hs : Stable r) : H.type r .IIIb := by
  obtain ⟨t, ht⟩ := H.exhaustive r hu
  cases t with
  | I => exact (H.typeI_not_discrete r ht hd).elim
  | II => exact (H.detOne_obstructs_stability r (H.typeII_reflection r ht hd) hs).elim
  | IIIa => exact (H.detOne_obstructs_stability r (H.typeIIIa_detOne r ht) hs).elim
  | IIIb => exact ht

/-! ### Local fields by residue characteristic -/

/-- The local fields of the paper, recorded by their residue data: `ℝ`, `ℂ`, or a
nonarchimedean field with residue field `𝔽_q`, `q = p^f` (`p` prime, `f ≥ 1`; either
characteristic is allowed). -/
inductive LocalFieldKind
  | real
  | complex
  | nonarchimedean (p f : ℕ) (hp : p.Prime) (hf : 0 < f)

namespace LocalFieldKind

/-- Residue characteristic, with `0` for the archimedean fields. -/
def residueChar : LocalFieldKind → ℕ
  | real => 0
  | complex => 0
  | nonarchimedean p _ _ _ => p

/-- Residue cardinality `q = p^f`, with `0` for the archimedean fields. -/
def residueCard : LocalFieldKind → ℕ
  | real => 0
  | complex => 0
  | nonarchimedean p f _ _ => p ^ f

def IsArchimedean (k : LocalFieldKind) : Prop := k.residueChar = 0
def IsDyadic (k : LocalFieldKind) : Prop := k.residueChar = 2
def HasOddResidue (k : LocalFieldKind) : Prop := Odd k.residueChar

theorem isArchimedean_iff (k : LocalFieldKind) :
    k.IsArchimedean ↔ k = real ∨ k = complex := by
  cases k with
  | real => simp [IsArchimedean, residueChar]
  | complex => simp [IsArchimedean, residueChar]
  | nonarchimedean p f hp hf =>
    simp only [IsArchimedean, residueChar, reduceCtorEq, or_self, iff_false]
    exact hp.ne_zero

/-- **The residue trichotomy** `p = 0 ∨ p = 2 ∨ Odd p`. -/
theorem residueChar_trichotomy (k : LocalFieldKind) :
    k.residueChar = 0 ∨ k.residueChar = 2 ∨ Odd k.residueChar := by
  cases k with
  | real => exact Or.inl rfl
  | complex => exact Or.inl rfl
  | nonarchimedean p f hp hf =>
    rcases hp.eq_two_or_odd' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Every local field is archimedean, of odd residue characteristic, or dyadic. -/
theorem cases (k : LocalFieldKind) : k.IsArchimedean ∨ k.HasOddResidue ∨ k.IsDyadic := by
  rcases k.residueChar_trichotomy with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- The three cases are mutually exclusive. -/
theorem exclusive (k : LocalFieldKind) :
    ¬ (k.IsArchimedean ∧ k.IsDyadic) ∧ ¬ (k.IsArchimedean ∧ k.HasOddResidue) ∧
      ¬ (k.IsDyadic ∧ k.HasOddResidue) := by
  unfold IsArchimedean IsDyadic HasOddResidue
  refine ⟨fun ⟨h1, h2⟩ => by omega, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [h1] at h2; exact (Nat.not_odd_zero h2)
  · rw [h1] at h2; exact (Nat.not_odd_iff_even.2 even_two) h2

/-- A nonarchimedean, non-dyadic field has odd residue characteristic. -/
theorem hasOddResidue_of (k : LocalFieldKind) (ha : ¬ k.IsArchimedean) (hd : ¬ k.IsDyadic) :
    k.HasOddResidue := by
  rcases k.cases with h | h | h
  · exact absurd h ha
  · exact h
  · exact absurd h hd

/-- Odd residue characteristic gives odd residue cardinality `q`. -/
theorem odd_residueCard (k : LocalFieldKind) (h : k.HasOddResidue) : Odd k.residueCard := by
  cases k with
  | real => exact absurd h Nat.not_odd_zero
  | complex => exact absurd h Nat.not_odd_zero
  | nonarchimedean p f hp hf => exact Odd.pow h

end LocalFieldKind

/-- A continuous Weil parameter is supplied with its continuity proof externally.
The exclusion inputs isolate archimedean sign rank, the odd type-II rank obstruction,
and the two steps in the odd type-IIIb rotation argument.

The base field is the concrete `field : LocalFieldKind`, so the archimedean / odd /
dyadic trichotomy (`fieldCases`) is a theorem rather than an input.  `signs` is the
group of continuous quadratic characters of `Γ = W_F` (the topology of `W_F` is not
modeled); its rank bounds over `ℝ, ℂ` and at odd residue characteristic are local class
field theory inputs. -/
structure WeilExclusion (H : Classification Γ G) where
  field : LocalFieldKind
  signs : Subgroup (Γ →* Multiplicative (ZMod 2))
  archSignRank : field.IsArchimedean → ¬ Nonempty (Fin 4 ↪ signs)
  unacceptableSignRank : ∀ r : Γ →* G, Unacceptable r → Nonempty (Fin 4 ↪ signs)
  oddSignRank : field.HasOddResidue → ¬ Nonempty (Fin 8 ↪ signs)
  typeIIIndependentSigns : ∀ r, H.type r .II → Discrete r →
    Unacceptable r → Nonempty (Fin 8 ↪ signs)
  rotationGroup : (Γ →* G) → Prop
  oddStableHasRotation : field.HasOddResidue → ∀ r, H.type r .IIIb → Discrete r →
    Stable r → Unacceptable r → rotationGroup r
  oddWildTame : field.HasOddResidue → ∀ r, ¬ rotationGroup r

namespace WeilExclusion

variable {H : Classification Γ G} (W : WeilExclusion H)

/-- The base field is `ℝ` or `ℂ`. -/
def archimedean : Prop := W.field.IsArchimedean
/-- The base field has odd residue characteristic. -/
def oddResidue : Prop := W.field.HasOddResidue
/-- The base field is dyadic (residue characteristic two). -/
def dyadic : Prop := W.field.IsDyadic

/-- The field trichotomy, now proved from `LocalFieldKind`. -/
theorem fieldCases : W.archimedean ∨ W.oddResidue ∨ W.dyadic := W.field.cases

end WeilExclusion

theorem stable_weil_only_dyadic (H : Classification Γ G) (W : WeilExclusion H)
    (r : Γ →* G) (hu : Unacceptable r) (hd : Discrete r) (hs : Stable r) : W.dyadic := by
  rcases W.fieldCases with ha | ho | hy
  · exact (W.archSignRank ha (W.unacceptableSignRank r hu)).elim
  · have ht := discrete_stable_typeIIIb H r hu hd hs
    exact (W.oddWildTame ho r (W.oddStableHasRotation ho r ht hd hs hu)).elim
  · exact hy

theorem discrete_typeII_only_dyadic (H : Classification Γ G) (W : WeilExclusion H)
    (r : Γ →* G) (hu : Unacceptable r) (hd : Discrete r) (ht : H.type r .II) : W.dyadic := by
  rcases W.fieldCases with ha | ho | hy
  · exact (W.archSignRank ha (W.unacceptableSignRank r hu)).elim
  · exact (W.oddSignRank ho (W.typeIIIndependentSigns r ht hd hu)).elim
  · exact hy

/-- The local −1-eigenvalue criterion and the global determinant-character test
applied to an actual pair of morphisms. -/
structure SignTwist (r s : Γ →* G) where
  negative : Γ → Prop
  minusEigenvalue : Γ → Prop
  equalOnPositive : ∀ g, ¬ negative g → s g = r g
  eigenvalueConjugator : ∀ g, negative g → minusEigenvalue g → ∃ b : G, b * r g = s g * b
  eigenvalueWhenNegative : ∀ g, negative g → minusEigenvalue g
  determinantRealized : Prop
  determinantCriterion : GloballyConjugate r s → determinantRealized
  outsideDeterminants : ¬ determinantRealized

theorem sign_twist_unacceptable {r s : Γ →* G} (D : SignTwist r s) : Unacceptable r := by
  classical
  refine ⟨s, ?_, fun h => D.outsideDeterminants (D.determinantCriterion h)⟩
  intro g
  by_cases h : D.negative g
  · exact D.eigenvalueConjugator g h (D.eigenvalueWhenNegative g h)
  · exact ⟨1, by simp [D.equalOnPositive g h]⟩

/-- The dyadic construction after Kummer induction, the Hilbert-symbol choice,
and splitting the pulled-back central extension. -/
structure DyadicIIIbLift where
  parameter : Γ →* G
  twist : Γ →* G
  twistData : SignTwist parameter twist
  finiteCentralizer : Discrete parameter
  onlyCentralScalars : Stable parameter

theorem stable_weil_iff_dyadic (H : Classification Γ G) (W : WeilExclusion H)
    (lift : W.dyadic → Nonempty (DyadicIIIbLift (Γ := Γ) (G := G))) :
    (∃ r : Γ →* G, Discrete r ∧ Stable r ∧ Unacceptable r ∧ H.type r .IIIb) ↔ W.dyadic := by
  constructor
  · rintro ⟨r, hd, hs, hu, _⟩
    exact stable_weil_only_dyadic H W r hu hd hs
  · intro h
    obtain ⟨D⟩ := lift h
    have hu := sign_twist_unacceptable D.twistData
    exact ⟨D.parameter, D.finiteCentralizer, D.onlyCentralScalars, hu,
      discrete_stable_typeIIIb H D.parameter hu D.finiteCentralizer D.onlyCentralScalars⟩

variable [Group V] [Group C]

/-- The character-order step in §3.1. The norm-one input gives a square in the
character image, and restriction of the vector module detects its square root. -/
theorem typeII_vector_order (m : ℕ) (π : Γ →* V) (weight : Γ →* C)
    (g u : Γ)
    (hdetected : ∀ n : ℕ, π g ^ n = 1 → weight g ^ n = 1)
    (hsquare : weight g ^ 2 = weight u) (horder : orderOf (weight u) = 2^m)
    (hm : 1 ≤ m) :
    2^(m+1) ∣ orderOf (π g) := by
  have hd : orderOf (weight g) ∣ orderOf (π g) :=
    orderOf_dvd_of_pow_eq_one (hdetected _ (pow_orderOf_eq_one _))
  have hp := orderOf_pow' (n := 2) (weight g) (by decide)
  rw [hsquare, horder] at hp
  have he := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf (weight g)) 2)
  rw [← hp] at he
  have hpow : 2 ∣ 2^m := by exact dvd_pow_self 2 (by omega)
  have hd2 : 2 ∣ orderOf (weight g) := he ▸ dvd_mul_of_dvd_left hpow _
  rw [Nat.gcd_eq_right hd2, ← pow_succ] at he
  exact he ▸ hd

/-- Local-field construction inputs for a single exponent in §3, including the
Chenevier–Gan restriction test and the detected high-order weight. -/
structure DyadicIILift (H : Classification Γ G) (π : G →* V) (m : ℕ) where
  parameter : Γ →* G
  twist : Γ →* G
  twistData : SignTwist parameter twist
  discrete : Discrete parameter
  finite : Set.Finite (Set.range parameter)
  typeII : H.type parameter .II
  weight : Γ →* C
  g : Γ
  u : Γ
  orderFinite : orderOf (π (parameter g)) ≠ 0
  detected : ∀ n : ℕ, π (parameter g) ^ n = 1 → weight g ^ n = 1
  normOneSquare : weight g ^ 2 = weight u
  prescribedOrder : orderOf (weight u) = 2^m

theorem dyadic_typeII_unbounded (H : Classification Γ G) (W : WeilExclusion H) (π : G →* V)
    (construct : W.dyadic → ∀ m ≥ 4, Nonempty (DyadicIILift (C := C) H π m)) :
    W.dyadic ↔ ∀ m ≥ 4, ∃ r : Γ →* G, Discrete r ∧ Set.Finite (Set.range r) ∧
      Unacceptable r ∧ H.type r .II ∧ ∃ g : Γ, 2^(m+1) ≤ orderOf (π (r g)) := by
  constructor
  · intro h m hm
    obtain ⟨D⟩ := construct h m hm
    have hd := typeII_vector_order m (π.comp D.parameter) D.weight D.g D.u
      D.detected D.normOneSquare D.prescribedOrder (by omega)
    exact ⟨D.parameter, D.discrete, D.finite, sign_twist_unacceptable D.twistData, D.typeII,
      D.g, Nat.le_of_dvd (Nat.pos_of_ne_zero D.orderFinite) hd⟩
  · intro h
    obtain ⟨r, hd, _, hu, ht, _⟩ := h 4 (by decide)
    exact discrete_typeII_only_dyadic H W r hu hd ht

/-- The lower bound for the vector order also forces arbitrarily large finite
spin images. -/
theorem dyadic_typeII_arbitrarily_large (H : Classification Γ G) (W : WeilExclusion H)
    (π : G →* V) (construct : W.dyadic → ∀ m ≥ 4, Nonempty (DyadicIILift (C := C) H π m))
    (h : W.dyadic) (N : ℕ) :
    ∃ r : Γ →* G, Discrete r ∧ Set.Finite (Set.range r) ∧ Unacceptable r ∧
      H.type r .II ∧ N < Nat.card r.range := by
  obtain ⟨r, hd, hf, hu, ht, g, hg⟩ :=
    (dyadic_typeII_unbounded H W π construct).mp h (N+4) (by omega)
  have hdiv := orderOf_map_dvd π (r g)
  have hrpos : 0 < orderOf (r g) := by
    have : Finite r.range := hf.to_subtype
    have hr : IsOfFinOrder (⟨r g, ⟨g,rfl⟩⟩ : r.range) := isOfFinOrder_of_finite _
    have hp := hr.orderOf_pos
    rw [← orderOf_injective r.range.subtype Subtype.coe_injective] at hp
    exact hp
  have hle := r.range.orderOf_le_card hf (show r g ∈ r.range from ⟨g,rfl⟩)
  have hn : N+4+1 < 2^(N+4+1) := Nat.lt_two_pow_self
  exact ⟨r, hd, hf, hu, ht, by
    have hv := Nat.le_of_dvd hrpos hdiv
    omega⟩

end DyadicSpinAcceptability.Structure
