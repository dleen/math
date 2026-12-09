import Langlands.DyadicSpinAcceptability.Engine

/-! The split subgroup and its exact signed Clifford ray certificates. -/

namespace DyadicSpinAcceptability.Spin8

/-- The quaternion normal form is `(-1)^a i^b j^c`, with code `a + 2b + 4c`. -/
def Q := Fin 8
instance : DecidableEq Q := inferInstanceAs (DecidableEq (Fin 8))
instance : Fintype Q := inferInstanceAs (Fintype (Fin 8))

def qCode (q : Q) : ℕ := (show Fin 8 from q).val
def qOf (n : ℕ) : Q := (OfNat.ofNat n : Fin 8)
def bit (n i : ℕ) : ℕ := n / 2 ^ i % 2

def qMul (q r : Q) : Q :=
  let n := qCode q
  let m := qCode r
  let a := (bit n 0 + bit m 0 + bit n 1 * bit m 1 + bit n 2 * bit m 2 +
    bit n 2 * bit m 1) % 2
  qOf (a + 2 * ((bit n 1 + bit m 1) % 2) + 4 * ((bit n 2 + bit m 2) % 2))

def qInv (q : Q) : Q := if qCode q < 2 then q else qOf (qCode q ^^^ 1)

instance : Group Q where
  one := qOf 0
  mul := qMul
  inv := qInv
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

abbrev Translations := ZMod 3 × ZMod 3

def dualI (a : Translations) : Translations := (a.2, -a.1)
def labelJ (v : Translations) : Translations := (v.1 + v.2, v.1 - v.2)
def dualJ (a : Translations) : Translations := -labelJ a

/-- Inverse transpose fixes `i` and sends the symmetric `j` to `-j`. -/
def dualAct (q : Q) (a : Translations) : Translations :=
  let a := if bit (qCode q) 2 = 1 then dualJ a else a
  let a := if bit (qCode q) 1 = 1 then dualI a else a
  if bit (qCode q) 0 = 1 then -a else a

theorem dualAct_mul : ∀ (q r : Q) (a : Translations),
    dualAct (q * r) a = dualAct q (dualAct r a) := by decide +kernel

theorem quaternion_fixed_point_free : ∀ (q : Q) (a : Translations),
    q ≠ 1 → a ≠ 0 → dualAct q a ≠ a := by decide +kernel

theorem dualAct_add (q : Q) (a b : Translations) :
    dualAct q (a + b) = dualAct q a + dualAct q b := by
  unfold dualAct
  split <;> split <;> split <;> apply Prod.ext <;> simp [dualI, dualJ, labelJ] <;> ring

def dualAction : Q →* MulAut (Multiplicative Translations) where
  toFun q :=
    { toFun := dualAct q
      invFun := dualAct q⁻¹
      left_inv := fun a => by
        change dualAct q⁻¹ (dualAct q a.toAdd) = a.toAdd
        rw [← dualAct_mul, inv_mul_cancel]
        rfl
      right_inv := fun a => by
        change dualAct q (dualAct q⁻¹ a.toAdd) = a.toAdd
        rw [← dualAct_mul, mul_inv_cancel]
        rfl
      map_mul' := dualAct_add q }
  map_one' := by apply MulEquiv.ext; intro a; rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro a
    exact dualAct_mul q r a.toAdd

abbrev H := Multiplicative Translations ⋊[dualAction] Q

def elt (a b : ZMod 3) (q : Q) : H := ⟨Multiplicative.ofAdd (a,b), q⟩

def coordinates : H ≃ Translations × Q where
  toFun h := (h.left.toAdd, h.right)
  invFun x := ⟨Multiplicative.ofAdd x.1, x.2⟩
  left_inv h := by cases h; rfl
  right_inv x := by cases x; rfl

instance : Fintype H := Fintype.ofEquiv _ coordinates.symm

theorem subgroup_order : Fintype.card H = 72 := by
  rw [Fintype.card_congr coordinates, Fintype.card_prod, Fintype.card_prod,
    ZMod.card, show Fintype.card Q = 8 by exact Fintype.card_fin 8]

def tx : H := elt 1 0 1
def ty : H := elt 0 1 1
def qi : H := elt 0 0 (qOf 2)
def qj : H := elt 0 0 (qOf 4)

def generators : List H := [tx, ty, qi, qj]

def normalWord (h : H) : List H :=
  List.replicate h.left.toAdd.1.val tx ++ List.replicate h.left.toAdd.2.val ty ++
  List.replicate (2 * bit (qCode h.right) 0 + bit (qCode h.right) 1) qi ++
  List.replicate (bit (qCode h.right) 2) qj

theorem normalWord_product : ∀ h : H, (normalWord h).prod = h := by decide +kernel

theorem normalWord_mem (h : H) : ∀ g ∈ normalWord h, g ∈ generators := by
  simp only [normalWord, List.mem_append, List.mem_replicate]
  intro g hg
  rcases hg with ((h | h) | h) | h <;> simp_all [generators]

abbrev C2 := Multiplicative (ZMod 2)
abbrev CenterBits := C2 × C2

def form (c : Fin 4) (q : Q) : C2 :=
  Multiplicative.ofAdd ((bit c 0 * bit (qCode q) 1 + bit c 1 * bit (qCode q) 2 : ℕ) : ZMod 2)

theorem form_mul : ∀ (c : Fin 4) (q r : Q), form c (q * r) = form c q * form c r := by
  decide +kernel

def signForm (c : Fin 4) : H →* C2 where
  toFun h := form c h.right
  map_one' := by change form c (qOf 0) = 1; revert c; decide +kernel
  map_mul' a b := form_mul c a.right b.right

def centerForm (c l : Fin 4) : H →* CenterBits :=
  (signForm c).prod (signForm l)

theorem selected_center_surjective : Function.Surjective (centerForm 1 2) := by
  intro z
  have step : ∀ z : CenterBits,
      centerForm 1 2 (elt 0 0 (qOf (2 * z.1.toAdd.val + 4 * z.2.toAdd.val))) = z := by
    decide +kernel
  exact ⟨_, step z⟩

/-! A ray keeps the spin sign and divides out only a positive common integer.
Blade masks use zero-based axis indices, as in the verifier. -/

abbrev Ray := List (ℕ × Entry)

def blade (mask : ℕ) : Ray := [(mask, (1, 0))]
def rayOne : Ray := blade 0
def rayOmega : Ray := blade 255
def rayNeg (r : Ray) : Ray := r.map fun (m,e) => (m, -e)
def rayMinus : Ray := rayNeg rayOne

def pop8 (n : ℕ) : ℕ := bit n 0 + bit n 1 + bit n 2 + bit n 3 +
  bit n 4 + bit n 5 + bit n 6 + bit n 7

def bladeSign (i j : ℕ) : ℤ :=
  let p := j ^^^ (j <<< 1)
  let p := p ^^^ (p <<< 2)
  let p := p ^^^ (p <<< 4)
  let x := i &&& p
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  if x.testBit 0 then -1 else 1

/-- The trie accumulates a coefficient at the eight-bit blade index. -/
inductive CoeffTrie
  | empty
  | leaf (value : Entry)
  | branch (left right : CoeffTrie)

def CoeffTrie.insert (m : ℕ) (x : Entry) : ℕ → CoeffTrie → CoeffTrie
  | 0, .leaf a => .leaf (a + x)
  | 0, _ => .leaf x
  | k + 1, t =>
    let (l, r) := match t with
      | .branch l r => (l, r)
      | _ => (.empty, .empty)
    if m.testBit k then .branch l (r.insert m x k) else .branch (l.insert m x k) r

def CoeffTrie.toRay (m : ℕ) : CoeffTrie → Ray → Ray
  | .empty, tail => tail
  | .leaf x, tail => if x == (0,0) then tail else (m,x) :: tail
  | .branch l r, tail => l.toRay (2*m) (r.toRay (2*m+1) tail)

def primitive (r : Ray) : Ray :=
  let g := r.foldl (fun g (_, (a,b)) => g.gcd (a.natAbs.gcd b.natAbs)) 0
  if g ≤ 1 then r else r.map fun (m,(a,b)) => (m, (a / (g : ℤ), b / (g : ℤ)))

def rayMul (a b : Ray) : Ray :=
  let terms := a.foldl (fun acc (i,x) => b.foldl (fun acc (j,y) =>
    let z := emul 3 x y
    if z == (0,0) then acc
    else
      let s := bladeSign i j
      CoeffTrie.insert (i ^^^ j) (s * z.1, s * z.2) 8 acc) acc) CoeffTrie.empty
  primitive (terms.toRay 0 [])

def rayAdj (r : Ray) : Ray := r.map fun (m, e) =>
  let d := pop8 m
  (m, if (d * (d+1) / 2) % 2 = 0 then e else -e)

def rayCoeff (r : Ray) (m : ℕ) : Entry :=
  ((r.find? fun p => p.1 == m).map Prod.snd).getD (0,0)

def rayNorm (r : Ray) : ℤ :=
  r.foldl (fun n (_, (a,b)) => n + a*a + 3*b*b) 0

def rayNormCross (r : Ray) : ℤ :=
  r.foldl (fun n (_, (a,b)) => n + a*b) 0

def intRay (xs : List (ℕ × ℤ)) : Ray := xs.map fun (m, x) => (m, (x,0))

/-- The signed-permutation lifts produced by the difference normals in the verifier. -/
def liftI : Ray := intRay
  [(17,1),(20,-1),(27,-1),(30,-1),(65,-1),(68,1),(75,1),(78,1),
   (177,1),(180,-1),(187,-1),(190,-1),(225,1),(228,-1),(235,-1),(238,-1)]
def liftJ : Ray := intRay
  [(5,-1),(20,-1),(39,1),(54,-1),(65,1),(80,-1),(99,1),(114,1),
   (141,-1),(156,1),(175,-1),(190,-1),(201,-1),(216,-1),(235,1),(250,-1)]

def commonSquare : Ray := blade 170

theorem quaternion_squares :
    rayMul liftI liftI = commonSquare ∧ rayMul liftJ liftJ = commonSquare ∧
    rayMul (rayMul liftI liftJ) (rayMul liftI liftJ) = commonSquare ∧
    rayMul commonSquare commonSquare = rayOne := by decide +kernel

def planeMask (k : ℕ) : ℕ := 3 <<< (2 * k)
def planes : List Translations := [(1,0), (0,1), (1,1), (1,2)]
def dot (a b : Translations) : ZMod 3 := a.1 * b.1 + a.2 * b.2

def translationRay (a : Translations) : Ray :=
  let factors := planes.zipIdx |>.filterMap fun (v,k) =>
    let u := dot v a
    if u = 0 then none else some [(0,(1,0)), (planeMask k,(0, if u = 1 then 1 else -1))]
  let r := factors.foldl rayMul rayOne
  if factors.length % 2 = 0 then r else rayNeg r

def quaternionRay (q : Q) : Ray :=
  let n := qCode q
  let x := if bit n 0 = 1 then commonSquare else rayOne
  let y := if bit n 1 = 1 then rayMul x liftI else x
  if bit n 2 = 1 then rayMul y liftJ else y

/-- The 72 signed primitive rays, in translation-then-quaternion normal order.
Each 14-bit digit packs a blade mask and two signed coefficients (offset 3). -/
def liftCodes : List ℕ :=
  [
    0x1c00,
    0x1caa,
    0x6bb9aeb6b91ce16af9abb6ad1cb17139c4b7111a416879a1b6851c11,
    0x73b9ceb6b91ce172f9cbb6ad1cb17139c4b6911c416879a1b7051a11,
    0x6be9ceb6b61ac96af9aaf7271a8d71c9c636941c4168d9c276851a05,
    0x73e9aeb6b61ac972f9caf7271a8d71c9c637141a4168d9c277051c05,
    0x73e9cee7349ac66aedaaf6a4dc8771e1c6c7141a4470e5c2d7045a05,
    0x6be9aee7349ac672edcaf6a4dc8771e1c6c6941c4470e5c2d6845c05,
    0xcff1ef07b323c060f13304c31a00,
    0x6aaa3a68e698964da9e667968356,
    0x6bba3ed6bad3e88f9dae48f89ce14f79edd4f6d8d87b5d3d47b4a3d176f8bbd76eebb82edddb42ec99b1653ab4d652cb48ad1d944ad09d418cb982d8cade28609e3246089321687a31d686d3188c5da148c49c11,
    0x67b8bed67aebe8af9dde4af899e172fa3bd72ed3b84eddab44ec9cb18e39e8d8e2d888621d384620a3814df987d4dede7879de37479c9371713a34d712d3484d1da444d09c41747ab1d746cb182c5d9142c49d11,
    0x6be93f94fd98f573ad3e88f9d8e44f6dad8635d3d48f29ac97b193c576fabbd76bcbac2e7d99c2e39d8d65c8b71658eb60ad4dd50ad099418ce9e3968d93354cade28709d324786e3184c5da14602a3098c19a05,
    0x67eabf977aebe82f6ddd8af29dc972f93bd8ec98b172be3ac8e8dea04e7dc9c624e3904e39a8d62093814df9e7d71c93714dbd86c718e360797d35c4d4dc50793a34d4d09a4174d8b35649cb24ac5d9142c19905,
    0x73e93f98fd98f567babed674abd18f298c96b1a3c56aed3b84edd8b476bebac764eb904e2d888721e3844dedc7861de374adbd96cad4d950612e3488d1da448ce9c3978da3352cb992d2c49911782a3094c19a05,
    0x77eabf96bb93ed4f898e14f798dd734a3d1771abc566eebb872bd3ac8e8d8a08e7d89c6a4e390661eb842ded9788dbdc6c798e360797e35c4d4da502d1d944ace99394cb9c2d608a321607a31d8c49a11ac19905,
    0xff1ef07b313c060f23308c31a00,
    0x6aa93a64e698968da9e66796b356,
    0x6bb93ed6bae3e84f9dae44f89ce18f79edd8f6d8d87b5e3d47b493d176fabbd76ecbb8aedddb4aec99b16538b4d652eb482d1d9442d09d414cb982d4cade28609d324608a321687931d686e3184c5da144c49c11,
    0x67babed67acbe82f9dde42f899e172f93bd72ee3b88eddab48ec9cb14e39e8d4e2d888621e38462093818df987d8dede7879dd37479ca371713934d712e3488d1da448d09c417478b1d746eb18ac5d914ac49d11,
    0x6bea3f98fd98f573ae3e84f9d8e48f6dad8635e3d44f29ac97b1a3c576f8bbd76bebacae7d99cae39d8d65cab71658cb602d4dd502d099414ce9e3968da3358cade28709e324786d3188c5da1460293094c19a05,
    0x67e8bf977acbe8af6ddd82f29dc972fa3bd4ec98b172bd3ac4e8dea08e7dc9c624d3908e39a8d620a3818df9e7d71ca3718dbd86c718d360797e35c8d4dc50793934d8d09a4174dab35649eb242c5d914ac19905,
    0x73ea3f94fd98f567b8bed6748bd14f298c96b193c56aee3b88edd8b476bcbac764cb908e2d888721d3848dedc7861dd3742dbd96c2d4d950612d3484d1da444ce9c3978d9335acb992dac4991178293098c19a05,
    0x77e8bf96bba3ed8f898e18f798dd73493d17718bc566ecbb872be3ac4e8d8a04e7d89c6a4d390661cb84aded9784dbdc6c798d360797d35c8d4da50ad1d9442ce99398cb9c2d6089321607931d4c49a112c19905,
    0xfcd8f0630d3c060cd3304c0da00,
    0x6aaa3a98e698998da9869616b359,
    0x77b8bed77acbe8af9dde42f899e16afa3bd6aee3b84eddab48ec9cb14e39e8d4e2de88621d3847a0a3814df9e7d4dede7861dd37479ca371713934d712d3488d1dc444d09a417478b1d746cb18ac5dd142c49911,
    0x73b93ed73ad3e84f9dae48f89ce18f798dd8f6d8d8635d3d47b4a3d166fabbd66eebb8aedddb42ec99b1653ab4d652eb48ad1dd442d099418cb982d8cad828609d324788a321687a31d686e3188c5dc144c49a11,
    0x77eabf673ae3e88f9dee48f6dad87b5d3d47726bc576f8bb26abd3ac8e8dea04e7dc9c7a4d3907634b812df99728dbde6c718e360797d35c8d4da502d359412ce9d364cad828709e324606e3188c5da142c25d05,
    0x73ea3f94fd98f577acbe77760bd48f29ac9631a3c572fa3bd8ec9eb166bcba36670b908e39a8d7a093814df987d71ca371adbd963ad71950613a34d8d09a414ce983968d93352cad9272c61914602a3094c19c05,
    0x67eabf667b8be2af799d2af29dc66aed3b88eddeb46abd3ac4e8d8a08e7de9c6a4d3908e2de88721e3844dedc7879dd3744dbdc6c618e360797d35c4d4dc50792d3488d1da4464e6b3564b4b21ac75911ac25d05,
    0x6be93f94fd98f56bb93ed8f89ee18f79edd734a3d18f29ec96b193c566ecbb766beba3ae7dd93ae2d98765e0b7465b2b60ad71d50ad219444ce9c3960da3354cb9c2d7889321787931d8c49a1178293094c19c05,
    0xccfde3c78ce330603d30c4c0da00,
    0x6aaa3a98e998a54e69e997a58395,
    0x6bb93ed77adde44f89ce14f798ddaf6ebd4634a3d16af93bd76eddb44ec9cb14e3988dae2eb84620a3814df987dadeeb7461ca371713a34d652d9448d09a418cb9e2d2cacb247889321687931d746dd144c49c11,
    0x67b9ceb8fa23e76b919e12f7a3db7b61ed74f50bd166f9cbb8ee23b76ad19b12e3a38b7a21e874e10b81adf937b61e18778dd2b716539c4b8d2234769119412cba32b78a1e274c90b217479a1b4c613177051d11,
    0x6be93f98fd9ef567aebe77760bd48f29ac9631a3c56af93bd8ec9eb176bcba36672b908e39a8d620a3818df9e7d71ca3712dbd963ad71d50613a34d4d09c414ce983968d93352cad927ac61d1478293098c19a05,
    0x67eabf66bad3e88f9dee48f6dad8635e3d47724bc566fabb272be3ac4e8d8a04e7dc9c7a4d3907634b812df99728dbde6c718e360617e35c4d4dc50ad35d41ace9d368cade28709e324606e3184c5dc142c25905,
    0x67eabf973b93ed8f898e14f79edd73493d17718bc576ecbb86abe3ac4e8dea08e7d89c6a4e390661eb842ded9788dbdc6c798e360617d35c8d4dc50ad1dd442ce99398cb9c2d788a321607931d8c49c11ac19d05,
    0x6bea3f94fd9ef577b8bed674abd18f298c96b1a3c572ed3b88edd8b466bebac764cb904e2de88721d3848dedc7879de3742dbd96cad4dd50612d3488d1dc448ce9c3978da3352cb992dac49d1160293098c19c05,
    0xf3d8cc7b0e3c0783e30c4c0da00,
    0x6aaa3a94e99ea54da9e69619b365,
    0x77b9aeb4fa23e76b919e12f7a3db7b618d78f52bd176f9abb4ee23b76ad19b1ae3938b6221e874e10b81adf937b61e1e774dd0b716539c4b8d213477111d41acb932b60a1e274c90b217479a1b4c623176851911,
    0x73ba3ed67adde44f89ce18f79edd2f6ebd4634a3d172fa3bd66eddb44ec9cb14e3988dae2cb847a093818df9e7d2deeb7461ca371713a34d652dd444d09c418cb9e2d2caeb24608a321687931d746d9148c49a11,
    0x77e8bf967aebe8af6ddd8af29dc96afa3bd8ec98b16abe3ac8e8d8a08e7dc9c624d3904e39a8d7a0a3818df987d71c93718dbd86c718d360617d35c4d4da50793a34d8d09c4174d8b35649eb24ac5dd14ac19d05,
    0x73e93f94fd9ef56bae3e88f9d8e44f6dad87b5e3d44f29ac97b1a3c566fabbd66bebac2e7d99cae39d8d65cab71658eb602d4d950ad09d414ce9e3968da3358cad828709d324786e3188c5dc14782a3098c19c05,
    0x73ea3f98fd9ef573ba3ed8f89ee14f798dd734a3d18f29ec96b193c576eebb776beba32e7dd93ae2d98765e0b7465b0b60ad719502d21d444ce9c3960da3354cb9c2d608a321787931d4c49c11602a3098c19a05,
    0x77eabf677babe2af799d22f29dc672ee3b88eddeb472be3ac8e8dea08e7de9c6a4d3904e2d888721e3844dedc7861de3744dbdc6c618e360617e35c8d4da50792d3484d1dc4464e4b3564b4b212c75d11ac25905,
    0xcfcd8f0630e3c060ce3308c0da00,
    0x6aa93a94e698994da98696168359,
    0x77babed77aebe82f9dde4af899e16af93bd6aed3b88eddab44ec9cb18e39e8d8e2de88621e3847a093818df9e7d8dede7861de37479c9371713a34d712e3484d1dc448d09a41747ab1d746eb182c5dd14ac49911,
    0x73ba3ed73ae3e88f9dae44f89ce14f798dd4f6d8d8635e3d47b493d166f8bbd66ecbb82edddb4aec99b16538b4d652cb482d1dd44ad099414cb982d4cad828609e3247889321687931d686d3184c5dc148c49a11,
    0x77e8bf673ad3e84f9dee44f6dad87b5e3d47724bc576fabb26abe3ac4e8dea08e7dc9c7a4e3907636b81adf99724dbde6c718d360797e35c4d4da50ad35941ace9d368cad828709d324606d3184c5da14ac25d05,
    0x73e93f98fd98f577aebe77762bd44f29ac963193c572f93bd4ec9eb166beba36672b904e39a8d7a0a3818df987d71c93712dbd9632d71950613934d4d09a418ce983968da335acad927ac6191460293098c19c05,
    0x67e8bf667babe22f799d22f29dc66aee3b84eddeb46abe3ac8e8d8a04e7de9c6a4e3904e2de88721d3848dedc7879de3748dbdc6c618d360797e35c8d4dc50792e3484d1da4464e4b3564b6b212c759112c25d05,
    0x6bea3f98fd98f56bba3ed4f89ee14f79edd73493d14f29ec96b1a3c566eebb766bcba32e7dd932e2d98765e2b7465b0b602d71d502d219448ce9c3960d93358cb9c2d788a321787a31d4c49a11782a3098c19c05,
    0xcf3d8cc7b0d3c0783d30c8c0da00,
    0x6aa93a98e99ea58da9e696198365,
    0x77b9aeb8fa13e76b919e1af793db7b618d74f50bd176f9abb8ee13b76ad19b12e3a38b6221e878e12b812dfa37b61e1e778dd2b716539c4b4d223477111d412cba32b60a1e278c92b217479a1b8c613176851911,
    0x73b93ed67adde48f89ce14f79eddaf6cbd463493d172f93bd66eddb48ec9cb18e3988d2e2eb847a0a3814df9e7dadecb7461c9371713934d652dd448d09c414cb9e2dacacb246089321687a31d746d9144c49a11,
    0x77eabf967acbe82f6ddd82f29dc96af93bd4ec98b16abd3ac4e8d8a04e7dc9c624e3908e39a8d7a093814df987d71ca3714dbd86c718e360617e35c8d4da50793934d4d09c4174dab35649cb242c5dd142c19d05,
    0x73ea3f98fd9ef56bad3e84f9d8e48f6dad87b5d3d48f29ac97b193c566f8bbd66bcbacae7d99c2e39d8d65c8b71658cb60ad4d9502d09d418ce9e3968d93354cad828709e324786d3184c5dc1478293094c19c05,
    0x73e93f94fd9ef573b93ed4f89ee18f798dd73493d14f29ec96b1a3c576ecbb776bcba3ae7dd932e2d98765e2b7465b2b602d71950ad21d448ce9c3960d93358cb9c2d6089321787a31d8c49c1160293094c19a05,
    0x77e8bf677b8be22f799d2af29dc672ed3b84eddeb472bd3ac4e8dea04e7de9c6a4e3908e2d888721d3848dedc7861dd3748dbdc6c618d360617d35c4d4da50792e3488d1dc4464e6b3564b6b21ac75d112c25905,
    0xcfde3c78cd330603e30c8c0da00,
    0x6aa93a94e998a58e69e997a5b395,
    0x6bba3ed77adde48f89ce18f798dd2f6cbd463493d16afa3bd76eddb48ec9cb18e3988d2e2cb8462093818df987d2decb7461c9371713934d652d9444d09a414cb9e2dacaeb24788a321687a31d746dd148c49c11,
    0x67b9ceb4fa13e76b919e1af793db7b61ed78f52bd166f9cbb4ee13b76ad19b1ae3938b7a21e878e12b812dfa37b61e18774dd0b716539c4b4d213476911941acb932b78a1e278c92b217479a1b8c623177051d11,
    0x6bea3f94fd9ef567acbe77762bd44f29ac963193c56afa3bd4ec9eb176beba36670b904e39a8d62093814df9e7d71c9371adbd9632d71d50613934d8d09c418ce983968da335acad9272c61d14782a3094c19a05,
    0x67e8bf66bae3e84f9dee44f6dad8635d3d47726bc566f8bb272bd3ac8e8d8a08e7dc9c7a4e3907636b81adf99724dbde6c718d360617d35c8d4dc502d35d412ce9d364cade28709d324606d3188c5dc14ac25905,
    0x67e8bf973ba3ed4f898e18f79edd734a3d1771abc576eebb86abd3ac8e8dea04e7d89c6a4d390661cb84aded9784dbdc6c798d360617e35c4d4dc502d1dd44ace99394cb9c2d7889321607a31d4c49c112c19d05,
    0x6be93f98fd9ef577babed6748bd14f298c96b193c572ee3b84edd8b466bcbac764eb908e2de88721e3844dedc7879dd374adbd96c2d4dd50612e3484d1dc444ce9c3978d9335acb992d2c49d11602a3094c19c05
  ]

def decodeRay : ℕ → ℕ → Ray
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then [] else
      (code % 256, (((code / 256 % 8 : ℕ) : ℤ) - 3, ((code / 2048 % 8 : ℕ) : ℤ) - 3)) ::
        decodeRay fuel (code / 16384)

def liftRay (h : H) : Ray :=
  decodeRay 48 (liftCodes.getD (24 * h.left.toAdd.1.val + 8 * h.left.toAdd.2.val + qCode h.right) 0)

theorem lift_generators :
    liftRay 1 = rayOne ∧ liftRay tx = translationRay (1,0) ∧
    liftRay ty = translationRay (0,1) ∧ liftRay qi = liftI ∧ liftRay qj = liftJ := by
  decide +kernel

def allH : List H :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 8).map fun q => elt a b q

theorem allH_complete : ∀ h : H, h ∈ allH := by decide +kernel

def txA : Multiplicative Translations := Multiplicative.ofAdd (1,0)
def tyA : Multiplicative Translations := Multiplicative.ofAdd (0,1)
def trWord (a : Multiplicative Translations) : List (Multiplicative Translations) :=
  List.replicate a.toAdd.1.val txA ++ List.replicate a.toAdd.2.val tyA
def qWord (q : Q) : List Q :=
  List.replicate (2 * bit (qCode q) 0 + bit (qCode q) 1) (qOf 2) ++
    List.replicate (bit (qCode q) 2) (qOf 4)

theorem trWord_product : ∀ a, (trWord a).prod = a := by decide +kernel
theorem qWord_product : ∀ q, (qWord q).prod = q := by decide +kernel
theorem trWord_mem (a : Multiplicative Translations) :
    ∀ g ∈ trWord a, g ∈ [txA, tyA] := by
  intro g hg
  simp only [trWord, List.mem_append, List.mem_replicate] at hg
  rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem qWord_mem (q : Q) : ∀ g ∈ qWord q, g ∈ [qOf 2, qOf 4] := by
  intro g hg
  simp only [qWord, List.mem_append, List.mem_replicate] at hg
  rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

def trRay (a : Multiplicative Translations) : Ray :=
  liftRay (SemidirectProduct.inl (φ := dualAction) a)

def qRay (q : Q) : Ray := liftRay (SemidirectProduct.inr (φ := dualAction) q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem tr_steps : ∀ g ∈ [txA, tyA], ∀ a, rayMul (trRay g) (trRay a) = trRay (g * a) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem q_steps : ∀ g ∈ [qOf 2, qOf 4], ∀ q, rayMul (qRay g) (qRay q) = qRay (g * q) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cross_steps : ∀ g ∈ [txA, tyA], ∀ q,
    rayMul (qRay q) (trRay g) = rayMul (trRay (dualAction q g)) (qRay q) := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem lift_decomposition : ∀ h : H, rayMul (trRay h.left) (qRay h.right) = liftRay h := by
  decide +kernel

def rayKey (r : Ray) : ℕ :=
  r.foldr (fun (m, (a,b)) acc =>
    m + 256 * (a + 3).toNat + 2048 * (b + 3).toNat + 16384 * acc) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem distinct_rays :
    ∀ a b : H, liftRay a = liftRay b → a = b := by
  have cert : keysDistinct ((allH.map liftRay).map rayKey) = true := by decide +kernel
  have nd := nodup_of_keysDistinct rayKey cert
  exact fun a b h => List.inj_on_of_nodup_map nd (allH_complete a) (allH_complete b) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem negative_scalar_absent : ∀ h : H, liftRay h ≠ rayMinus := by decide +kernel

/-- The action on weights uses the original matrices, before inverse transpose. -/
def labelAct (q : Q) (v : Translations) : Translations :=
  let v := if bit (qCode q) 2 = 1 then labelJ v else v
  let v := if bit (qCode q) 1 = 1 then dualI v else v
  if bit (qCode q) 0 = 1 then -v else v

theorem weight_action_dual : ∀ (q : Q) (a v : Translations),
    dot (dualAct q a) (labelAct q v) = dot a v := by decide +kernel

def vectorTrace (h : H) : ℤ :=
  (planes.filter fun v => labelAct h.right v == v).foldl
    (fun t v => t + if dot h.left.toAdd v = 0 then 2 else -1) 0

def halfNumerator (plus : Bool) (r : Ray) : Entry :=
  let a := rayCoeff r 0
  let b := rayCoeff r 255
  if plus then a + b else a - b

/-- The integral characters on this subgroup, including their spin sheet. -/
def halfTrace (h : H) : ℤ :=
  let r := liftRay h
  8 * (rayCoeff r 0).1 / (Int.sqrt (rayNorm r))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem half_trace_certificate : ∀ h : H,
    let r := liftRay h
    let root := Int.sqrt (rayNorm r)
    rayCoeff r 255 = (0,0) ∧ (rayCoeff r 0).2 = 0 ∧ rayNormCross r = 0 ∧
      0 < root ∧ root * root = rayNorm r ∧ 8 * (rayCoeff r 0).1 = halfTrace h * root := by
  decide +kernel

def traceTriple (h : H) : ℤ × ℤ × ℤ := (vectorTrace h, halfTrace h, halfTrace h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem character_off_translations : ∀ h : H, h.right ≠ 1 → traceTriple h = (0,0,0) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem characters_inverse : ∀ h : H, traceTriple h⁻¹ = traceTriple h := by decide +kernel

def characterSquare (f : H → ℤ) : ℤ := (allH.map fun h => f h * f h).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem allH_nodup : allH.Nodup := by decide +kernel

theorem character_sums : characterSquare vectorTrace = 72 ∧ characterSquare halfTrace = 72 := by
  decide +kernel

def planeImplementer (c : Fin 4) : Ray :=
  let selected := [0,1,2,3].filter fun k => (bit c 0 * bit k 0 + bit c 1 * bit k 1) % 2 == 1
  blade (selected.foldl (fun mask k => mask + planeMask k) 0)

/-- Output codes list the sign on `i` first, and the sign on `j` second. -/
def implementedSign (c : Fin 4) : Fin 4 := ![0, 3, 1, 2] c

def twistRay (c l : Fin 4) (h : H) : Ray :=
  let r := liftRay h
  let r := if signForm c h = 1 then r else rayMul rayOmega r
  if signForm l h = 1 then r else rayNeg r

def centerImageSize (c l : Fin 4) : ℕ :=
  (((List.finRange 8).map fun q => centerForm c l (elt 0 0 q)).eraseDups).length

def centralParameters : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun c => (List.finRange 4).map fun l => (c,l)

theorem central_twist_inventory :
    (centralParameters.filter (fun (c,l) => centerImageSize c l == 4)).length = 6 ∧
    (centralParameters.filter (fun (c,l) => centerImageSize c l == 4 && l == implementedSign c)).length = 3 ∧
    (centralParameters.filter (fun (c,l) => centerImageSize c l == 2 && l != implementedSign c)).length = 9 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem twistRay_product : ∀ (g : H), g ∈ generators → ∀ a b : Bool,
    let r := if a then liftRay g else rayMul rayOmega (liftRay g)
    (if b then r else rayNeg r) =
      rayMul (if b then rayOne else rayMinus)
        (rayMul (if a then rayOne else rayOmega) (liftRay g)) := by
  intro g hg
  simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem implementer_certificate : ∀ (c : Fin 4) (g : H), g ∈ generators →
    rayMul (planeImplementer c) (liftRay g) =
      rayMul (twistRay c (implementedSign c) g) (planeImplementer c) := by
  intro c g hg
  simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> revert c <;> decide +kernel

theorem signs_distinct : ∀ c d : Fin 4,
    (signForm c qi = signForm d qi ∧ signForm c qj = signForm d qj) → c = d := by
  decide +kernel

def collisionA : Ray := blade (planeMask 1 + planeMask 3)
def collisionB : Ray :=
  rayMul (blade (planeMask 1))
    (rayMul [(0,(1,0)), (planeMask 2,(1,0))] [(0,(1,0)), (planeMask 3,(1,0))])

def rayVectorTrace (r : Ray) : Entry :=
  (List.range 8).foldl (fun t i =>
    t + rayCoeff (rayMul (rayMul r (blade (1 <<< i))) (rayAdj r)) (1 <<< i)) (0,0)

theorem collision_certificate :
    rayVectorTrace collisionA = (0,0) ∧ rayVectorTrace collisionB = (0,0) ∧
    rayVectorTrace (rayMul collisionA collisionA) = (8,0) ∧
    rayVectorTrace (rayMul collisionB collisionB) = (0,0) ∧
    halfNumerator true collisionA = (0,0) ∧ halfNumerator false collisionA = (0,0) ∧
    halfNumerator true collisionB = (0,0) ∧ halfNumerator false collisionB = (0,0) := by
  decide +kernel

end DyadicSpinAcceptability.Spin8
