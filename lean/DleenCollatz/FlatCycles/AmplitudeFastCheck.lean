import DleenCollatz.FlatCycles.AmplitudeGroups

/-! # Pure natural-number evaluation of the grouped amplitude certificates

The executable path uses only lists, natural arithmetic, and the numerator and
denominator fields of its rational inputs. Finset and rational arithmetic occur
only in the soundness proofs, never in the certificate loop.
-/
namespace Collatz.FlatCycles.AmplitudeGroups
open scoped BigOperators

/-- Tail-recursive count of the first `M` allowed positions, with an accumulator. -/
def allowedCountAux (K R S r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | M+1, acc => allowedCountAux K R S r M (acc+if (r+M*K)%R < S then 1 else 0)

theorem allowedCountAux_eq (K R S r M acc : ℕ) :
    allowedCountAux K R S r M acc = acc+(PhaseEncoding.allowed K R M S r).card := by
  induction M generalizing acc with
  | zero => simp [allowedCountAux, PhaseEncoding.allowed]
  | succ M ih =>
    rw [allowedCountAux, ih]
    simp only [PhaseEncoding.allowed, Finset.card_filter, Finset.sum_range_succ]
    omega

/-- Duplicates are harmless: this list has exactly two entries per column. -/
def breaksList (K R M S : ℕ) : List ℕ :=
  (List.range M).flatMap fun j => [PhaseEncoding.lowerBreak K R j, PhaseEncoding.upperBreak K R S j]

theorem breaks_subset_breaksList (K R M S : ℕ) :
    PhaseEncoding.breaks K R M S ⊆ (breaksList K R M S).toFinset := by
  intro r hr
  apply List.mem_toFinset.mpr
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj), by simp⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj), by simp⟩

/-- The residue table is computed once per group. -/
def residues (K R M : ℕ) : List ℕ := (List.range M).map fun j => j*K%R

/-- With `r,q<R`, one comparison replaces the inner modulo operation. -/
def visitBit (R S r q : ℕ) : ℕ :=
  if r+q < R then (if r+q < S then 1 else 0) else (if r+q < R+S then 1 else 0)

def allowedCountResidues (R S r : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => visitBit R S r q+allowedCountResidues R S r qs

private theorem visitBit_eq {R S r q : ℕ} (hr : r < R) (hq : q < R) :
    visitBit R S r q = if (r+q)%R < S then 1 else 0 := by
  by_cases hw : r+q < R
  · rw [Nat.mod_eq_of_lt hw]
    unfold visitBit
    split_ifs <;> omega
  · have he : (r+q)%R = r+q-R := by
      rw [show r+q = (r+q-R)+R by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show r+q-R < R by omega)]
      omega
    rw [he]
    unfold visitBit
    split_ifs <;> omega

private theorem allowedCountResidues_append (R S r : ℕ) (xs ys : List ℕ) :
    allowedCountResidues R S r (xs++ys) = allowedCountResidues R S r xs+allowedCountResidues R S r ys := by
  induction xs with
  | nil => simp [allowedCountResidues]
  | cons q qs ih => simp only [List.cons_append, allowedCountResidues, ih, Nat.add_assoc]

theorem allowedCountResidues_eq {K R S r : ℕ} (hR : 0 < R) (hr : r < R) (M : ℕ) :
    allowedCountResidues R S r (residues K R M) = (PhaseEncoding.allowed K R M S r).card := by
  induction M with
  | zero => simp [residues, allowedCountResidues, PhaseEncoding.allowed]
  | succ M ih =>
    have he : residues K R (M+1) = residues K R M++[M*K%R] := by
      simp only [residues, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [he, allowedCountResidues_append]
    simp only [allowedCountResidues, Nat.add_zero, visitBit_eq hr (Nat.mod_lt _ hR), ih,
      PhaseEncoding.allowed, Finset.card_filter, Finset.sum_range_succ]
    have hm : (r+M*K%R)%R = (r+M*K)%R := by simp only [Nat.add_mod, Nat.mod_mod]
    rw [hm]

def checkVisitsRaw (K R M S N : ℕ) : Bool :=
  decide (0 < R) &&
    (breaksList K R M S).all fun r => decide (allowedCountResidues R S r (residues K R M) ≤ N)

theorem checkVisitsRaw_sound {K R M S N : ℕ} (h : checkVisitsRaw K R M S N = true) :
    ∀ r ∈ PhaseEncoding.breaks K R M S, (PhaseEncoding.allowed K R M S r).card ≤ N := by
  have hh : 0 < R ∧ ∀ r ∈ breaksList K R M S,
      allowedCountResidues R S r (residues K R M) ≤ N := by
    simpa only [checkVisitsRaw, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h
  intro r hr
  have hm := List.mem_toFinset.mp (breaks_subset_breaksList K R M S hr)
  have hrR : r < R := by
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ hh.1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ hh.1
  simpa only [allowedCountResidues_eq hh.1 hrR] using hh.2 r hm

/-- A literal avoids re-evaluating the scale's power expression in inner kernel reductions. -/
def fastScale : ℕ := 340282366920938463463374607431768211456

/-- Shared literal residues for every certified window (at most 100 columns). -/
def cachedResidues : List ℕ := [
  0, 199052424305386198278438341857831005649, 57822481689833933093502076283893799842, 256874905995220131371940418141724805491,
  115644963379667866187004152567787599684, 314697387685054064465442494425618605333, 173467445069501799280506228851681399526, 32237502453949534095569963277744193719,
  231289926759335732374008305135575199368, 90059984143783467189072039561637993561, 289112408449169665467510381419468999210, 147882465833617400282574115845531793403,
  6652523218065135097637850271594587596, 205704947523451333376076192129425593245, 64475004907899068191139926555488387438, 263527429213285266469578268413319393087,
  122297486597733001284642002839382187280, 321349910903119199563080344697213192929, 180119968287566934378144079123275987122, 38890025672014669193207813549338781315,
  237942449977400867471646155407169786964, 96712507361848602286709889833232581157, 295764931667234800565148231691063586806, 154534989051682535380211966117126380999,
  13305046436130270195275700543189175192, 212357470741516468473714042401020180841, 71127528125964203288777776827082975034, 270179952431350401567216118684913980683,
  128950009815798136382279853110976774876, 328002434121184334660718194968807780525, 186772491505632069475781929394870574718, 45542548890079804290845663820933368911,
  244594973195466002569284005678764374560, 103365030579913737384347740104827168753, 302417454885299935662786081962658174402, 161187512269747670477849816388720968595,
  19957569654195405292913550814783762788, 219009993959581603571351892672614768437, 77780051344029338386415627098677562630, 276832475649415536664853968956508568279,
  135602533033863271479917703382571362472, 334654957339249469758356045240402368121, 193425014723697204573419779666465162314, 52195072108144939388483514092527956507,
  251247496413531137666921855950358962156, 110017553797978872481985590376421756349, 309069978103365070760423932234252761998, 167840035487812805575487666660315556191,
  26610092872260540390551401086378350384, 225662517177646738668989742944209356033, 84432574562094473484053477370272150226, 283484998867480671762491819228103155875,
  142255056251928406577555553654165950068, 1025113636376141392619288080228744261, 200077537941762339671057629938059749910, 58847595326210074486121364364122544103,
  257900019631596272764559706221953549752, 116670077016044007579623440648016343945, 315722501321430205858061782505847349594, 174492558705877940673125516931910143787,
  33262616090325675488189251357972937980, 232315040395711873766627593215803943629, 91085097780159608581691327641866737822, 290137522085545806860129669499697743471,
  148907579469993541675193403925760537664, 7677636854441276490257138351823331857, 206730061159827474768695480209654337506, 65500118544275209583759214635717131699,
  264552542849661407862197556493548137348, 123322600234109142677261290919610931541, 322375024539495340955699632777441937190, 181145081923943075770763367203504731383,
  39915139308390810585827101629567525576, 238967563613777008864265443487398531225, 97737620998224743679329177913461325418, 296790045303610941957767519771292331067,
  155560102688058676772831254197355125260, 14330160072506411587894988623417919453, 213382584377892609866333330481248925102, 72152641762340344681397064907311719295,
  271205066067726542959835406765142724944, 129975123452174277774899141191205519137, 329027547757560476053337483049036524786, 187797605142008210868401217475099318979,
  46567662526455945683464951901162113172, 245620086831842143961903293758993118821, 104390144216289878776967028185055913014, 303442568521676077055405370042886918663,
  162212625906123811870469104468949712856, 20982683290571546685532838895012507049, 220035107595957744963971180752843512698, 78805164980405479779034915178906306891,
  277857589285791678057473257036737312540, 136627646670239412872536991462800106733, 335680070975625611150975333320631112382, 194450128360073345966039067746693906575,
  53220185744521080781102802172756700768, 252272610049907279059541144030587706417, 111042667434355013874604878456650500610, 310095091739741212153043220314481506259
  ]

private theorem cachedResidues_checked : cachedResidues = residues FiniteAmplitude.betaLo fastScale 100 := by
  decide +kernel

theorem cachedResidues_eq {M : ℕ} (hM : M ≤ 100) :
    cachedResidues.take M = residues FiniteAmplitude.betaLo fastScale M := by
  rw [cachedResidues_checked]
  simp only [residues, ← List.map_take, List.take_range, Nat.min_eq_left hM]

def endpointList (R S : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun q => [(R-q)%R, (R+S-q)%R]

private theorem endpointList_eq (M S : ℕ) :
    endpointList fastScale S (residues FiniteAmplitude.betaLo fastScale M) =
      breaksList FiniteAmplitude.betaLo fastScale M S := by
  simp only [endpointList, residues, breaksList, List.flatMap_map,
    PhaseEncoding.lowerBreak, PhaseEncoding.upperBreak]

/-- Case analysis forces the breakpoint once. The successor branch carries a literal
predecessor, avoiding repeated reduction of its modulo expression in every column. -/
def checkAt (R S N : ℕ) (xs : List ℕ) : ℕ → Bool
  | 0 => decide (allowedCountResidues R S 0 xs ≤ N)
  | r+1 => decide (allowedCountResidues R S (r+1) xs ≤ N)

private theorem checkAt_eq (R S N : ℕ) (xs : List ℕ) (r : ℕ) :
    checkAt R S N xs r = decide (allowedCountResidues R S r xs ≤ N) := by
  cases r <;> rfl

/-- Width case analysis forces its value once before any point is checked. -/
def checkCachedWidth (M S N : ℕ) : Bool :=
  match S with
  | 0 => false
  | s+1 =>
    let xs := cachedResidues.take M
    (endpointList fastScale (s+1) xs).all (checkAt fastScale (s+1) N xs)

/-- Cached fixed-orbit checker; all executable data and operations are List/Nat. -/
def checkVisitsCached (K R M S N : ℕ) : Bool :=
  decide (K = FiniteAmplitude.betaLo ∧ R = fastScale ∧ M ≤ 100) && checkCachedWidth M S N

theorem checkVisitsCached_sound {K R M S N : ℕ} (h : checkVisitsCached K R M S N = true) :
    ∀ r ∈ PhaseEncoding.breaks K R M S, (PhaseEncoding.allowed K R M S r).card ≤ N := by
  have hh : (K = FiniteAmplitude.betaLo ∧ R = fastScale ∧ M ≤ 100) ∧
      checkCachedWidth M S N = true := by
    simpa only [checkVisitsCached, Bool.and_eq_true, decide_eq_true_eq] using h
  rcases hh.1 with ⟨rfl, rfl, hM⟩
  cases S with
  | zero => simp [checkCachedWidth] at hh
  | succ S =>
    have hall : ∀ r ∈ endpointList fastScale (S+1) (cachedResidues.take M),
        allowedCountResidues fastScale (S+1) r (cachedResidues.take M) ≤ N := by
      simpa only [checkCachedWidth, List.all_eq_true, checkAt_eq, decide_eq_true_eq] using hh.2
    simp only [cachedResidues_eq hM, endpointList_eq] at hall
    have hraw : checkVisitsRaw FiniteAmplitude.betaLo fastScale M (S+1) N = true := by
      simpa only [checkVisitsRaw, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using
        (And.intro (by decide : 0 < fastScale) hall)
    exact checkVisitsRaw_sound hraw

/-- The already-proved 41-grid estimate is a constant-cost Nat certificate. -/
def gridBudget (M S : ℕ) : ℕ := ((M+40)/41)*((41*S+fastScale-1)/fastScale+1)

def checkGridVisitsFast (K R M S N : ℕ) : Bool :=
  decide (K = FiniteAmplitude.betaLo ∧ R = fastScale ∧ 0 < S ∧ gridBudget M S ≤ N)

private theorem le_ceil_div_mul (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n ≤ (n+d-1)/d*d := by
  have hh := Nat.div_add_mod (n+d-1) d
  have hr := Nat.mod_lt (n+d-1) hd
  have he : n+d-1+1 = n+d := by omega
  nlinarith only [hh, hr, he]

theorem checkGridVisitsFast_sound {K R M S N : ℕ} (h : checkGridVisitsFast K R M S N = true) :
    ∀ r ∈ PhaseEncoding.breaks K R M S, (PhaseEncoding.allowed K R M S r).card ≤ N := by
  have hh : K = FiniteAmplitude.betaLo ∧ R = fastScale ∧ 0 < S ∧ gridBudget M S ≤ N :=
    of_decide_eq_true h
  rcases hh with ⟨rfl, rfl, hS, hN⟩
  have hR : (0 : ℝ) < fastScale := by norm_num [fastScale]
  have herr : |(FiniteAmplitude.betaLo : ℝ)/fastScale-(65 : ℝ)/41| < 1/(41 : ℝ)^2 := by
    norm_num [FiniteAmplitude.betaLo, fastScale]
  have hv := RotationCount.reduced_rational_grid (65 : ℤ) (by decide : 0 < 41)
    (by decide : IsCoprime (41 : ℤ) 65)
    (div_pos (Nat.cast_pos.mpr hS) hR)
    (by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using herr) M
  have hB : ⌈(M : ℝ)/41⌉₊ ≤ (M+40)/41 := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 41)).mpr
    exact_mod_cast le_ceil_div_mul M (by decide : 0 < 41)
  have hT : ⌈((S : ℝ)/fastScale)*41⌉₊ ≤ (41*S+fastScale-1)/fastScale := by
    apply Nat.ceil_le.mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hR).mpr
    have hc := le_ceil_div_mul (41*S) (by decide : 0 < fastScale)
    have hc' : S*41 ≤ (41*S+fastScale-1)/fastScale*fastScale := by
      simpa only [Nat.mul_comm] using hc
    exact_mod_cast hc'
  have hprod := Nat.mul_le_mul hB (Nat.add_le_add_right hT 1)
  have hmax : RotationCount.maxVisits ((FiniteAmplitude.betaLo : ℝ)/fastScale) M ((S : ℝ)/fastScale) ≤ N :=
    hv.trans (hprod.trans hN)
  intro r _
  rw [RotationCount.allowed_eq_visits (by decide : 0 < fastScale)]
  exact (RotationCount.visit_le_max _ _ _ _).trans hmax

/-- Fast arithmetic when the grid budget suffices, exact cached visits otherwise. -/
def checkVisitsFast (K R M S N : ℕ) : Bool :=
  checkGridVisitsFast K R M S N || checkVisitsCached K R M S N

theorem checkVisitsFast_sound {K R M S N : ℕ} (h : checkVisitsFast K R M S N = true) :
    ∀ r ∈ PhaseEncoding.breaks K R M S, (PhaseEncoding.allowed K R M S r).card ≤ N := by
  have hh : checkGridVisitsFast K R M S N = true ∨ checkVisitsCached K R M S N = true := by
    simpa only [checkVisitsFast, Bool.or_eq_true] using h
  exact hh.elim checkGridVisitsFast_sound checkVisitsCached_sound

/-- Every inequality is denominator-cleared before evaluation. The `m≤100` guard
bounds the certificate loop independently of the correctness specification. -/
def FastArithmetic (start : ℕ) (dl dh : ℚ) (G : Group) : Prop :=
  let l := dl.num.toNat
  let L := dl.den
  let h := dh.num.toNat
  let H := dh.den
  0 < start ∧ start ≤ G.last ∧ 0 < l ∧ 0 < h ∧ l*H < h*L ∧
  0 < G.m ∧ G.m ≤ 100 ∧ G.width ≤ fastScale ∧
  281*H*start+1000*h*start+1000*H ≤ 1000*H*start ∧
  143*G.last*L ≤ 207*2^G.n*l ∧
  (G.n+1)*fastScale ≤ G.m*FiniteAmplitude.betaLo ∧
  fastScale*(281*H*start+1000*h*start+1000*H+1000*G.m*h)+
    1000*G.m*H*start ≤ 1000*G.width*H*start ∧
  2*G.m*2^G.visits < start

instance (start : ℕ) (dl dh : ℚ) (G : Group) : Decidable (FastArithmetic start dl dh G) := by
  unfold FastArithmetic
  infer_instance

/-- Pure List/Nat checker. No Finset, Multiset, quotient, or rational arithmetic
is evaluated by either Boolean branch. -/
def checkValidFast (start : ℕ) (dl dh : ℚ) (G : Group) : Bool :=
  decide (FastArithmetic start dl dh G) &&
    checkVisitsFast FiniteAmplitude.betaLo fastScale G.m G.width G.visits

private theorem rat_nat_fraction {q : ℚ} (hq : 0 < q.num.toNat) :
    q = (q.num.toNat : ℚ)/q.den := by
  have hnum : 0 ≤ q.num := by omega
  have he : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum
  rw [show (q.num.toNat : ℚ) = (q.num : ℚ) by exact_mod_cast he]
  exact (Rat.num_div_den q).symm

private theorem cap_sound {h H r : ℕ} (hH : 0 < H) (hr : 0 < r)
    (hc : 281*H*r+1000*h*r+1000*H ≤ 1000*H*r) :
    (281/1000 : ℚ)+(h : ℚ)/H+1/r ≤ 1 := by
  have hHQ : (0 : ℚ) < H := Nat.cast_pos.mpr hH
  have hrQ : (0 : ℚ) < r := Nat.cast_pos.mpr hr
  have he : (281/1000 : ℚ)+(h : ℚ)/H+1/r =
      ((281*H*r+1000*h*r+1000*H : ℕ) : ℚ)/(1000*(H : ℚ)*r) := by
    push_cast
    field_simp
  rw [he]
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast hc

private theorem size_sound {l L n last : ℕ} (hL : 0 < L)
    (hc : 143*last*L ≤ 207*2^n*l) :
    (143/207 : ℚ)*last ≤ 2^n*((l : ℚ)/L) := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 207) (Nat.cast_pos.mpr hL)).mpr
  have he : 143*last*L ≤ (2^n*l)*207 := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hc
  exact_mod_cast he

private theorem transport_sound {D h H r m W : ℕ} (hD : 0 < D) (hH : 0 < H) (hr : 0 < r)
    (hc : D*(281*H*r+1000*h*r+1000*H+1000*m*h)+1000*m*H*r ≤ 1000*W*H*r) :
    (D : ℚ)*(281/1000+(h : ℚ)/H+1/r+m*((h : ℚ)/H/r+1/D)) ≤ W := by
  have hDQ : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hHQ : (0 : ℚ) < H := Nat.cast_pos.mpr hH
  have hrQ : (0 : ℚ) < r := Nat.cast_pos.mpr hr
  have he : (D : ℚ)*(281/1000+(h : ℚ)/H+1/r+m*((h : ℚ)/H/r+1/D)) =
      ((D*(281*H*r+1000*h*r+1000*H+1000*m*h)+1000*m*H*r : ℕ) : ℚ)/
        (1000*(H : ℚ)*r) := by
    push_cast
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (show (0 : ℚ) < 1000*(H : ℚ)*r by positivity)).mpr
  have hn : D*(281*H*r+1000*h*r+1000*H+1000*m*h)+1000*m*H*r ≤ W*(1000*H*r) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hc
  exact_mod_cast hn

/-- Soundness separates the cheap executable certificate from its Finset/rational specification. -/
theorem checkValidFast_sound {start : ℕ} {dl dh : ℚ} {G : Group}
    (hcheck : checkValidFast start dl dh G = true) : Valid start dl dh G := by
  have hh : decide (FastArithmetic start dl dh G) = true ∧
      checkVisitsFast FiniteAmplitude.betaLo fastScale G.m G.width G.visits = true := by
    simpa only [checkValidFast, Bool.and_eq_true] using hcheck
  obtain ⟨hr, hlast, hl, hhpos, hlt, hm, _, hwidth, hcap, hsize, hwindow, htrans, hbudget⟩ :=
    of_decide_eq_true hh.1
  have hdl := rat_nat_fraction hl
  have hdh := rat_nat_fraction hhpos
  refine ⟨hr, hlast, ?_, ?_, hm, hwidth, ?_, ?_, hwindow, ?_, checkVisitsFast_sound hh.2, hbudget⟩
  · rw [hdl]
    exact div_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr (Rat.pos dl))
  · rw [hdl, hdh]
    apply (div_lt_div_iff₀ (Nat.cast_pos.mpr (Rat.pos dl)) (Nat.cast_pos.mpr (Rat.pos dh))).mpr
    exact_mod_cast hlt
  · rw [hdh]
    exact cap_sound (Rat.pos dh) hr hcap
  · rw [hdl]
    exact size_sound (Rat.pos dl) hsize
  · rw [hdh]
    exact transport_sound (by decide : 0 < fastScale) (Rat.pos dh) hr htrans

end Collatz.FlatCycles.AmplitudeGroups
