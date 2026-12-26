import ShadowOrientedRegion42ThirdSource
namespace ShadowOrientedRegion42IndependentSeedRows
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Row where
  root : Prog
  rev : Bool
  seed : Prog
  regionSource : Prog
  sk : Nat
  sl : Nat
  knownStart : Prog
  pk : Nat
  pl : Nat
  badStart : Prog
  qk : Nat
  ql : Nat
  meeting : Prog
  P : List Edge
  Q : List Edge

def valid (s : Row) : Bool :=
  decide (s.root.d%8192=0 ∧ s.root.d%3=0 ∧
    0<s.regionSource.a ∧ 42*(s.regionSource.a+1)≤(price s.root s.rev).a ∧
    42*s.regionSource.d≤(price s.root s.rev).d) &&
  meet s.seed s.sk s.regionSource s.sl &&
  meet s.seed s.pk s.knownStart s.pl &&
  meet (badArm s.root s.rev) s.qk s.badStart s.ql &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) false s.knownStart s.meeting s.P &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) true s.badStart s.meeting s.Q

theorem convOfMeet {x y : Prog} {k l : Nat} (ok : meet x k y l=true) (t : Nat) :
    Converges (x.at t) ↔ Converges (y.at t) := by
  have E := meet_sound x k y l ok t
  have H := converges_shift (x.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (y.at t) l)

theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬WMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨h8,h3,pos,p0,p1⟩:=ok.1.1.1.1.1
  have P := priceAt s.root s.rev t h8 h3
  have regionPrice : 42*(s.regionSource.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.regionSource.at t := by unfold Prog.at; omega
  have init : ¬Converges ((badArm s.root s.rev).at t) := by
    rw [badValue]
    have M := LM.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have P0 : (price s.root s.rev).at t≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by rw [P]; exact Nat.le_refl _
  have regionConv:=ShadowOrientedRegion42V2.region LM termPos regionPrice
  have seed:= (convOfMeet ok.1.1.1.1.2 t).mpr regionConv
  have C : State s.knownStart false t := (convOfMeet ok.1.1.1.2 t).mp seed
  have N : State s.badStart true t := fun h => init ((convOfMeet ok.1.1.2 t).mpr h)
  exact ShadowOrientedNarrowExternalPathV2.pathSound ok.2 t LM P0 N
    (ShadowOrientedNarrowExternalPathV2.pathSound ok.1.2 t LM P0 C)

def row0 : Row := ⟨⟨1421402826053,2507653251072⟩,false,⟨145715999089664,257073640316928⟩,⟨2276812485776,4016775629952⟩,6,0,⟨145715999089664,257073640316928⟩,0,0,⟨25585250868967,45137758519296⟩,0,1,⟨172700443365527,304679870005248⟩,[⟨.backward,⟨291431998179328,514147280633856⟩⟩,
  ⟨.backward,⟨582863996358656,1028294561267712⟩⟩,
  ⟨.backward,⟨388575997572437,685529707511808⟩⟩,
  ⟨.backward,⟨259050665048291,457019805007872⟩⟩,
  ⟨.backward,⟨172700443365527,304679870005248⟩⟩],[⟨.backward,⟨51170501737934,90275517038592⟩⟩,
  ⟨.backward,⟨34113667825289,60183678025728⟩⟩,
  ⟨.lift ⟨11371222608429,20061226008576⟩,⟨307023010427603,541653102231552⟩⟩,
  ⟨.forward,⟨460534515641405,812479653347328⟩⟩,
  ⟨.forward,⟨690801773462108,1218719480020992⟩⟩,
  ⟨.forward,⟨345400886731054,609359740010496⟩⟩,
  ⟨.forward,⟨172700443365527,304679870005248⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨2072988132265,2507653251072⟩,true,⟨5903157611024,7140934453248⟩,⟨368947350689,446308403328⟩,4,0,⟨1749083736599,2115832430592⟩,0,3,⟨6218964396797,7522959753216⟩,0,0,⟨1554741099199,1880739938304⟩,[⟨.backward,⟨3498167473198,4231664861184⟩⟩,
  ⟨.backward,⟨6996334946396,8463329722368⟩⟩,
  ⟨.backward,⟨13992669892792,16926659444736⟩⟩,
  ⟨.backward,⟨27985339785584,33853318889472⟩⟩,
  ⟨.drop ⟨1036494066132,1253826625536⟩,⟨3109482198398,3761479876608⟩⟩,
  ⟨.forward,⟨1554741099199,1880739938304⟩⟩],[⟨.forward,⟨9328446595196,11284439629824⟩⟩,
  ⟨.forward,⟨4664223297598,5642219814912⟩⟩,
  ⟨.forward,⟨2332111648799,2821109907456⟩⟩,
  ⟨.backward,⟨1554741099199,1880739938304⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬WMin (row1.root.at t) row1.rev := exclude row1 ok1 t

def row2 : Row := ⟨⟨1456244933729,2507653251072⟩,false,⟨895727157206336,1542441841901568⟩,⟨2624200655878,4518872583696⟩,10,0,⟨223931789301584,385610460475392⟩,2,0,⟨39318613210703,67706637778944⟩,0,0,⟨49762619844797,85691213438976⟩,[⟨.drop ⟨8293769974132,14281868906496⟩,⟨24881309922398,42845606719488⟩⟩,
  ⟨.forward,⟨12440654961199,21422803359744⟩⟩,
  ⟨.forward,⟨18660982441799,32134205039616⟩⟩,
  ⟨.backward,⟨37321964883598,64268410079232⟩⟩,
  ⟨.backward,⟨74643929767196,128536820158464⟩⟩,
  ⟨.backward,⟨49762619844797,85691213438976⟩⟩],[⟨.forward,⟨58977919816055,101559956668416⟩⟩,
  ⟨.forward,⟨88466879724083,152339935002624⟩⟩,
  ⟨.forward,⟨132700319586125,228509902503936⟩⟩,
  ⟨.forward,⟨199050479379188,342764853755904⟩⟩,
  ⟨.forward,⟨99525239689594,171382426877952⟩⟩,
  ⟨.forward,⟨49762619844797,85691213438976⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel
theorem exclude2 (t : Nat) : ¬WMin (row2.root.at t) row2.rev := exclude row2 ok2 t

def row3 : Row := ⟨⟨1831537382879,2507653251072⟩,true,⟨250348266022400,342764853755904⟩,⟨488961457075,669462604992⟩,9,0,⟨3911691656600,5355700839936⟩,6,0,⟨3663074765759,5015306502144⟩,0,1,⟨27816474002485,38084983750656⟩,[⟨.backward,⟨2607794437733,3570467226624⟩⟩,
  ⟨.backward,⟨5215588875466,7140934453248⟩⟩,
  ⟨.backward,⟨10431177750932,14281868906496⟩⟩,
  ⟨.backward,⟨20862355501864,28563737812992⟩⟩,
  ⟨.backward,⟨41724711003728,57127475625984⟩⟩,
  ⟨.backward,⟨27816474002485,38084983750656⟩⟩],[⟨.lift ⟨1221024921919,1671768834048⟩,⟨32967672891833,45137758519296⟩⟩,
  ⟨.forward,⟨49451509337750,67706637778944⟩⟩,
  ⟨.forward,⟨24725754668875,33853318889472⟩⟩,
  ⟨.forward,⟨37088632003313,50779978334208⟩⟩,
  ⟨.forward,⟨55632948004970,76169967501312⟩⟩,
  ⟨.forward,⟨27816474002485,38084983750656⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel
theorem exclude3 (t : Nat) : ¬WMin (row3.root.at t) row3.rev := exclude row3 ok3 t
end ShadowOrientedRegion42IndependentSeedRows
