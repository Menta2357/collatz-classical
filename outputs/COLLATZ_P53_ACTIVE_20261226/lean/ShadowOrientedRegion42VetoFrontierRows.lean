import ShadowOrientedRegion42IndependentSeedRows
namespace ShadowOrientedRegion42VetoFrontierRows
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
inductive Link where
  | edge (e : Edge)
  | physical (q : Prog) (k l : Nat)

def dst : Link → Prog
  | .edge e => e.dst
  | .physical q _ _ => q

def stepOK (budget : Prog) (bad : Bool) (start : Prog) (e : Link) : Bool :=
  match e with
  | .edge e => ShadowOrientedNarrowExternalPathV2.stepOK budget bad start e
  | .physical q k l => meet start k q l

def pathOK (budget : Prog) (bad : Bool) (start terminal : Prog) : List Link → Bool
  | [] => meet start 0 terminal 0
  | e::es => stepOK budget bad start e && pathOK budget bad (dst e) terminal es

private theorem eqConv {p q : Prog} {k l : Nat} (h : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem stepSound {budget start : Prog} {a : Nat} {rev bad : Bool} {e : Link}
    (ok : stepOK budget bad start e=true) (t : Nat) (LM : WMin a rev)
    (B : budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev)
    (h : State start bad t) : State (dst e) bad t := by
  cases e with
  | edge e => exact ShadowOrientedNarrowExternalPathV2.stepSound ok t LM B h
  | physical q k l => exact stateEquiv (eqConv ok t) h

theorem pathSound {budget start terminal : Prog} {a : Nat} {rev bad : Bool} {es : List Link}
    (ok : pathOK budget bad start terminal es=true) (t : Nat) (LM : WMin a rev)
    (B : budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev)
    (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [pathOK,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound ok.1 t LM B h)

structure Row where
  root : Prog
  rev : Bool
  seed : Prog
  regionSource : Prog
  meeting : Prog
  R : List Link
  P : List Link
  Q : List Link

def valid (s : Row) : Bool :=
  decide (s.root.d%8192=0 ∧ s.root.d%3=0 ∧
    0<s.regionSource.a ∧ 42*(s.regionSource.a+1)≤(price s.root s.rev).a ∧
    42*s.regionSource.d≤(price s.root s.rev).d) &&
  pathOK (price s.root s.rev) true s.seed s.regionSource s.R &&
  pathOK (price s.root s.rev) false s.seed s.meeting s.P &&
  pathOK (price s.root s.rev) true (badArm s.root s.rev) s.meeting s.Q

theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬WMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨h8,h3,pos,p0,p1⟩:=ok.1.1.1
  have P := priceAt s.root s.rev t h8 h3
  have regionPrice : 42*(s.regionSource.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.regionSource.at t := by unfold Prog.at; omega
  have init : State (badArm s.root s.rev) true t := by
    change ¬Converges ((badArm s.root s.rev).at t)
    rw [badValue]
    have M := LM.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have P0 : (price s.root s.rev).at t≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by rw [P]; exact Nat.le_refl _
  have regionConv:=ShadowOrientedRegion42V2.region LM termPos regionPrice
  have seed : State s.seed false t := by
    apply Classical.byContradiction
    intro N
    exact pathSound ok.1.1.2 t LM P0 N regionConv
  exact pathSound ok.2 t LM P0 init (pathSound ok.1.2 t LM P0 seed)

def row0 : Row := ⟨⟨309903471237,2507653251072⟩,false,⟨1568886323141,12694994583552⟩,⟨588332371178,4760622968832⟩,⟨16734787446836,135413275557888⟩,[.edge ⟨.forward,⟨2353329484712,19042491875328⟩⟩,
  .physical ⟨588332371178,4760622968832⟩ 2 0],[.edge ⟨.backward,⟨3137772646282,25389989167104⟩⟩,
  .edge ⟨.backward,⟨6275545292564,50779978334208⟩⟩,
  .edge ⟨.backward,⟨4183696861709,33853318889472⟩⟩,
  .edge ⟨.backward,⟨8367393723418,67706637778944⟩⟩,
  .edge ⟨.backward,⟨16734787446836,135413275557888⟩⟩],[.physical ⟨5578262482279,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨11156524964558,90275517038592⟩⟩,
  .edge ⟨.backward,⟨7437683309705,60183678025728⟩⟩,
  .edge ⟨.backward,⟨4958455539803,40122452017152⟩⟩,
  .edge ⟨.lift ⟨1652818513267,13374150672384⟩,⟨44626099858229,361102068154368⟩⟩,
  .edge ⟨.forward,⟨66939149787344,541653102231552⟩⟩,
  .edge ⟨.forward,⟨33469574893672,270826551115776⟩⟩,
  .edge ⟨.forward,⟨16734787446836,135413275557888⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨275028597249,2507653251072⟩,false,⟨12530990462192,114254951251968⟩,⟨522124602591,4760622968832⟩,⟨4400457555995,40122452017152⟩,[.physical ⟨783186903887,7140934453248⟩ 4 0,
  .physical ⟨522124602591,4760622968832⟩ 0 1],[.physical ⟨3712886062871,33853318889472⟩ 0 3,
  .edge ⟨.backward,⟨7425772125742,67706637778944⟩⟩,
  .edge ⟨.backward,⟨14851544251484,135413275557888⟩⟩,
  .edge ⟨.backward,⟨29703088502968,270826551115776⟩⟩,
  .edge ⟨.backward,⟨59406177005936,541653102231552⟩⟩,
  .edge ⟨.backward,⟨39604118003957,361102068154368⟩⟩,
  .edge ⟨.drop ⟨1466819185331,13374150672384⟩,⟨4400457555995,40122452017152⟩⟩],[.physical ⟨4950514750495,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨9901029500990,90275517038592⟩⟩,
  .edge ⟨.backward,⟨6600686333993,60183678025728⟩⟩,
  .edge ⟨.backward,⟨4400457555995,40122452017152⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬WMin (row1.root.at t) row1.rev := exclude row1 ok1 t

def row2 : Row := ⟨⟨2496032613767,2507653251072⟩,false,⟨14215685745599,14281868906496⟩,⟨6318082553599,6347497291776⟩,⟨303267962572778,304679870005248⟩,[.physical ⟨6318082553599,6347497291776⟩ 0 2],[.edge ⟨.backward,⟨28431371491198,28563737812992⟩⟩,
  .edge ⟨.backward,⟨56862742982396,57127475625984⟩⟩,
  .edge ⟨.backward,⟨113725485964792,114254951251968⟩⟩,
  .edge ⟨.backward,⟨227450971929584,228509902503936⟩⟩,
  .edge ⟨.backward,⟨151633981286389,152339935002624⟩⟩,
  .edge ⟨.backward,⟨303267962572778,304679870005248⟩⟩],[.physical ⟨44928587047819,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨89857174095638,90275517038592⟩⟩,
  .edge ⟨.backward,⟨59904782730425,60183678025728⟩⟩,
  .edge ⟨.lift ⟨19968260910141,20061226008576⟩,⟨539143044573827,541653102231552⟩⟩,
  .edge ⟨.forward,⟨808714566860741,812479653347328⟩⟩,
  .edge ⟨.forward,⟨1213071850291112,1218719480020992⟩⟩,
  .edge ⟨.forward,⟨606535925145556,609359740010496⟩⟩,
  .edge ⟨.forward,⟨303267962572778,304679870005248⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel
theorem exclude2 (t : Nat) : ¬WMin (row2.root.at t) row2.rev := exclude row2 ok2 t

def row3 : Row := ⟨⟨1163004053673,2507653251072⟩,false,⟨35326248130340,76169967501312⟩,⟨981284670287,2115832430592⟩,⟨18608064858779,40122452017152⟩,[.edge ⟨.forward,⟨17663124065170,38084983750656⟩⟩,
  .edge ⟨.forward,⟨8831562032585,19042491875328⟩⟩,
  .edge ⟨.drop ⟨327094890095,705277476864⟩,⟨981284670287,2115832430592⟩⟩],[.physical ⟨15700554724595,33853318889472⟩ 0 2,
  .edge ⟨.backward,⟨31401109449190,67706637778944⟩⟩,
  .edge ⟨.backward,⟨62802218898380,135413275557888⟩⟩,
  .edge ⟨.backward,⟨125604437796760,270826551115776⟩⟩,
  .edge ⟨.backward,⟨251208875593520,541653102231552⟩⟩,
  .edge ⟨.backward,⟨167472583729013,361102068154368⟩⟩,
  .edge ⟨.drop ⟨6202688286259,13374150672384⟩,⟨18608064858779,40122452017152⟩⟩],[.physical ⟨20934072966127,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨41868145932254,90275517038592⟩⟩,
  .edge ⟨.backward,⟨27912097288169,60183678025728⟩⟩,
  .edge ⟨.backward,⟨18608064858779,40122452017152⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel
theorem exclude3 (t : Nat) : ¬WMin (row3.root.at t) row3.rev := exclude row3 ok3 t

def row4 : Row := ⟨⟨129020771649,2507653251072⟩,false,⟨5878508908292,114254951251968⟩,⟨163291914119,3173748645888⟩,⟨2064332346395,40122452017152⟩,[.edge ⟨.forward,⟨2939254454146,57127475625984⟩⟩,
  .edge ⟨.forward,⟨1469627227073,28563737812992⟩⟩,
  .edge ⟨.drop ⟨54430638039,1057916215296⟩,⟨163291914119,3173748645888⟩⟩],[.physical ⟨1741780417271,33853318889472⟩ 0 3,
  .edge ⟨.backward,⟨3483560834542,67706637778944⟩⟩,
  .edge ⟨.backward,⟨6967121669084,135413275557888⟩⟩,
  .edge ⟨.backward,⟨13934243338168,270826551115776⟩⟩,
  .edge ⟨.backward,⟨27868486676336,541653102231552⟩⟩,
  .edge ⟨.backward,⟨18578991117557,361102068154368⟩⟩,
  .edge ⟨.drop ⟨688110782131,13374150672384⟩,⟨2064332346395,40122452017152⟩⟩],[.physical ⟨2322373889695,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨4644747779390,90275517038592⟩⟩,
  .edge ⟨.backward,⟨3096498519593,60183678025728⟩⟩,
  .edge ⟨.backward,⟨2064332346395,40122452017152⟩⟩]⟩
theorem ok4 : valid row4=true := by decide +kernel
theorem exclude4 (t : Nat) : ¬WMin (row4.root.at t) row4.rev := exclude row4 ok4 t

def row5 : Row := ⟨⟨2311056405381,2507653251072⟩,false,⟨11699723052245,12694994583552⟩,⟨4387396144592,4760622968832⟩,⟨124797045890612,135413275557888⟩,[.edge ⟨.forward,⟨17549584578368,19042491875328⟩⟩,
  .physical ⟨4387396144592,4760622968832⟩ 2 0],[.edge ⟨.backward,⟨23399446104490,25389989167104⟩⟩,
  .edge ⟨.backward,⟨46798892208980,50779978334208⟩⟩,
  .edge ⟨.backward,⟨31199261472653,33853318889472⟩⟩,
  .edge ⟨.backward,⟨62398522945306,67706637778944⟩⟩,
  .edge ⟨.backward,⟨124797045890612,135413275557888⟩⟩],[.physical ⟨41599015296871,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨83198030593742,90275517038592⟩⟩,
  .edge ⟨.backward,⟨55465353729161,60183678025728⟩⟩,
  .edge ⟨.backward,⟨36976902486107,40122452017152⟩⟩,
  .edge ⟨.lift ⟨12325634162035,13374150672384⟩,⟨332792122374965,361102068154368⟩⟩,
  .edge ⟨.forward,⟨499188183562448,541653102231552⟩⟩,
  .edge ⟨.forward,⟨249594091781224,270826551115776⟩⟩,
  .edge ⟨.forward,⟨124797045890612,135413275557888⟩⟩]⟩
theorem ok5 : valid row5=true := by decide +kernel
theorem exclude5 (t : Nat) : ¬WMin (row5.root.at t) row5.rev := exclude row5 ok5 t

def row6 : Row := ⟨⟨1280405512425,2507653251072⟩,false,⟨38892317439932,76169967501312⟩,⟨1080342151109,2115832430592⟩,⟨20486488198811,40122452017152⟩,[.edge ⟨.forward,⟨19446158719966,38084983750656⟩⟩,
  .edge ⟨.forward,⟨9723079359983,19042491875328⟩⟩,
  .edge ⟨.drop ⟨360114050369,705277476864⟩,⟨1080342151109,2115832430592⟩⟩],[.physical ⟨17285474417747,33853318889472⟩ 0 2,
  .edge ⟨.backward,⟨34570948835494,67706637778944⟩⟩,
  .edge ⟨.backward,⟨69141897670988,135413275557888⟩⟩,
  .edge ⟨.backward,⟨138283795341976,270826551115776⟩⟩,
  .edge ⟨.backward,⟨276567590683952,541653102231552⟩⟩,
  .edge ⟨.backward,⟨184378393789301,361102068154368⟩⟩,
  .edge ⟨.drop ⟨6828829399603,13374150672384⟩,⟨20486488198811,40122452017152⟩⟩],[.physical ⟨23047299223663,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨46094598447326,90275517038592⟩⟩,
  .edge ⟨.backward,⟨30729732298217,60183678025728⟩⟩,
  .edge ⟨.backward,⟨20486488198811,40122452017152⟩⟩]⟩
theorem ok6 : valid row6=true := by decide +kernel
theorem exclude6 (t : Nat) : ¬WMin (row6.root.at t) row6.rev := exclude row6 ok6 t

def row7 : Row := ⟨⟨292473761671,2507653251072⟩,false,⟨1665729470771,14281868906496⟩,⟨740324209231,6347497291776⟩,⟨35535562043114,304679870005248⟩,[.physical ⟨740324209231,6347497291776⟩ 0 2],[.edge ⟨.backward,⟨3331458941542,28563737812992⟩⟩,
  .edge ⟨.backward,⟨6662917883084,57127475625984⟩⟩,
  .edge ⟨.backward,⟨13325835766168,114254951251968⟩⟩,
  .edge ⟨.backward,⟨26651671532336,228509902503936⟩⟩,
  .edge ⟨.backward,⟨17767781021557,152339935002624⟩⟩,
  .edge ⟨.backward,⟨35535562043114,304679870005248⟩⟩],[.physical ⟨5264527710091,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨10529055420182,90275517038592⟩⟩,
  .edge ⟨.backward,⟨7019370280121,60183678025728⟩⟩,
  .edge ⟨.lift ⟨2339790093373,20061226008576⟩,⟨63174332521091,541653102231552⟩⟩,
  .edge ⟨.forward,⟨94761498781637,812479653347328⟩⟩,
  .edge ⟨.forward,⟨142142248172456,1218719480020992⟩⟩,
  .edge ⟨.forward,⟨71071124086228,609359740010496⟩⟩,
  .edge ⟨.forward,⟨35535562043114,304679870005248⟩⟩]⟩
theorem ok7 : valid row7=true := by decide +kernel
theorem exclude7 (t : Nat) : ¬WMin (row7.root.at t) row7.rev := exclude row7 ok7 t

def row8 : Row := ⟨⟨2358404359401,2507653251072⟩,false,⟨181329972680096,192805230237696⟩,⟨5666561646253,6025163444928⟩,⟨286546129667309,304679870005248⟩,[.physical ⟨5666561646253,6025163444928⟩ 5 0],[.physical ⟨80591098968931,85691213438976⟩ 0 2,
  .edge ⟨.backward,⟨161182197937862,171382426877952⟩⟩,
  .edge ⟨.backward,⟨107454798625241,114254951251968⟩⟩,
  .edge ⟨.backward,⟨214909597250482,228509902503936⟩⟩,
  .edge ⟨.backward,⟨429819194500964,457019805007872⟩⟩,
  .edge ⟨.backward,⟨286546129667309,304679870005248⟩⟩],[.physical ⟨42451278469231,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨84902556938462,90275517038592⟩⟩,
  .edge ⟨.backward,⟨56601704625641,60183678025728⟩⟩,
  .edge ⟨.lift ⟨18867234875213,20061226008576⟩,⟨509415341630771,541653102231552⟩⟩,
  .edge ⟨.forward,⟨764123012446157,812479653347328⟩⟩,
  .edge ⟨.forward,⟨1146184518669236,1218719480020992⟩⟩,
  .edge ⟨.forward,⟨573092259334618,609359740010496⟩⟩,
  .edge ⟨.forward,⟨286546129667309,304679870005248⟩⟩]⟩
theorem ok8 : valid row8=true := by decide +kernel
theorem exclude8 (t : Nat) : ¬WMin (row8.root.at t) row8.rev := exclude row8 ok8 t

def row9 : Row := ⟨⟨1367021387397,2507653251072⟩,false,⟨442914929516864,812479653347328⟩,⟨2595204665138,4760622968832⟩,⟨21872342198363,40122452017152⟩,[.physical ⟨6920545773701,12694994583552⟩ 6 0,
  .edge ⟨.forward,⟨10380818660552,19042491875328⟩⟩,
  .physical ⟨2595204665138,4760622968832⟩ 2 0],[.physical ⟨27682183094804,50779978334208⟩ 4 0,
  .edge ⟨.backward,⟨18454788729869,33853318889472⟩⟩,
  .edge ⟨.backward,⟨36909577459738,67706637778944⟩⟩,
  .edge ⟨.backward,⟨73819154919476,135413275557888⟩⟩,
  .edge ⟨.backward,⟨147638309838952,270826551115776⟩⟩,
  .edge ⟨.backward,⟨295276619677904,541653102231552⟩⟩,
  .edge ⟨.backward,⟨196851079785269,361102068154368⟩⟩,
  .edge ⟨.drop ⟨7290780732787,13374150672384⟩,⟨21872342198363,40122452017152⟩⟩],[.physical ⟨24606384973159,45137758519296⟩ 0 1,
  .edge ⟨.backward,⟨49212769946318,90275517038592⟩⟩,
  .edge ⟨.backward,⟨32808513297545,60183678025728⟩⟩,
  .edge ⟨.backward,⟨21872342198363,40122452017152⟩⟩]⟩
theorem ok9 : valid row9=true := by decide +kernel
theorem exclude9 (t : Nat) : ¬WMin (row9.root.at t) row9.rev := exclude row9 ok9 t

def row10 : Row := ⟨⟨2042633248824,2507653251072⟩,false,⟨52350456037265,64268410079232⟩,⟨4595924809855,5642219814912⟩,⟨157051368111797,192805230237696⟩,[.physical ⟨4595924809855,5642219814912⟩ 0 6],[.edge ⟨.forward,⟨78525684055898,96402615118848⟩⟩,
  .edge ⟨.forward,⟨39262842027949,48201307559424⟩⟩,
  .edge ⟨.forward,⟨58894263041924,72301961339136⟩⟩,
  .edge ⟨.backward,⟨117788526083848,144603922678272⟩⟩,
  .edge ⟨.backward,⟨235577052167696,289207845356544⟩⟩,
  .edge ⟨.backward,⟨157051368111797,192805230237696⟩⟩],[.physical ⟨13787774429567,16926659444736⟩ 2 0,
  .edge ⟨.forward,⟨20681661644351,25389989167104⟩⟩,
  .edge ⟨.forward,⟨31022492466527,38084983750656⟩⟩,
  .edge ⟨.forward,⟨46533738699791,57127475625984⟩⟩,
  .edge ⟨.forward,⟨69800608049687,85691213438976⟩⟩,
  .edge ⟨.forward,⟨104700912074531,128536820158464⟩⟩,
  .edge ⟨.forward,⟨157051368111797,192805230237696⟩⟩]⟩
theorem ok10 : valid row10=true := by decide +kernel
theorem exclude10 (t : Nat) : ¬WMin (row10.root.at t) row10.rev := exclude row10 ok10 t
end ShadowOrientedRegion42VetoFrontierRows
