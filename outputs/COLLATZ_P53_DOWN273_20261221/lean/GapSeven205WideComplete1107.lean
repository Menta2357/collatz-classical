import GapSeven205WideAllCuts
import GapSeven205ExteriorOther
namespace GapSeven205WideComplete1107
open Lean
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open GapSeven205ExteriorBase
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
local elab "mkanchors" : term =>
  let pre := Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205Union") 0
  return mkConst (Name.str (Name.str pre "GapSeven205Union") "anchors")
local elab "aux205(" p:str ")" : term =>
  let pre := Name.num (Name.str (Name.str Name.anonymous "_private") "GapSeven205ExteriorBase") 0
  return mkConst (Name.str (Name.str pre "GapSeven205ExteriorBase") p.getString)

private theorem divEq (t n : Nat) : t=t%n+n*(t/n) := (Nat.mod_add_div t n).symm
private theorem pX (t : Nat) : Path (X (4688510133977655201547347+5440166188265831286177792*t)) 66 (484539316845500848+562220051373121536*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 14065530401932965604642043 66 484539316845500848 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (4688510133977655201547347+5440166188265831286177792*t)=14065530401932965604642043+16320498564797493858533376*t by unfold X; omega]
  exact liftAffine (z:=221184) book (by decide) (by decide) t
private theorem pY (t : Nat) : Path (Y (4688510133977655201547347+5440166188265831286177792*t)) 66 (484539316845500855+562220051373121536*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 126589773617396690441778389 66 484539316845500855 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (4688510133977655201547347+5440166188265831286177792*t)=126589773617396690441778389+146884487083177444726800384*t by unfold Y; omega]
  exact liftAffine (z:=1990656) book (by decide) (by decide) t
theorem fromB (t : Nat) (lb : Transfer (8517292678924819+9882774340543152*t)) : Transfer (4688510133977655201547347+5440166188265831286177792*t) := by
  apply GapSevenPort.via (k:=66) (u:=7570926825710950+8784688302705024*t)
  · rw [(pX t).1]; omega
  · rw [(pY t).1]; omega
  have hh := Base0A11Cut205.transferViaB (59147865825866+68630377364883*t)
    (by rw [show Base0A11Cut205.b (59147865825866+68630377364883*t)=8517292678924819+9882774340543152*t by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(7570926825710950+8784688302705024*t)=Base0A11Cut205.a (59147865825866+68630377364883*t) by unfold Base0A11Cut205.a; omega]
  exact hh
private theorem rare (z : Nat) (h : Anchors) : Transfer (8517292678924819+39531097362172608*(83203131+268435456*z)) := by
  rw [show (8517292678924819+39531097362172608*(83203131+268435456*z))=11239179347+17179869184*(191451462504680+617673396283947*z) by omega]
  apply GapSeven205WideRare.doubleWideFrom
  · rw [show (1778073289+2717908992*(191451462504680+617673396283947*z))=(520347651473022392155849+1678780077879318936551424*z) by omega]
    exact payOutside (a:=1810555444784720627288652469814355) (d:=5841333965851681082096808370372608) z h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (562593499+859963392*(191451462504680+617673396283947*z))=(164641249098885991268059+531176509016503257268224*z) by omega]
    exact payOutside (a:=1810555444784720627288652469814355) (d:=5841333965851681082096808370372608) z h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (3086931+4718592*(191451462504680+617673396283947*z))=(903381339362886097491+2914548746318262042624*z) by omega]
    exact payOutside (a:=1810555444784720627288652469814355) (d:=5841333965851681082096808370372608) z h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (83347185+127401984*(191451462504680+617673396283947*z))=(24391296162797924632305+78692816150593075150848*z) by omega]
    exact payOutside (a:=1810555444784720627288652469814355) (d:=5841333965851681082096808370372608) z h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem lane0 (t : Nat) (ext : GapSeven205Union.Exterior) (h : Anchors) : Transfer (4688510133977655201547347+21760664753063325144711168*t) := by
  rw [show (4688510133977655201547347+21760664753063325144711168*t)=4688510133977655201547347+5440166188265831286177792*(4*t) by omega]
  apply fromB
  rw [show 8517292678924819+9882774340543152*(4*t)=8517292678924819+39531097362172608*t by omega]
  by_cases ht : t%268435456=83203131
  · have eq : t = 83203131+268435456*(t/268435456) := by have e := divEq t 268435456; omega
    rw [eq]
    exact rare (t/268435456) h
  · have hn := fun hc => ht ((GapSeven205WideAllCuts.cut1107_21 t).mp hc)
    have leaf := GapSeven205WideMod3.leaf ext (j:=8517292678924819+39531097362172608*t)
      (by omega) (by omega) (by omega) hn
    let B : Nat := 8517292678924819
    let D : Nat := 39531097362172608
    exact aux205("give") leaf
      (P53Flex.affineFlex B D t (by unfold P53Flex.AffineFlex B D; decide +kernel))
      (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp
        (show GapSeven205Compose.masks.all (fun p => decide (B % Nat.gcd D p.1 ≠ p.2 % Nat.gcd D p.1))=true by decide +kernel) (m,r) mem)))
      (aux205("retain") t (by decide +kernel))
private theorem pay259 (t : Nat) (h : Anchors) (hn : t%16≠7) : Transfer (36800134038935943+79062194724345216*t) := by
  have cases : t%16=0 ∨ t%16=1 ∨ t%16=2 ∨ t%16=3 ∨ t%16=4 ∨ t%16=5 ∨ t%16=6 ∨ t%16=7 ∨ t%16=8 ∨ t%16=9 ∨ t%16=10 ∨ t%16=11 ∨ t%16=12 ∨ t%16=13 ∨ t%16=14 ∨ t%16=15 := by omega
  rcases cases with r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  · have eq : t=0+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(0+16*(t/16)))=(36800134038935943+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=10128676322243486487725139) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=1+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(1+16*(t/16)))=(115862328763281159+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=31889341075306811632436307) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=2+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(2+16*(t/16)))=(194924523487626375+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=53650005828370136777147475) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=3+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(3+16*(t/16)))=(273986718211971591+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=75410670581433461921858643) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=4+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(4+16*(t/16)))=(353048912936316807+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=97171335334496787066569811) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=5+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(5+16*(t/16)))=(432111107660662023+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=118932000087560112211280979) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=6+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(6+16*(t/16)))=(511173302385007239+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=140692664840623437355992147) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · exact False.elim (hn r7)
  · have eq : t=8+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(8+16*(t/16)))=(669297691833697671+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=184213994346750087645414483) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=9+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(9+16*(t/16)))=(748359886558042887+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=205974659099813412790125651) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=10+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(10+16*(t/16)))=(827422081282388103+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=227735323852876737934836819) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=11+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(11+16*(t/16)))=(906484276006733319+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=249495988605940063079547987) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=12+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(12+16*(t/16)))=(985546470731078535+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=271256653359003388224259155) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=13+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(13+16*(t/16)))=(1064608665455423751+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=293017318112066713368970323) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=14+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(14+16*(t/16)))=(1143670860179768967+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=314777982865130038513681491) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=15+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (36800134038935943+79062194724345216*(15+16*(t/16)))=(1222733054904114183+1264995115589523456*(t/16)) by omega]
    exact payOutside (a:=336538647618193363658392659) (d:=348170636049013202315378688) (t/16) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem lane1 (t : Nat) (h : Anchors) : Transfer (10128676322243486487725139+21760664753063325144711168*t) := by
  by_cases ht : t%16=7
  · have eq : t=7+16*(t/16) := by have e := divEq t 16; omega
    rw [eq,show (10128676322243486487725139+21760664753063325144711168*(7+16*(t/16)))=(162453329593686762500703315+348170636049013202315378688*(t/16)) by omega]
    exact GapSeven205ExteriorOther.transfer7_16 (t/16) h
  · rw [show (10128676322243486487725139+21760664753063325144711168*t)=(4688510133977655201547347+5440166188265831286177792*(1+4*t)) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(1+4*t))=259+576*(31944560797687+68630377364883*t) by omega]
    apply GapSeven205Compose.via259
    · rw [show (519+1152*(31944560797687+68630377364883*t))=(36800134038935943+79062194724345216*t) by omega]
      exact pay259 t h ht
    · rw [show (9355+20736*(31944560797687+68630377364883*t))=(662402412700846987+1423119505038213888*t) by omega]
      exact payOutside (a:=10128676322243486487725139) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show (7185241+15925248*(31944560797687+68630377364883*t))=(508725052954250486617+1092955779869348265984*t) by omega]
      exact payOutside (a:=10128676322243486487725139) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show (168403+373248*(31944560797687+68630377364883*t))=(11923243428615245779+25616151090687849984*t) by omega]
      exact payOutside (a:=10128676322243486487725139) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show (88699+196608*(31944560797687+68630377364883*t))=(6280556209311734395+13493281232954916864*t) by omega]
      exact payOutside (a:=10128676322243486487725139) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show (1419193+3145728*(31944560797687+68630377364883*t))=(100488899348987750329+215892499727278669824*t) by omega]
      exact payOutside (a:=10128676322243486487725139) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem lane2 (t : Nat) (h : Anchors) : Transfer (15568842510509317773902931+21760664753063325144711168*t) := by
  have cases : t%32=0 ∨ t%32=1 ∨ t%32=2 ∨ t%32=3 ∨ t%32=4 ∨ t%32=5 ∨ t%32=6 ∨ t%32=7 ∨ t%32=8 ∨ t%32=9 ∨ t%32=10 ∨ t%32=11 ∨ t%32=12 ∨ t%32=13 ∨ t%32=14 ∨ t%32=15 ∨ t%32=16 ∨ t%32=17 ∨ t%32=18 ∨ t%32=19 ∨ t%32=20 ∨ t%32=21 ∨ t%32=22 ∨ t%32=23 ∨ t%32=24 ∨ t%32=25 ∨ t%32=26 ∨ t%32=27 ∨ t%32=28 ∨ t%32=29 ∨ t%32=30 ∨ t%32=31 := by omega
  rcases cases with r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | r16 | r17 | r18 | r19 | r20 | r21 | r22 | r23 | r24 | r25 | r26 | r27 | r28 | r29 | r30 | r31
  · have eq : t=0+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(0+32*(t/32)))=(15568842510509317773902931+696341272098026404630757376*(t/32)) by omega]
    rw [show (15568842510509317773902931+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(0+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(0+32*(t/32))))=(28282841360011123+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=15568842510509317773902931) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=1+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(1+32*(t/32)))=(37329507263572642918614099+696341272098026404630757376*(t/32)) by omega]
    rw [show (37329507263572642918614099+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(1+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(1+32*(t/32))))=(67813938722183731+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=37329507263572642918614099) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=2+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(2+32*(t/32)))=(59090172016635968063325267+696341272098026404630757376*(t/32)) by omega]
    rw [show (59090172016635968063325267+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(2+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(2+32*(t/32))))=(107345036084356339+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=59090172016635968063325267) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=3+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(3+32*(t/32)))=(80850836769699293208036435+696341272098026404630757376*(t/32)) by omega]
    rw [show (80850836769699293208036435+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(3+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(3+32*(t/32))))=(146876133446528947+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=80850836769699293208036435) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=4+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(4+32*(t/32)))=(102611501522762618352747603+696341272098026404630757376*(t/32)) by omega]
    rw [show (102611501522762618352747603+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(4+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(4+32*(t/32))))=(186407230808701555+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=102611501522762618352747603) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=5+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(5+32*(t/32)))=(124372166275825943497458771+696341272098026404630757376*(t/32)) by omega]
    rw [show (124372166275825943497458771+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(5+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(5+32*(t/32))))=(225938328170874163+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=124372166275825943497458771) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=6+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(6+32*(t/32)))=(146132831028889268642169939+696341272098026404630757376*(t/32)) by omega]
    rw [show (146132831028889268642169939+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(6+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(6+32*(t/32))))=(265469425533046771+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=146132831028889268642169939) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=7+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(7+32*(t/32)))=(167893495781952593786881107+696341272098026404630757376*(t/32)) by omega]
    rw [show (167893495781952593786881107+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(7+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(7+32*(t/32))))=(305000522895219379+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=167893495781952593786881107) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=8+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(8+32*(t/32)))=(189654160535015918931592275+696341272098026404630757376*(t/32)) by omega]
    rw [show (189654160535015918931592275+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(8+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(8+32*(t/32))))=(344531620257391987+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=189654160535015918931592275) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=9+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(9+32*(t/32)))=(211414825288079244076303443+696341272098026404630757376*(t/32)) by omega]
    exact GapSeven205ExteriorOther.transfer51_16 (t/32) h
  · have eq : t=10+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(10+32*(t/32)))=(233175490041142569221014611+696341272098026404630757376*(t/32)) by omega]
    rw [show (233175490041142569221014611+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(10+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(10+32*(t/32))))=(423593814981737203+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=233175490041142569221014611) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=11+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(11+32*(t/32)))=(254936154794205894365725779+696341272098026404630757376*(t/32)) by omega]
    rw [show (254936154794205894365725779+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(11+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(11+32*(t/32))))=(463124912343909811+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=254936154794205894365725779) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=12+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(12+32*(t/32)))=(276696819547269219510436947+696341272098026404630757376*(t/32)) by omega]
    rw [show (276696819547269219510436947+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(12+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(12+32*(t/32))))=(502656009706082419+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=276696819547269219510436947) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=13+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(13+32*(t/32)))=(298457484300332544655148115+696341272098026404630757376*(t/32)) by omega]
    rw [show (298457484300332544655148115+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(13+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(13+32*(t/32))))=(542187107068255027+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=298457484300332544655148115) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=14+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(14+32*(t/32)))=(320218149053395869799859283+696341272098026404630757376*(t/32)) by omega]
    rw [show (320218149053395869799859283+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(14+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(14+32*(t/32))))=(581718204430427635+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=320218149053395869799859283) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=15+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(15+32*(t/32)))=(341978813806459194944570451+696341272098026404630757376*(t/32)) by omega]
    rw [show (341978813806459194944570451+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(15+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(15+32*(t/32))))=(621249301792600243+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=341978813806459194944570451) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=16+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(16+32*(t/32)))=(363739478559522520089281619+696341272098026404630757376*(t/32)) by omega]
    rw [show (363739478559522520089281619+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(16+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(16+32*(t/32))))=(660780399154772851+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=363739478559522520089281619) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=17+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(17+32*(t/32)))=(385500143312585845233992787+696341272098026404630757376*(t/32)) by omega]
    rw [show (385500143312585845233992787+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(17+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(17+32*(t/32))))=(700311496516945459+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=385500143312585845233992787) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=18+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(18+32*(t/32)))=(407260808065649170378703955+696341272098026404630757376*(t/32)) by omega]
    rw [show (407260808065649170378703955+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(18+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(18+32*(t/32))))=(739842593879118067+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=407260808065649170378703955) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=19+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(19+32*(t/32)))=(429021472818712495523415123+696341272098026404630757376*(t/32)) by omega]
    rw [show (429021472818712495523415123+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(19+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(19+32*(t/32))))=(779373691241290675+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=429021472818712495523415123) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=20+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(20+32*(t/32)))=(450782137571775820668126291+696341272098026404630757376*(t/32)) by omega]
    rw [show (450782137571775820668126291+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(20+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(20+32*(t/32))))=(818904788603463283+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=450782137571775820668126291) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=21+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(21+32*(t/32)))=(472542802324839145812837459+696341272098026404630757376*(t/32)) by omega]
    rw [show (472542802324839145812837459+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(21+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(21+32*(t/32))))=(858435885965635891+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=472542802324839145812837459) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=22+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(22+32*(t/32)))=(494303467077902470957548627+696341272098026404630757376*(t/32)) by omega]
    rw [show (494303467077902470957548627+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(22+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(22+32*(t/32))))=(897966983327808499+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=494303467077902470957548627) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=23+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(23+32*(t/32)))=(516064131830965796102259795+696341272098026404630757376*(t/32)) by omega]
    rw [show (516064131830965796102259795+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(23+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(23+32*(t/32))))=(937498080689981107+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=516064131830965796102259795) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=24+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(24+32*(t/32)))=(537824796584029121246970963+696341272098026404630757376*(t/32)) by omega]
    rw [show (537824796584029121246970963+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(24+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(24+32*(t/32))))=(977029178052153715+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=537824796584029121246970963) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=25+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(25+32*(t/32)))=(559585461337092446391682131+696341272098026404630757376*(t/32)) by omega]
    exact GapSeven205ExteriorOther.transfer1075_16 (t/32) h
  · have eq : t=26+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(26+32*(t/32)))=(581346126090155771536393299+696341272098026404630757376*(t/32)) by omega]
    rw [show (581346126090155771536393299+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(26+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(26+32*(t/32))))=(1056091372776498931+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=581346126090155771536393299) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=27+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(27+32*(t/32)))=(603106790843219096681104467+696341272098026404630757376*(t/32)) by omega]
    rw [show (603106790843219096681104467+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(27+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(27+32*(t/32))))=(1095622470138671539+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=603106790843219096681104467) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=28+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(28+32*(t/32)))=(624867455596282421825815635+696341272098026404630757376*(t/32)) by omega]
    rw [show (624867455596282421825815635+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(28+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(28+32*(t/32))))=(1135153567500844147+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=624867455596282421825815635) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=29+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(29+32*(t/32)))=(646628120349345746970526803+696341272098026404630757376*(t/32)) by omega]
    rw [show (646628120349345746970526803+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(29+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(29+32*(t/32))))=(1174684664863016755+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=646628120349345746970526803) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=30+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(30+32*(t/32)))=(668388785102409072115237971+696341272098026404630757376*(t/32)) by omega]
    rw [show (668388785102409072115237971+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(30+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(30+32*(t/32))))=(1214215762225189363+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=668388785102409072115237971) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · have eq : t=31+32*(t/32) := by have e := divEq t 32; omega
    rw [eq,show (15568842510509317773902931+21760664753063325144711168*(31+32*(t/32)))=(690149449855472397259949139+696341272098026404630757376*(t/32)) by omega]
    rw [show (690149449855472397259949139+696341272098026404630757376*(t/32))=(4688510133977655201547347+5440166188265831286177792*(2+4*(31+32*(t/32)))) by omega]
    apply fromB
    rw [show (8517292678924819+9882774340543152*(2+4*(31+32*(t/32))))=(1253746859587361971+1264995115589523456*(t/32)) by omega]
    exact payOutside (a:=690149449855472397259949139) (d:=696341272098026404630757376) (t/32) h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
private theorem lane3 (t : Nat) (h : Anchors) : Transfer (21009008698775149060080723+21760664753063325144711168*t) := by
  rw [show (21009008698775149060080723+21760664753063325144711168*t)=(4688510133977655201547347+5440166188265831286177792*(3+4*t)) by omega]
  apply fromB
  rw [show (8517292678924819+9882774340543152*(3+4*t))=547+576*(66259749480128+68630377364883*t) by omega]
  apply GapSeven205WidePilot.via547
  · rw [show (93499+98304*(66259749480128+68630377364883*t))=(6513598412894596411+6746640616477458432*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (4487995+4718592*(66259749480128+68630377364883*t))=(312652723818940627771+323838749590918004736*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (631123+663552*(66259749480128+68630377364883*t))=(43966789287038525779+45539824161222844416*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (70123+73728*(66259749480128+68630377364883*t))=(4885198809670947307+5059980462358093824*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (420741+442368*(66259749480128+68630377364883*t))=(29311192858025683845+30359882774148562944*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (2243955+2359296*(66259749480128+68630377364883*t))=(156326361909470313843+161919374795459002368*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (140241+147456*(66259749480128+68630377364883*t))=(9770397619341894609+10119960924716187648*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (3786525+3981312*(66259749480128+68630377364883*t))=(263800735722231154461+273238944967337066496*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  · rw [show (1682899+1769472*(66259749480128+68630377364883*t))=(117244771432102735315+121439531096594251776*t) by omega]
    exact payOutside (a:=21009008698775149060080723) (d:=21760664753063325144711168) t h (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
theorem transfer (t : Nat) (ext : GapSeven205Union.Exterior) : Transfer (4688510133977655201547347+5440166188265831286177792*t) := by
  have h := mkanchors ext
  have cases : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases cases with r0 | r1 | r2 | r3
  · have eq : t=0+4*(t/4) := by have z := divEq t 4; omega
    rw [eq,show (4688510133977655201547347+5440166188265831286177792*(0+4*(t/4)))=(4688510133977655201547347+21760664753063325144711168*(t/4)) by omega]
    exact lane0 (t/4) ext h
  · have eq : t=1+4*(t/4) := by have z := divEq t 4; omega
    rw [eq,show (4688510133977655201547347+5440166188265831286177792*(1+4*(t/4)))=(10128676322243486487725139+21760664753063325144711168*(t/4)) by omega]
    exact lane1 (t/4) h
  · have eq : t=2+4*(t/4) := by have z := divEq t 4; omega
    rw [eq,show (4688510133977655201547347+5440166188265831286177792*(2+4*(t/4)))=(15568842510509317773902931+21760664753063325144711168*(t/4)) by omega]
    exact lane2 (t/4) h
  · have eq : t=3+4*(t/4) := by have z := divEq t 4; omega
    rw [eq,show (4688510133977655201547347+5440166188265831286177792*(3+4*(t/4)))=(21009008698775149060080723+21760664753063325144711168*(t/4)) by omega]
    exact lane3 (t/4) h
#print axioms transfer
end GapSeven205WideComplete1107
