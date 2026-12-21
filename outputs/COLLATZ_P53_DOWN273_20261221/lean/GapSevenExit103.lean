import GapSevenPortFirst
import Phase51RouteBooks
import P53PairRoutes
import CollatzResidualBase0Rank0Phase103
namespace GapSevenExit103
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Phase51RouteBooks P53Pair
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

theorem collapse (q : Nat) (leaf : Transfer (51+64*q)) : Transfer (103+128*q) := by
  intro hx
  have x := (P53Three.meeting (CollatzResidualBase0Rank0Phase103.aX q) (CollatzResidualBase0Rank0Phase103.bX q)).mp hx
  exact (P53Three.meeting (CollatzResidualBase0Rank0Phase103.bY q) (CollatzResidualBase0Rank0Phase103.aY q)).mp (leaf x)
theorem via51 (u : Nat) (h0:Transfer (r2_s1 u)) (h1:Transfer (r2_s2 u)) (h2:Transfer (r2_s3 u)) (h3:Transfer (r2_s4 u)) (h4:Transfer (r2_s5 u)) (h5:Transfer (r2_s6 u)) : Transfer (r2_a u) := by
  intro hx
  have x0 := (P53Three.meeting (r2_p0 u) (r2_p1 u)).mp hx
  have x1 := (P53Three.meeting (r2_p2 u) (r2_p3 u)).mp (h0 x0)
  have x2 := (P53Three.meeting (r2_p4 u) (r2_p5 u)).mp (h1 x1)
  have x3 := (P53Three.meeting (r2_p6 u) (r2_p7 u)).mp (h2 x2)
  have x4 := (P53Three.meeting (r2_p8 u) (r2_p9 u)).mp (h3 x3)
  have x5 := (P53Three.meeting (r2_p10 u) (r2_p11 u)).mp (h4 x4)
  exact (P53Three.meeting (r2_p12 u) (r2_p13 u)).mp (h5 x5)
theorem via1075 (u : Nat) (h0:Transfer (924169+2359296*u)) (h1:Transfer (519841+1327104*u))
    (h2:Transfer (57759+147456*u)) : Transfer (7219+18432*u) := by
  intro hx
  have x0 := (P53Three.meeting (row3mod9P00 u) (row3mod9P01 u)).mp hx
  have x1 := (P53Three.meeting (row3mod9P02 u) (row3mod9P03 u)).mp (h0 x0)
  have x2 := (P53Three.meeting (row3mod9P04 u) (row3mod9P05 u)).mp (h1 x1)
  exact (P53Three.meeting (row3mod9P06 u) (row3mod9P07 u)).mp (h2 x2)
private theorem p85_51X (t : Nat) : Path (X (857298112694858022997+7968993439842526298112*t)) 51 (11947297896402160+111055812616912896*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 2571894338084574068993 51 11947297896402160 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (857298112694858022997+7968993439842526298112*t)=2571894338084574068993+23906980319527578894336*t by unfold X; omega]
  exact liftAffine (z:=10616832) book (by decide) (by decide) t
private theorem p85_51Y (t : Nat) : Path (Y (857298112694858022997+7968993439842526298112*t)) 51 (11947297896402167+111055812616912896*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 23147049042761166620939 51 11947297896402167 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (857298112694858022997+7968993439842526298112*t)=23147049042761166620939+215162822875748210049024*t by unfold Y; omega]
  exact liftAffine (z:=95551488) book (by decide) (by decide) t
theorem transfer85_51 (t : Nat) (ih : Phase829Operational.Restricted (857298112694858022997+7968993439842526298112*t)) : Transfer (857298112694858022997+7968993439842526298112*t) := by
  apply GapSevenPort.via (k:=51) (u:=186676529631283+1735247072139264*t)
  · rw [(p85_51X t).1]; omega
  · rw [(p85_51Y t).1]; omega
  · rw [show 1+2*(186676529631283+1735247072139264*t)=103+128*(2916820775488+27113235502176*t) by omega]
    apply collapse
    rw [show 51+64*(2916820775488+27113235502176*t)=r2_a (30383549744+282429536481*t) by unfold r2_a; omega]
    apply via51
    · rw [show r2_s1 (30383549744+282429536481*t)=191156766342434737+1776893001870606336*t by unfold r2_s1; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s2 (30383549744+282429536481*t)=2293881196109216851+21322716022447276032*t by unfold r2_s2; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s3 (30383549744+282429536481*t)=573470299027304203+5330679005611819008*t by unfold r2_s3; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s4 (30383549744+282429536481*t)=120966391201071961+1124440102746243072*t by unfold r2_s4; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s5 (30383549744+282429536481*t)=13440710133452439+124937789194027008*t by unfold r2_s5; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s6 (30383549744+282429536481*t)=71683787378413011+666334875701477376*t by unfold r2_s6; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms transfer85_51
private theorem p1107_51X (t : Nat) : Path (X (27766715135761611360879699+87042659012253300578844672*t)) 66 (2869582191029914864+8995520821969944576*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 83300145407284834082639099 66 2869582191029914864 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (27766715135761611360879699+87042659012253300578844672*t)=83300145407284834082639099+261127977036759901736534016*t by unfold X; omega]
  exact liftAffine (z:=3538944) book (by decide) (by decide) t
private theorem p1107_51Y (t : Nat) : Path (Y (27766715135761611360879699+87042659012253300578844672*t)) 66 (2869582191029914871+8995520821969944576*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 749701308665563506743751893 66 2869582191029914871 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (27766715135761611360879699+87042659012253300578844672*t)=749701308665563506743751893+2350151793330839115628806144*t by unfold Y; omega]
  exact liftAffine (z:=31850496) book (by decide) (by decide) t
theorem transfer1107_51 (t : Nat) (ih : Phase829Operational.Restricted (27766715135761611360879699+87042659012253300578844672*t)) : Transfer (27766715135761611360879699+87042659012253300578844672*t) := by
  apply GapSevenPort.via (k:=66) (u:=44837221734842419+140555012843280384*t)
  · rw [(p1107_51X t).1]; omega
  · rw [(p1107_51Y t).1]; omega
  · rw [show 1+2*(44837221734842419+140555012843280384*t)=103+128*(700581589606912+2196172075676256*t) by omega]
    apply collapse
    rw [show 51+64*(700581589606912+2196172075676256*t)=r2_a (7297724891738+22876792454961*t) by unfold r2_a; omega]
    apply via51
    · rw [show r2_s1 (7297724891738+22876792454961*t)=45913315056478638001+143928333151519113216*t by unfold r2_s1; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s2 (7297724891738+22876792454961*t)=550959780677743656019+1727139997818229358592*t by unfold r2_s2; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s3 (7297724891738+22876792454961*t)=137739945169435913995+431784999454557339648*t by unfold r2_s3; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s4 (7297724891738+22876792454961*t)=29054519684177888089+91079648322445688832*t by unfold r2_s4; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s5 (7297724891738+22876792454961*t)=3228279964908654231+10119960924716187648*t by unfold r2_s5; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show r2_s6 (7297724891738+22876792454961*t)=17217493146179489235+53973124931819667456*t by unfold r2_s6; omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms transfer1107_51
private theorem p85_1075X (t : Nat) : Path (X (4841794832616121172053+7968993439842526298112*t)) 51 (67475204204858608+111055812616912896*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 14525384497848363516161 51 67475204204858608 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (4841794832616121172053+7968993439842526298112*t)=14525384497848363516161+23906980319527578894336*t by unfold X; omega]
  exact liftAffine (z:=10616832) book (by decide) (by decide) t
private theorem p85_1075Y (t : Nat) : Path (Y (4841794832616121172053+7968993439842526298112*t)) 51 (67475204204858615+111055812616912896*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 130728460480635271645451 51 67475204204858615 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (4841794832616121172053+7968993439842526298112*t)=130728460480635271645451+215162822875748210049024*t by unfold Y; omega]
  exact liftAffine (z:=95551488) book (by decide) (by decide) t
theorem transfer85_1075 (t : Nat) (ih : Phase829Operational.Restricted (4841794832616121172053+7968993439842526298112*t)) : Transfer (4841794832616121172053+7968993439842526298112*t) := by
  apply GapSevenPort.via (k:=51) (u:=1054300065700915+1735247072139264*t)
  · rw [(p85_1075X t).1]; omega
  · rw [(p85_1075Y t).1]; omega
  · rw [show 1+2*(1054300065700915+1735247072139264*t)=103+128*(16473438526576+27113235502176*t) by omega]
    apply collapse
    rw [show 51+64*(16473438526576+27113235502176*t)=7219+18432*(57199439328+94143178827*t) by omega]
    apply via1075
    · rw [show 924169+2359296*(57199439328+94143178827*t)=134950408409717257+222111625233825792*t by omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 519841+1327104*(57199439328+94143178827*t)=75909604730465953+124937789194027008*t by omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 57759+147456*(57199439328+94143178827*t)=8434400525607327+13881976577114112*t by omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms transfer85_1075
private theorem p1107_1075X (t : Nat) : Path (X (71288044641888261650302035+87042659012253300578844672*t)) 66 (7367342602014887152+8995520821969944576*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 213864133925664784950906107 66 7367342602014887152 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (71288044641888261650302035+87042659012253300578844672*t)=213864133925664784950906107+261127977036759901736534016*t by unfold X; omega]
  exact liftAffine (z:=3538944) book (by decide) (by decide) t
private theorem p1107_1075Y (t : Nat) : Path (Y (71288044641888261650302035+87042659012253300578844672*t)) 66 (7367342602014887159+8995520821969944576*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 1924777205330983064558154965 66 7367342602014887159 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (71288044641888261650302035+87042659012253300578844672*t)=1924777205330983064558154965+2350151793330839115628806144*t by unfold Y; omega]
  exact liftAffine (z:=31850496) book (by decide) (by decide) t
theorem transfer1107_1075 (t : Nat) (ih : Phase829Operational.Restricted (71288044641888261650302035+87042659012253300578844672*t)) : Transfer (71288044641888261650302035+87042659012253300578844672*t) := by
  apply GapSevenPort.via (k:=66) (u:=115114728156482611+140555012843280384*t)
  · rw [(p1107_1075X t).1]; omega
  · rw [(p1107_1075Y t).1]; omega
  · rw [show 1+2*(115114728156482611+140555012843280384*t)=103+128*(1798667627445040+2196172075676256*t) by omega]
    apply collapse
    rw [show 51+64*(1798667627445040+2196172075676256*t)=7219+18432*(6245373706406+7625597484987*t) by omega]
    apply via1075
    · rw [show 924169+2359296*(6245373706406+7625597484987*t)=14734685204029774345+17991041643939889152*t by omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 519841+1327104*(6245373706406+7625597484987*t)=8288260427266748065+10119960924716187648*t by omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 57759+147456*(6245373706406+7625597484987*t)=920917825251860895+1124440102746243072*t by omega]
      exact GapSevenPort.affineLeaf t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms transfer1107_1075
end GapSevenExit103

