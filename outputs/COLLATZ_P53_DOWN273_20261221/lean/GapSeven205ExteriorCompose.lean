import GapSeven205ExteriorBase
import GapSeven205Compose

namespace GapSeven205ExteriorCompose
open Lean
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205Compose GapSeven205ExteriorBase
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
local elab "bk205(" m:str "," p:str ")" : term =>
  let pref := Name.str Name.anonymous "_private"
  let pref := if m.getString.startsWith "GapSeven205Batch" then pref else (pref.str "F5_GAP_SELECTOR").str "LEAN"
  let nm := Name.str (Name.num (Name.str pref m.getString) 0) m.getString
  return mkConst (Name.str nm p.getString)

theorem transfer7 (t : Nat) (ext : Anchors) : Transfer (27445253275997583704149+31875973759370105192448*t) := by
  have l0 := payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) (b:=1936288669737518193) (e:=2248880205492486144) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l1 := payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) (b:=82614983242134109597) (e:=95952222101012742144) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l2 := payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) (b:=78419691124369486843) (e:=91079648322445688832) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l3 := payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) (b:=544581188363676991) (e:=632497557794761728) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l4 := payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) (b:=247844949726402328549) (e:=287856666303038226432) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l5 := payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) (b:=3872577339475036381) (e:=4497760410984972288) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have inner : Transfer (7+2048*(6565648972363+7625597484987*t)) := by
    apply via7
    · rw [show 1137+294912*(6565648972363+7625597484987*t) = (1936288669737518193+2248880205492486144*t) by omega]; exact l0
    · rw [show 48541+12582912*(6565648972363+7625597484987*t) = (82614983242134109597+95952222101012742144*t) by omega]; exact l1
    · rw [show 46075+11943936*(6565648972363+7625597484987*t) = (78419691124369486843+91079648322445688832*t) by omega]; exact l2
    · rw [show 319+82944*(6565648972363+7625597484987*t) = (544581188363676991+632497557794761728*t) by omega]; exact l3
    · rw [show 145381+37748736*(6565648972363+7625597484987*t) = (247844949726402328549+287856666303038226432*t) by omega]; exact l4
    · rw [show 2269+589824*(6565648972363+7625597484987*t) = (3872577339475036381+4497760410984972288*t) by omega]; exact l5
  have lb : Transfer (6723224547699715+7808611824626688*t) := by
    rw [show (6723224547699715+7808611824626688*t)=259+576*(11672264839756+13556617751088*t) by omega]
    apply via259
    · rw [show 519+1152*(11672264839756+13556617751088*t) = 7+2048*(6565648972363+7625597484987*t) by omega]; exact inner
    · rw [show 9355+20736*(11672264839756+13556617751088*t) = (242036083717189771+281110025686560768*t) by omega]
      exact payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 7185241+15925248*(11672264839756+13556617751088*t) = (185883712294801744729+215892499727278669824*t) by omega]
      exact payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 168403+373248*(11672264839756+13556617751088*t) = (4356649506909415891+5059980462358093824*t) by omega]
      exact payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 88699+196608*(11672264839756+13556617751088*t) = (2294860645614836347+2665339502805909504*t) by omega]
      exact payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 1419193+3145728*(11672264839756+13556617751088*t) = (36717770329837381561+42645432044894552064*t) by omega]
      exact payOutside (a:=27445253275997583704149) (d:=31875973759370105192448) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  apply GapSevenPort.via (k:=51) (u:=5976199597955302+6940988288557056*t)
  · rw [(bk205("GapSeven205Compose","p7X") t).1]; omega
  · rw [(bk205("GapSeven205Compose","p7Y") t).1]; omega
  have h := Base0A11Cut205.transferViaB (46689059359025+54226471004352*t) (by rw [show Base0A11Cut205.b (46689059359025+54226471004352*t)=(6723224547699715+7808611824626688*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(5976199597955302+6940988288557056*t)=Base0A11Cut205.a (46689059359025+54226471004352*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer7

theorem transfer51 (t : Nat) (ext : Anchors) : Transfer (39896805525751531044949+63751947518740210384896*t) := by
  have l0 := payOutside (a:=39896805525751531044949) (d:=63751947518740210384896) (b:=10008026666695184305) (e:=15992037016835457024) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l1 := payOutside (a:=39896805525751531044949) (d:=63751947518740210384896) (b:=120096320000342211667) (e:=191904444202025484288) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l2 := payOutside (a:=39896805525751531044949) (d:=63751947518740210384896) (b:=30024080000085552907) (e:=47976111050506371072) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l3 := payOutside (a:=39896805525751531044949) (d:=63751947518740210384896) (b:=6333204375018046297) (e:=10119960924716187648) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l4 := payOutside (a:=39896805525751531044949) (d:=63751947518740210384896) (b:=703689375002005143) (e:=1124440102746243072) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l5 := payOutside (a:=39896805525751531044949) (d:=63751947518740210384896) (b:=3753010000010694099) (e:=5997013881313296384) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have inner : Transfer (Phase51RouteBooks.r2_a (1590732998322+2541865828329*t)) := by
    apply GapSevenExit103.via51
    · rw [show Phase51RouteBooks.r2_s1 (1590732998322+2541865828329*t) = (10008026666695184305+15992037016835457024*t) by unfold Phase51RouteBooks.r2_s1; omega]; exact l0
    · rw [show Phase51RouteBooks.r2_s2 (1590732998322+2541865828329*t) = (120096320000342211667+191904444202025484288*t) by unfold Phase51RouteBooks.r2_s2; omega]; exact l1
    · rw [show Phase51RouteBooks.r2_s3 (1590732998322+2541865828329*t) = (30024080000085552907+47976111050506371072*t) by unfold Phase51RouteBooks.r2_s3; omega]; exact l2
    · rw [show Phase51RouteBooks.r2_s4 (1590732998322+2541865828329*t) = (6333204375018046297+10119960924716187648*t) by unfold Phase51RouteBooks.r2_s4; omega]; exact l3
    · rw [show Phase51RouteBooks.r2_s5 (1590732998322+2541865828329*t) = (703689375002005143+1124440102746243072*t) by unfold Phase51RouteBooks.r2_s5; omega]; exact l4
    · rw [show Phase51RouteBooks.r2_s6 (1590732998322+2541865828329*t) = (3753010000010694099+5997013881313296384*t) by unfold Phase51RouteBooks.r2_s6; omega]; exact l5
  have lb : Transfer (9773463541694515+15617223649253376*t) := by
    rw [show (9773463541694515+15617223649253376*t) = (Phase51RouteBooks.r2_a (1590732998322+2541865828329*t)) by unfold Phase51RouteBooks.r2_a; omega]; exact inner
  apply GapSevenPort.via (k:=51) (u:=8687523148172902+13881976577114112*t)
  · rw [(bk205("GapSeven205Compose","p51X") t).1]; omega
  · rw [(bk205("GapSeven205Compose","p51Y") t).1]; omega
  have h := Base0A11Cut205.transferViaB (67871274595100+108452942008704*t) (by rw [show Base0A11Cut205.b (67871274595100+108452942008704*t)=(9773463541694515+15617223649253376*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(8687523148172902+13881976577114112*t)=Base0A11Cut205.a (67871274595100+108452942008704*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer51

theorem transfer1075 (t : Nat) (ext : Anchors) : Transfer (8020831766381425852501+63751947518740210384896*t) := by
  have l0 := payOutside (a:=8020831766381425852501) (d:=63751947518740210384896) (b:=251501019784681993) (e:=1999004627104432128) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l1 := payOutside (a:=8020831766381425852501) (d:=63751947518740210384896) (b:=141469323628883617) (e:=1124440102746243072) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l2 := payOutside (a:=8020831766381425852501) (d:=63751947518740210384896) (b:=15718813736542623) (e:=124937789194027008) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have inner : Transfer (13363+55296*(35533342684+282429536481*t)) := by
    apply via1075R6
    · rw [show 1710601+7077888*(35533342684+282429536481*t) = (251501019784681993+1999004627104432128*t) by omega]; exact l0
    · rw [show 962209+3981312*(35533342684+282429536481*t) = (141469323628883617+1124440102746243072*t) by omega]; exact l1
    · rw [show 106911+442368*(35533342684+282429536481*t) = (15718813736542623+124937789194027008*t) by omega]; exact l2
  have lb : Transfer (1964851717067827+15617223649253376*t) := by
    rw [show (1964851717067827+15617223649253376*t) = (13363+55296*(35533342684+282429536481*t)) by omega]; exact inner
  apply GapSevenPort.via (k:=51) (u:=1746534859615846+13881976577114112*t)
  · rw [(bk205("GapSeven205Compose","p1075X") t).1]; omega
  · rw [(bk205("GapSeven205Compose","p1075Y") t).1]; omega
  have h := Base0A11Cut205.transferViaB (13644803590748+108452942008704*t) (by rw [show Base0A11Cut205.b (13644803590748+108452942008704*t)=(1964851717067827+15617223649253376*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(1746534859615846+13881976577114112*t)=Base0A11Cut205.a (13644803590748+108452942008704*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer1075

end GapSeven205ExteriorCompose
