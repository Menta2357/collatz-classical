import GapSeven205ExteriorBase
import GapSeven205Other

namespace GapSeven205ExteriorOther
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

theorem transfer7_16 (t : Nat) (ext : Anchors) : Transfer (162453329593686762500703315+348170636049013202315378688*t) := by
  have l0 := payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) (b:=84993911583746753649) (e:=182159296644891377664) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l1 := payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) (b:=3626406894239861489053) (e:=7772129990182032113664) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l2 := payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) (b:=3442253419141743522811) (e:=7377451514118100795392) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l3 := payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) (b:=23904537632928774463) (e:=51232302181375699968) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l4 := payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) (b:=10879220682719584466917) (e:=23316389970546096340992) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l5 := payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) (b:=169987823167493507293) (e:=364318593289782755328) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have inner : Transfer (7+2048*(288200926322926+617673396283947*t)) := by
    apply via7
    · rw [show 1137+294912*(288200926322926+617673396283947*t) = (84993911583746753649+182159296644891377664*t) by omega]; exact l0
    · rw [show 48541+12582912*(288200926322926+617673396283947*t) = (3626406894239861489053+7772129990182032113664*t) by omega]; exact l1
    · rw [show 46075+11943936*(288200926322926+617673396283947*t) = (3442253419141743522811+7377451514118100795392*t) by omega]; exact l2
    · rw [show 319+82944*(288200926322926+617673396283947*t) = (23904537632928774463+51232302181375699968*t) by omega]; exact l3
    · rw [show 145381+37748736*(288200926322926+617673396283947*t) = (10879220682719584466917+23316389970546096340992*t) by omega]; exact l4
    · rw [show 2269+589824*(288200926322926+617673396283947*t) = (169987823167493507293+364318593289782755328*t) by omega]; exact l5
  have lb : Transfer (295117748554676227+632497557794761728*t) := by
    rw [show (295117748554676227+632497557794761728*t)=259+576*(512357202351868+1098086037838128*t) by omega]
    apply via259
    · rw [show 519+1152*(512357202351868+1098086037838128*t) = (7+2048*(288200926322926+617673396283947*t)) by omega]; exact inner
    · rw [show 9355+20736*(512357202351868+1098086037838128*t) = (10624238947968344203+22769912080611422208*t) by omega]
      exact payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 7185241+15925248*(512357202351868+1098086037838128*t) = (8159415512039688348505+17487292477909572255744*t) by omega]
      exact payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 168403+373248*(512357202351868+1098086037838128*t) = (191236301063430195667+409858417451005599744*t) by omega]
      exact payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 88699+196608*(512357202351868+1098086037838128*t) = (100733524839996152443+215892499727278669824*t) by omega]
      exact payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    · rw [show 1419193+3145728*(512357202351868+1098086037838128*t) = (1611736397439938439097+3454279995636458717184*t) by omega]
      exact payOutside (a:=162453329593686762500703315) (d:=348170636049013202315378688) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  apply GapSevenPort.via (k:=66) (u:=262326887604156646+562220051373121536*t)
  · rw [(bk205("GapSeven205Other","p7_16X") t).1]; omega
  · rw [(bk205("GapSeven205Other","p7_16Y") t).1]; omega
  have h := Base0A11Cut205.transferViaB (2049428809407473+4392344151352512*t) (by rw [show Base0A11Cut205.b (2049428809407473+4392344151352512*t)=(295117748554676227+632497557794761728*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(262326887604156646+562220051373121536*t)=Base0A11Cut205.a (2049428809407473+4392344151352512*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer7_16

theorem transfer51_16 (t : Nat) (ext : Anchors) : Transfer (211414825288079244076303443+696341272098026404630757376*t) := by
  have l0 := payOutside (a:=211414825288079244076303443) (d:=696341272098026404630757376) (b:=393280222842434146225) (e:=1295354998363672018944) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l1 := payOutside (a:=211414825288079244076303443) (d:=696341272098026404630757376) (b:=4719362674109209754707) (e:=15544259980364064227328) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l2 := payOutside (a:=211414825288079244076303443) (d:=696341272098026404630757376) (b:=1179840668527302438667) (e:=3886064995091016056832) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l3 := payOutside (a:=211414825288079244076303443) (d:=696341272098026404630757376) (b:=248872641017477858137) (e:=819716834902011199488) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l4 := payOutside (a:=211414825288079244076303443) (d:=696341272098026404630757376) (b:=27652515668608650903) (e:=91079648322445688832) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l5 := payOutside (a:=211414825288079244076303443) (d:=696341272098026404630757376) (b:=147480083565912804819) (e:=485758124386377007104) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have inner : Transfer (Phase51RouteBooks.r2_a (62510207945892+205891132094649*t)) := by
    apply GapSevenExit103.via51
    · rw [show Phase51RouteBooks.r2_s1 (62510207945892+205891132094649*t) = (393280222842434146225+1295354998363672018944*t) by unfold Phase51RouteBooks.r2_s1; omega]; exact l0
    · rw [show Phase51RouteBooks.r2_s2 (62510207945892+205891132094649*t) = (4719362674109209754707+15544259980364064227328*t) by unfold Phase51RouteBooks.r2_s2; omega]; exact l1
    · rw [show Phase51RouteBooks.r2_s3 (62510207945892+205891132094649*t) = (1179840668527302438667+3886064995091016056832*t) by unfold Phase51RouteBooks.r2_s3; omega]; exact l2
    · rw [show Phase51RouteBooks.r2_s4 (62510207945892+205891132094649*t) = (248872641017477858137+819716834902011199488*t) by unfold Phase51RouteBooks.r2_s4; omega]; exact l3
    · rw [show Phase51RouteBooks.r2_s5 (62510207945892+205891132094649*t) = (27652515668608650903+91079648322445688832*t) by unfold Phase51RouteBooks.r2_s5; omega]; exact l4
    · rw [show Phase51RouteBooks.r2_s6 (62510207945892+205891132094649*t) = (147480083565912804819+485758124386377007104*t) by unfold Phase51RouteBooks.r2_s6; omega]; exact l5
  have lb : Transfer (384062717619564595+1264995115589523456*t) := by
    rw [show (384062717619564595+1264995115589523456*t) = (Phase51RouteBooks.r2_a (62510207945892+205891132094649*t)) by unfold Phase51RouteBooks.r2_a; omega]; exact inner
  apply GapSevenPort.via (k:=66) (u:=341389082328501862+1124440102746243072*t)
  · rw [(bk205("GapSeven205Other","p51_16X") t).1]; omega
  · rw [(bk205("GapSeven205Other","p51_16Y") t).1]; omega
  have h := Base0A11Cut205.transferViaB (2667102205691420+8784688302705024*t) (by rw [show Base0A11Cut205.b (2667102205691420+8784688302705024*t)=(384062717619564595+1264995115589523456*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(341389082328501862+1124440102746243072*t)=Base0A11Cut205.a (2667102205691420+8784688302705024*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer51_16

theorem transfer1075_16 (t : Nat) (ext : Anchors) : Transfer (559585461337092446391682131+696341272098026404630757376*t) := by
  have l0 := payOutside (a:=559585461337092446391682131) (d:=696341272098026404630757376) (b:=130119715253033769481) (e:=161919374795459002368) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l1 := payOutside (a:=559585461337092446391682131) (d:=696341272098026404630757376) (b:=73192339829831495329) (e:=91079648322445688832) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have l2 := payOutside (a:=559585461337092446391682131) (d:=696341272098026404630757376) (b:=8132482203314610591) (e:=10119960924716187648) t ext (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
  have inner : Transfer (13363+55296*(18383974888135+22876792454961*t)) := by
    apply via1075R6
    · rw [show 1710601+7077888*(18383974888135+22876792454961*t) = (130119715253033769481+161919374795459002368*t) by omega]; exact l0
    · rw [show 962209+3981312*(18383974888135+22876792454961*t) = (73192339829831495329+91079648322445688832*t) by omega]; exact l1
    · rw [show 106911+442368*(18383974888135+22876792454961*t) = (8132482203314610591+10119960924716187648*t) by omega]; exact l2
  have lb : Transfer (1016560275414326323+1264995115589523456*t) := by
    rw [show (1016560275414326323+1264995115589523456*t) = (13363+55296*(18383974888135+22876792454961*t)) by omega]; exact inner
  apply GapSevenPort.via (k:=66) (u:=903609133701623398+1124440102746243072*t)
  · rw [(bk205("GapSeven205Other","p1075_16X") t).1]; omega
  · rw [(bk205("GapSeven205Other","p1075_16Y") t).1]; omega
  have h := Base0A11Cut205.transferViaB (7059446357043932+8784688302705024*t) (by rw [show Base0A11Cut205.b (7059446357043932+8784688302705024*t)=(1016560275414326323+1264995115589523456*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(903609133701623398+1124440102746243072*t)=Base0A11Cut205.a (7059446357043932+8784688302705024*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer1075_16

end GapSeven205ExteriorOther
