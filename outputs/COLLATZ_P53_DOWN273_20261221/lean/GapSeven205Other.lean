import GapSeven205Compose
namespace GapSeven205Other
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open GapSeven205Compose
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
private theorem p7_16X (t : Nat) : Path (X (162453329593686762500703315+348170636049013202315378688*t)) 66 (16788920806666025392+35982083287879778304*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 487359988781060287502109947 66 16788920806666025392 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (162453329593686762500703315+348170636049013202315378688*t)=487359988781060287502109947+1044511908147039606946136064*t by unfold X; omega]
  exact liftAffine (z:=14155776) book (by decide) (by decide) t
private theorem p7_16Y (t : Nat) : Path (Y (162453329593686762500703315+348170636049013202315378688*t)) 66 (16788920806666025399+35982083287879778304*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 4386239899029542587518989525 66 16788920806666025399 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (162453329593686762500703315+348170636049013202315378688*t)=4386239899029542587518989525+9400607173323356462515224576*t by unfold Y; omega]
  exact liftAffine (z:=127401984) book (by decide) (by decide) t
theorem transfer7_16 (t : Nat) (ih : Phase829Operational.Restricted (162453329593686762500703315+348170636049013202315378688*t)) : Transfer (162453329593686762500703315+348170636049013202315378688*t) := by
  have l0 := pay (b:=84993911583746753649) (e:=182159296644891377664) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := pay (b:=3626406894239861489053) (e:=7772129990182032113664) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := pay (b:=3442253419141743522811) (e:=7377451514118100795392) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l3 := pay (b:=23904537632928774463) (e:=51232302181375699968) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l4 := pay (b:=10879220682719584466917) (e:=23316389970546096340992) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l5 := pay (b:=169987823167493507293) (e:=364318593289782755328) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 7185241+15925248*(512357202351868+1098086037838128*t) = (8159415512039688348505+17487292477909572255744*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 168403+373248*(512357202351868+1098086037838128*t) = (191236301063430195667+409858417451005599744*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 88699+196608*(512357202351868+1098086037838128*t) = (100733524839996152443+215892499727278669824*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 1419193+3145728*(512357202351868+1098086037838128*t) = (1611736397439938439097+3454279995636458717184*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply GapSevenPort.via (k:=66) (u:=262326887604156646+562220051373121536*t)
  · rw [(p7_16X t).1]; omega
  · rw [(p7_16Y t).1]; omega
  have h := Base0A11Cut205.transferViaB (2049428809407473+4392344151352512*t) (by rw [show Base0A11Cut205.b (2049428809407473+4392344151352512*t)=(295117748554676227+632497557794761728*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(262326887604156646+562220051373121536*t)=Base0A11Cut205.a (2049428809407473+4392344151352512*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer7_16
private theorem p51_16X (t : Nat) : Path (X (211414825288079244076303443+696341272098026404630757376*t)) 66 (21848901269024119216+71964166575759556608*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 634244475864237732228910331 66 21848901269024119216 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (211414825288079244076303443+696341272098026404630757376*t)=634244475864237732228910331+2089023816294079213892272128*t by unfold X; omega]
  exact liftAffine (z:=28311552) book (by decide) (by decide) t
private theorem p51_16Y (t : Nat) : Path (Y (211414825288079244076303443+696341272098026404630757376*t)) 66 (21848901269024119223+71964166575759556608*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 5708200282778139590060192981 66 21848901269024119223 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (211414825288079244076303443+696341272098026404630757376*t)=5708200282778139590060192981+18801214346646712925030449152*t by unfold Y; omega]
  exact liftAffine (z:=254803968) book (by decide) (by decide) t
theorem transfer51_16 (t : Nat) (ih : Phase829Operational.Restricted (211414825288079244076303443+696341272098026404630757376*t)) : Transfer (211414825288079244076303443+696341272098026404630757376*t) := by
  have l0 := pay (b:=393280222842434146225) (e:=1295354998363672018944) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := pay (b:=4719362674109209754707) (e:=15544259980364064227328) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := pay (b:=1179840668527302438667) (e:=3886064995091016056832) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l3 := pay (b:=248872641017477858137) (e:=819716834902011199488) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l4 := pay (b:=27652515668608650903) (e:=91079648322445688832) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l5 := pay (b:=147480083565912804819) (e:=485758124386377007104) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  · rw [(p51_16X t).1]; omega
  · rw [(p51_16Y t).1]; omega
  have h := Base0A11Cut205.transferViaB (2667102205691420+8784688302705024*t) (by rw [show Base0A11Cut205.b (2667102205691420+8784688302705024*t)=(384062717619564595+1264995115589523456*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(341389082328501862+1124440102746243072*t)=Base0A11Cut205.a (2667102205691420+8784688302705024*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer51_16
private theorem p1075_16X (t : Nat) : Path (X (559585461337092446391682131+696341272098026404630757376*t)) 66 (57830984556903897520+71964166575759556608*t) 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 1678756384011277339175046395 66 57830984556903897520 26 27254377245325 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (559585461337092446391682131+696341272098026404630757376*t)=1678756384011277339175046395+2089023816294079213892272128*t by unfold X; omega]
  exact liftAffine (z:=28311552) book (by decide) (by decide) t
private theorem p1075_16Y (t : Nat) : Path (Y (559585461337092446391682131+696341272098026404630757376*t)) 66 (57830984556903897527+71964166575759556608*t) 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by
  have book : Path 15108807456101496052575417557 66 57830984556903897527 24 516508860753385617611 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEO" := by unfold Path; decide +kernel
  rw [show Y (559585461337092446391682131+696341272098026404630757376*t)=15108807456101496052575417557+18801214346646712925030449152*t by unfold Y; omega]
  exact liftAffine (z:=254803968) book (by decide) (by decide) t
theorem transfer1075_16 (t : Nat) (ih : Phase829Operational.Restricted (559585461337092446391682131+696341272098026404630757376*t)) : Transfer (559585461337092446391682131+696341272098026404630757376*t) := by
  have l0 := pay (b:=130119715253033769481) (e:=161919374795459002368) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := pay (b:=73192339829831495329) (e:=91079648322445688832) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := pay (b:=8132482203314610591) (e:=10119960924716187648) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have inner : Transfer (13363+55296*(18383974888135+22876792454961*t)) := by
    apply via1075R6
    · rw [show 1710601+7077888*(18383974888135+22876792454961*t) = (130119715253033769481+161919374795459002368*t) by omega]; exact l0
    · rw [show 962209+3981312*(18383974888135+22876792454961*t) = (73192339829831495329+91079648322445688832*t) by omega]; exact l1
    · rw [show 106911+442368*(18383974888135+22876792454961*t) = (8132482203314610591+10119960924716187648*t) by omega]; exact l2
  have lb : Transfer (1016560275414326323+1264995115589523456*t) := by
    rw [show (1016560275414326323+1264995115589523456*t) = (13363+55296*(18383974888135+22876792454961*t)) by omega]; exact inner
  apply GapSevenPort.via (k:=66) (u:=903609133701623398+1124440102746243072*t)
  · rw [(p1075_16X t).1]; omega
  · rw [(p1075_16Y t).1]; omega
  have h := Base0A11Cut205.transferViaB (7059446357043932+8784688302705024*t) (by rw [show Base0A11Cut205.b (7059446357043932+8784688302705024*t)=(1016560275414326323+1264995115589523456*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(903609133701623398+1124440102746243072*t)=Base0A11Cut205.a (7059446357043932+8784688302705024*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer1075_16
end GapSeven205Other
