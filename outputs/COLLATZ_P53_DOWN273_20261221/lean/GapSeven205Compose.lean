import GapSevenExit103
import GapSevenRestored
import Base0A11Cut205
namespace GapSeven205Compose
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
def masks : List (Nat×Nat) := Phase1107DoubleWide.masks.filter fun p => p ≠ (2048,1137)
private theorem give {origin j : Nat} (ih : Phase829Operational.Restricted origin) (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) (price : P53Balance.NewDown origin j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih j live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_ price
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

theorem pay {a d b e : Nat} (t : Nat)
    (ih : Phase829Operational.Restricted (a+d*t)) (hf : P53Flex.AffineFlex b e)
    (hm : masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1))=true)
    (hr : b%Nat.gcd e R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd e R107Adaptive.row.d)
    (hp : AutoRank.check P53Balance.weights522 ⟨a,d,b,e⟩=true) : Transfer (b+e*t) :=
  give ih (P53Flex.affineFlex _ _ t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t hr) (AutoRank.sound P53Balance.weights522 ⟨a,d,b,e⟩ hp t)
theorem via7 (u : Nat) (h0 : Transfer (1137+294912*u))
    (h1 : Transfer (48541+12582912*u))
    (h2 : Transfer (46075+11943936*u))
    (h3 : Transfer (319+82944*u))
    (h4 : Transfer (145381+37748736*u))
    (h5 : Transfer (2269+589824*u)) : Transfer (7+2048*u) := by
  intro hx
  have x0 := (P53Three.meeting (P53Repair677.path0_0 u) (P53Repair677.path0_1 u)).mp hx
  have x1 := (P53Three.meeting (P53Repair677.path0_2 u) (P53Repair677.path0_3 u)).mp (h0 x0)
  have x2 := (P53Three.meeting (P53Repair677.path0_4 u) (P53Repair677.path0_5 u)).mp (h1 x1)
  have x3 := (P53Three.meeting (P53Repair677.path0_6 u) (P53Repair677.path0_7 u)).mp (h2 x2)
  have x4 := (P53Three.meeting (P53Repair677.path0_8 u) (P53Repair677.path0_9 u)).mp (h3 x3)
  have x5 := (P53Three.meeting (P53Repair677.path0_10 u) (P53Repair677.path0_11 u)).mp (h4 x4)
  exact (P53Three.meeting (P53Repair677.path0_12 u) (P53Repair677.path0_13 u)).mp (h5 x5)
theorem via1075R6 (u : Nat) (h0 : Transfer (1710601+7077888*u))
    (h1 : Transfer (962209+3981312*u))
    (h2 : Transfer (106911+442368*u)) : Transfer (13363+55296*u) := by
  intro hx
  have x0 := (P53Three.meeting (P53Pair.row6mod27P00 u) (P53Pair.row6mod27P01 u)).mp hx
  have x1 := (P53Three.meeting (P53Pair.row6mod27P02 u) (P53Pair.row6mod27P03 u)).mp (h0 x0)
  have x2 := (P53Three.meeting (P53Pair.row6mod27P04 u) (P53Pair.row6mod27P05 u)).mp (h1 x1)
  exact (P53Three.meeting (P53Pair.row6mod27P06 u) (P53Pair.row6mod27P07 u)).mp (h2 x2)
theorem via259 (u : Nat) (h0 : Transfer (519+1152*u))
    (h1 : Transfer (9355+20736*u))
    (h2 : Transfer (7185241+15925248*u))
    (h3 : Transfer (168403+373248*u))
    (h4 : Transfer (88699+196608*u))
    (h5 : Transfer (1419193+3145728*u)) : Transfer (259+576*u) := by
  intro hx
  have x0 := (P53Three.meeting (P53M32.row259P00 u) (P53M32.row259P01 u)).mp hx
  have x1 := (P53Three.meeting (P53M32.row259P02 u) (P53M32.row259P03 u)).mp (h0 x0)
  have x2 := (P53Three.meeting (P53M32.row259P04 u) (P53M32.row259P05 u)).mp (h1 x1)
  have x3 := (P53Three.meeting (P53M32.row259P06 u) (P53M32.row259P07 u)).mp (h2 x2)
  have x4 := (P53Three.meeting (P53M32.row259P08 u) (P53M32.row259P09 u)).mp (h3 x3)
  have x5 := (P53Three.meeting (P53M32.row259P10 u) (P53M32.row259P11 u)).mp (h4 x4)
  exact (P53Three.meeting (P53M32.row259P12 u) (P53M32.row259P13 u)).mp (h5 x5)
private theorem p7X (t : Nat) : Path (X (27445253275997583704149+31875973759370105192448*t)) 51 (382476774269139376+444223250467651584*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 82335759827992751112449 51 382476774269139376 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (27445253275997583704149+31875973759370105192448*t)=82335759827992751112449+95627921278110315577344*t by unfold X; omega]
  exact liftAffine (z:=42467328) book (by decide) (by decide) t
private theorem p7Y (t : Nat) : Path (Y (27445253275997583704149+31875973759370105192448*t)) 51 (382476774269139383+444223250467651584*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 741021838451934760012043 51 382476774269139383 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (27445253275997583704149+31875973759370105192448*t)=741021838451934760012043+860651291502992840196096*t by unfold Y; omega]
  exact liftAffine (z:=382205952) book (by decide) (by decide) t
theorem transfer7 (t : Nat) (ih : Phase829Operational.Restricted (27445253275997583704149+31875973759370105192448*t)) : Transfer (27445253275997583704149+31875973759370105192448*t) := by
  have l0 := pay (b:=1936288669737518193) (e:=2248880205492486144) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := pay (b:=82614983242134109597) (e:=95952222101012742144) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := pay (b:=78419691124369486843) (e:=91079648322445688832) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l3 := pay (b:=544581188363676991) (e:=632497557794761728) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l4 := pay (b:=247844949726402328549) (e:=287856666303038226432) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l5 := pay (b:=3872577339475036381) (e:=4497760410984972288) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 7185241+15925248*(11672264839756+13556617751088*t) = (185883712294801744729+215892499727278669824*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 168403+373248*(11672264839756+13556617751088*t) = (4356649506909415891+5059980462358093824*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 88699+196608*(11672264839756+13556617751088*t) = (2294860645614836347+2665339502805909504*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 1419193+3145728*(11672264839756+13556617751088*t) = (36717770329837381561+42645432044894552064*t) by omega]
      exact pay t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply GapSevenPort.via (k:=51) (u:=5976199597955302+6940988288557056*t)
  · rw [(p7X t).1]; omega
  · rw [(p7Y t).1]; omega
  have h := Base0A11Cut205.transferViaB (46689059359025+54226471004352*t) (by rw [show Base0A11Cut205.b (46689059359025+54226471004352*t)=(6723224547699715+7808611824626688*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(5976199597955302+6940988288557056*t)=Base0A11Cut205.a (46689059359025+54226471004352*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer7
private theorem p51X (t : Nat) : Path (X (39896805525751531044949+63751947518740210384896*t)) 51 (556001481483065776+888446500935303168*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 119690416577254593134849 51 556001481483065776 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (39896805525751531044949+63751947518740210384896*t)=119690416577254593134849+191255842556220631154688*t by unfold X; omega]
  exact liftAffine (z:=84934656) book (by decide) (by decide) t
private theorem p51Y (t : Nat) : Path (Y (39896805525751531044949+63751947518740210384896*t)) 51 (556001481483065783+888446500935303168*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 1077213749195291338213643 51 556001481483065783 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (39896805525751531044949+63751947518740210384896*t)=1077213749195291338213643+1721302583005985680392192*t by unfold Y; omega]
  exact liftAffine (z:=764411904) book (by decide) (by decide) t
theorem transfer51 (t : Nat) (ih : Phase829Operational.Restricted (39896805525751531044949+63751947518740210384896*t)) : Transfer (39896805525751531044949+63751947518740210384896*t) := by
  have l0 := pay (b:=10008026666695184305) (e:=15992037016835457024) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := pay (b:=120096320000342211667) (e:=191904444202025484288) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := pay (b:=30024080000085552907) (e:=47976111050506371072) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l3 := pay (b:=6333204375018046297) (e:=10119960924716187648) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l4 := pay (b:=703689375002005143) (e:=1124440102746243072) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l5 := pay (b:=3753010000010694099) (e:=5997013881313296384) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  · rw [(p51X t).1]; omega
  · rw [(p51Y t).1]; omega
  have h := Base0A11Cut205.transferViaB (67871274595100+108452942008704*t) (by rw [show Base0A11Cut205.b (67871274595100+108452942008704*t)=(9773463541694515+15617223649253376*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(8687523148172902+13881976577114112*t)=Base0A11Cut205.a (67871274595100+108452942008704*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer51
private theorem p1075X (t : Nat) : Path (X (8020831766381425852501+63751947518740210384896*t)) 51 (111778231015414192+888446500935303168*t) 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by
  have book : Path 24062495299144277557505 51 111778231015414192 21 2228196801101 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (8020831766381425852501+63751947518740210384896*t)=24062495299144277557505+191255842556220631154688*t by unfold X; omega]
  exact liftAffine (z:=84934656) book (by decide) (by decide) t
private theorem p1075Y (t : Nat) : Path (Y (8020831766381425852501+63751947518740210384896*t)) 51 (111778231015414199+888446500935303168*t) 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by
  have book : Path 216562457692298498017547 51 111778231015414199 19 15764824568074903 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (8020831766381425852501+63751947518740210384896*t)=216562457692298498017547+1721302583005985680392192*t by unfold Y; omega]
  exact liftAffine (z:=764411904) book (by decide) (by decide) t
theorem transfer1075 (t : Nat) (ih : Phase829Operational.Restricted (8020831766381425852501+63751947518740210384896*t)) : Transfer (8020831766381425852501+63751947518740210384896*t) := by
  have l0 := pay (b:=251501019784681993) (e:=1999004627104432128) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l1 := pay (b:=141469323628883617) (e:=1124440102746243072) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l2 := pay (b:=15718813736542623) (e:=124937789194027008) t ih (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have inner : Transfer (13363+55296*(35533342684+282429536481*t)) := by
    apply via1075R6
    · rw [show 1710601+7077888*(35533342684+282429536481*t) = (251501019784681993+1999004627104432128*t) by omega]; exact l0
    · rw [show 962209+3981312*(35533342684+282429536481*t) = (141469323628883617+1124440102746243072*t) by omega]; exact l1
    · rw [show 106911+442368*(35533342684+282429536481*t) = (15718813736542623+124937789194027008*t) by omega]; exact l2
  have lb : Transfer (1964851717067827+15617223649253376*t) := by
    rw [show (1964851717067827+15617223649253376*t) = (13363+55296*(35533342684+282429536481*t)) by omega]; exact inner
  apply GapSevenPort.via (k:=51) (u:=1746534859615846+13881976577114112*t)
  · rw [(p1075X t).1]; omega
  · rw [(p1075Y t).1]; omega
  have h := Base0A11Cut205.transferViaB (13644803590748+108452942008704*t) (by rw [show Base0A11Cut205.b (13644803590748+108452942008704*t)=(1964851717067827+15617223649253376*t) by unfold Base0A11Cut205.b; omega]; exact lb)
  rw [show 1+2*(1746534859615846+13881976577114112*t)=Base0A11Cut205.a (13644803590748+108452942008704*t) by unfold Base0A11Cut205.a; omega]
  exact h
#print axioms transfer1075
end GapSeven205Compose
