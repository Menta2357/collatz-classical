import R107Reduced
import Phase1107DoubleWide
import P53M32Routes0
import P53Repair677
namespace GapSevenRestored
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
private theorem p85X (t : Nat) : Path (X (709435929729029898325+1992248359960631574528*t)) 56 (926877374834699+2602870608208896*t) 22 36035481609367271 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEEEEEEO" := by
  have book : Path 2128307789187089694977 56 926877374834699 22 36035481609367271 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEEEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (709435929729029898325+1992248359960631574528*t)=2128307789187089694977+5976745079881894723584*t by unfold X; omega]
  exact liftAffine (z:=82944) book (by decide) (by decide) t
private theorem p85Y (t : Nat) : Path (Y (709435929729029898325+1992248359960631574528*t)) 56 (8341896373512293+23425835473880064*t) 22 468434459798042093 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEOOOOEE" := by
  have book : Path 19154770102683807254795 56 8341896373512293 22 468434459798042093 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEOOOOOEOOEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (709435929729029898325+1992248359960631574528*t)=19154770102683807254795+53790705718937052512256*t by unfold Y; omega]
  exact liftAffine (z:=746496) book (by decide) (by decide) t

theorem transfer85 (t : Nat) (ih : Phase829Operational.Restricted (709435929729029898325+1992248359960631574528*t)) : Transfer (709435929729029898325+1992248359960631574528*t) := by
  have leaf0 : Transfer (88980227984131185+249875578388054016*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (88980227984131185%Nat.gcd 249875578388054016 p.1 ≠ p.2%Nat.gcd 249875578388054016 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,88980227984131185,249875578388054016⟩ (by decide +kernel) t
  have leaf1 : Transfer (3796489727322930589+10661358011223638016*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (3796489727322930589%Nat.gcd 10661358011223638016 p.1 ≠ p.2%Nat.gcd 10661358011223638016 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,3796489727322930589,10661358011223638016⟩ (by decide +kernel) t
  have leaf2 : Transfer (3603699233357313019+10119960924716187648*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (3603699233357313019%Nat.gcd 10119960924716187648 p.1 ≠ p.2%Nat.gcd 10119960924716187648 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,3603699233357313019,10119960924716187648⟩ (by decide +kernel) t
  have leaf3 : Transfer (25025689120536895+70277506421640192*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (25025689120536895%Nat.gcd 70277506421640192 p.1 ≠ p.2%Nat.gcd 70277506421640192 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,25025689120536895,70277506421640192⟩ (by decide +kernel) t
  have leaf4 : Transfer (11389469181968791525+31984074033670914048*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (11389469181968791525%Nat.gcd 31984074033670914048 p.1 ≠ p.2%Nat.gcd 31984074033670914048 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,11389469181968791525,31984074033670914048⟩ (by decide +kernel) t
  have leaf5 : Transfer (177960455968262365+499751156776108032*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (177960455968262365%Nat.gcd 499751156776108032 p.1 ≠ p.2%Nat.gcd 499751156776108032 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,177960455968262365,499751156776108032⟩ (by decide +kernel) t
  have leaf6 : Transfer (4943345999118397+13881976577114112*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (4943345999118397%Nat.gcd 13881976577114112 p.1 ≠ p.2%Nat.gcd 13881976577114112 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨709435929729029898325,1992248359960631574528,4943345999118397,13881976577114112⟩ (by decide +kernel) t

  have seven : Transfer (7+2048*(301717895454+847288609443*t)) := by
    intro hx
    have x0 := (P53Three.meeting (P53Repair677.path0_0 _) (P53Repair677.path0_1 _)).mp hx
    have f0 : Transfer (1137+294912*(301717895454+847288609443*t)) := by
      rw [show (1137+294912*(301717895454+847288609443*t)) = (88980227984131185+249875578388054016*t) by omega]
      exact leaf0
    have x1 := (P53Three.meeting (P53Repair677.path0_2 _) (P53Repair677.path0_3 _)).mp (f0 x0)
    have f1 : Transfer (48541+12582912*(301717895454+847288609443*t)) := by
      rw [show (48541+12582912*(301717895454+847288609443*t)) = (3796489727322930589+10661358011223638016*t) by omega]
      exact leaf1
    have x2 := (P53Three.meeting (P53Repair677.path0_4 _) (P53Repair677.path0_5 _)).mp (f1 x1)
    have f2 : Transfer (46075+11943936*(301717895454+847288609443*t)) := by
      rw [show (46075+11943936*(301717895454+847288609443*t)) = (3603699233357313019+10119960924716187648*t) by omega]
      exact leaf2
    have x3 := (P53Three.meeting (P53Repair677.path0_6 _) (P53Repair677.path0_7 _)).mp (f2 x2)
    have f3 : Transfer (319+82944*(301717895454+847288609443*t)) := by
      rw [show (319+82944*(301717895454+847288609443*t)) = (25025689120536895+70277506421640192*t) by omega]
      exact leaf3
    have x4 := (P53Three.meeting (P53Repair677.path0_8 _) (P53Repair677.path0_9 _)).mp (f3 x3)
    have f4 : Transfer (145381+37748736*(301717895454+847288609443*t)) := by
      rw [show (145381+37748736*(301717895454+847288609443*t)) = (11389469181968791525+31984074033670914048*t) by omega]
      exact leaf4
    have x5 := (P53Three.meeting (P53Repair677.path0_10 _) (P53Repair677.path0_11 _)).mp (f4 x4)
    have f5 : Transfer (2269+589824*(301717895454+847288609443*t)) := by
      rw [show (2269+589824*(301717895454+847288609443*t)) = (177960455968262365+499751156776108032*t) by omega]
      exact leaf5
    have x6 := (P53Three.meeting (P53Repair677.path0_12 _) (P53Repair677.path0_13 _)).mp (f5 x5)
    exact x6
  have mid : Transfer (3+192*(1609162109088+4518872583696*t)) := by
    intro hx
    have f0 : Transfer (7+384*(1609162109088+4518872583696*t)) := by
      rw [show (7+384*(1609162109088+4518872583696*t)) = (7+2048*(301717895454+847288609443*t)) by omega]
      exact seven
    have f1 : Transfer (61+3072*(1609162109088+4518872583696*t)) := by
      rw [show (61+3072*(1609162109088+4518872583696*t)) = (4943345999118397+13881976577114112*t) by omega]
      exact leaf6
    have x0 := (P53Three.meeting (P53M32.row3P00 _) (P53M32.row3P01 _)).mp hx
    have x1 := (P53Three.meeting (P53M32.row3P02 _) (P53M32.row3P03 _)).mp (f0 x0)
    exact (P53Three.meeting (P53M32.row3P04 _) (P53M32.row3P05 _)).mp (f1 x1)
  have leaf : Transfer (308959124944899+867623536069632*t) := by
    rw [show (308959124944899+867623536069632*t) = (3+192*(1609162109088+4518872583696*t)) by omega]
    exact mid
  intro hx
  have eX := (p85X t).1
  have eY := (p85Y t).1
  have adjX : TerrasClock.orbit (X (709435929729029898325+1992248359960631574528*t)) 56 = X (308959124944899+867623536069632*t) := by rw [eX]; unfold X; omega
  have adjY : TerrasClock.orbit (Y (709435929729029898325+1992248359960631574528*t)) 56 = Y (308959124944899+867623536069632*t) := by rw [eY]; unfold Y; omega
  have h := (converges_shift (X (709435929729029898325+1992248359960631574528*t)) 56).mpr hx
  rw [adjX] at h
  have z := leaf h
  rw [← adjY] at z
  exact (converges_shift (Y (709435929729029898325+1992248359960631574528*t)) 56).mp z
#print axioms transfer85
private theorem p1107X (t : Nat) : Path (X (3030959498490409731540051+21760664753063325144711168*t)) 71 (29366052650883083+210832519264920576*t) 27 1180591702480543039399 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO" := by
  have book : Path 9092878495471229194620155 71 29366052650883083 27 1180591702480543039399 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (3030959498490409731540051+21760664753063325144711168*t)=9092878495471229194620155+65281994259189975434133504*t by unfold X; omega]
  exact liftAffine (z:=27648) book (by decide) (by decide) t
private theorem p1107Y (t : Nat) : Path (Y (3030959498490409731540051+21760664753063325144711168*t)) 71 (264294473857947749+1897492673384285184*t) 27 15347691789943337598313 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEOOOOEE" := by
  have book : Path 81835906459241062751581397 71 264294473857947749 27 15347691789943337598313 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEOOEEOOOOEOEOEOEEEOOOEOOOOEOEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (3030959498490409731540051+21760664753063325144711168*t)=81835906459241062751581397+587537948332709778907201536*t by unfold Y; omega]
  exact liftAffine (z:=248832) book (by decide) (by decide) t

theorem transfer1107 (t : Nat) (ih : Phase829Operational.Restricted (3030959498490409731540051+21760664753063325144711168*t)) : Transfer (3030959498490409731540051+21760664753063325144711168*t) := by
  have leaf0 : Transfer (2819141054484776049+20239921849432375296*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (2819141054484776049%Nat.gcd 20239921849432375296 p.1 ≠ p.2%Nat.gcd 20239921849432375296 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,2819141054484776049,20239921849432375296⟩ (by decide +kernel) t
  have leaf1 : Transfer (120283351658017111453+863569998909114679296*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (120283351658017111453%Nat.gcd 863569998909114679296 p.1 ≠ p.2%Nat.gcd 863569998909114679296 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,120283351658017111453,863569998909114679296⟩ (by decide +kernel) t
  have leaf2 : Transfer (114175212706633430011+819716834902011199488*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (114175212706633430011%Nat.gcd 819716834902011199488 p.1 ≠ p.2%Nat.gcd 819716834902011199488 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,114175212706633430011,819716834902011199488⟩ (by decide +kernel) t
  have leaf3 : Transfer (792883421573843263+5692478020152855552*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (792883421573843263%Nat.gcd 5692478020152855552 p.1 ≠ p.2%Nat.gcd 5692478020152855552 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,792883421573843263,5692478020152855552⟩ (by decide +kernel) t
  have leaf4 : Transfer (360850054974051334117+2590709996727344037888*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (360850054974051334117%Nat.gcd 2590709996727344037888 p.1 ≠ p.2%Nat.gcd 2590709996727344037888 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,360850054974051334117,2590709996727344037888⟩ (by decide +kernel) t
  have leaf5 : Transfer (5638282108969552093+40479843698864750592*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (5638282108969552093%Nat.gcd 40479843698864750592 p.1 ≠ p.2%Nat.gcd 40479843698864750592 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,5638282108969552093,40479843698864750592⟩ (by decide +kernel) t
  have leaf6 : Transfer (156618947471376445+1124440102746243072*t) := by
    refine give ih (P53Flex.affineFlex _ _ t (by unfold P53Flex.AffineFlex; decide +kernel)) ?_ (retain t (by decide +kernel)) ?_
    · intro m r mem
      have hh := List.all_eq_true.mp (show masks.all (fun p =>
          decide (156618947471376445%Nat.gcd 1124440102746243072 p.1 ≠ p.2%Nat.gcd 1124440102746243072 p.1))=true by decide +kernel) (m,r) mem
      exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)
    · exact AutoRank.sound P53Balance.weights522 ⟨3030959498490409731540051,21760664753063325144711168,156618947471376445,1124440102746243072⟩ (by decide +kernel) t

  have seven : Transfer (7+2048*(9559261930626+68630377364883*t)) := by
    intro hx
    have x0 := (P53Three.meeting (P53Repair677.path0_0 _) (P53Repair677.path0_1 _)).mp hx
    have f0 : Transfer (1137+294912*(9559261930626+68630377364883*t)) := by
      rw [show (1137+294912*(9559261930626+68630377364883*t)) = (2819141054484776049+20239921849432375296*t) by omega]
      exact leaf0
    have x1 := (P53Three.meeting (P53Repair677.path0_2 _) (P53Repair677.path0_3 _)).mp (f0 x0)
    have f1 : Transfer (48541+12582912*(9559261930626+68630377364883*t)) := by
      rw [show (48541+12582912*(9559261930626+68630377364883*t)) = (120283351658017111453+863569998909114679296*t) by omega]
      exact leaf1
    have x2 := (P53Three.meeting (P53Repair677.path0_4 _) (P53Repair677.path0_5 _)).mp (f1 x1)
    have f2 : Transfer (46075+11943936*(9559261930626+68630377364883*t)) := by
      rw [show (46075+11943936*(9559261930626+68630377364883*t)) = (114175212706633430011+819716834902011199488*t) by omega]
      exact leaf2
    have x3 := (P53Three.meeting (P53Repair677.path0_6 _) (P53Repair677.path0_7 _)).mp (f2 x2)
    have f3 : Transfer (319+82944*(9559261930626+68630377364883*t)) := by
      rw [show (319+82944*(9559261930626+68630377364883*t)) = (792883421573843263+5692478020152855552*t) by omega]
      exact leaf3
    have x4 := (P53Three.meeting (P53Repair677.path0_8 _) (P53Repair677.path0_9 _)).mp (f3 x3)
    have f4 : Transfer (145381+37748736*(9559261930626+68630377364883*t)) := by
      rw [show (145381+37748736*(9559261930626+68630377364883*t)) = (360850054974051334117+2590709996727344037888*t) by omega]
      exact leaf4
    have x5 := (P53Three.meeting (P53Repair677.path0_10 _) (P53Repair677.path0_11 _)).mp (f4 x4)
    have f5 : Transfer (2269+589824*(9559261930626+68630377364883*t)) := by
      rw [show (2269+589824*(9559261930626+68630377364883*t)) = (5638282108969552093+40479843698864750592*t) by omega]
      exact leaf5
    have x6 := (P53Three.meeting (P53Repair677.path0_12 _) (P53Repair677.path0_13 _)).mp (f5 x5)
    exact x6
  have mid : Transfer (3+192*(50982730296672+366028679279376*t)) := by
    intro hx
    have f0 : Transfer (7+384*(50982730296672+366028679279376*t)) := by
      rw [show (7+384*(50982730296672+366028679279376*t)) = (7+2048*(9559261930626+68630377364883*t)) by omega]
      exact seven
    have f1 : Transfer (61+3072*(50982730296672+366028679279376*t)) := by
      rw [show (61+3072*(50982730296672+366028679279376*t)) = (156618947471376445+1124440102746243072*t) by omega]
      exact leaf6
    have x0 := (P53Three.meeting (P53M32.row3P00 _) (P53M32.row3P01 _)).mp hx
    have x1 := (P53Three.meeting (P53M32.row3P02 _) (P53M32.row3P03 _)).mp (f0 x0)
    exact (P53Three.meeting (P53M32.row3P04 _) (P53M32.row3P05 _)).mp (f1 x1)
  have leaf : Transfer (9788684216961027+70277506421640192*t) := by
    rw [show (9788684216961027+70277506421640192*t) = (3+192*(50982730296672+366028679279376*t)) by omega]
    exact mid
  intro hx
  have eX := (p1107X t).1
  have eY := (p1107Y t).1
  have adjX : TerrasClock.orbit (X (3030959498490409731540051+21760664753063325144711168*t)) 71 = X (9788684216961027+70277506421640192*t) := by rw [eX]; unfold X; omega
  have adjY : TerrasClock.orbit (Y (3030959498490409731540051+21760664753063325144711168*t)) 71 = Y (9788684216961027+70277506421640192*t) := by rw [eY]; unfold Y; omega
  have h := (converges_shift (X (3030959498490409731540051+21760664753063325144711168*t)) 71).mpr hx
  rw [adjX] at h
  have z := leaf h
  rw [← adjY] at z
  exact (converges_shift (Y (3030959498490409731540051+21760664753063325144711168*t)) 71).mp z
#print axioms transfer1107
end GapSevenRestored
