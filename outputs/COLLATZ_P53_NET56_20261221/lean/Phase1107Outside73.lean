import Phase829Operational
import P53FlexAffine
namespace Phase1107Outside73
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live NewDown weights522)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def masks : List (Nat × Nat) := [(32,3),(256,199),(2048,7),(2048,13),(2048,21),(2048,25),(2048,1),(2048,27),(2048,31),(2048,33),(2048,37),(2048,39),(2048,677),(2048,29),(2048,217),(2048,1557),(2048,43),(2048,49),(2048,55),(2048,57),(2048,69),(2048,1137),(2048,51),(2048,1569),(2048,2041),(2048,555),(2048,1239),(2048,405),(2048,829),(2048,73),(2048,341),(2048,1075)]
def MaskOK (b s : Nat) : Bool :=
  masks.all (fun p => decide (b%Nat.gcd s p.1 ≠ p.2%Nat.gcd s p.1))
private theorem avoid {b s t m r : Nat} (ok : MaskOK b s = true)
    (mem : (m,r) ∈ masks) : (b+s*t)%m ≠ r := by
  have hh := List.all_eq_true.mp ok (m,r) mem
  exact P53Three.affineAvoid (t:=t) (of_decide_eq_true hh)

def Restricted (origin : Nat) : Prop :=
  ∀ j : Nat, Live j → ¬R107Adaptive.Added135 j →
    j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j →
    NewDown origin j → j%2048≠73 → Transfer j

private theorem give {origin : Nat} (ih : Restricted origin) {j : Nat} (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (price : NewDown origin j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : Live j := by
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
  refine ih j live (fun h => n 2048 1137 (by decide) (Dual51.addedPhase h))
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_ price (n 2048 73 (by decide))
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h


private theorem path0_0 (t : Nat) : Path (X (11239179347+17179869184*t)) 22 (1424064806+2176782336*t) 11 361703 "OOEOOEOOOOEOOEEOEEEEEE" := by
  have book : Path 33717538043 22 1424064806 11 361703 "OOEOOEOOOOEOOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (11239179347+17179869184*t)=33717538043+51539607552*t by unfold X; omega]
  exact liftAffine (z:=12288) book (by decide) (by decide) t

private theorem path0_1 (t : Nat) : Path (X (1778073289+2717908992*t)) 13 (1424064806+2176782336*t) 7 37249 "OEEOOEEEEOOOO" := by
  have book : Path 5334219869 13 1424064806 7 37249 "OEEOOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (1778073289+2717908992*t)=5334219869+8153726976*t by unfold X; omega]
  exact liftAffine (z:=995328) book (by decide) (by decide) t

private theorem path1_0 (t : Nat) : Path (Y (1778073289+2717908992*t)) 25 (760358819+1162261467*t) 12 14061865 "OOOEOEOOOEEEEEOOOEEEEOOEE" := by
  have book : Path 48007978823 25 760358819 12 14061865 "OOOEOEOOOEEEEEOOOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1778073289+2717908992*t)=48007978823+73383542784*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem path1_1 (t : Nat) : Path (X (562593499+859963392*t)) 17 (760358819+1162261467*t) 10 438517 "OOEEOOEEOOEOEOOEO" := by
  have book : Path 1687780499 17 760358819 10 438517 "OOEEOOEEOOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (562593499+859963392*t)=1687780499+2579890176*t by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) t

private theorem path2_0 (t : Nat) : Path (Y (562593499+859963392*t)) 17 (9387146+14348907*t) 4 16579 "OEEOEOEEEEEEEEOEE" := by
  have book : Path 15190024493 17 9387146 4 16579 "OEEOEOEEEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (562593499+859963392*t)=15190024493+23219011584*t by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) t

private theorem path2_1 (t : Nat) : Path (X (3086931+4718592*t)) 19 (9387146+14348907*t) 12 1846453 "OOEOOEOOOEEOEOOEOEO" := by
  have book : Path 9260795 19 9387146 12 1846453 "OOEOOEOOOEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (3086931+4718592*t)=9260795+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem path3_0 (t : Nat) : Path (Y (3086931+4718592*t)) 10 (2197631+3359232*t) 3 905 "OEEEEEEOEO" := by
  have book : Path 83347157 10 2197631 3 905 "OEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (3086931+4718592*t)=83347157+127401984*t by unfold Y; omega]
  exact liftAffine (z:=124416) book (by decide) (by decide) t

private theorem path3_1 (t : Nat) : Path (X (83347185+127401984*t)) 10 (2197631+3359232*t) 2 131 "OEEEEEEOEE" := by
  have book : Path 250041557 10 2197631 2 131 "OEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (83347185+127401984*t)=250041557+382205952*t by unfold X; omega]
  exact liftAffine (z:=373248) book (by decide) (by decide) t

private theorem path4_0 (t : Nat) : Path (Y (83347185+127401984*t)) 0 (2250374015+3439853568*t) 0 0 "" := by
  have book : Path 2250374015 0 2250374015 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (83347185+127401984*t)=2250374015+3439853568*t by unfold Y; omega]
  exact liftAffine (z:=3439853568) book (by decide) (by decide) t

private theorem path4_1 (t : Nat) : Path (Y (11239179347+17179869184*t)) 15 (2250374015+3439853568*t) 5 22993 "OEEEEEEOEEOOOEE" := by
  have book : Path 303457842389 15 2250374015 5 22993 "OEEEEEEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (11239179347+17179869184*t)=303457842389+463856467968*t by unfold Y; omega]
  exact liftAffine (z:=14155776) book (by decide) (by decide) t

 theorem transfer (t : Nat) (ih : Restricted (11239179347+17179869184*t)) : Transfer (11239179347+17179869184*t) := by
  have price1 : NewDown (11239179347+17179869184*t) (1778073289+2717908992*t) := by
    exact AutoRank.sound weights522 (⟨11239179347,17179869184,1778073289,2717908992⟩ : Four.Row) (by decide +kernel) t
  have h1 : Transfer (1778073289+2717908992*t) := give ih
    (P53Flex.affineFlex 1778073289 2717908992 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 1778073289 2717908992 = true) mem) price1
  have price2 : NewDown (11239179347+17179869184*t) (562593499+859963392*t) := by
    exact AutoRank.sound weights522 (⟨11239179347,17179869184,562593499,859963392⟩ : Four.Row) (by decide +kernel) t
  have h2 : Transfer (562593499+859963392*t) := give ih
    (P53Flex.affineFlex 562593499 859963392 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 562593499 859963392 = true) mem) price2
  have price3 : NewDown (11239179347+17179869184*t) (3086931+4718592*t) := by
    exact AutoRank.sound weights522 (⟨11239179347,17179869184,3086931,4718592⟩ : Four.Row) (by decide +kernel) t
  have h3 : Transfer (3086931+4718592*t) := give ih
    (P53Flex.affineFlex 3086931 4718592 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 3086931 4718592 = true) mem) price3
  have price4 : NewDown (11239179347+17179869184*t) (83347185+127401984*t) := by
    exact AutoRank.sound weights522 (⟨11239179347,17179869184,83347185,127401984⟩ : Four.Row) (by decide +kernel) t
  have h4 : Transfer (83347185+127401984*t) := give ih
    (P53Flex.affineFlex 83347185 127401984 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 83347185 127401984 = true) mem) price4
  intro hx
  have t0 := (P53Three.meeting (path0_0 t) (path0_1 t)).mp hx
  have t1 := (P53Three.meeting (path1_0 t) (path1_1 t)).mp (h1 t0)
  have t2 := (P53Three.meeting (path2_0 t) (path2_1 t)).mp (h2 t1)
  have t3 := (P53Three.meeting (path3_0 t) (path3_1 t)).mp (h3 t2)
  exact (P53Three.meeting (path4_0 t) (path4_1 t)).mp (h4 t3)

end Phase1107Outside73
#print axioms Phase1107Outside73.transfer

