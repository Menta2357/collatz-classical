import Phase829Operational
import P53FlexAffine
namespace Phase85ShadowTwo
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

private theorem give {origin : Nat} (ih : Phase829Operational.Restricted origin) {j : Nat} (hf : P53Flex.FlexSafe j)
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
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_ price
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h


private theorem p0 (t : Nat) : Path (X (88244361363541+118747255799808*t)) 35 (8954930313593+12050326889856*t) 19 123500589349 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOO" := by
  have book : Path 264733084090625 35 8954930313593 19 123500589349 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (88244361363541+118747255799808*t)=264733084090625+356241767399424*t by unfold X; omega]
  exact liftAffine (z:=10368) book (by decide) (by decide) t

private theorem p1 (t : Nat) : Path (X (2208600062965+2972033482752*t)) 17 (8954930313593+12050326889856*t) 11 724837 "OEOEOOOOEOEOEOEOO" := by
  have book : Path 6625800188897 17 8954930313593 11 724837 "OEOEOOOOEOEOEOEOO" := by unfold Path; decide +kernel
  rw [show X (2208600062965+2972033482752*t)=6625800188897+8916100448256*t by unfold X; omega]
  exact liftAffine (z:=68024448) book (by decide) (by decide) t

private theorem p2 (t : Nat) : Path (Y (2208600062965+2972033482752*t)) 24 (5666791839068+7625597484987*t) 13 12400463 "OOEOEOOOEEOEOOEOEOEEOOEE" := by
  have book : Path 59632201700075 24 5666791839068 13 12400463 "OOEOEOOOEEOEOOEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (2208600062965+2972033482752*t)=59632201700075+80244904034304*t by unfold Y; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) t

private theorem p3 (t : Nat) : Path (X (8834400251859+11888133931008*t)) 26 (5666791839068+7625597484987*t) 15 191496599 "OOEOOEOEOOEEOEOOEOEEOEOOEO" := by
  have book : Path 26503200755579 26 5666791839068 15 191496599 "OOEOOEOEOOEEOEOOEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (8834400251859+11888133931008*t)=26503200755579+35664401793024*t by unfold X; omega]
  exact liftAffine (z:=531441) book (by decide) (by decide) t

private theorem p4 (t : Nat) : Path (Y (8834400251859+11888133931008*t)) 19 (36851565077+49589822592*t) 4 272923 "OEEEEEEEEOEOEEEEEEO" := by
  have book : Path 238528806800213 19 36851565077 4 272923 "OEEEEEEEEOEOEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (8834400251859+11888133931008*t)=238528806800213+320979616137216*t by unfold Y; omega]
  exact liftAffine (z:=612220032) book (by decide) (by decide) t

private theorem p5 (t : Nat) : Path (Y (88244361363541+118747255799808*t)) 35 (36851565077+49589822592*t) 12 17192145829 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEO" := by
  have book : Path 2382597756815627 35 36851565077 12 17192145829 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (88244361363541+118747255799808*t)=2382597756815627+3206175906594816*t by unfold Y; omega]
  exact liftAffine (z:=93312) book (by decide) (by decide) t

theorem transfer (t : Nat) (ih : Phase829Operational.Restricted (88244361363541+118747255799808*t)) : Transfer (88244361363541+118747255799808*t) := by
  have price0 : NewDown (88244361363541+118747255799808*t) (2208600062965+2972033482752*t) :=
    AutoRank.sound weights522 (⟨88244361363541,118747255799808,2208600062965,2972033482752⟩ : Four.Row) (by decide +kernel) t
  have leaf0 : Transfer (2208600062965+2972033482752*t) := give ih
    (P53Flex.affineFlex 2208600062965 2972033482752 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 2208600062965 2972033482752 = true) mem) price0
  have price1 : NewDown (88244361363541+118747255799808*t) (8834400251859+11888133931008*t) :=
    AutoRank.sound weights522 (⟨88244361363541,118747255799808,8834400251859,11888133931008⟩ : Four.Row) (by decide +kernel) t
  have leaf1 : Transfer (8834400251859+11888133931008*t) := give ih
    (P53Flex.affineFlex 8834400251859 11888133931008 t (by unfold P53Flex.AffineFlex; decide +kernel))
    (fun _ _ mem => avoid (by decide +kernel : MaskOK 8834400251859 11888133931008 = true) mem) price1
  intro hx
  have t0 := (P53Three.meeting (p0 t) (p1 t)).mp hx
  have t1 := (P53Three.meeting (p2 t) (p3 t)).mp (leaf0 t0)
  exact (P53Three.meeting (p4 t) (p5 t)).mp (leaf1 t1)
end Phase85ShadowTwo
#print axioms Phase85ShadowTwo.transfer
