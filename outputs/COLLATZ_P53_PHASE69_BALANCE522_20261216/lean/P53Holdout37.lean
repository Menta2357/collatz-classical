import P53Scope322
import P53Rank345

namespace Holdout37
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem path0 (t : Nat) :
    Path (X (2085+6144*t)) 3 (7040+20736*t) 2 7 "OEO" := by
  have base : Path 6257 3 7040 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (2085+6144*t)=6257+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path1 (t : Nat) :
    Path (X (4171+12288*t)) 4 (7040+20736*t) 2 5 "OOEE" := by
  have base : Path 12515 4 7040 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (4171+12288*t)=12515+36864*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path2 (t : Nat) :
    Path (Y (4171+12288*t)) 3 (42239+124416*t) 1 1 "OEE" := by
  have base : Path 112637 3 42239 1 1 "OEE" := by
    unfold Path; decide +kernel
  rw [show Y (4171+12288*t)=112637+331776*t by unfold Y; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path3 (t : Nat) :
    Path (X (14079+41472*t)) 0 (42239+124416*t) 0 0 "" := by
  have base : Path 42239 0 42239 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (14079+41472*t)=42239+124416*t by unfold X; omega]
  exact liftAffine (z:=124416) base (by decide) (by decide) t

theorem path4 (t : Nat) :
    Path (Y (14079+41472*t)) 0 (380153+1119744*t) 0 0 "" := by
  have base : Path 380153 0 380153 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (14079+41472*t)=380153+1119744*t by unfold Y; omega]
  exact liftAffine (z:=1119744) base (by decide) (by decide) t

theorem path5 (t : Nat) :
    Path (X (4271893+12582912*t)) 13 (380153+1119744*t) 5 2893 "OEOEOEEEEOOEE" := by
  have base : Path 12815681 13 380153 5 2893 "OEOEOEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (4271893+12582912*t)=12815681+37748736*t by unfold X; omega]
  exact liftAffine (z:=4608) base (by decide) (by decide) t

theorem path6 (t : Nat) :
    Path (Y (4271893+12582912*t)) 19 (53459+157464*t) 5 17359 "OOEOEEEEOEEEEEOEEEE" := by
  have base : Path 115341131 19 53459 5 17359 "OOEOEEEEOEEEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4271893+12582912*t)=115341131+339738624*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path7 (t : Nat) :
    Path (X (100117+294912*t)) 12 (53459+157464*t) 6 10727 "OEOEOEEEEOOO" := by
  have base : Path 300353 12 53459 6 10727 "OEOEOEEEEOOO" := by
    unfold Path; decide +kernel
  rw [show X (100117+294912*t)=300353+884736*t by unfold X; omega]
  exact liftAffine (z:=216) base (by decide) (by decide) t

theorem path8 (t : Nat) :
    Path (Y (100117+294912*t)) 11 (106913+314928*t) 4 325 "OOEOEEEEOEE" := by
  have base : Path 2703179 11 106913 4 325 "OOEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (100117+294912*t)=2703179+7962624*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem path9 (t : Nat) :
    Path (Y (2085+6144*t)) 7 (106913+314928*t) 5 319 "OOEOOEO" := by
  have base : Path 56315 7 106913 5 319 "OOEOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (2085+6144*t)=56315+165888*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

def rows : List Four.Row := [⟨2085,6144,4171,12288⟩,⟨2085,6144,14079,41472⟩,⟨2085,6144,4271893,12582912⟩,⟨2085,6144,100117,294912⟩]

theorem checked : rows.all (AutoRank.check P53Local345.weights) = true := by decide +kernel

theorem combinedChecked :
    (P53Local345.rows ++ rows).all (AutoRank.check P53Local345.weights) = true := by
  simp only [List.all_append, P53Local345.checked, checked, Bool.true_and]

theorem wf : WellFounded (AutoRank.Edge (P53Local345.rows ++ rows)) :=
  AutoRank.wellFounded combinedChecked

def IH (a : Nat) := ∀ j, P53Local322.Allowed j → j%2048≠33 → j%2048≠37 →
  4096 * P53Local345.rank j < 729 * P53Local345.rank a → Transfer j

theorem pay {a j : Nat} (ih : IH a) (flex : P53Flex.FlexSafe j)
    (off : PhaseSeven.Off j) (n941 : j%2048≠941) (n283 : j%2048≠283)
    (n13 : j%2048≠13) (n21 : j%2048≠21) (n25 : j%2048≠25)
    (n1 : j%2048≠1) (n27 : j%2048≠27) (n31 : j%2048≠31)
    (n33 : j%2048≠33) (n37 : j%2048≠37)
    (e : AutoRank.Edge rows j a) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have ok : P53Phase25.Allowed j :=
    ⟨⟨⟨P53Flex.uOfFlex flex ng direct fav,off,n941,n283⟩,n13⟩,n21,n25⟩
  exact ih j ⟨ok,fun h => h.elim n1 (fun f => f.elim n27 n31)⟩ n33 n37
    (AutoRank.contraction checked e)

theorem holdout (t : Nat) (ih : IH (2085+6144*t)) : Transfer (2085+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (path0 t) (path1 t)).mp hx
  have y0 : Converges (Y (4171+12288*t)) := by
    have e : AutoRank.Edge rows (4171+12288*t) (2085+6144*t) :=
      ⟨⟨2085,6144,4171,12288⟩,List.mem_of_getElem? (i:=0) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 4171 12288 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) e x0
  have x1 := (P53Three.meeting (path2 t) (path3 t)).mp y0
  have y1 : Converges (Y (14079+41472*t)) := by
    have e : AutoRank.Edge rows (14079+41472*t) (2085+6144*t) :=
      ⟨⟨2085,6144,14079,41472⟩,List.mem_of_getElem? (i:=1) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 14079 41472 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) e x1
  have x2 := (P53Three.meeting (path4 t) (path5 t)).mp y1
  have y2 : Converges (Y (4271893+12582912*t)) := by
    have e : AutoRank.Edge rows (4271893+12582912*t) (2085+6144*t) :=
      ⟨⟨2085,6144,4271893,12582912⟩,List.mem_of_getElem? (i:=2) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 4271893 12582912 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) e x2
  have x3 := (P53Three.meeting (path6 t) (path7 t)).mp y2
  have y3 : Converges (Y (100117+294912*t)) := by
    have e : AutoRank.Edge rows (100117+294912*t) (2085+6144*t) :=
      ⟨⟨2085,6144,100117,294912⟩,List.mem_of_getElem? (i:=3) rfl,t,rfl,rfl⟩
    exact pay ih (P53Flex.affineFlex 100117 294912 t (by decide))
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) e x3
  exact (P53Three.meeting (path8 t) (path9 t)).mp y3

theorem liveSplit {i : Nat} (ph : i%2048=37) (need : P53Weighted.Need i) :
    (∃ t, i=37+6144*t) ∨ ∃ t, i=2085+6144*t := by
  have h := P53Local322.needTernary need
  have eq : i = 2048*(i/2048)+37 := by omega
  by_cases z : (i/2048)%3=0
  · left
    exact ⟨i/2048/3, by omega⟩
  · have o : (i/2048)%3=1 := by omega
    right
    exact ⟨i/2048/3,by omega⟩

end Holdout37
