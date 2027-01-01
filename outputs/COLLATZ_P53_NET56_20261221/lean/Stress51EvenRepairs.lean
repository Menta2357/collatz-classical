import P53Bridge73
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 9000000
namespace Nexo51Even3
def a (u : Nat) := 116787+4194304*u
def c (u : Nat) := 9237+331776*u
theorem xaA (u : Nat) : Path (X (a u)) 15 (23384+839808*u) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 350363 15 23384 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a u) = 350363+12582912*u by unfold X a; omega]
  exact liftAffine (z:=384) book (by decide) (by decide) u

theorem xcC (u : Nat) : Path (X (c u)) 5 (23384+839808*u) 3 37 "OEOEO" := by
  have book : Path 27713 5 23384 3 37 "OEOEO" := by unfold Path; decide +kernel
  rw [show X (c u) = 27713+995328*u by unfold X c; omega]
  exact liftAffine (z:=31104) book (by decide) (by decide) u

theorem yaA (u : Nat) : Path (Y (a u)) 22 (14798+531441*u) 9 1516865 "OEEEEOOEEEOOOEOEOEEOEE" := by
  have book : Path 3153269 22 14798 9 1516865 "OEEEEOOEEEOOOEOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (a u) = 3153269+113246208*u by unfold Y a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem ycC (u : Nat) : Path (Y (c u)) 12 (14798+531441*u) 5 3791 "OOEOEEEEEOEO" := by
  have book : Path 249419 12 14798 5 3791 "OOEOEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (c u) = 249419+8957952*u by unfold Y c; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem oriented (u : Nat) : Transfer (a u) ↔ Transfer (c u) := by
  unfold Transfer
  rw [P53Three.meeting (xaA u) (xcC u), P53Three.meeting (yaA u) (ycC u)]

theorem priced (u : Nat) : P53Balance.NewDown (a u) (c u) :=
  AutoRank.sound P53Balance.weights522 ⟨116787,4194304,9237,331776⟩ (by decide +kernel) u
end Nexo51Even3
namespace Nexo51Even5Refined
def a (u : Nat) := 130205747+134217728*u
def c (u : Nat) := 20598955+21233664*u
theorem xaA (u : Nat) : Path (X (a u)) 15 (26070554+26873856*u) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 390617243 15 26070554 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a u) = 390617243+402653184*u by unfold X a; omega]
  exact liftAffine (z:=12288) book (by decide) (by decide) u

theorem xcC (u : Nat) : Path (X (c u)) 6 (26070554+26873856*u) 3 47 "OOEEEO" := by
  have book : Path 61796867 6 26070554 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c u) = 61796867+63700992*u by unfold X c; omega]
  exact liftAffine (z:=995328) book (by decide) (by decide) u

theorem yaA (u : Nat) : Path (Y (a u)) 27 (13919996+14348907*u) 12 71691739 "OEEEEOOEEEOOOEOEEOOEOOEEOEE" := by
  have book : Path 3515555189 27 13919996 12 71691739 "OEEEEOOEEEOOOEOEEOOEOOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (a u) = 3515555189+3623878656*u by unfold Y a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) u

theorem ycC (u : Nat) : Path (Y (c u)) 18 (13919996+14348907*u) 8 218819 "OEEOOEOEEEOOEOEEEO" := by
  have book : Path 556171805 18 13919996 8 218819 "OEEOOEOEEEOOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (c u) = 556171805+573308928*u by unfold Y c; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) u

theorem oriented (u : Nat) : Transfer (a u) ↔ Transfer (c u) := by
  unfold Transfer
  rw [P53Three.meeting (xaA u) (xcC u), P53Three.meeting (yaA u) (ycC u)]

theorem priced (u : Nat) : P53Balance.NewDown (a u) (c u) :=
  AutoRank.sound P53Balance.weights522 ⟨130205747,134217728,20598955,21233664⟩ (by decide +kernel) u
end Nexo51Even5Refined
