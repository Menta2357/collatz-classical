import CollatzResidualBase0W768Complete

namespace Base65ZeroPaths

open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 150000

def a (j : Nat) := 63 + 64*j
def u (j : Nat) := 6*(a j) + 4
def v (j : Nat) := 54*(a j) + 42
def meetingX (j : Nat) := 287 + 288*j
def meetingY (j : Nat) := 2180 + 2187*j

theorem originalX (j : Nat) : Path (X (a j)) 1 (meetingX j) 1 1 "O" := by
  have book : Path 191 1 287 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (a j) = 191+192*j by unfold X a; omega,
    show meetingX j = 287+288*j by rfl]
  exact liftAffine (z:=96) book (by decide) (by decide) j

theorem sourceUX (j : Nat) : Path (X (u j)) 2 (meetingX j) 0 0 "EE" := by
  have book : Path 1148 2 287 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (u j) = 1148+1152*j by unfold X u a; omega,
    show meetingX j = 287+288*j by rfl]
  exact liftAffine (z:=288) book (by decide) (by decide) j

theorem middle (j : Nat) : Y (u j) = X (v j) := by
  unfold Y X u v
  omega

theorem sourceVY (j : Nat) : Path (Y (v j)) 7 (meetingY j) 1 16 "EEEEOEE" := by
  have book : Path 93008 7 2180 1 16 "EEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (v j) = 93008+93312*j by unfold Y v a; omega,
    show meetingY j = 2180+2187*j by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem originalY (j : Nat) : Path (Y (a j)) 6 (meetingY j) 4 119 "OEOOEO" := by
  have book : Path 1721 6 2180 4 119 "OEOOEO" := by unfold Path; decide +kernel
  rw [show Y (a j) = 1721+1728*j by unfold Y a; omega,
    show meetingY j = 2180+2187*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem transport (j : Nat) (hu : Transfer (6*(63+64*j)+4))
    (hv : Transfer (54*(63+64*j)+42)) : Transfer (63+64*j) := by
  change Transfer (a j)
  intro hx
  have atMeeting := (converges_shift _ 1).mpr hx
  rw [(originalX j).1] at atMeeting
  have xu : Converges (X (u j)) :=
    (converges_shift _ 2).mp (by rwa [(sourceUX j).1])
  have yu : Converges (Y (u j)) := hu xu
  have xv : Converges (X (v j)) := by rwa [middle j] at yu
  have yv : Converges (Y (v j)) := hv xv
  have result := (converges_shift _ 7).mpr yv
  rw [(sourceVY j).1] at result
  exact (converges_shift _ 6).mp (by rwa [(originalY j).1])

end Base65ZeroPaths
