import CollatzResidualBase0W768Complete

namespace Base65Odd3

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Remaining0 outside liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 150000

def a (j : Nat) := 1280 + 1296*j
def u (j : Nat) := 18214 + 18432*j
def v (j : Nat) := 3108642 + 3145728*j
def meetingX (j : Nat) := 2882 + 2916*j

theorem originalX (j : Nat) : Path (X (a j)) 2 (meetingX j) 1 2 "EO" := by
  have book : Path 3842 2 2882 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (a j) = 3842+3888*j by unfold X a; omega,
    show meetingX j = 2882+2916*j by rfl]
  exact liftAffine (z:=972) book (by decide) (by decide) j

theorem sourceUX (j : Nat) : Path (X (u j)) 9 (meetingX j) 3 196 "EEOEEOOEE" := by
  have book : Path 54644 9 2882 3 196 "EEOEEOOEE" := by unfold Path; decide +kernel
  rw [show X (u j) = 54644+55296*j by unfold X u; omega,
    show meetingX j = 2882+2916*j by rfl]
  exact liftAffine (z:=108) book (by decide) (by decide) j

theorem sourceVX (j : Nat) : Path (X (v j)) 9 (Y (u j)) 3 520 "EEEOEEOEO" := by
  have book : Path 9325928 9 491798 3 520 "EEEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (v j) = 9325928+9437184*j by unfold X v; omega,
    show Y (u j) = 491798+497664*j by unfold Y u; omega]
  exact liftAffine (z:=18432) book (by decide) (by decide) j

theorem sourceVY (j : Nat) : Path (Y (v j)) 16 (Y (a j)) 3 34322 "EOEEEEEEEOEEEEEO" := by
  have book : Path 83933354 16 34580 3 34322 "EOEEEEEEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (v j) = 83933354+84934656*j by unfold Y v; omega,
    show Y (a j) = 34580+34992*j by unfold Y a; omega]
  exact liftAffine (z:=1296) book (by decide) (by decide) j

private theorem eligibleAtTwo {i : Nat} (phase : i%4 = 2) (ternary : (i+1)%3 ≠ 0) :
    Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · rintro (⟨a, k, c, eq, _, _⟩ | ⟨a, k, c, eq, _, _⟩) <;> omega

theorem sourceU (j : Nat) : LowRank (u j) ∧ Eligible0 (u j) ∧ u j%32 = 6 := by
  refine ⟨⟨3, 2277+2304*j, by decide, by omega, ?_⟩, ?_, ?_⟩
  · unfold u
    omega
  · apply eligibleAtTwo <;> unfold u <;> omega
  · unfold u
    omega

theorem sourceV (j : Nat) : LowRank (v j) ∧ Eligible0 (v j) ∧ v j%32 = 2 := by
  refine ⟨⟨2, 777161+786432*j, by decide, by omega, ?_⟩, ?_, ?_⟩
  · unfold v
    omega
  · apply eligibleAtTwo <;> unfold v <;> omega
  · unfold v
    omega

theorem transferFamily (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) :
    Transfer (1280+1296*j) := by
  change Transfer (a j)
  intro hx
  have atMeeting := (converges_shift _ 2).mpr hx
  rw [(originalX j).1] at atMeeting
  have xu : Converges (X (u j)) :=
    (converges_shift _ 9).mp (by rwa [(sourceUX j).1])
  obtain ⟨rankU, guardU, phaseU⟩ := sourceU j
  have yu := outside rem rankU guardU (by omega) xu
  have xv : Converges (X (v j)) :=
    (converges_shift _ 9).mp (by rwa [(sourceVX j).1])
  obtain ⟨rankV, guardV, phaseV⟩ := sourceV j
  have yv := outside rem rankV guardV (by omega) xv
  have result := (converges_shift _ 16).mpr yv
  rwa [(sourceVY j).1] at result

end Base65Odd3
