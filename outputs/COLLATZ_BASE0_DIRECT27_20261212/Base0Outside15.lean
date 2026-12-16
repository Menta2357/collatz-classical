import CollatzResidualBase65Selector

namespace Base0Outside15

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Removed liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def a (j : Nat) := 15+32*j
def u (j : Nat) := 6*(a j)+4
def v (j : Nat) := 288*(a j)+226
def meetingX (j : Nat) := 71+144*j
def meetingMiddle (j : Nat) := 2558+5184*j
def meetingY (j : Nat) := 1079+2187*j

theorem u_admitted (j : Nat) :
    LowRank (u j) ∧ Eligible0 (u j) ∧ ¬Removed (u j) ∧ u j%32≠15 := by
  refine ⟨⟨5,3+6*j,by decide,by omega,by unfold u a; omega⟩, ?_, ?_, ?_⟩
  · refine ⟨by unfold u a; omega,by unfold u a; omega,?_⟩
    unfold u a
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · intro h
    have phase := CollatzResidualBase0W768Complete.support32 h
    unfold u a at phase
    omega
  · unfold u a
    omega

theorem v_admitted (j : Nat) :
    LowRank (v j) ∧ Eligible0 (v j) ∧ ¬Removed (v j) ∧ v j%32≠15 := by
  refine ⟨⟨2,1137+2304*j,by decide,by omega,by unfold v a; omega⟩, ?_, ?_, ?_⟩
  · refine ⟨by unfold v a; omega,by unfold v a; omega,?_⟩
    unfold v a
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · intro h
    have phase := CollatzResidualBase0W768Complete.support32 h
    unfold v a at phase
    omega
  · unfold v a
    omega

theorem originalX (j : Nat) : Path (X (a j)) 1 (meetingX j) 1 1 "O" := by
  have book : Path 47 1 71 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (a j) = 47+96*j by unfold X a; omega,
      show meetingX j = 71+144*j by rfl]
  exact liftAffine (z:=48) book (by decide) (by decide) j

theorem sourceUX (j : Nat) : Path (X (u j)) 2 (meetingX j) 0 0 "EE" := by
  have book : Path 284 2 71 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (u j) = 284+576*j by unfold X u a; omega,
      show meetingX j = 71+144*j by rfl]
  exact liftAffine (z:=144) book (by decide) (by decide) j

theorem sourceUY (j : Nat) : Path (Y (u j)) 0 (meetingMiddle j) 0 0 "" := by
  have book : Path 2558 0 2558 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (u j) = 2558+5184*j by unfold Y u a; omega,
      show meetingMiddle j = 2558+5184*j by rfl]
  exact liftAffine (z:=5184) book (by decide) (by decide) j

theorem sourceVX (j : Nat) : Path (X (v j)) 4 (meetingMiddle j) 1 8 "EEEO" := by
  have book : Path 13640 4 2558 1 8 "EEEO" := by unfold Path; decide +kernel
  rw [show X (v j) = 13640+27648*j by unfold X v a; omega,
      show meetingMiddle j = 2558+5184*j by rfl]
  exact liftAffine (z:=1728) book (by decide) (by decide) j

theorem sourceVY (j : Nat) : Path (Y (v j)) 10 (meetingY j) 2 38 "EOEEEOEEEE" := by
  have book : Path 122762 10 1079 2 38 "EOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (v j) = 122762+248832*j by unfold Y v a; omega,
      show meetingY j = 1079+2187*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

theorem originalY (j : Nat) : Path (Y (a j)) 5 (meetingY j) 4 103 "OEOOO" := by
  have book : Path 425 5 1079 4 103 "OEOOO" := by unfold Path; decide +kernel
  rw [show Y (a j) = 425+864*j by unfold Y a; omega,
      show meetingY j = 1079+2187*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem transfer_family
    (rem : ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 → Transfer i)
    (j : Nat) : Transfer (a j) := by
  intro hx
  have atX := (converges_shift _ 1).mpr hx
  rw [(originalX j).1] at atX
  have xu : Converges (X (u j)) :=
    (converges_shift _ 2).mp (by rwa [(sourceUX j).1])
  have hu := rem (u j) (u_admitted j).1 (u_admitted j).2.1
    (u_admitted j).2.2.1 (u_admitted j).2.2.2
  have atUY := (converges_shift _ 0).mpr (hu xu)
  rw [(sourceUY j).1] at atUY
  have xv : Converges (X (v j)) :=
    (converges_shift _ 4).mp (by rwa [(sourceVX j).1])
  have hv := rem (v j) (v_admitted j).1 (v_admitted j).2.1
    (v_admitted j).2.2.1 (v_admitted j).2.2.2
  have atVY := (converges_shift _ 10).mpr (hv xv)
  rw [(sourceVY j).1] at atVY
  exact (converges_shift _ 5).mp (by rwa [(originalY j).1])

theorem transfer
    (rem : ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 → Transfer i)
    (i : Nat) (phase : i%32=15) : Transfer i := by
  have eq : i = a (i/32) := by unfold a; omega
  rw [eq]
  exact transfer_family rem (i/32)

theorem gain
    (rem : ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 → Transfer i)
    (j : Nat) : Transfer (15+96*j) := by
  have eq : 15+96*j = a (3*j) := by unfold a; omega
  rw [eq]
  exact transfer_family rem (3*j)

end Base0Outside15
