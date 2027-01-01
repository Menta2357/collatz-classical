import P53ThreeSafeA

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open A1563Clock (Live)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem eligible (i : Nat) (h : Safe i) : Eligible0 i := by
  rcases h with ⟨_,n2,n3,n2047,n93,-⟩
  have odd : i%2=1 := by omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,e⟩; omega
  · rintro ⟨s,e⟩; omega
  · rintro (⟨j,l,d,e,_,_⟩ | ⟨j,l,d,e,g,_⟩)
    · omega
    · rw [Nat.mul_assoc 32] at g
      have identity : i+35+128*(43*j+13)=128*(17*(4^l*d)) := by omega
      apply n93
      omega

theorem removed58Exact {i : Nat} (hit : Base0Corte58Q12.Removed58 i) :
    i%2048=1585 := by
  rcases hit with ⟨s,_,rfl⟩
  unfold Base0Corte58Q12.a58
  omega

end P53Three
