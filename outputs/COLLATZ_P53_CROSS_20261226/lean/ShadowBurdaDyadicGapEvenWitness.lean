import ShadowBurdaDyadicGapEvenNet
namespace ShadowBurdaDyadicGapEvenWitness
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapEvenNet (Guard)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem family (z : Nat) (h3 : (7383405+4194304*z)%3≠2)
    (h54 : (7383405+4194304*z)%54≠9) : Guard (7383405+4194304*z) := by
  let e : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
  let f : PairRow := ⟨⟨10,64⟩,6,⟨2,9⟩⟩
  have X := meet_sound ⟨35480366,20155392⟩ 3 ⟨39915413,22674816⟩ 0 (by decide +kernel) z
  have Y := meet_sound ⟨35480369,20155392⟩ 3 ⟨39915416,22674816⟩ 0 (by decide +kernel) z
  dsimp only [Prog.at] at X Y
  have fm : f∈ShadowBurdaDyadicOddPort.rows := by
    simp [f,ShadowBurdaDyadicOddPort.rows,ShadowBurdaDyadicOddPort.bank,ShadowBurdaThreeBank.bank4,ShadowBurdaGroup1Minus4.pairs]
  have F : 19957706+11337408*z=f.root.at (311839+177147*z) := by
    simp [f,Prog.at]; omega
  have P := ShadowBurdaDyadicGapRouterBank.Paid.threeOdd (19957706+11337408*z) f fm (311839+177147*z) F
  rw [show 2*(19957706+11337408*z)+1=39915413+22674816*z by omega] at P
  refine ⟨h3,h54,e,by simp [e,entries],3605+2048*z,0,23653577+13436928*z,
    35480366+20155392*z,3,3,39915413+22674816*z,?_,by decide,?_,by omega,?_,by omega,
    by decide, X,?_,P⟩
  · simp [e,Prog.at]; omega
  · simp [e,Prog.at]; omega
  · dsimp [e]; omega
  · rw [show 35480366+20155392*z+3=35480369+20155392*z by omega,
      show 39915413+22674816*z+3=39915416+22674816*z by omega]
    exact Y
theorem witness : Guard 7383405 := by
  simpa using family 0 (by decide) (by decide)
end ShadowBurdaDyadicGapEvenWitness
