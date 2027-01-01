import ShadowBurdaDyadicGapNet
namespace ShadowBurdaDyadicGapWitness
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (Fresh)
open ShadowBurdaDyadicGapNet (Guard)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem freshTable : ShadowBurdaDyadicOddPort.rows.all
    (fun f => decide (428081525%f.root.d≠f.root.a%f.root.d ∧ f.root.d ∣ 5159780352)) = true := by
  decide +kernel
theorem fresh (z : Nat) : Fresh (856163051+10319560704*z) := by
  intro f fm s eq
  have H := of_decide_eq_true (List.all_eq_true.mp freshTable f fm)
  have D := Nat.mod_eq_zero_of_dvd H.2
  have E : 428081525+5159780352*z=f.root.a+f.root.d*s := by
    simp only [Prog.at] at eq
    omega
  have L : (428081525+5159780352*z)%f.root.d=428081525%f.root.d := by
    rw [Nat.add_mod,Nat.mul_mod,D]
    simp
  have R : (f.root.a+f.root.d*s)%f.root.d=f.root.a%f.root.d := by
    rw [Nat.add_mod,Nat.mul_mod]
    simp
  rw [E,R] at L
  exact H.1 L.symm
theorem family (z : Nat) (h3 : (178166125+2147483648*z)%3≠2)
    (h54 : (178166125+2147483648*z)%54≠9) : Guard (178166125+2147483648*z) := by
  let e : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
  let f : PairRow := ⟨⟨315,2048⟩,11,⟨38,243⟩⟩
  have X := meet_sound ⟨856163051,10319560704⟩ 5 ⟨722387575,8707129344⟩ 0 (by decide +kernel) z
  have Y := meet_sound ⟨856163054,10319560704⟩ 5 ⟨722387578,8707129344⟩ 0 (by decide +kernel) z
  dsimp only [Prog.at] at X Y
  have fm : f∈ShadowBurdaDyadicOddPort.rows := by
    simp [f,ShadowBurdaDyadicOddPort.rows,ShadowBurdaDyadicOddPort.bank,ShadowBurdaThreeBank.bank4,ShadowBurdaGroup1Minus4.pairs]
  have G : 361193787+4353564672*z=f.root.at (176364+2125764*z) := by
    simp [f,Prog.at]; omega
  have P := ShadowBurdaDyadicGapRouterBank.Paid.threeOdd (361193787+4353564672*z) f fm (176364+2125764*z) G
  rw [show 2*(361193787+4353564672*z)+1=722387575+8707129344*z by omega] at P
  refine ⟨h3,h54,e,by simp [e,entries],86995+1048576*z,0,570775367+6879707136*z,
    856163051+10319560704*z,5,3,722387575+8707129344*z,?_,by decide,?_,by omega,?_,by omega,
    fresh z,by decide, X,?_,P⟩
  · simp [e,Prog.at]; omega
  · simp [e,Prog.at]; omega
  · dsimp [e]; omega
  · rw [show 856163051+10319560704*z+3=856163054+10319560704*z by omega,
      show 722387575+8707129344*z+3=722387578+8707129344*z by omega]
    exact Y
theorem witness : Guard 178166125 := by
  simpa using family 0 (by decide) (by decide)
end ShadowBurdaDyadicGapWitness
