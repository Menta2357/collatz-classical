import ShadowBurdaDyadicGapMeetNet
namespace ShadowBurdaDyadicGapMeetWitness
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (Fresh)
open ShadowBurdaDyadicGapAsyncV2 (FreshOne)
open ShadowBurdaDyadicGapMeetNet (Guard NoFive)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem freshTable : ShadowBurdaDyadicOddPort.rows.all
    (fun f => decide (3366%f.root.d≠f.root.a%f.root.d ∧ f.root.d ∣ 262144)) = true := by
  decide +kernel
private theorem freshOneTable : ShadowBurdaAdjacentEvenV2.rows.all
    (fun f => decide (841%f.root.d≠f.root.a%f.root.d ∧ f.root.d ∣ 65536)) = true := by
  decide +kernel
private theorem avoid (f : Prog) (A D z s : Nat)
    (fr : A%f.d≠f.a%f.d) (dv : f.d ∣ D) : A+D*z≠f.at s := by
  intro E
  have H := Nat.mod_eq_zero_of_dvd dv
  have L : (A+D*z)%f.d=A%f.d := by
    rw [Nat.add_mod,Nat.mul_mod,H]
    simp
  have R : (f.a+f.d*s)%f.d=f.a%f.d := by
    rw [Nat.add_mod,Nat.mul_mod]
    simp
  simp only [Prog.at] at E
  rw [E,R] at L
  exact fr L.symm
theorem fresh (v : Nat) : Fresh (6733+524288*v) := by
  intro f fm s eq
  have H := of_decide_eq_true (List.all_eq_true.mp freshTable f fm)
  exact avoid f.root 3366 262144 v s H.1 H.2 (by omega)
theorem freshOne (v : Nat) : FreshOne (841+65536*v) := by
  intro f fm s
  have H := of_decide_eq_true (List.all_eq_true.mp freshOneTable f fm)
  exact avoid f.root 841 65536 v s H.1 H.2
theorem noFive (v : Nat) : NoFive (6733+524288*v) := by
  intro k c q K L R
  exact ShadowBurdaDyadicBank1AltReturn.notFive v k c q K L R (fresh v) (freshOne v)
theorem family (z : Nat) (h3 : (776599917+2147483648*z)%3≠2)
    (h54 : (776599917+2147483648*z)%54≠9) : Guard (776599917+2147483648*z) := by
  let e : Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
  let v := 7118+19683*z
  refine ⟨h3,h54,e,by simp [e,entries],379199+1048576*z,0,2487925811+6879707136*z,
    6733+524288*v,17,?_,by decide,?_,by omega,?_,by omega,fresh v,noFive v,
    ShadowBurdaDyadicBank1AltReturn.meet17 v⟩
  · simp [e,Prog.at]; omega
  · simp [e,Prog.at]; omega
  · dsimp [e,v]; omega
theorem witness : Guard 776599917 := by
  simpa using family 0 (by decide) (by decide)
end ShadowBurdaDyadicGapMeetWitness
