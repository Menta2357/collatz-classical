import AdaptiveOddRunTerras
namespace RedV43Height
open AdaptiveOddRun
set_option maxHeartbeats 1500000
def A (k u : Nat) := 2^(k+4)*u-2
theorem terminalLeft (c : Nat) (phase : c%4=3) :
    orbit (3*c-1) 2=(3*c-1)/4 := by
  let z:=c/4
  have E : c=4*z+3 := by omega
  rw [E]
  have e0 : 3*(4*z+3)-1=4*(3*z+2) := by omega
  rw [e0]
  have v := evenRun 2 (3*z+2)
  change orbit (4*(3*z+2)) 2=3*z+2 at v
  rw [v]
  omega
theorem terminalRight (c : Nat) (phase : c%4=3) :
    orbit (c-1) 2=(3*c-1)/4 := by
  let z:=c/4
  have E : c=4*z+3 := by omega
  rw [E]
  have G : 4*z+3-1=4*z+2 := by omega
  rw [G]
  change F (F (4*z+2))=(3*(4*z+3)-1)/4
  have E1 : F (4*z+2)=2*z+1 := by unfold F;rw [if_neg (by omega)];omega
  have E2 : F (2*z+1)=3*z+2 := by unfold F;rw [if_pos (by omega)];omega
  rw [E1,E2]
  omega
theorem leftRun (k u : Nat) (hu : 0<u) :
    orbit (A k u) (k+4)=3^(k+3)*u-1 := by
  have pow : 2^(k+4)=2*2^(k+3) := by rw [show k+4=1+(k+3) by omega,Nat.pow_add]
  have pos : 0<2^(k+3)*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have E : A k u=2*(2^(k+3)*u-1) := by unfold A;rw [pow, Nat.mul_assoc];omega
  rw [E,show k+4=1+(k+3) by omega,add]
  have H := evenRun 1 (2^(k+3)*u-1)
  change orbit (2*(2^(k+3)*u-1)) 1=2^(k+3)*u-1 at H
  rw [H,oddRun _ _ hu]
theorem rightRun (k u : Nat) (hu : 0<u) :
    orbit (3*A k u-2) (k+4)=3^(k+2)*u-1 := by
  have p : 2^(k+4)=8*2^(k+1) := by rw [show k+4=3+(k+1) by omega,Nat.pow_add]
  have pos : 0<2^(k+1)*(3*u) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have E : 3*A k u-2=8*(2^(k+1)*(3*u)-1) := by
    unfold A
    rw [p,show 8*2^(k+1)*u=8*(2^(k+1)*u) by ac_rfl,
       show 2^(k+1)*(3*u)=3*(2^(k+1)*u) by ac_rfl] at *
    omega
  rw [E,show k+4=3+(k+1) by omega,add]
  have H := evenRun 3 (2^(k+1)*(3*u)-1)
  change orbit (8*(2^(k+1)*(3*u)-1)) 3=2^(k+1)*(3*u)-1 at H
  rw [H,oddRun _ _ (by omega)]
  have P : 3^(k+1)*(3*u)=3^(k+2)*u := by
    calc
      3^(k+1)*(3*u)=(3^(k+1)*3)*u := by ac_rfl
      _=3^(k+2)*u := congrArg (fun x : Nat => x*u) (Nat.pow_succ 3 (k+1)).symm
  rw [P]
theorem meet (k u : Nat) (hu : 0<u) (phase : (3^(k+3)*u)%4=1) :
    TerrasClock.orbit (A k u) (k+6)=TerrasClock.orbit (3*A k u-2) (k+6) := by
  have P : 3^(k+3)*u=3*(3^(k+2)*u) := by rw [show k+3=k+2+1 by omega,Nat.pow_succ];ac_rfl
  have H : (3^(k+2)*u)%4=3 := by rw [P] at phase;omega
  rw [←matchOrbit,←matchOrbit,show k+6=(k+4)+2 by omega,
      add (A k u) (k+4) 2,add (3*A k u-2) (k+4) 2,
      leftRun k u hu,rightRun k u hu,P,terminalLeft _ H,terminalRight _ H]
#print axioms meet
end RedV43Height
