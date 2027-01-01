import ShadowNeighborLaterBook
namespace ShadowNeighborLaterBookV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem terminal (r v h z : Nat) (hv : 0<v) (hh : 2≤h) (eq : 3^(r+2)*v=1+2^h*z) :
    orbit (ShadowLowRunBook.y r v) (r+1+h)=z := by
  let a := 3^(r+1)*v
  have ap : 0<a := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have E : 3*a=1+2^h*z := by
    unfold a
    calc
      3*(3^(r+1)*v) = (3^(r+1)*3)*v := by ac_rfl
      _ = 3^(r+2)*v := by
        exact congrArg (fun x : Nat => x*v) (Nat.pow_succ 3 (r+1)).symm
      _ = 1+2^h*z := eq
  have pow4 : 2^h=4*2^(h-2) := by
    calc
      2^h = 2^(2+(h-2)) := by congr 1;omega
      _ = 4*2^(h-2) := by rw [Nat.pow_add]
  have E4 : 3*a=1+4*(2^(h-2)*z) := by rw [pow4,Nat.mul_assoc] at E;exact E
  let b := (a-1)/2
  have ab : a=2*b+1 ∧ b%2=1 := by unfold b;omega
  have n : 0<3^r*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have aa : a=3*(3^r*v) := by unfold a;rw [Nat.pow_succ];ac_rfl
  have first : 3*(2*3^r*v-1)+1=4*b := by
    rw [show 2*3^r*v=2*(3^r*v) by ac_rfl]
    omega
  have odd : (2*3^r*v-1)%2=1 := by rw [show 2*3^r*v=2*(3^r*v) by ac_rfl];omega
  have firstBook := ShadowLowStep.nextBook _ _ 2 odd (by decide) first
  have pow2 : 2^h=2*2^(h-1) := by
    calc
      2^h = 2^(1+(h-1)) := by congr 1;omega
      _ = 2*2^(h-1) := by rw [Nat.pow_add]
  have E2 : 3*a=1+2*(2^(h-1)*z) := by rw [pow2,Nat.mul_assoc] at E;exact E
  have second : 3*b+1=2^(h-1)*z := by omega
  have secondBook := ShadowLowStep.nextBook _ _ (h-1) ab.2 (by omega) second
  rw [show r+1+h=r+2+(h-1) by omega,orbit_add,orbit_add,ShadowLowRunBook.run r v hv,firstBook,secondBook]

end ShadowNeighborLaterBookV2
