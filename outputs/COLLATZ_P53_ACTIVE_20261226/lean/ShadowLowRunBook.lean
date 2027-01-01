import ShadowLowRunCRT
import ShadowLowStep
import ShadowLowRunBarrier
namespace ShadowLowRunBook
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def y (r v : Nat) := 2^(r+1)*v-1

theorem ystep (r v : Nat) (hv : 0<v) :
    orbit (y (r+1) v) 1=y r (3*v) := by
  let a := 2^(r+1)*v
  have ap : 0<a := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have A : y (r+1) v=2*a-1 := by
    unfold y a;rw [show r+1+1=(r+1)+1 by rfl,Nat.pow_succ]
    rw [show 2^(r+1)*2*v=2*(2^(r+1)*v) by ac_rfl]
  have B : y r (3*v)=3*a-1 := by unfold y a;rw [show 2^(r+1)*(3*v)=3*(2^(r+1)*v) by ac_rfl]
  rw [A,B]
  exact ShadowLowStep.nextBook _ _ 1 (by omega) (by decide) (by omega)

theorem run (r v : Nat) (hv : 0<v) :
    orbit (y r v) r=2*3^r*v-1 := by
  induction r generalizing v with
  | zero => simp [y,orbit]
  | succ r ih =>
    rw [show r+1=1+r by omega,orbit_add]
    -- restore the exponent parameter on the input only
    rw [show 1+r=r+1 by omega,ystep r v hv,ih (3*v) (by omega)]
    rw [Nat.pow_succ]
    congr 1
    ac_rfl

theorem modThreePow (r : Nat) : 3^r%4=if r%2=0 then 1 else 3 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases h : r%2=0
    · have h' : (r+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (r+1)%2=0 := by omega
      simp [h,h']

theorem terminalTwo (r v : Nat) (hv : 0<v) (H : v%4=ShadowLowRunCRT.v0 r) :
    ∃ z, 0<z ∧ z%2=1 ∧ 3*(2*3^r*v-1)+1=4*z ∧
      orbit (2*3^r*v-1) 2=z := by
  let A := 3^(r+1)*v
  have ap : 0<A := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have R : A%4=3 := by
    unfold A
    rw [Nat.mul_mod,modThreePow,H]
    unfold ShadowLowRunCRT.v0
    by_cases h : r%2=0
    · have h' : (r+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (r+1)%2=0 := by omega
      simp [h,h']
  let z := (A-1)/2
  have Z : 0<z ∧ z%2=1 ∧ A=2*z+1 := by unfold z;omega
  have G : 0<3^r*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have E : A=3*(3^r*v) := by unfold A;rw [Nat.pow_succ];ac_rfl
  have B : 3*(2*3^r*v-1)+1=4*z := by rw [show 2*3^r*v=2*(3^r*v) by ac_rfl];omega
  have odd : (2*3^r*v-1)%2=1 := by rw [show 2*3^r*v=2*(3^r*v) by ac_rfl];omega
  exact ⟨z,Z.1,Z.2.1,B,ShadowLowStep.nextBook _ _ 2 odd (by decide) B⟩
end ShadowLowRunBook
