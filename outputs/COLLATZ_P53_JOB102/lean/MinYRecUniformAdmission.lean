import MinYRecHighFamilyUniform
import MinYRecLift3
import MinYRecDoubleAdmission
namespace MinYRecUniformAdmission
open WMinReturn911 WMinPhysicalReuseCore MinYRecDoubleAdmission
open MinYRecHighFamilyUniform MinYWeightSupport
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def x (w : Nat) := 179181935416158198969313+2153693963075557766310747*w
def orig (w : Nat) := 277095794924720633642972181735591+3330578717865425254530368975929344*w
def A (n u : Nat) := jA (4+n) u
def B (n u : Nat) := jB (4+n) u
theorem ingress (n : Nat) : ∃ w0 q : Nat, ∀ t : Nat,
    x (w0+2^(200+3*n)*t)+2=3*(2^(200+3*n)*(q+717897987691852588770249*t)) := by
  obtain ⟨w,q,H⟩:=MinYRecLift3.lift 179181935416158198969315 2153693963075557766310747 0 (200+3*n) (by decide) (by decide) (by decide)
  refine ⟨w,q,fun t => ?_⟩
  have E:=H t
  simp only [Nat.zero_add] at E
  change 179181935416158198969315+2153693963075557766310747*(w+2^(200+3*n)*t)=3*(2^(200+3*n)*(q+717897987691852588770249*t)) at E
  unfold x
  omega
theorem uPos {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : 0<u := by
  by_cases H : u=0
  · rw [H,Nat.mul_zero,Nat.mul_zero] at E
    unfold x at E
    omega
  · omega
theorem v3u {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) : u%3≠0 := by
  intro H
  have K : 3∣u := Nat.dvd_of_mod_eq_zero H
  have J : 9∣3*(2^(200+3*n)*u) := by
    obtain ⟨r,R⟩:=K
    refine ⟨2^(200+3*n)*r,?_⟩
    rw [R]
    change 3*(2^(200+3*n)*(3*r))=(3*3)*(2^(200+3*n)*r)
    ac_rfl
  rw [←E] at J
  have Z:=Nat.mod_eq_zero_of_dvd J
  unfold x at Z
  omega
theorem Aeq {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) :
    A n u=125257251407288999761631882707+1505541200683944040244705230848*w := by
  have P:=uPos E
  have H : 2^(200+3*n)*u=59727311805386066323105+717897987691852588770249*w := by
    unfold x at E
    omega
  have K : 2^(209+3*(4+n))*u=2097152*(2^(200+3*n)*u) := by
    rw [show 209+3*(4+n)=21+(200+3*n) by omega,Nat.pow_add,Nat.mul_assoc]
  unfold A jA
  rw [K,H]
  omega
theorem Aphase (n u : Nat) (P : 0<u) : A n u%2048=1491 := by
  unfold A jA
  rw [show 209+3*(4+n)=11+(210+3*n) by omega,Nat.pow_add,Nat.mul_assoc]
  have H : 0<2^(210+3*n)*u := Nat.mul_pos (Nat.pow_pos (by decide)) P
  have K : 414253≤2048*(2^(210+3*n)*u) := by
    have B : 203≤2^(210+3*n) := Nat.le_trans (by decide : 203≤2^8) (Nat.pow_le_pow_right (by decide) (by omega))
    have Z:=Nat.mul_le_mul B (show 1≤u by omega)
    omega
  omega
theorem Bphase (n u : Nat) (P : 0<u) : B n u%55296=55293 := by
  unfold B jB
  have Z : 2^(1+3*(4+n))*3^121*u=55296*(4*2^(3*n)*3^118*u) := by
    rw [show 1+3*(4+n)=13+3*n by omega,Nat.pow_add,show 121=3+118 by decide,Nat.pow_add]
    calc
      8192*2^(3*n)*(27*3^118)*u=(8192*27)*(2^(3*n)*3^118*u) := by ac_rfl
      _=55296*(4*2^(3*n)*3^118*u) := by
        change 221184*(2^(3*n)*3^118*u)=55296*(4*2^(3*n)*3^118*u)
        rw [show 221184=55296*4 by decide]
        ac_rfl
  rw [Z]
  have K : 0<4*2^(3*n)*3^118*u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))) P
  omega
theorem Bscaled {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) :
    2^187*(B n u+3)=3^120*(x w+2) := by
  have P:=uPos E
  have H : 3≤2^(1+3*(4+n))*3^121*u := by
    have K : 0<2^(1+3*(4+n))*u := Nat.mul_pos (Nat.pow_pos (by decide)) P
    have Z : 2^(1+3*(4+n))*3^121*u=3^121*(2^(1+3*(4+n))*u) := by ac_rfl
    rw [Z]
    change 3≤5391030899743293631239539488528815119194426882613553319203*(2^(1+3*(4+n))*u)
    omega
  unfold B jB
  rw [Nat.sub_add_cancel H,E]
  rw [show 1+3*(4+n)=13+3*n by omega,show 121=120+1 by decide,Nat.pow_add 3,Nat.pow_one]
  calc
    _ = (2^187*2^(13+3*n))*(3^120*3*u) := by ac_rfl
    _ = 3^120*(3*(2^(200+3*n)*u)) := by rw [←Nat.pow_add,show 187+(13+3*n)=200+3*n by omega];ac_rfl
end MinYRecUniformAdmission
