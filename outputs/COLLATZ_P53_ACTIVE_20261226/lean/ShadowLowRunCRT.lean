import Shadow17CRT
import Shadow17Active
namespace ShadowLowRunCRT
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Shadow17CRT (chosen)
open DyadicAffineExact (M)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def v0 (r : Nat) : Nat := if r%2=0 then 1 else 3

theorem v0Bounds (r : Nat) : 0<v0 r ∧ v0 r<4 ∧ v0 r%2=1 := by
  unfold v0
  split <;> decide

theorem crt (q r extra : Nat) (hq : 100≤q) :
    ∃ t u v, extra≤t ∧ 18≤u ∧ 0<v ∧ v%4=v0 r ∧
      27*Shadow17Freshness.a t+37=2^(11*q+7)*u ∧
      3^(7*q+6)*u=89+2^(r+2)*v := by
  let k := 11*q+7
  let J := 7*q+6
  let a := 2^(r+2)
  let m := M (r+4)
  let c := 89+a*v0 r+2^(r+3)
  let u := chosen k J (r+3) c extra
  let n := 3^J*u
  have ap : 0<a := Nat.pow_pos (by decide)
  have hm : m=4*a := by unfold m M a;rw [show r+4=(r+2)+2 by omega,Nat.pow_add];change 2^(r+2)*4=4*2^(r+2);ac_rfl
  have hk : 11≤k := by unfold k;omega
  obtain ⟨t,tbig,nform⟩ := Shadow17CRT.index k J (r+3) c extra hk
  have hu : 18≤u := by have H := Shadow17CRT.large k J (r+3) c extra;unfold u;omega
  have D : 89≤n := by
    have H := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<3) (show 2≤J by unfold J;omega))
    change 9*u≤n at H
    omega
  have hm' : M (r+3+1)=m := by rfl
  have H := Shadow17CRT.shadowMod k J (r+3) c extra
  change n%M (r+3+1)=(c+2^(r+3))%M (r+3+1) at H
  rw [hm'] at H
  have P : c+2^(r+3)=89+a*v0 r+m := by
    unfold c
    rw [show 2^(r+3)=2*a by unfold a;rw [show r+3=(r+2)+1 by omega,Nat.pow_succ];ac_rfl,hm]
    omega
  rw [P,Nat.add_mod_right] at H
  let z := n-89
  have nz : n=89+z := by unfold z;omega
  obtain ⟨vp,vl,vo⟩ := v0Bounds r
  have av : a*v0 r<m := by
    rw [hm, Nat.mul_comm 4 a]
    exact Nat.mul_lt_mul_of_pos_left vl ap
  rw [nz,Nat.add_mod 89 z m,Nat.add_mod 89 (a*v0 r) m,Nat.mod_eq_of_lt av] at H
  have R : z%m=a*v0 r := by
    have R1 := Nat.mod_lt 89 (by omega : 0<m)
    have R2 := Nat.mod_lt z (by omega : 0<m)
    by_cases h1 : 89%m+z%m<m
    · rw [Nat.mod_eq_of_lt h1] at H
      by_cases h2 : 89%m+a*v0 r<m
      · rw [Nat.mod_eq_of_lt h2] at H;omega
      · have E : 89%m+a*v0 r=m+(89%m+a*v0 r-m) := by omega
        rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 89%m+a*v0 r-m<m)] at H;omega
    · have E : 89%m+z%m=m+(89%m+z%m-m) := by omega
      rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 89%m+z%m-m<m)] at H
      by_cases h2 : 89%m+a*v0 r<m
      · rw [Nat.mod_eq_of_lt h2] at H;omega
      · have E' : 89%m+a*v0 r=m+(89%m+a*v0 r-m) := by omega
        rw [E',Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : 89%m+a*v0 r-m<m)] at H;omega
  let v := 4*(z/m)+v0 r
  have Q := Nat.div_add_mod z m
  rw [R] at Q
  have vp' : 0<v := by unfold v;omega
  have vm : v%4=v0 r := by unfold v;rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt vl]
  have F : a*v=z := by unfold v;rw [Nat.mul_add,show a*(4*(z/m))=4*a*(z/m) by ac_rfl,←hm];omega
  refine ⟨t,u,v,tbig,hu,vp',vm,nform,?_⟩
  change n=89+a*v
  rw [F,nz]
end ShadowLowRunCRT
