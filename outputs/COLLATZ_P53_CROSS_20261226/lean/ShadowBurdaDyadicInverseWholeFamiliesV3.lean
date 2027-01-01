import ShadowBurdaDyadicInverseWholeNormalizeV2
namespace ShadowBurdaDyadicInverseWholeFamiliesV3
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicInverseWholeBank (Paid)
set_option maxHeartbeats 600000
private theorem odd3 (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem choose (h a k : Nat) (al : a<2^k) :
    ∃ c0 : Nat, 0<c0 ∧ c0<2^(k+2) ∧ c0%2=1 ∧ (3^h*c0)%2^(k+2)=4*a+3 := by
  have E : 2^(k+2)=4*2^k := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm]
  have lt : 4*a+3<2^(k+2) := by rw [E]; omega
  obtain ⟨c0,cl,C⟩ := DyadicSelector.existsAffine 0 (3^h) (4*a+3) (k+2) (odd3 h)
  have J : (3^h*c0)%2^(k+2)=4*a+3 := by rw [Nat.zero_add] at C; exact C.trans (Nat.mod_eq_of_lt lt)
  have Q := Nat.mod_add_div (3^h*c0) (2^(k+2))
  rw [J,E] at Q
  let w:=3^h*c0/(4*2^k)
  change 4*a+3+(4*2^k)*w=3^h*c0 at Q
  have O : (3^h*c0)%2=1 := by
    rw [←Q,show (4*2^k)*w=2*(2*2^k*w) by rw [show (4:Nat)=2*2 by decide]; ac_rfl,Nat.add_mul_mod_self_left]
    omega
  rw [Nat.mul_mod,odd3] at O
  have co : c0%2=1 := by simpa using O
  exact ⟨c0,by omega,cl,co,J⟩
theorem uniform (r : Row) (rm : r∈entries) (h a k : Nat) (al : a<2^k) :
    ∃ t0 : Nat, t0<2^(r.sep+h+k+3) ∧ ∀ w : Nat, ∃ p c : Nat,
      r.e.base.at (t0+2^(r.sep+h+k+3)*w)+1=2^r.sep*(2*p) ∧
      p+1=2^h*c ∧ c%2=1 ∧ (3^(h-1)*c)%2^(k+2)=4*a+3 := by
  obtain ⟨c0,pc,lc,oc,ph⟩ := choose (h-1) a k al
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  let l := r.sep+h+1
  let N := (2:Nat)^(r.sep+1)
  let M := (2:Nat)^(k+2)
  obtain ⟨t0,lt,F⟩ := ShadowBurdaDyadicAffineLift.lift (r.e.base.a+1+N) r.e.base.d l (k+2) c0 od lc
  have ex : l+(k+2)=r.sep+h+k+3 := by unfold l; omega
  rw [ex] at lt F
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨z,Z⟩ := F w
  let c:=c0+M*z
  let t:=t0+2^(r.sep+h+k+3)*w
  have Z' : r.e.base.a+1+N+r.e.base.d*t=2^l*c := Z
  have cp : 0<c := by unfold c; omega
  have co : c%2=1 := by
    have MM : M=2*(2^(k+1)) := by unfold M; rw [show k+2=k+1+1 by omega,Nat.pow_succ,Nat.mul_comm]
    unfold c; rw [MM,Nat.mul_assoc,Nat.add_mul_mod_self_left,oc]
  have C : (3^(h-1)*c)%2^(k+2)=4*a+3 := by
    change (3^(h-1)*(c0+M*z))%M=4*a+3
    rw [Nat.mul_add,show 3^(h-1)*(M*z)=M*(3^(h-1)*z) by ac_rfl,Nat.add_mul_mod_self_left]
    exact ph
  let p:=2^h*c-1
  have pos : 0<2^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have P : p+1=2^h*c := by unfold p; omega
  have K : 2^l=N*2^h := by unfold l N; rw [←Nat.pow_add]; congr 1; omega
  have EE : r.e.base.at t+1+N=N*(p+1) := by
    rw [P,←Nat.mul_assoc,←K]
    exact (by change r.e.base.a+r.e.base.d*t+1+N=2^l*c; calc
      _=r.e.base.a+1+N+r.e.base.d*t := by ac_rfl
      _=_ := Z')
  rw [Nat.mul_add,Nat.mul_one] at EE
  have G := Nat.add_right_cancel EE
  have R : r.e.base.at t+1=2^r.sep*(2*p) := by rw [G,show N=2^r.sep*2 by unfold N; rw [Nat.pow_succ],Nat.mul_assoc]
  exact ⟨p,c,R,P,co,C⟩
theorem families (r : Row) (rm : r∈entries) (h a k : Nat) (hh : 13≤h) (al : a<2^k)
    (pay : ∀ w : Nat, Paid (a+2^k*w)) :
    ∃ t0 : Nat, t0<2^(r.sep+h+k+3) ∧ ∀ w : Nat, Transfer (r.e.root.at (t0+2^(r.sep+h+k+3)*w)) := by
  obtain ⟨t0,lt,H⟩ := uniform r rm h a k al
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨p,c,E,P,_,C⟩ := H w
  exact ShadowBurdaDyadicInverseWholeNormalizeV2.transfer r rm _ p h c a k E P hh C pay
end ShadowBurdaDyadicInverseWholeFamiliesV3
