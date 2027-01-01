import ShadowBurdaDyadicEvenReturnFreshV2
namespace ShadowBurdaDyadicEvenReturnCRTV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 600000
private theorem odd3 (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem choose (h k : Nat) :
    ∃ b0 d0 : Nat, b0<2^(k+4) ∧ 0<d0 ∧ d0<4 ∧ d0%2=1 ∧
       (3^(k+1)*d0)%4=3 ∧ (2+3^h*b0)%2^(k+4)=2^(k+2)*d0 := by
  obtain ⟨d0,dp,dl,do',ph⟩ := ShadowBurdaAdjacentCRTV3.choose (k+1)
  have E : 2^(k+4)=2^(k+2)*4 := by rw [show k+4=k+2+2 by omega,Nat.pow_add]
  have lt : 2^(k+2)*d0<2^(k+4) := by rw [E]; exact Nat.mul_lt_mul_of_pos_left dl (Nat.pow_pos (by decide))
  obtain ⟨b0,bl,C⟩ := DyadicSelector.existsAffine 2 (3^h) (2^(k+2)*d0) (k+4) (odd3 h)
  exact ⟨b0,d0,bl,dp,dl,do',ph,C.trans (Nat.mod_eq_of_lt lt)⟩
theorem normalize (h k b d0 : Nat) (dp : 0<d0) (od : d0%2=1)
    (ph : (3^(k+1)*d0)%4=3)
    (C : (2+3^h*b)%2^(k+4)=2^(k+2)*d0) :
    ∃ v d : Nat, 3^h*b=4*v+2 ∧ v+1=2^k*d ∧ b%4=2 ∧ d%2=1 ∧
        (3^k*(3*d))%4=3 := by
  let z:= (2+3^h*b)/2^(k+4)
  let d:=d0+4*z
  have Q := Nat.mod_add_div (2+3^h*b) (2^(k+4))
  rw [C] at Q
  change 2^(k+2)*d0+2^(k+4)*z=2+3^h*b at Q
  have E : 2^(k+4)=2^(k+2)*4 := by rw [show k+4=k+2+2 by omega,Nat.pow_add]
  have F : 2+3^h*b=2^(k+2)*d := by
    rw [←Q,E]; unfold d; rw [Nat.mul_add,Nat.mul_assoc]
  have dp' : 0<d := by unfold d; omega
  have O : d%2=1 := by unfold d; omega
  have G : 2^(k+2)=4*2^k := by rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm]
  have M : (2+3^h*b)%4=0 := by
    rw [F,G,Nat.mul_assoc,Nat.mul_mod]; simp
  have B : b%4=2 := by
    rw [Nat.add_mod,Nat.mul_mod] at M
    rcases ShadowBurdaAdjacentCRTV3.pow3mod h with H|H <;> rw [H] at M <;> omega
  let v:=2^k*d-1
  have pos : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp'
  have V : v+1=2^k*d := by unfold v; omega
  have U : 3^h*b=4*v+2 := by rw [G,Nat.mul_assoc,←V] at F; omega
  have S : (3^k*(3*d))%4=3 := by
    rw [←Nat.mul_assoc,←Nat.pow_succ]
    unfold d
    rw [Nat.mul_add,show 3^(k+1)*(4*z)=4*(3^(k+1)*z) by ac_rfl,Nat.add_mul_mod_self_left,ph]
  exact ⟨v,d,U,V,B,O,S⟩
theorem offsets : entries.all (fun r => decide (2^r.sep≤r.e.base.a+1))=true := by decide +kernel
theorem uniform (r : Row) (rm : r∈entries) (h k : Nat) :
    ∃ t0 : Nat, t0<2^(r.sep+2*h+k+5) ∧ ∀ w : Nat, ∃ b v d : Nat,
      r.e.base.at (t0+2^(r.sep+2*h+k+5)*w)+1=2^r.sep*(1+2*(4^h*b)) ∧
      3^h*b=4*v+2 ∧ v+1=2^k*d ∧ b%4=2 ∧ d%2=1 ∧ (3^k*(3*d))%4=3 := by
  obtain ⟨b0,d0,bl,dp,dl,oc,ph,C⟩ := choose h k
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have Ao := of_decide_eq_true (List.all_eq_true.mp offsets r rm)
  let l:=r.sep+2*h+1
  let N := (2:Nat)^r.sep
  let A:=r.e.base.a+1-N
  let M:=(2:Nat)^(k+4)
  obtain ⟨t0,lt,F⟩ := ShadowBurdaDyadicAffineLift.lift A r.e.base.d l (k+4) b0 od bl
  have ex : l+(k+4)=r.sep+2*h+k+5 := by unfold l; omega
  rw [ex] at lt F
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨z,Z⟩ := F w
  let b:=b0+M*z
  let t:=t0+2^(r.sep+2*h+k+5)*w
  have Z' : A+r.e.base.d*t=2^l*b := Z
  have C' : (2+3^h*b)%2^(k+4)=2^(k+2)*d0 := by
    change (2+3^h*(b0+M*z))%M=2^(k+2)*d0
    rw [Nat.mul_add,show 2+(3^h*b0+3^h*(M*z))=(2+3^h*b0)+M*(3^h*z) by ac_rfl,Nat.add_mul_mod_self_left]
    exact C
  have K : 2^l=N*(2*(4^h)) := by
    unfold l N
    rw [show r.sep+2*h+1=r.sep+(2*h+1) by omega,Nat.pow_add,Nat.pow_succ,Nat.pow_mul]
    rw [show (2:Nat)^2=4 by decide]; ac_rfl
  have L : r.e.base.at t+1=N*(1+2*(4^h*b)) := by
    rw [K,Nat.mul_assoc] at Z'
    unfold A N at Z'
    change r.e.base.a+r.e.base.d*t+1=2^r.sep*(1+2*(4^h*b))
    have X : 2^r.sep≤r.e.base.a+1 := Ao
    rw [show 2^r.sep*(1+2*(4^h*b))=2^r.sep+2^r.sep*(2*4^h*b) by rw [Nat.mul_add,Nat.mul_one, Nat.mul_assoc 2]]
    omega
  obtain ⟨v,d,U,V,B,O,S⟩ := normalize h k b d0 dp oc ph C'
  exact ⟨b,v,d,L,U,V,B,O,S⟩
end ShadowBurdaDyadicEvenReturnCRTV2
