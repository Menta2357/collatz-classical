import ShadowBurdaDyadicMod16ThreeReturn
namespace ShadowBurdaDyadicMod16ThreeCRT
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 600000
private theorem odd3 (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem choose (h a : Nat) (al : a<4194304) :
    ∃ b0 : Nat, b0<67108864 ∧ (3^h*b0)%67108864=16*a+3 := by
  obtain ⟨b0,bl,C⟩ := DyadicSelector.existsAffine 0 (3^h) (16*a+3) 26 (odd3 h)
  have D : (3^h*b0)%67108864=16*a+3 := by
    change (0+3^h*b0)%67108864=(16*a+3)%67108864 at C
    rw [Nat.zero_add] at C
    exact C.trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨b0,bl,D⟩
theorem normalize (h b a : Nat) (al : a<4194304) (C : (3^h*b)%67108864=16*a+3) :
    ∃ v : Nat, 3^h*b=16*v+3 ∧ v%4194304=a ∧ b%4≠0 := by
  have Q := Nat.mod_add_div (3^h*b) 67108864
  rw [C] at Q
  let z:=3^h*b/67108864
  let v:=a+4194304*z
  have U : 3^h*b=16*v+3 := by change 16*a+3+67108864*z=3^h*b at Q; unfold v; omega
  have V : v%4194304=a := by unfold v; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt al]
  have B : b%4≠0 := by
    intro Z
    have H : (3^h*b)%4=0 := by rw [Nat.mul_mod,Z,Nat.mul_zero,Nat.zero_mod]
    rw [U] at H
    omega
  exact ⟨v,U,V,B⟩
theorem uniform (r : Row) (rm : r∈entries) (h a : Nat) (al : a<4194304) :
    ∃ t0 : Nat, t0<2^(r.sep+2*h+27) ∧ ∀ w : Nat, ∃ b v : Nat,
      r.e.base.at (t0+2^(r.sep+2*h+27)*w)+1=2^r.sep*(1+2*(4^h*b)) ∧
      3^h*b=16*v+3 ∧ v%4194304=a ∧ b%4≠0 := by
  obtain ⟨b0,bl,C⟩ := choose h a al
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  have od := (of_decide_eq_true H.1.2).2.2.1
  have Ao := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaDyadicEvenReturnCRTV2.offsets r rm)
  let l:=r.sep+2*h+1
  let N := (2:Nat)^r.sep
  let A:=r.e.base.a+1-N
  obtain ⟨t0,lt,F⟩ := ShadowBurdaDyadicAffineLift.lift A r.e.base.d l 26 b0 od bl
  have ex : l+26=r.sep+2*h+27 := by unfold l; omega
  rw [ex] at lt F
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨z,Z⟩ := F w
  let b:=b0+67108864*z
  let t:=t0+2^(r.sep+2*h+27)*w
  have Z' : A+r.e.base.d*t=2^l*b := Z
  have C' : (3^h*b)%67108864=16*a+3 := by
    unfold b
    rw [Nat.mul_add,show 3^h*(67108864*z)=67108864*(3^h*z) by ac_rfl,Nat.add_mul_mod_self_left]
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
    rw [show 2^r.sep*(1+2*(4^h*b))=2^r.sep+2^r.sep*(2*4^h*b) by rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2]]
    omega
  obtain ⟨v,U,V,B⟩ := normalize h b a al C'
  exact ⟨b,v,L,U,V,B⟩
end ShadowBurdaDyadicMod16ThreeCRT
