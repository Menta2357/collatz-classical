import FacundoSpineSignedPriceV2
namespace FacundoBranchBudgetV3
open TerrasClock
set_option maxHeartbeats 600000
-- Physical lifts, not residue representatives.
theorem branch (m : Nat) (M : m%3=2) :
    ∃ z k : Nat, 0<z ∧ z%3=2 ∧ 0<k ∧ k≤4 ∧ orbit z k=m ∧ z≤6*m := by
  have P : 2≤m := by omega
  rcases (show m%9=2 ∨ m%9=5 ∨ m%9=8 by omega) with R|R|R
  · let z:=(4*m-2)/3
    have Z : 3*z=4*m-2 := by dsimp [z]; omega
    have E : z%2=0 := by omega
    have O : (z/2)%2=1 := by omega
    refine ⟨z,2,by omega,by omega,by decide,by decide,?_,by omega⟩
    change shortcut (shortcut z)=m
    simp [shortcut,show z%2≠1 by omega,O]
    omega
  · let z:=(16*m-2)/3
    have Z : 3*z=16*m-2 := by dsimp [z]; omega
    have E : z%2=0 := by omega
    have O : (z/2)%2=1 := by omega
    have H : shortcut (shortcut z)=4*m := by
      simp [shortcut,show z%2≠1 by omega,O]
      omega
    refine ⟨z,4,by omega,by omega,by decide,by decide,?_,by omega⟩
    rw [show (4:Nat)=2+2 by decide,orbit_add]
    change orbit (shortcut (shortcut z)) 2=m
    rw [H]
    change shortcut (shortcut (4*m))=m
    have A : (4*m)%2≠1 := by omega
    have B : (4*m/2)%2≠1 := by omega
    simp [shortcut,A,B]
    omega
  · let z:=(2*m-1)/3
    have Z : 3*z=2*m-1 := by dsimp [z]; omega
    have O : z%2=1 := by omega
    refine ⟨z,1,by omega,by omega,by decide,by decide,?_,by omega⟩
    change shortcut z=m
    simp only [shortcut,O,if_pos]
    omega
-- As many genuine inverse branches as desired; size and clock explicitly paid.
theorem chain (m b : Nat) (M : m%3=2) :
    ∃ z k : Nat, 0<z ∧ z%3=2 ∧ b≤k ∧ k≤4*b ∧ orbit z k=m ∧ z≤6^b*m := by
  induction b with
  | zero => exact ⟨m,0,by omega,M,by decide,by decide,rfl,by simp⟩
  | succ b ih =>
    obtain ⟨z,k,Z,R,KL,KU,O,C⟩:=ih
    obtain ⟨v,l,V,S,LL,LU,Q,D⟩:=branch z R
    refine ⟨v,l+k,V,S,by omega,by omega,?_,?_⟩
    · rw [orbit_add,Q,O]
    · have H := Nat.mul_le_mul_left 6 C
      rw [Nat.pow_succ]
      exact Nat.le_trans D (by simpa only [←Nat.mul_assoc,Nat.mul_comm 6 (6^b)] using H)
theorem signedCycle (h d p s : Nat) (_D : 0<d)
    (P : 2*p+5=3^(9+7*h)*d)
    (S : 2*s+1=3^(12+11*h)*d) :
    ∃ z k : Nat, 0<z ∧ z%3=2 ∧ 2*h+1≤k ∧ k≤4*(2*h+1) ∧ orbit z k=p ∧ z≤s := by
  have A : (3:Nat)^(9+7*h)%3=0 := by
    rw [show 9+7*h=1+(8+7*h) by omega,Nat.pow_add]; simp
  have B : (3^(9+7*h)*d)%3=0 := by rw [Nat.mul_mod,A]; simp
  have M : p%3=2 := by omega
  obtain ⟨z,k,Z,R,KL,KU,O,C⟩:=chain p (2*h+1) M
  refine ⟨z,k,Z,R,KL,KU,O,?_⟩
  let q:=6^(2*h+1)
  let f:=3^(3+4*h)
  have L : q<f := by
    have H : (36:Nat)^h≤81^h:=Nat.pow_le_pow_left (by decide) h
    have Q : 0<(81:Nat)^h:=Nat.pow_pos (by decide)
    unfold q f
    rw [Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
    change 36^h*6<27*81^h
    omega
  have F : 0<f := Nat.pow_pos (by decide)
  have SP : 2*s+1=f*(2*p+5) := by
    rw [P,S,show 12+11*h=(3+4*h)+(9+7*h) by omega,Nat.pow_add,Nat.mul_assoc]
  have C' : z≤q*p:=C
  have J := Nat.mul_le_mul_right p (Nat.le_of_lt L)
  have G : 2*s+1=2*(f*p)+5*f := by rw [SP,Nat.mul_add]; congr 1 <;> ac_rfl
  omega
end FacundoBranchBudgetV3
