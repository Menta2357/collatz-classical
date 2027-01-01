import RedV45SecondHeight
namespace RedV45
set_option maxHeartbeats 1500000
open AdaptiveOddRun
def force (d c i j : Nat) : Nat × Nat :=
  if i=0 then (if j=0 then (d,c/2) else (d+1,(3*c-1)/2))
  else (if j=0 then (d-1,(c+3^(d-1))/2) else (d,(3*c+3^d-1)/2))
theorem arbitraryPhysical (d c x y : Nat) (hd:0<d) (hc:0<c)
    (R:y+c=3^d*x) :
    let Q:=force d c (x%2) (y%2)
    d≤Q.1+1 ∧ 0<Q.2 ∧ F y+Q.2=3^Q.1*F x := by
  have yp:=yParity d c x y R
  have E3 : 3^d=3^(d-1)*3 := by
    conv => lhs;rw [show d=(d-1)+1 by omega,Nat.pow_succ]
  by_cases hx:x%2=0
  · by_cases hy:y%2=0
    · simp [force,hx,hy,F]
      refine ⟨by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*(y/2+c/2)=y+c := by omega
        _=3^d*x := R
        _=2*(3^d*(x/2)) := by rw [show 2*(3^d*(x/2))=3^d*(2*(x/2)) by ac_rfl,show 2*(x/2)=x by omega]
    · have hy':y%2=1 := by omega
      simp [force,hx,hy',F]
      refine ⟨by omega,by omega,?_⟩
      rw [Nat.pow_succ]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*((3*y+1)/2+(3*c-1)/2)=3*(y+c) := by omega
        _=3*(3^d*x) := by rw [R]
        _=2*(3^d*3*(x/2)) := by rw [show 2*(3^d*3*(x/2))=3*(3^d*(2*(x/2))) by ac_rfl,show 2*(x/2)=x by omega]
  · have hx':x%2=1 := by omega
    by_cases hy:y%2=0
    · simp [force,hx',hy,F]
      have odd:=powOdd (d-1)
      refine ⟨by omega,by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*(y/2+(c+3^(d-1))/2)=y+c+3^(d-1) := by omega
        _=3^d*x+3^(d-1) := by rw [R]
        _=3^(d-1)*(3*x+1) := by rw [E3,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
        _=2*(3^(d-1)*((3*x+1)/2)) := by rw [show 2*(3^(d-1)*((3*x+1)/2))=3^(d-1)*(2*((3*x+1)/2)) by ac_rfl,show 2*((3*x+1)/2)=3*x+1 by omega]
    · have hy':y%2=1 := by omega
      simp [force,hx',hy',F]
      have odd:=powOdd d
      have P:0<3^d := Nat.pow_pos (by decide)
      refine ⟨by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*((3*y+1)/2+(3*c+3^d-1)/2)=3*(y+c)+3^d := by omega
        _=3*(3^d*x)+3^d := by rw [R]
        _=3^d*(3*x+1) := by rw [Nat.mul_add,Nat.mul_one];ac_rfl
        _=2*(3^d*((3*x+1)/2)) := by rw [show 2*(3^d*((3*x+1)/2))=3^d*(2*((3*x+1)/2)) by ac_rfl,show 2*((3*x+1)/2)=3*x+1 by omega]
#print axioms arbitraryPhysical
end RedV45
