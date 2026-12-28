import RedV47PositiveRank
namespace RedV47
set_option maxHeartbeats 1500000
open AdaptiveOddRun
theorem yParity (d c x y : Nat) (R:y=3^d*x+c) : y%2=(x%2+c%2)%2 := by
  rw [R,Nat.add_mod,Nat.mul_mod,RedV45.powOdd]
  omega

theorem physical (d c x y : Nat) (R:y=3^d*x+c) (G:x%2=bit d c) :
    let Q:=next d c
    if Q.1 then F y+Q.2.2=3^Q.2.1*F x
    else F y=3^Q.2.1*F x+Q.2.2 := by
  have yp:=yParity d c x y R
  by_cases hc:c=0
  · subst c
    by_cases hd:d=0
    · subst d
      have E:y=x := by simpa using R
      simp [next,E]
    · have xp:x%2=1 := by simpa [bit,hd] using G
      have ye:y%2=1 := by omega
      simp [next,hd,F,xp,ye]
      have O:=RedV45.powOdd d
      have P:0<3^d := Nat.pow_pos (by decide)
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*((3*y+1)/2+(3^d-1)/2)=3*y+3^d := by omega
        _=3^d*(3*x+1) := by simp only [Nat.add_zero] at R;rw [R,Nat.mul_add,Nat.mul_one];congr 1;ac_rfl
        _=2*(3^d*((3*x+1)/2)) := by rw [show 2*(3^d*((3*x+1)/2))=3^d*(2*((3*x+1)/2)) by ac_rfl,show 2*((3*x+1)/2)=3*x+1 by omega]
  by_cases he:c%2=0
  · have xp:x%2=0 := by simpa [bit,hc,he] using G
    have ye:y%2=0 := by omega
    simp [next,hc,he,F,xp,ye]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc
      2*(y/2)=y := by omega
      _=3^d*x+c := R
      _=2*(3^d*(x/2)+c/2) := by rw [Nat.mul_add,show 2*(3^d*(x/2))=3^d*(2*(x/2)) by ac_rfl,show 2*(x/2)=x by omega,show 2*(c/2)=c by omega]
  by_cases hd:d=0
  · subst d
    have xp:x%2=0 := by simpa [bit,hc,he] using G
    have ye:y%2=1 := by omega
    simp [next,hc,he,F,xp,ye]
    simp only [Nat.pow_zero,Nat.one_mul] at R
    omega
  · have xp:x%2=1 := by simpa [bit,hc,he,hd] using G
    have ye:y%2=0 := by omega
    have E3:3^d=3^(d-1)*3 := by conv=>lhs;rw [show d=(d-1)+1 by omega,Nat.pow_succ]
    have O:=RedV45.powOdd (d-1)
    have H:0<3^(d-1) := Nat.pow_pos (by decide)
    by_cases Q:3^(d-1)≤c
    · simp [next,hc,he,hd,Q,F,xp,ye]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*(y/2)=y := by omega
        _=3^d*x+c := R
        _=3^(d-1)*(3*x+1)+(c-3^(d-1)) := by rw [E3,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc];omega
        _=2*(3^(d-1)*((3*x+1)/2)+(c-3^(d-1))/2) := by
          rw [Nat.mul_add 2 _ _,show 2*(3^(d-1)*((3*x+1)/2))=3^(d-1)*(2*((3*x+1)/2)) by ac_rfl,show 2*((3*x+1)/2)=3*x+1 by omega,show 2*((c-3^(d-1))/2)=c-3^(d-1) by omega]
    · simp [next,hc,he,hd,Q,F,xp,ye]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc
        2*(y/2+(3^(d-1)-c)/2)=y+(3^(d-1)-c) := by omega
        _=3^d*x+3^(d-1) := by rw [R];omega
        _=3^(d-1)*(3*x+1) := by rw [E3,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
        _=2*(3^(d-1)*((3*x+1)/2)) := by rw [show 2*(3^(d-1)*((3*x+1)/2))=3^(d-1)*(2*((3*x+1)/2)) by ac_rfl,show 2*((3*x+1)/2)=3*x+1 by omega]
#print axioms physical
end RedV47
