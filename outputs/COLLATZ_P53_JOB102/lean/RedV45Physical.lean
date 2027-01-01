import RedV45Termination
import AdaptiveOddRun
namespace RedV45
open AdaptiveOddRun (F)
set_option maxHeartbeats 1500000
def bit (d c : Nat) : Nat := if c%2=0 then 0 else if d=0 ∨ (d=1 ∧ c=1) then 0 else 1
theorem bit01 (d c : Nat) : bit d c<2 := by unfold bit;split <;> (try split) <;> decide
theorem powOdd (d : Nat) : 3^d%2=1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem yParity (d c x y : Nat) (R:y+c=3^d*x) : y%2=(x%2+c%2)%2 := by
  have H := congrArg (fun z : Nat=>z%2) R
  change (y+c)%2=(3^d*x)%2 at H
  rw [Nat.add_mod,Nat.mul_mod,powOdd] at H
  omega
theorem physical (d c x y : Nat) (hc:0<c) (R:y+c=3^d*x) (G:x%2=bit d c) :
    F y+(step d c).2=3^(step d c).1*F x := by
  have yp := yParity d c x y R
  by_cases he:c%2=0
  · have xp:x%2=0 := by simpa [bit,he] using G
    have ye:y%2=0 := by omega
    rw [step,if_pos he]
    change F y+c/2=3^d*F x
    unfold F
    rw [if_neg (by omega),if_neg (by omega)]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    calc
      2*(y/2+c/2)=y+c := by omega
      _=3^d*x := R
      _=2*(3^d*(x/2)) := by rw [show 2*(3^d*(x/2))=3^d*(2*(x/2)) by ac_rfl,show 2*(x/2)=x by omega]
  by_cases hd:d=0
  · subst d
    have xp:x%2=0 := by simpa [bit,he] using G
    have ye:y%2=1 := by omega
    rw [step,if_neg he,if_pos rfl]
    change F y+(3*c-1)/2=3*F x
    unfold F
    rw [if_pos ye,if_neg (by omega)]
    simp only [Nat.pow_zero,Nat.one_mul] at R
    omega
  by_cases sp : d=1 ∧ c=1
  · obtain ⟨rfl,rfl⟩:=sp
    have xp:x%2=0 := by simpa [bit] using G
    have ye:y%2=1 := by omega
    change F y+1=9*F x
    unfold F
    rw [if_pos ye,if_neg (by omega)]
    change y+1=3*x at R
    omega
  · have xp:x%2=1 := by simpa [bit,he,hd,sp] using G
    have ye:y%2=0 := by omega
    rw [step,if_neg he,if_neg hd,if_neg sp]
    change F y+(c+3^(d-1))/2=3^(d-1)*F x
    unfold F
    rw [if_neg (by omega),if_pos xp]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    have E3 : 3^d=3^(d-1)*3 := by
      calc
        3^d=3^((d-1)+1) := congrArg (fun x : Nat => (3:Nat)^x) (by omega)
        _=3^(d-1)*3 := Nat.pow_succ 3 (d-1)
    have odd := powOdd (d-1)
    calc
      2*(y/2+(c+3^(d-1))/2)=y+c+3^(d-1) := by omega
      _=3^d*x+3^(d-1) := by rw [R]
      _=3^(d-1)*(3*x+1) := by rw [E3,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
      _=2*(3^(d-1)*((3*x+1)/2)) := by
        rw [show 2*(3^(d-1)*((3*x+1)/2))=3^(d-1)*(2*((3*x+1)/2)) by ac_rfl,show 2*((3*x+1)/2)=3*x+1 by omega]
#print axioms physical
end RedV45
