import ShadowBurdaDyadicGapMinus10Tail
namespace ShadowBurdaDyadicGapMinus10FreshV3
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (Fresh)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem table : ShadowBurdaDyadicOddPort.rows.all
    (fun f => decide (let d:=Nat.gcd f.root.d 256
      171%d ≠ f.root.a%d))=true := by decide +kernel
theorem fresh (w h b : Nat) (hh : 2≤h) (E : 3*w+2=4^h*b) :
    Fresh (32*w+23) := by
  have P : 4^h=16*4^(h-2) := by
    calc
      4^h=4^(2+(h-2)) := by congr 1; omega
      _=16*4^(h-2) := by rw [Nat.pow_add]
  rw [P,Nat.mul_assoc] at E
  have W : w%16=10 := by omega
  have A : 16*w+11=171+256*(w/16) := by omega
  intro f fm s eq
  have H := of_decide_eq_true (List.all_eq_true.mp table f fm)
  let d:=Nat.gcd f.root.d 256
  change 171%d≠f.root.a%d at H
  have D := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right f.root.d 256)
  have D' := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left f.root.d 256)
  change 256%d=0 at D
  change f.root.d%d=0 at D'
  have B : 16*w+11=f.root.a+f.root.d*s := by
    simp only [Prog.at] at eq
    omega
  have L : (171+256*(w/16))%d=171%d := by
    rw [Nat.add_mod,Nat.mul_mod,D]; simp
  have R : (f.root.a+f.root.d*s)%d=f.root.a%d := by
    rw [Nat.add_mod,Nat.mul_mod,D']; simp
  rw [←A,B,R] at L
  exact H L.symm
end ShadowBurdaDyadicGapMinus10FreshV3
