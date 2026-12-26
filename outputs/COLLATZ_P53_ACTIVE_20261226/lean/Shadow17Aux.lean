import Shadow17Suffix
namespace Shadow17Aux
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem block (u B : Nat) (hu : 0<u) (hb : B=5∨B=7) :
    orbit (8*u-B) 3=9*u-B := by
  let v := u-1
  have E : u=v+1 := by unfold v;omega
  rcases hb with rfl|rfl
  · have H := meet_sound ⟨3,8⟩ 3 ⟨4,9⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E,show 8*(v+1)-5=3+8*v by omega,show 9*(v+1)-5=4+9*v by omega]
    exact H
  · have H := meet_sound ⟨1,8⟩ 3 ⟨2,9⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [E,show 8*(v+1)-7=1+8*v by omega,show 9*(v+1)-7=2+9*v by omega]
    exact H

theorem cycles (h u B : Nat) (hu : 0<u) (hb : B=5∨B=7) :
    orbit (2^(3*h)*u-B) (3*h)=3^(2*h)*u-B := by
  induction h generalizing u with
  | zero => simp [orbit]
  | succ h ih =>
    rw [show 3*(h+1)=3+3*h by omega,Nat.pow_add, Nat.mul_assoc,orbit_add]
    change orbit (orbit (8*(2^(3*h)*u)-B) 3) (3*h)=3^(2*(h+1))*u-B
    rw [block _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hu) hb]
    rw [show 9*(2^(3*h)*u)=2^(3*h)*(9*u) by ac_rfl,ih _ (by omega)]
    rw [show 2*(h+1)=2*h+2 by omega,Nat.pow_add,Nat.mul_assoc]

theorem end5 (v : Nat) (hv : 3≤v) : orbit (4*v-7) 2=3*v-5 := by
  let t := v-3
  have E : v=3+t := by unfold t;omega
  have H := meet_sound ⟨5,4⟩ 2 ⟨4,3⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at H
  rw [E,show 4*(3+t)-7=5+4*t by omega,show 3*(3+t)-5=4+3*t by omega]
  exact H

theorem end7 (v : Nat) (hv : 3≤v) : orbit (2*v-5) 1=3*v-7 := by
  let t := v-3
  have E : v=3+t := by unfold t;omega
  have H := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at H
  rw [E,show 2*(3+t)-5=1+2*t by omega,show 3*(3+t)-7=2+3*t by omega]
  exact H

def e (L B : Nat) := if L%2=0 then 0 else if B=5 then 2 else 1
def base (L B : Nat) := if L%2=0 then B else if B=5 then 7 else 5
def E (L B d : Nat) := 3*(L/2)+e L B+d

theorem aux (L B d u : Nat) (hb : B=5∨B=7) (hu : 18≤u) :
    orbit (2^(E L B d)*u-base L B) (E L B d-d)=2^d*(3^L*u)-B := by
  let h := L/2
  have Z : 0<2^d*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have V : 18≤2^d*(3^(2*h)*u) := by
    have H := Nat.mul_le_mul_right u (show 1≤(3:Nat)^(2*h) by exact Nat.pow_pos (by decide))
    have K := Nat.mul_le_mul_right (3^(2*h)*u) (show 1≤(2:Nat)^d by exact Nat.pow_pos (by decide))
    simp only [Nat.one_mul] at H K
    omega
  by_cases even : L%2=0
  · have LL : L=2*h := by unfold h;omega
    have EE : E L B d=3*h+d := by simp [E,e,even,h]
    have BB : base L B=B := by simp [base,even]
    rw [EE,BB,show 3*h+d-d=3*h by omega,Nat.pow_add,Nat.mul_assoc,cycles h _ B Z hb,LL]
    congr 1
    ac_rfl
  · have LL : L=2*h+1 := by unfold h;omega
    rcases hb with rfl|rfl
    · have EE : E L 5 d=3*h+2+d := by simp [E,e,even,h]
      have BB : base L 5=7 := by simp [base,even]
      rw [EE,BB,show 3*h+2+d-d=3*h+2 by omega,show 3*h+2+d=3*h+(2+d) by omega,Nat.pow_add,Nat.mul_assoc,orbit_add]
      have Z' : 0<2^(2+d)*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      rw [cycles h _ 7 Z' (by simp)]
      rw [show 3^(2*h)*(2^(2+d)*u)=4*(2^d*(3^(2*h)*u)) by rw [Nat.pow_add];change 3^(2*h)*(4*2^d*u)=_;ac_rfl,
        end5 _ (by omega),LL,Nat.pow_add,Nat.pow_one]
      congr 1
      ac_rfl
    · have EE : E L 7 d=3*h+1+d := by simp [E,e,even,h]
      have BB : base L 7=5 := by simp [base,even]
      rw [EE,BB,show 3*h+1+d-d=3*h+1 by omega,show 3*h+1+d=3*h+(1+d) by omega,Nat.pow_add,Nat.mul_assoc,orbit_add]
      have Z' : 0<2^(1+d)*u := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      rw [cycles h _ 5 Z' (by simp)]
      rw [show 3^(2*h)*(2^(1+d)*u)=2*(2^d*(3^(2*h)*u)) by rw [Nat.pow_add];change 3^(2*h)*(2*2^d*u)=_;ac_rfl,
        end7 _ (by omega),LL,Nat.pow_add,Nat.pow_one]
      congr 1
      ac_rfl

theorem price (q i : Nat) (hq : 80≤q) (hi : i<7) :
    41+E (7*q+i-Shadow17Suffix.p i) (Shadow17Suffix.b i) (Shadow17Suffix.d i)
      ≤11*q+Shadow17Books.A i := by
  have cases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i <;>
    simp only [E,e,Shadow17Suffix.p,Shadow17Suffix.b,Shadow17Suffix.d,Shadow17Books.A] <;> split <;> (try simp only [if_true,if_false,show (7:Nat)≠5 by decide,if_neg]) <;> omega
end Shadow17Aux
