import ShadowOrientedNegativeTailFifteenR
import ShadowOrientedRegionEntryV2
namespace ShadowOrientedNegativeCycleRegionV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowOrientedRegionEntryV2 (price priceAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Row where
  r : Nat
  rev : Bool
  e : Nat
  k : Nat
  l : Nat
  b : Nat
  z : Nat

def D (s : Row) : Nat := 8192*3^s.e
def root (s : Row) : Prog := ⟨D s-s.r,D s⟩
def terminal (s : Row) : Prog := ⟨s.z-s.b,s.z⟩
def valid (s : Row) : Bool :=
  decide (0<s.r ∧ s.r≤D s ∧ (D s)%8192=0 ∧ (D s)%3=0 ∧
    0<(terminal s).a ∧ 68*((terminal s).a+1)≤(price (root s) s.rev).a ∧
    68*(terminal s).d≤(price (root s) s.rev).d) &&
    meet (badArm (root s) s.rev) s.k (terminal s) s.l

theorem excludeBase (s : Row) (ok : valid s=true) (t : Nat) :
    ¬WMin ((root s).at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok.1 with ⟨rp,rh,h8,h3,tp,p0,p1⟩
  have P := priceAt (root s) s.rev t h8 h3
  have B : 68*((terminal s).at t+1)≤ShadowOrientedPrice43NarrowDual.score ((root s).at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have pos : 0<(terminal s).at t := by unfold Prog.at; omega
  have C:=ShadowOrientedRegion68V2.region LM pos B
  have E:=meet_sound (badArm (root s) s.rev) s.k (terminal s) s.l ok.2 t
  have F:Converges (orbit ((terminal s).at t) s.l) := (converges_shift ((terminal s).at t) s.l).mpr C
  rw [←E] at F
  have U:Converges ((badArm (root s) s.rev).at t) := (converges_shift _ _).mp F
  rw [badValue] at U
  cases R : s.rev <;> simp [R,value] at U LM <;> exact LM.1.2 U

theorem exclude (s : Row) (ok : valid s=true) {h c : Nat} (hh : 13≤h) (hc : 0<c)
    (div : c%(3^s.e)=0) : ¬WMin (2^h*c-s.r) s.rev := by
  have OK:=ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have rh := ok.1.2.1
  let w:=2^(h-13)*(c/3^s.e)
  have cp : 0<c/3^s.e := by
    have H := Nat.mod_add_div c (3^s.e)
    rw [div,Nat.zero_add] at H
    by_cases E:c/3^s.e=0
    · rw [E,Nat.mul_zero] at H; omega
    · exact Nat.pos_of_ne_zero E
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have E : c=3^s.e*(c/3^s.e) := by
    have H := Nat.mod_add_div c (3^s.e)
    rw [div,Nat.zero_add] at H
    exact H.symm
  have G : 2^h*c=D s*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 2^(13+(h-13))*(3^s.e*(c/3^s.e)) := congrArg (fun z : Nat => 2^(13+(h-13))*z) E
      _ = _ := by unfold D w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide]; ac_rfl
  have V : D s*w-s.r=(root s).at (w-1) := by
    unfold root Prog.at
    have T : D s*w=D s+D s*(w-1) := by
      calc
        _ = D s*(1+(w-1)) := congrArg (fun x : Nat => D s*x) (by omega)
        _ = _ := by rw [Nat.mul_add,Nat.mul_one]
    change D s*w-s.r=D s-s.r+D s*(w-1)
    rw [T]; omega
  rw [G,V]
  exact excludeBase s OK (w-1)

def r1 : Row := ⟨1,true,6,0,7,1,1048576⟩
def r2 : Row := ⟨2,true,3,2,4,1,32768⟩
theorem ok1 : valid r1=true := by decide +kernel
theorem ok2 : valid r2=true := by decide +kernel
theorem one {h c : Nat} (hh : 13≤h) (hc : 0<c) (div : c%729=0) :
    ¬WMin (2^h*c-1) true := exclude r1 ok1 hh hc div
theorem two {h c : Nat} (hh : 13≤h) (hc : 0<c) (div : c%27=0) :
    ¬WMin (2^h*c-2) true := exclude r2 ok2 hh hc div
end ShadowOrientedNegativeCycleRegionV2
