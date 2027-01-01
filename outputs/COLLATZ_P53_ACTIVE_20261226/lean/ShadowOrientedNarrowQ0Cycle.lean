import ShadowOrientedNarrowResidualV2
namespace ShadowOrientedNarrowQ0Cycle
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

private theorem residue9 (z t : Nat) (zp : 0<z) (E : z=8192*t) : (9*z-1)%8192=8191 := by omega
private theorem residue8 (z t : Nat) (zp : 0<z) (E : z=8192*t) : (8*z-1)%8192=8191 := by omega
private theorem ternary8 (z : Nat) (zp : 0<z) (h : z%3≠2) : (8*z-1)%3≠0 := by omega

/-- Change the source of a discounted q=0 forward discrepancy from 9z−1
to 8z−1. The bad arms meet via one physical negative-shadow cycle;
the known arms meet after their exact positive ternary phase.
The source is strictly less costly under the SAME narrow order. -/
theorem exclude {a h c : Nat} (hh : 13≤h) (hc : 0<c)
    (origin : a+1=9*(2^h*c))
    (phase : (3^(h+3)*c)%4=3)
    (ternary : (2^h*c)%3≠2) : ¬WMin a false := by
  intro LM
  let z:=2^h*c
  have zp : 0<z := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  change a+1=9*z at origin
  change z%3≠2 at ternary
  let b:=8*z-1
  have A0 : a=9*z-1 := by clear ternary phase; omega
  have Z : z=8192*(2^(h-13)*c) := by
    unfold z
    have H : 2^h=8192*2^(h-13) := by
      calc
        _ = 2^(13+(h-13)) := congrArg (fun x : Nat => 2^x) (by omega)
        _ = _ := by rw [Nat.pow_add,show (2:Nat)^13=8192 by decide]
    rw [H,Nat.mul_assoc]
  have Ares : a%8192=8191 := by rw [A0]; exact residue9 z _ zp Z
  have Bres : b%8192=8191 := residue8 z _ zp Z
  have A3 : a%3≠0 := by clear Ares Bres Z ternary phase; omega
  have B3 : b%3≠0 := ternary8 z zp ternary
  have SA : ShadowOrientedPrice43NarrowDual.score a false=3*Y a := by
    simp [ShadowOrientedPrice43NarrowDual.score,Ares,A3]
  have SB : ShadowOrientedPrice43NarrowDual.score b false=3*Y b := by
    simp [ShadowOrientedPrice43NarrowDual.score,Bres,B3]
  clear Ares Bres A3 B3 Z ternary
  have bl : b<a := by unfold b; omega
  have price : ShadowOrientedPrice43NarrowDual.score b false<ShadowOrientedPrice43NarrowDual.score a false := by
    rw [SA,SB]; unfold Y; omega
  have XA : X a=27*z-1 := by unfold X; omega
  have XB : X b=24*z-1 := by unfold X b; omega
  have YA : Y a=243*z-7 := by unfold Y; omega
  have YB : Y b=216*z-7 := by unfold Y b; omega
  let U:=3^(h+3)*c
  have XA' : X a=2^h*(27*c)-1 := by
    rw [XA]; unfold z; rw [show 27*(2^h*c)=2^h*(27*c) by ac_rfl]
  have XB' : X b=2^(h+3)*(3*c)-1 := by
    rw [XB]; unfold z; rw [Nat.pow_add,show (2:Nat)^3=8 by decide,show (24:Nat)=8*3 by decide]; ac_rfl
  have A := (Base0Direct27.oddPrefix h (27*c) (by omega)).1
  have B := (Base0Direct27.oddPrefix (h+3) (3*c) (by omega)).1
  rw [←XA',show 3^h*(27*c)=U by unfold U; rw [Nat.pow_add,show (3:Nat)^3=27 by decide,Nat.mul_assoc]] at A
  rw [←XB',show 3^(h+3)*(3*c)=3*U by unfold U; ac_rfl] at B
  have Aeq := converges_shift (X a) h
  have Beq := converges_shift (X b) (h+3)
  rw [A] at Aeq
  rw [B] at Beq
  have G := ShadowOrientedHeightLadder.samePair (u:=U) phase
  have goodB := Beq.mp (G.mp (Aeq.mpr LM.1.1))
  have C : orbit (Y b) 3=Y a := by
    have E := ShadowOrientedPhase1SameShadow.cycleStep (z:=27*z) (Nat.mul_pos (by decide) zp)
    rw [show 8*(27*z)-7=Y b by rw [YB]; omega,
      show 9*(27*z)-7=Y a by rw [YA]; omega] at E
    exact E
  have Cshift := converges_shift (Y b) 3
  rw [C] at Cshift
  exact LM.1.2 (Cshift.mpr (payF LM price goodB))
end ShadowOrientedNarrowQ0Cycle
