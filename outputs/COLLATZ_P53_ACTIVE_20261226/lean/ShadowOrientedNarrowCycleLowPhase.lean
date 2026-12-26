import ShadowOrientedNarrowCycleTransfer
namespace ShadowOrientedNarrowCycleLowPhase
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedHeightLadder (peel4 samePair)
set_option maxHeartbeats 1500000

private theorem scale (h c : Nat) (hh : h≤3) :
    3^(h+3)*c≤92*(2^h*c) := by
  have E : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
  rcases E with rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow,Nat.reduceAdd] <;> omega

/-- In phase 1 the formerly missing coalescence is replaced by one
strictly paid transfer, in addition to the smaller 8z−1 source.
The uniform low-height domain is h≤3. -/
theorem exclude {a h c : Nat} {r : Bool} (hc : 0<c) (hh : h≤3)
    (origin : a+1=9*(2^h*c))
    (phase : (3^(h+3)*c)%4=1)
    (full : ShadowOrientedPrice43NarrowDual.score a r=4*value a r) :
    ¬WMin a r := by
  intro LM
  let z:=2^h*c
  have zp : 0<z := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  change a+1=9*z at origin
  let b:=8*z-1
  have bl : b<a := by unfold b; omega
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
  have C : orbit (Y b) 3=Y a := by
    have E := ShadowOrientedPhase1SameShadow.cycleStep (z:=27*z) (Nat.mul_pos (by decide) zp)
    rw [show 8*(27*z)-7=Y b by rw [YB]; omega,
      show 9*(27*z)-7=Y a by rw [YA]; omega] at E
    exact E
  have Cshift := converges_shift (Y b) 3
  rw [C] at Cshift
  have U1 : U%4=1 := phase
  have U3 : U%3=0 := by
    unfold U
    rw [show h+3=(h+2)+1 by omega,Nat.pow_succ,show 3^(h+2)*3*c=3*(3^(h+2)*c) by ac_rfl]
    simp
  let m:=U/4
  have M : U=4*m+1 := by unfold m; omega
  let i:=(m-2)/3
  have I : m=3*i+2 := by unfold i; omega
  have X0 : U-1=4*X i := by unfold X; omega
  have Y0 : 9*U-1=4*Y i := by unfold Y; omega
  have G := samePair (u:=3*U) (by omega)
  rw [show 3*(3*U)=9*U by omega,Y0] at G
  have LX : Converges (X a) ↔ Converges (X i) := by
    rw [X0] at Aeq
    exact Aeq.symm.trans (peel4 _)
  have LY : Converges (X b) ↔ Converges (Y i) :=
    Beq.symm.trans (G.trans (peel4 _))
  have small : U≤92*z := scale h c hh
  have il : value i r<value a r := by
    cases r
    · change Y i<Y a
      rw [YA]; omega
    · change X i<X a
      rw [XA]; omega
  have bel : value b r<value a r := by
    cases r <;> simp [value,X,Y] <;> omega
  have H1 := upper i r
  have H2 := upper b r
  have P1 : ShadowOrientedPrice43NarrowDual.score i r<ShadowOrientedPrice43NarrowDual.score a r := by omega
  have P2 : ShadowOrientedPrice43NarrowDual.score b r<ShadowOrientedPrice43NarrowDual.score a r := by omega
  cases r
  · exact LM.1.2 (Cshift.mpr (payF LM P2 (LY.mpr (payF LM P1 (LX.mp LM.1.1)))))
  · exact LM.1.2 (LX.mpr (payR LM P1 (LY.mp (payR LM P2 (Cshift.mp LM.1.1)))))
end ShadowOrientedNarrowCycleLowPhase
