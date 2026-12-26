import ShadowOrientedNarrowQ0Cycle
namespace ShadowOrientedNarrowCycleTransfer
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- Two physical coalescences, independent of weights and height.
A change from 9z−1 to 8z−1 shrinks the two bad-arm candidates. -/
theorem coalesce {a h c : Nat} (hc : 0<c)
    (origin : a+1=9*(2^h*c))
    (phase : (3^(h+3)*c)%4=3) :
    ∃ b : Nat, b<a ∧ (Converges (X a) ↔ Converges (X b)) ∧
      (Converges (Y a) ↔ Converges (Y b)) := by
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
  have G := ShadowOrientedHeightLadder.samePair (u:=U) phase
  have C : orbit (Y b) 3=Y a := by
    have E := ShadowOrientedPhase1SameShadow.cycleStep (z:=27*z) (Nat.mul_pos (by decide) zp)
    rw [show 8*(27*z)-7=Y b by rw [YB]; omega,
      show 9*(27*z)-7=Y a by rw [YA]; omega] at E
    exact E
  have Cshift := converges_shift (Y b) 3
  rw [C] at Cshift
  exact ⟨b,bl,Aeq.symm.trans (G.trans Beq),Cshift⟩

/-- Same general contraction pays in either orientation whenever the origin
has the full coefficient 4. No special low/high bound on h. -/
theorem excludeFullPrice {a h c : Nat} {r : Bool} (hc : 0<c)
    (origin : a+1=9*(2^h*c))
    (phase : (3^(h+3)*c)%4=3)
    (full : ShadowOrientedPrice43NarrowDual.score a r=4*value a r) :
    ¬WMin a r := by
  intro LM
  obtain ⟨b,bl,L,R⟩ := coalesce hc origin phase
  have H := upper b r
  have lt : value b r<value a r := by
    cases r <;> simp [value,X,Y] <;> omega
  have price : ShadowOrientedPrice43NarrowDual.score b r<ShadowOrientedPrice43NarrowDual.score a r := by omega
  cases r
  · exact LM.1.2 (R.mpr (payF LM price (L.mp LM.1.1)))
  · exact LM.1.2 (L.mpr (payR LM price (R.mp LM.1.1)))
end ShadowOrientedNarrowCycleTransfer
