import ShadowOrientedPhase1Q8External
namespace ShadowOrientedPhase1SameShadow
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedPrice43Selective
open ShadowOrientedPhase1Q8External (physicalEq)
set_option maxHeartbeats 1500000

theorem cycleStep {z : Nat} (hz : 0<z) : orbit (8*z-7) 3=9*z-7 := by
  let t:=z-1
  have E := meet_sound ⟨1,8⟩ 3 ⟨2,9⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at E
  have A : 8*z-7=1+8*t := by unfold t; omega
  have B : 9*z-7=2+9*t := by unfold t; omega
  rw [A,B,E]
  rfl

theorem cycle {c : Nat} (hc : 0<c) (k : Nat) :
    orbit (8^k*c-7) (3*k)=9^k*c-7 := by
  induction k generalizing c with
  | zero => simp [orbit]
  | succ k ih =>
    have Z : 0<8^k*c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
    have P : 8^(k+1)*c=8*(8^k*c) := by rw [Nat.pow_succ]; ac_rfl
    have Q : 9*(8^k*c)=8^k*(9*c) := by ac_rfl
    rw [P,show 3*(k+1)=3+3*k by omega,orbit_add,cycleStep Z,Q,ih (Nat.mul_pos (by decide) hc),Nat.pow_succ,Nat.mul_assoc]

/-- Same negative three-cycle, adaptive shared cut. The two paid sources
are priced against the real origin. The guard V≡23 mod32 is sufficient,
but no universal same-shadow coalescence is asserted. -/
theorem cut {o k c : Nat} {r : Bool} (LM : WMin o r) (hk : 2≤k) (hc : 0<c)
    (phase : (27*9^k*c)%32=23)
    (budget : 4*(12*(2^(3*k+1)*c)-1)≤ShadowOrientedPrice43Selective.score o r) :
    Converges (2^(3*k+1)*c-1) → Converges (9*(2^(3*k+1)*c)-1) := by
  let z:=8^k*c
  have zp : 0<z:=Nat.mul_pos (Nat.pow_pos (by decide)) hc
  have W : 2^(3*k+1)*c=2*z := by
    unfold z
    rw [Nat.pow_succ,Nat.pow_mul,show (2:Nat)^3=8 by decide]; ac_rfl
  rw [W] at budget ⊢
  let t:=z-1
  have T : z=1+t := by unfold t; omega
  let j1:=z-1
  let j2:=4*z-1
  have X1 : X j1=3*z-1 := by unfold j1 X; omega
  have Y1 : Y j1=27*z-7 := by unfold j1 Y; omega
  have X2 : X j2=12*z-1 := by unfold j2 X; omega
  have Y2 : Y j2=108*z-7 := by unfold j2 Y; omega
  have D4 : z%4=0 := by
    unfold z
    rw [show k=2+(k-2) by omega,Nat.pow_add,show (8:Nat)^2=64 by decide,Nat.mul_assoc]
    have K : 4∣64*(8^(k-2)*c) := Nat.dvd_mul_right_of_dvd (by decide) _
    exact Nat.mod_eq_zero_of_dvd K
  have low : (9*j1+7)%2048≠0 := by unfold j1; omega
  have price1 : ShadowOrientedPrice43Selective.score j1 false<ShadowOrientedPrice43Selective.score o r := by
    have L : ShadowOrientedPrice43Selective.score j1 false=3*(27*z-7) := by
      simp [ShadowOrientedPrice43Selective.score,low,Y1]
    rw [L]; omega
  have price2 : ShadowOrientedPrice43Selective.score j2 true<ShadowOrientedPrice43Selective.score o r := by
    change 3*X j2<_
    rw [X2]; omega
  have A := physicalEq ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) t
  have B := physicalEq ⟨11,12⟩ 1 ⟨17,18⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at A B
  rw [show 1+2*t=2*z-1 by omega,show 2+3*t=X j1 by rw [X1]; omega] at A
  rw [show 11+12*t=X j2 by rw [X2]; omega,show 17+18*t=9*(2*z)-1 by omega] at B
  have CY1 := converges_shift (Y j1) (3*k)
  have CY2 := converges_shift (Y j2) (3*k)
  let V:=27*9^k*c
  have E1 : Y j1=8^k*(27*c)-7 := by rw [Y1]; unfold z; rw [show 27*(8^k*c)=8^k*(27*c) by ac_rfl]
  have E2 : Y j2=8^k*(108*c)-7 := by rw [Y2]; unfold z; rw [show 108*(8^k*c)=8^k*(108*c) by ac_rfl]
  rw [E1,cycle (Nat.mul_pos (by decide) hc),show 9^k*(27*c)=V by unfold V; ac_rfl] at CY1
  rw [E2,cycle (Nat.mul_pos (by decide) hc),show 9^k*(108*c)=4*V by unfold V; rw [show (108:Nat)=4*27 by decide]; ac_rfl] at CY2
  rw [←E1] at CY1
  rw [←E2] at CY2
  let s:=V/32
  have V0 : V=23+32*s := by unfold V s; omega
  have C := physicalEq ⟨16,32⟩ 5 ⟨85,128⟩ 7 (by decide +kernel) s
  dsimp only [Prog.at] at C
  rw [show 16+32*s=V-7 by omega,show 85+128*s=4*V-7 by omega] at C
  intro good
  exact B.mp (payR LM price2 (CY2.mp (C.mp (CY1.mpr (payF LM price1 (A.mp good))))))
end ShadowOrientedPhase1SameShadow
