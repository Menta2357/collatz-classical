import ShadowOrientedDualQ8External
import ShadowOrientedPhase1SameShadow
namespace ShadowOrientedDualSameShadow
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedPrice43DualDiscount
open ShadowOrientedPhase1Q8External (physicalEq)
set_option maxHeartbeats 1500000

open ShadowOrientedPhase1SameShadow (cycle)

/-- Same negative three-cycle, adaptive shared cut. The two paid sources
are priced against the real origin. The guard V≡23 mod32 is sufficient,
but no universal same-shadow coalescence is asserted. -/
theorem cut {o k c : Nat} {r : Bool} (LM : WMin o r) (hk : 5≤k) (hc : 0<c)
    (phase : (27*9^k*c)%32=23)
    (budget : 4*(12*(2^(3*k+1)*c)-1)≤ShadowOrientedPrice43DualDiscount.score o r) :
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
  have Z : z=32768*(8^(k-5)*c) := by
    unfold z
    have E : 8^k=32768*8^(k-5) := by
      calc
        _ = 8^(5+(k-5)) := congrArg (fun x : Nat => 8^x) (by omega)
        _ = _ := by rw [Nat.pow_add,show (8:Nat)^5=32768 by decide]
    rw [E,Nat.mul_assoc]
  have discount : j1%8192=8191 := by unfold j1; omega
  have price1 : ShadowOrientedPrice43DualDiscount.score j1 false<ShadowOrientedPrice43DualDiscount.score o r := by
    have H : ShadowOrientedPrice43DualDiscount.score j1 false=3*(27*z-7) := by
      simp [ShadowOrientedPrice43DualDiscount.score,discount,Y1]
    rw [H]; omega
  have price2 : ShadowOrientedPrice43DualDiscount.score j2 true<ShadowOrientedPrice43DualDiscount.score o r := by
    have H := ShadowOrientedPrice43DualDiscount.upper j2 true
    change ShadowOrientedPrice43DualDiscount.score j2 true≤4*X j2 at H
    rw [X2] at H; omega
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
end ShadowOrientedDualSameShadow
