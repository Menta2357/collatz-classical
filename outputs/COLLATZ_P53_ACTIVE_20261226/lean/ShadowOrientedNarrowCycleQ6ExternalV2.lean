import ShadowOrientedNarrowCycleDeepExternal
namespace ShadowOrientedNarrowCycleQ6ExternalV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedPhase1Q8External (physicalEq)
open ShadowOrientedHeightLadder (peel4 samePair)
open ShadowOrientedNarrowCycleExternal (onePayUnder lowerF)
set_option maxHeartbeats 1500000

theorem q8 {o : Nat} {r : Bool} (LM : WMin o r) (t : Nat)
        (budget : 4*(3881+3888*t)<ShadowOrientedPrice43NarrowDual.score o r) :
    Converges (63+64*t) → Converges (575+576*t) := by
  let j1:=71+72*t
  let j2:=63+64*t
  let j3:=127+128*t
  let j4:=143+144*t
  have X1 : X j1=215+216*t := by unfold X j1; omega
  have Y1 : Y j1=1937+1944*t := by unfold Y j1; omega
  have X2 : X j2=191+192*t := by unfold X j2; omega
  have Y2 : Y j2=1721+1728*t := by unfold Y j2; omega
  have X3 : X j3=383+384*t := by unfold X j3; omega
  have Y3 : Y j3=3449+3456*t := by unfold Y j3; omega
  have X4 : X j4=431+432*t := by unfold X j4; omega
  have Y4 : Y j4=3881+3888*t := by unfold Y j4; omega
  have P1 : ShadowOrientedPrice43NarrowDual.score j1 false<ShadowOrientedPrice43NarrowDual.score o r := by
    have H := upper j1 false
    change ShadowOrientedPrice43NarrowDual.score j1 false≤4*Y j1 at H
    rw [Y1] at H
    have G : 4*(1937+1944*t)≤4*(3881+3888*t) := by omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans H G) budget
  have P2 : ShadowOrientedPrice43NarrowDual.score j2 true<ShadowOrientedPrice43NarrowDual.score o r := by
    have H := upper j2 true
    change ShadowOrientedPrice43NarrowDual.score j2 true≤4*X j2 at H
    rw [X2] at H
    have G : 4*(191+192*t)≤4*(3881+3888*t) := by omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans H G) budget
  have P3 : ShadowOrientedPrice43NarrowDual.score j3 true<ShadowOrientedPrice43NarrowDual.score o r := by
    have H := upper j3 true
    change ShadowOrientedPrice43NarrowDual.score j3 true≤4*X j3 at H
    rw [X3] at H
    have G : 4*(383+384*t)≤4*(3881+3888*t) := by omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans H G) budget
  have P4 : ShadowOrientedPrice43NarrowDual.score j4 false<ShadowOrientedPrice43NarrowDual.score o r := by
    have H := upper j4 false
    change ShadowOrientedPrice43NarrowDual.score j4 false≤4*Y j4 at H
    rw [Y4] at H
    exact Nat.lt_of_le_of_lt H budget
  have A := physicalEq ⟨63,64⟩ 3 ⟨215,216⟩ 0 (by decide +kernel) t
  have B := physicalEq ⟨1721,1728⟩ 3 ⟨1937,1944⟩ 0 (by decide +kernel) t
  have C := physicalEq ⟨191,192⟩ 2 ⟨431,432⟩ 0 (by decide +kernel) t
  have D := physicalEq ⟨3449,3456⟩ 3 ⟨3881,3888⟩ 0 (by decide +kernel) t
  have E := physicalEq ⟨383,384⟩ 1 ⟨575,576⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at A B C D E
  rw [←X1] at A
  rw [←Y2,←Y1] at B
  rw [←X2,←X4] at C
  rw [←Y3,←Y4] at D
  rw [←X3] at E
  intro good
  exact E.mp (payR LM P3 (D.mpr (payF LM P4
    (C.mp (payR LM P2 (B.mpr (payF LM P1 (A.mp good))))))))

theorem child {o a d : Nat} {r : Bool} (LM : WMin o r)
    (hd : 0<d) (eq : 3^6*d=4*a+3)
    (budget : 4*(3888*d-7)<ShadowOrientedPrice43NarrowDual.score o r) :
    Converges (X a) → Converges (Y a) := by
  let t:=d-1
  obtain ⟨A,B⟩:=ShadowOrientedTernaryDeepCut.smallPair hd eq
  have E1 : 2^6*d-1=63+64*t := by unfold t; rw [show (2:Nat)^6=64 by decide]; omega
  have E2 : 2^6*(9*d)-1=575+576*t := by unfold t; rw [show (2:Nat)^6=64 by decide]; omega
  rw [E1] at A
  rw [E2] at B
  have P : 4*(3881+3888*t)<ShadowOrientedPrice43NarrowDual.score o r := by unfold t; omega
  intro good
  exact B.mp (q8 LM t P (A.mpr good))

private theorem price6 {z d B : Nat} (zp : 0<z) (E : 729*d=4*(8*z-1)+3)
    (L : 3*(243*z-7)≤B) : 4*(3888*d-7)<B := by
  have H : 15552*d≤688*z := by omega
  omega

/-- The q_b=6 price barrier of the two-source circuit is removed by the
four-source circuit, at the same actual origin score. -/
theorem exclude {a h c : Nat} (hc : 0<c)
    (origin : a+1=9*(2^h*c)) (ternary : (2^h*c)%3=2)
    (phase : (3^(h+3)*c)%4=1 ∨ (3^(h+3)*c)%4=3)
    (payable : ∃ d : Nat, 0<d ∧ 3^6*d=4*(8*(2^h*c)-1)+3) :
    ¬WMin a false := by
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
  have L := lowerF a
  change U%4=1 ∨ U%4=3 at phase
  change z%3=2 at ternary
  have goodB : Converges (X b) := by
    have goodU := Aeq.mpr LM.1.1
    rcases phase with p|p
    · have U3 : U%3=0 := by
        unfold U
        rw [show h+3=(h+2)+1 by omega,Nat.pow_succ,show 3^(h+2)*3*c=3*(3^(h+2)*c) by ac_rfl]
        simp
      let m:=U/4
      have M : U=4*m+1 := by unfold m; omega
      let i:=(m-2)/3
      have I : m=3*i+2 := by unfold i; omega
      have Q : 3^(h+2)*c=4*i+3 := by
        have E : U=3*(3^(h+2)*c) := by unfold U; rw [show h+3=(h+2)+1 by omega,Nat.pow_succ]; ac_rfl
        omega
      have X0 : U-1=4*X i := by unfold X; omega
      have Y0 : 9*U-1=4*Y i := by unfold Y; omega
      have G := samePair (u:=3*U) (by omega)
      rw [show 3*(3*U)=9*U by omega,Y0] at G
      have W : 2^(h+2)*c=4*z := by unfold z; rw [Nat.pow_add,show (2:Nat)^2=4 by decide]; ac_rfl
      have P : (2^(h+2)*c)%3=2 := by rw [W]; omega
      have Bprice : 4*(8*(2^(h+2)*c)-2)<ShadowOrientedPrice43NarrowDual.score a false := by
        rw [W]; omega
      rw [X0] at goodU
      have goodI := (peel4 _).mp goodU
      have goodY := onePayUnder LM (show 1≤h+2 by omega) hc Q P Bprice goodI
      exact Beq.mp (G.mpr ((peel4 _).mpr goodY))
    · exact Beq.mp ((samePair (u:=U) p).mp goodU)
  obtain ⟨d,hd,E⟩:=payable
  change 3^6*d=4*b+3 at E
  rw [show (3:Nat)^6=729 by decide] at E
  have L0 : 3*(243*z-7)≤ShadowOrientedPrice43NarrowDual.score a false := by rw [←YA]; exact L
  have lt : 4*(3888*d-7)<ShadowOrientedPrice43NarrowDual.score a false := price6 zp E L0
  have goodYB:=child LM hd (by rw [show (3:Nat)^6=729 by decide]; exact E) lt goodB
  exact LM.1.2 (Cshift.mpr goodYB)
end ShadowOrientedNarrowCycleQ6ExternalV2
