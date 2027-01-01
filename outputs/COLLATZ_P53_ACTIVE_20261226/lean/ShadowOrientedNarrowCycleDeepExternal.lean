import ShadowOrientedNarrowCycleExternal
namespace ShadowOrientedNarrowCycleDeepExternal
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedHeightLadder (peel4 samePair)
open ShadowOrientedNarrowCycleExternal (onePayUnder lowerF)
set_option maxHeartbeats 1500000

theorem deepUnder {o : Nat} {r : Bool} (LM : WMin o r)
    {a q c : Nat} (hc : 0<c) (eq : 3^q*c=4*a+3)
    (q6 : 6≤q)
    (budget : 4*(4374*(2^(q-6)*c)-7)<ShadowOrientedPrice43NarrowDual.score o r) :
    Converges (X a) → Converges (Y a) := by
  let k := 2^(q-6)*c
  have kp : 0<k := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  let t := k-1
  have K : k=1+t := by unfold t; omega
  have W : 2^q*c=64*k := by
    unfold k
    have E : 2^q=2^6*2^(q-6) := by
      calc
        _ = 2^(6+(q-6)) := congrArg (fun z : Nat => 2^z) (by omega)
        _ = _ := Nat.pow_add 2 6 (q-6)
    rw [E,show (2:Nat)^6=64 by decide,Nat.mul_assoc]
  obtain ⟨S1,S2,S3⟩ := ShadowOrientedTernaryDeepCutOpt.shortCut t
  obtain ⟨L,R⟩ := ShadowOrientedTernaryDeepCut.smallPair hc eq
  have P1 : 2^q*c-1=63+64*t := by omega
  have P2 : 2^q*(9*c)-1=575+576*t := by
    rw [show 2^q*(9*c)=9*(2^q*c) by ac_rfl,W]
    omega
  rw [P1] at L
  rw [P2] at R
  have H1 := upper (161+162*t) false
  change ShadowOrientedPrice43NarrowDual.score (161+162*t) false≤4*Y (161+162*t) at H1
  have H2 := upper (127+128*t) true
  change ShadowOrientedPrice43NarrowDual.score (127+128*t) true≤4*X (127+128*t) at H2
  change 4*(4374*k-7)<ShadowOrientedPrice43NarrowDual.score o r at budget
  have Y1 : ShadowOrientedPrice43NarrowDual.score (161+162*t) false<ShadowOrientedPrice43NarrowDual.score o r := by
    unfold Y at H1; omega
  have X2 : ShadowOrientedPrice43NarrowDual.score (127+128*t) true<ShadowOrientedPrice43NarrowDual.score o r := by
    unfold X at H2; omega
  intro good
  have C1 := S1.mp (L.mpr good)
  have C2 := payF LM Y1 C1
  have C3 := payR LM X2 (S3.mpr C2)
  exact R.mp (S2.mpr C3)

/-- High q_b now pays even in the previously excluded ternary phase. -/
theorem exclude {a h c : Nat} (hc : 0<c)
    (origin : a+1=9*(2^h*c)) (ternary : (2^h*c)%3=2)
    (phase : (3^(h+3)*c)%4=1 ∨ (3^(h+3)*c)%4=3)
    (payable : ∃ q d : Nat, 7≤q ∧ 0<d ∧ 3^q*d=4*(8*(2^h*c)-1)+3) :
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
  obtain ⟨q,d,hq,hd,E⟩:=payable
  change 3^q*d=4*b+3 at E
  have H := Nat.mul_le_mul_right d
    (ShadowOrientedTernaryDeepCutSharp.scaledMargin (q:=q) (b:=7) (A:=17496) (B:=81) hq (by decide) (by decide))
  rw [Nat.mul_assoc (4*17496),Nat.mul_assoc 81,E] at H
  have lt : 4*(4374*(2^(q-6)*d)-7)<ShadowOrientedPrice43NarrowDual.score a false := by
    unfold b at H; omega
  have goodYB:=deepUnder LM hd E (by omega) lt goodB
  exact LM.1.2 (Cshift.mpr goodYB)
end ShadowOrientedNarrowCycleDeepExternal
