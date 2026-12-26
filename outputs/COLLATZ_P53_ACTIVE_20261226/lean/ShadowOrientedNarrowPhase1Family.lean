import ShadowOrientedNarrowSameShadow
namespace ShadowOrientedNarrowPhase1Family
open ShadowOrientedMinimum ShadowOrientedHeightLadder CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000

/-- All three phase-1 rungs are paid at the dual minimum's real
price when the last shadow reaches the exact V≡23 mod32 guard.
No upper bound on k; this is a family, not universal coverage. -/
theorem exclude {a n k c : Nat} (hk : 6≤k) (hc : 0<c)
    (height : n+11=3*k+3)
    (high : 3*X a+1=2^(n+11)*c)
    (phase : (3^(n+6)*c)%4=1)
    (Vphase : (27*9^k*c)%32=23) : ¬WMin a false := by
  intro LM
  obtain ⟨b,bl,low⟩ := lowerExists hc high
  have B := ShadowOriented17Reduce.reduction (a:=b) (n:=n) hc low
  have A := ShadowOriented17Reduce.reduction (a:=a) (n:=n+6) hc (by
    rw [show n+6+5=n+11 by omega]; exact high)
  let u:=3^(n+6)*c
  let W:=2^(n+5)*c
  have W0 : W=9*b+7 := by unfold W; rw [←low]; unfold X; omega
  have WH : 2^(n+11)*c=64*W := by
    unfold W
    rw [show n+11=n+5+6 by omega,Nat.pow_add,show (2:Nat)^6=64 by decide]
    ac_rfl
  have Ya : Y a+1=192*W := by rw [WH] at high; unfold X at high; unfold Y; omega
  have budget : ShadowOrientedPrice43NarrowDual.score a false=4*Y a := highForwardScore high
  have u3 : u%3=0 := by
    unfold u
    rw [show n+6=n+5+1 by omega,Nat.pow_succ,show 3^(n+5)*3*c=3*(3^(n+5)*c) by ac_rfl]
    omega
  have U1 : u%4=1 := phase
  let m:=u/4
  have M : u=4*m+1 := by unfold m; omega
  let j:=(m-2)/3
  have J : m=3*j+2 := by unfold j; omega
  have U : u=3*(4*j+3) := by omega
  let j1:=next j
  let j2:=next j1
  have Q1 : 3^(n+5)*c=4*j+3 := by
    unfold u at U
    rw [show n+6=n+5+1 by omega,Nat.pow_succ,show 3^(n+5)*3*c=3*(3^(n+5)*c) by ac_rfl] at U
    omega
  have Q2 : 3^(n+7)*c=4*j1+3 := by
    rw [show n+7=n+5+2 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      show 3^(n+5)*9*c=9*(3^(n+5)*c) by ac_rfl,Q1]
    unfold j1 next; omega
  have Q3 : 3^(3*k+1)*c=4*j2+3 := by
    rw [show 3*k+1=n+7+2 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      show 3^(n+7)*9*c=9*(3^(n+7)*c) by ac_rfl,Q2]
    unfold j2 next; omega
  have P1 : W=64*(2^(n+5-6)*c) := by
    unfold W
    have E : 2^(n+5)=64*2^(n+5-6) := by
      calc
        _ = 2^(6+(n+5-6)) := congrArg (fun z : Nat => 2^z) (by omega)
        _ = _ := by rw [Nat.pow_add,show (2:Nat)^6=64 by decide]
    rw [E,Nat.mul_assoc]
  have P2 : 4*W=64*(2^(n+7-6)*c) := by
    unfold W
    rw [show n+7-6=n+1 by omega,
      show n+5=4+(n+1) by omega,Nat.pow_add,show (2:Nat)^4=16 by decide,Nat.mul_assoc]
    rw [←Nat.mul_assoc 4 16]
  have P3 : 2^(3*k+1)*c=16*W := by
    unfold W
    rw [show 3*k+1=4+(n+5) by omega,Nat.pow_add,show (2:Nat)^4=16 by decide,Nat.mul_assoc]
  have F1 : 3*(3888*(2^(n+5-6)*c)-7)<ShadowOrientedPrice43NarrowDual.score a false := by rw [budget]; omega
  have F2 : 3*(3888*(2^(n+7-6)*c)-7)<ShadowOrientedPrice43NarrowDual.score a false := by rw [budget]; omega
  have F3 : 4*(12*(2^(3*k+1)*c)-1)≤ShadowOrientedPrice43NarrowDual.score a false := by rw [P3,budget]; omega
  have CXa := converges_shift (X a) (n+6+5)
  rw [A.1] at CXa
  have CXb := converges_shift (X b) (n+5)
  rw [B.1] at CXb
  have Bgood : Converges (X b) := CXb.mp (CXa.mpr LM.1.1)
  have BY : ShadowOrientedPrice43NarrowDual.score b false<ShadowOrientedPrice43NarrowDual.score a false := by
    have H := ShadowOrientedPrice43NarrowDual.upper b false
    change ShadowOrientedPrice43NarrowDual.score b false≤4*Y b at H
    rw [budget]; unfold Y at H ⊢; omega
  have YB := payF LM BY Bgood
  have CYb := converges_shift (Y b) (n+5)
  rw [B.2] at CYb
  have G0 : Converges (u-1) := CYb.mpr YB
  have PL : u-1=4*X j := by unfold X; omega
  rw [PL] at G0
  have Jgood : Converges (X j) := (peel4 _).mp G0
  have JY := ShadowOrientedNarrowQ8External.child LM (show 15≤n+5 by omega) hc Q1 F1 Jgood
  have J1good : Converges (X j1) := by unfold j1; rw [nextX]; exact JY
  have J1Y := ShadowOrientedNarrowQ8External.child LM (show 15≤n+7 by omega) hc Q2 F2 J1good
  have J2good : Converges (X j2) := by unfold j2; rw [nextX]; exact J1Y
  obtain ⟨S1,S2⟩ := ShadowOrientedTernaryDeepCut.smallPair hc Q3
  rw [show 2^(3*k+1)*(9*c)=9*(2^(3*k+1)*c) by ac_rfl] at S2
  have T : (8^k*c)%3=2 := by
    have H : 2^(n+11)*c=8*(8^k*c) := by
      rw [height,show 3*k+3=3+3*k by omega,Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by decide,Nat.mul_assoc]
    rw [H] at high
    omega
  have good := S2.mp (ShadowOrientedNarrowSameShadow.cut LM (show 5≤k by omega) hc T Vphase F3 (S1.mpr J2good))
  have Hpow : 3^(n+12)*c=729*u := by
    unfold u
    rw [show n+12=n+6+6 by omega,Nat.pow_add,show (3:Nat)^6=729 by decide]
    ac_rfl
  have PR : 729*u-1=4*Y j2 := by unfold j2 j1 next Y; omega
  have CY := converges_shift (Y a) (n+6+5)
  rw [A.2,show n+6+6=n+12 by omega,Hpow,PR] at CY
  exact LM.1.2 (CY.mp ((peel4 _).mpr good))
end ShadowOrientedNarrowPhase1Family
