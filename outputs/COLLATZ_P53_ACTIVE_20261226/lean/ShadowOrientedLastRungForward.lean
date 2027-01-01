import ShadowOrientedTernaryExternalPrice
namespace ShadowOrientedLastRungForward
open ShadowOrientedMinimum ShadowOrientedHeightLadder CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- At the phase-3 lower endpoint, the first two rungs can be paid by
the original forward minimum. The last rung is a real discrepancy,
not necessarily minimal. -/
theorem last {a n c : Nat} (LM : Minimal a false) (hc : 0<c)
    (high : 3*X a+1=2^(n+11)*c)
    (phase : (3^(n+6)*c)%4=3) :
    ∃ i, 3^(n+10)*c=4*i+3 ∧ Bad i false := by
  obtain ⟨b,bl,low⟩ := lowerExists hc high
  have B := ShadowOriented17Reduce.reduction (a:=b) (n:=n) hc low
  have A := ShadowOriented17Reduce.reduction (a:=a) (n:=n+6) hc (by
    rw [show n+6+5=n+11 by omega]; exact high)
  let u := 3^(n+6)*c
  let W := 2^(n+5)*c
  have ul : u%4=3 := phase
  have W0 : W=9*b+7 := by unfold W; rw [←low]; unfold X; omega
  have WH : 2^(n+11)*c=64*W := by
    unfold W
    rw [show n+11=n+5+6 by omega,Nat.pow_add,show (2:Nat)^6=64 by decide]
    ac_rfl
  have Ya : Y a+1=192*W := by rw [WH] at high; unfold X at high; unfold Y; omega
  have u3 : u%3=0 := by
    unfold u
    rw [show n+6=(n+5)+1 by omega,Nat.pow_succ,show 3^(n+5)*3*c=3*(3^(n+5)*c) by ac_rfl]
    omega
  let m := 3*u/4
  have M : 3*u=4*m+1 := by unfold m; omega
  let j := (m-2)/3
  have J : m=3*j+2 := by unfold j; omega
  have U : u=4*j+3 := by omega
  let j1 := next j
  let j2 := next j1
  have Q1 : 3^(n+6)*c=4*j+3 := U
  have Q2 : 3^(n+8)*c=4*j1+3 := by
    rw [show n+8=n+6+2 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      show 3^(n+6)*9*c=9*u by unfold u; ac_rfl,U]
    unfold j1 next; omega
  have Q3 : 3^(n+10)*c=4*j2+3 := by
    rw [show n+10=n+8+2 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      show 3^(n+8)*9*c=9*(3^(n+8)*c) by ac_rfl,Q2]
    unfold j2 next; omega
  have P1 : 2^(n+6)*c=2*W := by
    unfold W
    rw [show n+6=n+5+1 by omega,Nat.pow_add,show (2:Nat)^1=2 by decide]
    ac_rfl
  have P2 : 2^(n+8)*c=8*W := by
    unfold W
    rw [show n+8=n+5+3 by omega,Nat.pow_add,show (2:Nat)^3=8 by decide]
    ac_rfl
  have E1 : (2^(n+6)*c)%3=2 := by rw [P1]; omega
  have E2 : (2^(n+8)*c)%3=2 := by rw [P2]; omega
  have F1 : 8*(2^(n+6)*c)-2<value a false := by rw [P1]; unfold value; simp only [Bool.false_eq_true,if_false]; omega
  have F2 : 8*(2^(n+8)*c)-2<value a false := by rw [P2]; unfold value; simp only [Bool.false_eq_true,if_false]; omega
  have CXa := converges_shift (X a) (n+6+5)
  rw [A.1] at CXa
  have CXb := converges_shift (X b) (n+5)
  rw [B.1] at CXb
  have Bgood : Converges (X b) := CXb.mp (CXa.mpr LM.1.1)
  have BY : Y b<value a false := by unfold value Y; simp only [Bool.false_eq_true,if_false]; omega
  have YB := payForward LM BY Bgood
  have CYb := converges_shift (Y b) (n+5)
  rw [B.2] at CYb
  have G0 : Converges (u-1) := CYb.mpr YB
  have L0 := samePair ul
  have PL : 3*u-1=4*X j := by unfold X; omega
  rw [PL] at L0
  have Jgood : Converges (X j) := (peel4 _).mp (L0.mp G0)
  have JY := ShadowOrientedTernaryExternalPrice.forward LM (show 1≤n+6 by omega) hc Q1 E1 F1 Jgood
  have J1good : Converges (X j1) := by unfold j1; rw [nextX]; exact JY
  have J1Y := ShadowOrientedTernaryExternalPrice.forward LM (show 1≤n+8 by omega) hc Q2 E2 F2 J1good
  have J2good : Converges (X j2) := by unfold j2; rw [nextX]; exact J1Y
  have Hpow : 3^(n+12)*c=729*u := by
    unfold u
    rw [show n+12=n+6+6 by omega,Nat.pow_add,show (3:Nat)^6=729 by decide]
    ac_rfl
  have PR : 3*(729*u)-1=4*Y j2 := by unfold j2 j1 next Y; omega
  have R0 := samePair (u:=729*u) (by omega)
  rw [PR] at R0
  have CY := converges_shift (Y a) (n+6+5)
  rw [A.2,show n+6+6=n+12 by omega,Hpow] at CY
  refine ⟨j2,Q3,J2good,?_⟩
  intro good
  exact LM.1.2 (CY.mp (R0.mpr ((peel4 _).mpr good)))
end ShadowOrientedLastRungForward
