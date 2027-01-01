import Q81GrowingMixedRank
import Q81RechargeDoseClosure

namespace CollatzCharacterBridge.Q81GrowingMixedExit

open StagedCylinder (Segment compose)
open Q81RechargeHighTwo (High)
open Q81RechargeDoseClosure (Settled)

set_option maxHeartbeats 800000

/-- Read the first physical edge after a compensated connector that ended
below the high phase-26 band. The residual cases retain their exact phase. -/
theorem consume_edge {N P Q Y j S B k D C a : Nat} (big : 32≤N)
    (origin : Segment N P j S B) (connector : Segment P Q k D C)
    (floor : 5*N<Q) (cap : Q<6*N) (phase : Q%27=26) (smaller : Q<P)
    (live : 1≤a) (edge : Segment Q Y 1 a 1) :
    Segment P Y (k+1) (D+a) (3*C+2^D) ∧
    Segment N Y (j+(k+1)) (S+(D+a)) (3^(k+1)*B+2^S*(3*C+2^D)) ∧
    ((3≤a ∧ Y<P ∧ B8ExactBalance.covers P (k+1) (D+a) (3*C+2^D) ∧ Settled N P) ∨
     (a=1 ∧ High N Y ∧ Q<Y) ∨
     (a=2 ∧ 3*N<Y ∧ 2*Y<9*N ∧ Y<Q ∧ Y%9=4)) := by
  have tail : Segment P Y (k+1) (D+a) (3*C+2^D) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose connector edge
  have full := compose origin tail
  have endpoint : orbit Q 1=Y := A2Header.physical_endpoint edge.physical
  have pos : 0<Y := endpoint ▸ step_pos Q
  have odd : Y%2=1 := endpoint ▸ step_odd Q
  have factor : 2^a*Y=3*Q+1 := edge.book
  have scale (b : Nat) (le : b≤a) : 2^b*Y≤3*Q+1 := by
    rw [←factor]
    exact Nat.mul_le_mul_right Y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) le)
  refine ⟨tail,full,?_⟩
  by_cases strong : 3≤a
  · have margin := scale 3 strong
    have less : Y<P := by omega
    refine Or.inl ⟨strong,less,(B8ExactBalance.covers_iff tail).2 less,?_⟩
    by_cases large : 5≤a
    · have descent := scale 5 large
      exact Or.inl (Or.inl ⟨Y,_,_,_,pos,odd,by omega,full⟩)
    by_cases four : a=4
    · have price := scale 4 (by omega)
      exact Or.inr ⟨Y,_,_,_,full,less,Or.inr
        (A2CertifiedLanding.reduce_window_certified (by omega) full pos odd (by omega))⟩
    have book : 8*Y=3*Q+1 := by
      simpa only [show a=3 by omega,Nat.reducePow] using factor
    exact Or.inr ⟨Y,_,_,_,full,less,Or.inl ⟨by omega,by omega,odd,by omega⟩⟩
  by_cases one : a=1
  · have book : 2*Y=3*Q+1 := by simpa only [one,Nat.pow_one] using factor
    exact Or.inr (Or.inl ⟨one,⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩)
  have two : a=2 := by omega
  have book : 4*Y=3*Q+1 := by simpa only [two,Nat.reducePow] using factor
  exact Or.inr (Or.inr ⟨two,by omega,by omega,by omega,by omega⟩)

end CollatzCharacterBridge.Q81GrowingMixedExit
