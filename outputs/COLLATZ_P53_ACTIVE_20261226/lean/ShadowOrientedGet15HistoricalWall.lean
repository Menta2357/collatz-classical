import ShadowOrientedGetAdmissionWallV2
namespace ShadowOrientedGet15HistoricalWall
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedRegionCheapRRows (root0 target0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def wall : Prog := ⟨42983422803028515,45598946227126272⟩
theorem sector15 (t : Nat) (m : Transfer (6*target0.at t+4))
    (n : Transfer (288*target0.at t+226)) : Transfer (target0.at t) := by
  let q:= (target0.at t)/32
  have E : target0.at t=15+32*q := by
    unfold q
    change 437249987823+463856467968*t=15+32*((437249987823+463856467968*t)/32)
    omega
  rw [E] at m n ⊢
  apply ShadowOdd15And45.paid15 q
  · rw [show ShadowOdd15And45.m15 q=6*(15+32*q)+4 by unfold ShadowOdd15And45.m15; omega]
    exact m
  · rw [show ShadowOdd15And45.n15 q=288*(15+32*q)+226 by unfold ShadowOdd15And45.n15; omega]
    exact n

theorem leafRoute (t : Nat) :
    6*target0.at t+4=94+96*(27328124238+28991029248*t) ∧
    378+384*(27328124238+28991029248*t)=378+1152*(9109374746+9663676416*t) ∧
    504+1536*(9109374746+9663676416*t)=24+96*(145749995941+154618822656*t) ∧
    76323+294912*(145749995941+154618822656*t)=wall.at t := by
  change 6*(437249987823+463856467968*t)+4=94+96*(27328124238+28991029248*t) ∧
    378+384*(27328124238+28991029248*t)=378+1152*(9109374746+9663676416*t) ∧
    504+1536*(9109374746+9663676416*t)=24+96*(145749995941+154618822656*t) ∧
    76323+294912*(145749995941+154618822656*t)=42983422803028515+45598946227126272*t
  omega

theorem wallPrice (t : Nat) : ¬NewDown (root0.at t) (wall.at t) := by
  have A := AutoRank.upper weights522 root0.a root0.d t
  have B := AutoRank.lower weights522 wall.a wall.d t
  have U : AutoRank.high weights522 root0.a root0.d=17179869184 := by decide +kernel
  have L : AutoRank.low weights522 wall.a wall.d=17179869184 := by decide +kernel
  rw [U] at A
  rw [L] at B
  have G := Nat.mul_le_mul_right (2*root0.at t+1) A
  have H := Nat.mul_le_mul_right (2*wall.at t+1) B
  change newRank (root0.at t)≤17179869184*(2*root0.at t+1) at G
  change 17179869184*(2*wall.at t+1)≤newRank (wall.at t) at H
  intro down
  unfold NewDown at down
  change newRank (root0.at t)≤17179869184*(2*(2363816027619+2507653251072*t)+1) at G
  change 17179869184*(2*(42983422803028515+45598946227126272*t)+1)≤newRank (wall.at t) at H
  omega
end ShadowOrientedGet15HistoricalWall
