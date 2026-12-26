import WallWeightedRegionV2
namespace TailWallCommon27High25V2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open TailWallCommon27Minus7V2 (root liftZ j)
open TailH200Gap12CheapCutV3 (s0 a0 i0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem coreMod (w k d inv : Nat) (eq : 3819+59049*j w=2^k*d)
    (hi : (inv*2^k)%19683=1) :
    (d/3)%19683=(inv*1273)%19683 := by
  obtain ⟨_,S⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
  have E : (2^k*(d/3))%19683=1273 := by rw [←S];unfold s0;omega
  have H := congrArg (fun x : Nat => (inv*x)%19683) E
  change (inv*((2^k*(d/3))%19683))%19683=(inv*1273)%19683 at H
  rw [Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_mod,hi,Nat.one_mul,Nat.mod_mod] at H
  exact H
theorem coreLower (w k d : Nat) (hk : 25≤k) (hl : k<30)
    (eq : 3819+59049*j w=2^k*d) : 4≤d/3 := by
  have cases : k=25∨k=26∨k=27∨k=28∨k=29 := by omega
  rcases cases with h|h|h|h|h
  · subst k
    have H := coreMod w 25 d 15710 eq (by decide)
    rw [show (15710*1273)%19683=902 by decide] at H
    exact Nat.le_trans (by omega : 4≤(d/3)%19683) (Nat.mod_le _ _)
  · subst k
    have H := coreMod w 26 d 7855 eq (by decide)
    rw [show (7855*1273)%19683=451 by decide] at H
    exact Nat.le_trans (by omega : 4≤(d/3)%19683) (Nat.mod_le _ _)
  · subst k
    have H := coreMod w 27 d 13769 eq (by decide)
    rw [show (13769*1273)%19683=10067 by decide] at H
    exact Nat.le_trans (by omega : 4≤(d/3)%19683) (Nat.mod_le _ _)
  · subst k
    have H := coreMod w 28 d 16726 eq (by decide)
    rw [show (16726*1273)%19683=14875 by decide] at H
    exact Nat.le_trans (by omega : 4≤(d/3)%19683) (Nat.mod_le _ _)
  · subst k
    have H := coreMod w 29 d 8363 eq (by decide)
    rw [show (8363*1273)%19683=17279 by decide] at H
    exact Nat.le_trans (by omega : 4≤(d/3)%19683) (Nat.mod_le _ _)

theorem regionalBudget (w k d : Nat) (hk : 25≤k) (hm : 4≤d/3)
    (eq : 3819+59049*j w=2^k*d) :
    WallWeightedRegionStepsV2.budget (d/3) (root (liftZ w)) := by
  obtain ⟨_,S⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
  have K : (2:Nat)^25≤2^k := Nat.pow_le_pow_right (by decide) hk
  have L := Nat.mul_le_mul_right (d/3) K
  rw [←S] at L
  have D : 8*2^36*(d/3+1)≤10*2^36*(d/3) := by omega
  have H := Nat.mul_lt_mul_of_pos_right (by decide : (2:Nat)^36*10<22100*2^25) (show 0<d/3 by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,show (2:Nat)^36*(10*(d/3))=10*2^36*(d/3) by ac_rfl] at H
  exact Nat.lt_of_le_of_lt D (Nat.lt_of_lt_of_le H
    (Nat.le_trans (Nat.mul_le_mul_left 22100 L) (Nat.le_trans (TailWallCommon27High30.scale w) (TailWallCommon27Minus7V2.raw _))))

theorem high (w k d : Nat) (hk : 25≤k) (hd : 0<d)
    (eq : 3819+59049*j w=2^k*d)
    (all : ∀ n,newRank n<newRank (root (liftZ w))→Transfer n) :
    Transfer (root (liftZ w)) := by
  by_cases h : 30≤k
  · exact TailWallCommon27High30.high w k d h hd eq all
  · apply TailWallCommon27Minus7V2.close _ _ all
    rw [TailWallCommon27Minus7V2.represented]
    have pay : Transfer (i0 (j w)) := by
      apply all
      have H := TailH200Gap12CheapCutV3.cheapRank (j w) k d (by omega) eq
      have L := TailWallCommon27Minus7V2.size (liftZ w)
      rw [TailWallCommon27Minus7V2.represented] at L
      exact Nat.lt_of_lt_of_le (by omega : newRank (i0 (j w))<2*root (liftZ w)+1) (TailWallCommon27Minus7V2.raw _)
    have lower := coreLower w k d hk (by omega) eq
    have hm := WallWeightedRegionV2.bounded (d/3) (root (liftZ w)) (regionalBudget w k d hk lower eq) all (d/3) (by omega) (by omega)
    exact TailH200Gap12CheapCutV3.cut (j w) k d eq pay hm

theorem highAll (k extra : Nat) (hk : 25≤k)
    (all : ∀ n,newRank n<newRank (root (liftZ (TailWallCommon27Minus7V2.chooseW k extra)))→Transfer n) :
    Transfer (root (liftZ (TailWallCommon27Minus7V2.chooseW k extra))) := by
  obtain ⟨d,hd,_,eq⟩ := TailWallCommon27Minus7V2.exactVal k extra
  exact high _ k d hk hd eq all
end TailWallCommon27High25V2
