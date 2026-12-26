import TailWallCommon27LowBarrier
namespace TailWallCommon27High30
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open TailWallCommon27Minus7V2 (root liftZ j)
open TailH200Gap12CheapCutV3 (s0 a0 i0)
set_option maxHeartbeats 1500000
theorem scale (w : Nat) : 22100*s0 (j w)≤2*root (liftZ w)+1 := by
  have H := TailWallCommon27Minus7V2.size (liftZ w)
  rw [TailWallCommon27Minus7V2.represented] at H
  have K : 13*s0 (j w)≤2*a0 (j w) := by
    unfold s0 a0 TailH200Gap12FrontierV2.origin
    omega
  omega
theorem core30 (w d : Nat) (eq : 3819+59049*j w=2^30*d) : (d/3)%19683=18481 := by
  obtain ⟨_,S⟩ := TailH200Gap12CheapCutV3.divided (j w) 30 d eq
  have E : (2^30*(d/3))%19683=1273 := by rw [←S];unfold s0;omega
  have H := congrArg (fun x : Nat => (14023*x)%19683) E
  change (14023*((2^30*(d/3))%19683))%19683=(14023*1273)%19683 at H
  rw [Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_mod,
    show (14023*2^30)%19683=1 by decide,Nat.one_mul,Nat.mod_mod] at H
  exact H
theorem fallback (w k d n : Nat) (hk : 30≤k) (hd : 0<d/3)
    (eq : 3819+59049*j w=2^k*d) (hn : n<171*(d/3+1)) :
    newRank n<newRank (root (liftZ w)) := by
  obtain ⟨_,S⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
  have W : newRank n≤2^36*(2*n+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right (2*n+1) (TailSlack512.weightBound n)
  by_cases hk' : 31≤k
  · have K : (2:Nat)^31≤2^k := Nat.pow_le_pow_right (by decide) hk'
    have L := Nat.mul_le_mul_right (d/3) K
    rw [←S] at L
    have D : 2*n+1≤683*(d/3) := by omega
    have E := Nat.mul_le_mul_left (2^36) D
    have H := Nat.mul_lt_mul_of_pos_right (by decide : (2:Nat)^36*683<22100*2^31) hd
    rw [Nat.mul_assoc,Nat.mul_assoc] at H
    exact Nat.lt_of_le_of_lt (Nat.le_trans W E) (Nat.lt_of_lt_of_le H
      (Nat.le_trans (Nat.mul_le_mul_left 22100 L) (Nat.le_trans (scale w) (TailWallCommon27Minus7V2.raw _))))
  · have kk : k=30 := by omega
    subst k
    have M := core30 w d eq
    have lower : 171≤d/3 := by omega
    have D : 2*n+1≤344*(d/3) := by omega
    have E := Nat.mul_le_mul_left (2^36) D
    have H := Nat.mul_lt_mul_of_pos_right (by decide : (2:Nat)^36*344<22100*2^30) hd
    rw [Nat.mul_assoc,Nat.mul_assoc,←S] at H
    exact Nat.lt_of_le_of_lt (Nat.le_trans W E) (Nat.lt_of_lt_of_le H
      (Nat.le_trans (scale w) (TailWallCommon27Minus7V2.raw _)))
theorem high (w k d : Nat) (hk : 30≤k) (hd : 0<d)
    (eq : 3819+59049*j w=2^k*d)
    (all : ∀ n,newRank n<newRank (root (liftZ w))→Transfer n) :
    Transfer (root (liftZ w)) := by
  apply TailWallCommon27Minus7V2.close _ _ all
  rw [TailWallCommon27Minus7V2.represented]
  have pay : Transfer (i0 (j w)) := by
    apply all
    have H := TailH200Gap12CheapCutV3.cheapRank (j w) k d (by omega) eq
    have L := TailWallCommon27Minus7V2.size (liftZ w)
    rw [TailWallCommon27Minus7V2.represented] at L
    exact Nat.lt_of_lt_of_le (by omega : newRank (i0 (j w))<2*root (liftZ w)+1) (TailWallCommon27Minus7V2.raw _)
  have hm : Converges (d/3) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨dv,_⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
    obtain ⟨n,hn,bn⟩ := TailRankCounterexample.failedTransfer (d/3) (by omega) bad
    exact bn (all n (fallback w k d n hk (by omega) eq hn))
  exact TailH200Gap12CheapCutV3.cut (j w) k d eq pay hm
theorem highAll (k extra : Nat) (hk : 30≤k)
    (all : ∀ n,newRank n<newRank (root (liftZ (TailWallCommon27Minus7V2.chooseW k extra)))→Transfer n) :
    Transfer (root (liftZ (TailWallCommon27Minus7V2.chooseW k extra))) := by
  obtain ⟨d,hd,_,eq⟩ := TailWallCommon27Minus7V2.exactVal k extra
  exact high _ k d hk hd eq all
end TailWallCommon27High30
