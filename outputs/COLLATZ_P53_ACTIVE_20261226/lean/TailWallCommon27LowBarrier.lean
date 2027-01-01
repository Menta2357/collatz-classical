import TailWallCommon27LowV2
namespace TailWallCommon27LowBarrier
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open TailWallCommon27Minus7V2 (root liftZ j)
open TailWallCommon27LowV2 (target)
set_option maxHeartbeats 1500000
theorem outerUpper (w : Nat) : root (liftZ w)≤3800*(3819+59049*j w) := by
  unfold root liftZ j TailWallMod3GapR0.a TailWallReverseNineRec167Real.t TailWallCommon27Minus7V2.r
  omega
theorem rawRoot (w : Nat) : newRank (root (liftZ w))≤2*root (liftZ w)+1 := by
  apply TailWallMod3GapR0.rawEven
  unfold root TailWallMod3GapR0.a
  omega
theorem barrier (w k d i b c : Nat) (hb : 0<b) (hd : 0<d)
    (eq : 3819+59049*j w=2^k*d) (T : target k d=b*i+c)
    (wall : b*3800*2^k+c≤3^k) :
    newRank (root (liftZ w))≤newRank i := by
  have B := outerUpper w
  rw [eq] at B
  have A := Nat.mul_le_mul_right d wall
  rw [Nat.add_mul,show b*3800*2^k*d=b*(3800*(2^k*d)) by ac_rfl] at A
  change b*(3800*(2^k*d))+c*d≤target k d at A
  have C : c≤c*d := Nat.le_mul_of_pos_right _ hd
  have D : b*root (liftZ w)+c≤target k d := by
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left b B) C) A
  rw [T] at D
  have L : root (liftZ w)≤i := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right D) hb
  have K := Nat.mul_le_mul_right (2*i+1) (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  have rawI : 2*i+1≤newRank i := by
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using K
  exact Nat.le_trans (rawRoot w) (Nat.le_trans (by omega) rawI)
theorem firstFour (w d : Nat) (hd : 0<d) (od : d%2=1)
    (eq : 3819+59049*j w=2^24*d) (h : target 24 d%4=3) :
    newRank (root (liftZ w))≤newRank (target 24 d/4) := by
  obtain ⟨T,_⟩ := TailWallCommon27LowV2.four w 24 d hd od eq h
  exact barrier w 24 d _ 4 3 (by decide) hd eq T (by decide)
theorem firstTwelve (w d : Nat) (hd : 0<d) (od : d%2=1)
    (eq : 3819+59049*j w=2^27*d) (h : target 27 d%4=1) :
    newRank (root (liftZ w))≤newRank (target 27 d/12) := by
  obtain ⟨T,_⟩ := TailWallCommon27LowV2.twelve w 27 d hd od eq h
  exact barrier w 27 d _ 12 9 (by decide) hd eq T (by decide)
end TailWallCommon27LowBarrier
