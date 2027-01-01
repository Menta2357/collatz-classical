import ShadowOrientedR9PreBreakV4
namespace ShadowOrientedR9WholeBarrier
open ShadowOrientedR9CyclePaymentV2 ShadowOrientedR9PostBreakWindow ShadowOrientedR9PreBreakV4 TerrasClock
set_option maxHeartbeats 2000000

theorem wholeBarrier {n H d k : Nat} (sum : n+17=2^H*d) (odd : d%2=1)
    (hH : 215≤H) (h3 : (2^(H-1)*d)%3≠2) (h9 : (2^(H-1)*d)%9≠6)
    (hk : k≤H+(H-215)/176) : NoPay (orbit n k) (6*(2^H*d)-100) := by
  by_cases early : k<11
  · let V := 2^(H-1)*d
    have H' : H=(H-1)+1 := by omega
    have E : 2^H*d=2*V := by
      calc
        _ = 2^((H-1)+1)*d := congrArg (fun z : Nat => 2^z*d) H'
        _ = _ := by unfold V; rw [Nat.pow_succ]; ac_rfl
    have P : V=8192*(2^(H-14)*d) := by
      unfold V
      have K : H-1=13+(H-14) := by omega
      rw [K,Nat.pow_add,show (2:Nat)^13=8192 by decide,Nat.mul_assoc]
    have T : 0<2^(H-14)*d := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    let t := 2^(H-14)*d-1
    have V' : V=8192*(t+1) := by unfold t; omega
    have n' : n=16367+16384*t := by omega
    have G3 : (8192*(t+1))%3≠2 := by change V%3≠2 at h3; rw [←V']; exact h3
    have G9 : (8192*(t+1))%9≠6 := by change V%9≠6 at h9; rw [←V']; exact h9
    have G := wholeLap t V k (by omega) G3 G9 early
    rw [←n'] at G
    have B : 12*V-100=6*(2^H*d)-100 := by rw [E]; omega
    rw [B] at G
    exact G
  by_cases prior : k≤H
  · exact afterFirstLap sum odd hH prior (by omega)
  · have K : 215+176*(k-H)≤H := by omega
    have G:= noPayWindow sum odd K
    have E : H+(k-H)=k := by omega
    rwa [E] at G

end ShadowOrientedR9WholeBarrier
