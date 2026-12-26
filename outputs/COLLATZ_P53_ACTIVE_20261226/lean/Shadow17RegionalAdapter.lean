import WallWeightedRegionTrim3
namespace Shadow17RegionalAdapter
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem raw (i : Nat) : 2*i+1≤newRank i := by
  have H := Nat.mul_le_mul_right (2*i+1)
    (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H

theorem paid (i m p q : Nat) (pos : 0<m)
    (ratio : 2^41*(m+5)≤27*i+37)
    (meet : orbit (27*i+20) p=orbit m q)
    (all : ∀ j,newRank j<newRank i→Transfer j) : Transfer i := by
  have W := raw i
  have B : WallWeightedRegionTrim3Pay.budget m i := by
    unfold WallWeightedRegionTrim3Pay.budget
    omega
  have cm := WallWeightedRegionTrim3.bounded m i B all m pos (Nat.le_refl _)
  have hc := (converges_shift m q).mpr cm
  have cy := (converges_shift (27*i+20) p).mp (by rwa [meet])
  exact fun _ => cy

theorem powers (i m k e u b : Nat) (hb : 5≤b)
    (margin : 41+e≤k) (nform : 27*i+37=2^k*u) (mform : m+b=2^e*u) :
    2^41*(m+5)≤27*i+37 := by
  have G := Nat.pow_le_pow_right (by decide : 0<2) margin
  rw [Nat.pow_add] at G
  have H := Nat.mul_le_mul_right u G
  rw [Nat.mul_assoc,←mform,←nform] at H
  exact Nat.le_trans (Nat.mul_le_mul_left (2^41) (by omega)) H
end Shadow17RegionalAdapter
