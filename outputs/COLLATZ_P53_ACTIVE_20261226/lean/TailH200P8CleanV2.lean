import TailH200JointPrice
import TailSmallOrbitFrontier
import TailEvenCleanDirect
namespace TailH200P8CleanV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open TailBudget (Slack)
open TailH200JointBypass (p8)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
def i (v : Nat) := 28183+82944*v
def m (v : Nat) := 56367+165888*v

theorem physical (v : Nat) :
    orbit (27*p8.at v+20) 14=27*i v+20 ∧ orbit (m v) 1=3*i v+2 := by
  constructor
  · have e := meet_sound ⟨4155861674,12230590464⟩ 14 ⟨760961,2239488⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 27*p8.at v+20=4155861674+12230590464*v by dsimp [p8,Prog.at];omega,
        show 27*i v+20=760961+2239488*v by unfold i;omega]
    exact e
  · have e := meet_sound ⟨56367,165888⟩ 1 ⟨84551,248832⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 3*i v+2=84551+248832*v by unfold i;omega]
    exact e

theorem clean (v : Nat) : Clean (i v) := by
  unfold Clean i
  omega

theorem sourceRank (v : Nat) : NewDown (p8.at v) (i v) := by
  have h := AutoRank.upper weights522 28183 82944 v
  have one : AutoRank.high weights522 28183 82944=1 := by decide +kernel
  rw [one] at h
  have wi : newRank (i v)≤2*i v+1 := by
    unfold newRank AutoRank.rank i
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*(28183+82944*v)+1) h
  have wn : 2*p8.at v+1≤newRank (p8.at v) := by
    have H := Nat.mul_le_mul_right (2*p8.at v+1)
      (AutoRank.baseBound (fun g => decide (p8.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  unfold NewDown
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 wi)
    (Nat.lt_of_lt_of_le (by dsimp [i,p8,Prog.at];omega) (Nat.mul_le_mul_left 729 wn))

theorem failure (v : Nat) (bad : ¬Transfer (p8.at v)) :
    ¬Transfer (i v) ∨ ¬Converges (m v) := by
  by_cases pay : Transfer (i v)
  · right
    intro hm
    have hx := (converges_shift (m v) 1).mpr hm
    rw [(physical v).2] at hx
    have hy := pay hx
    change Converges (27*i v+20) at hy
    rw [←(physical v).1] at hy
    exact bad (fun _ => (converges_shift (27*p8.at v+20) 14).mp hy)
  · exact Or.inl pay

theorem fallbackPrice (v j : Nat) (h : j<171*(m v+1)) :
    newRank j≤2^33*newRank (p8.at v) := by
  have wj : newRank j≤2^36*(2*j+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right (2*j+1) (TailSlack512.weightBound j)
  have wp : 2*p8.at v+1≤newRank (p8.at v) := by
    have H := Nat.mul_le_mul_right (2*p8.at v+1)
      (AutoRank.baseBound (fun g => decide (p8.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have bound : 8*(2*j+1)≤2*p8.at v+1 := by dsimp [m,p8,Prog.at] at *;omega
  have scaled := Nat.mul_le_mul_left (2^33) bound
  rw [←Nat.mul_assoc,show (2:Nat)^33*8=2^36 by decide] at scaled
  exact Nat.le_trans wj (Nat.le_trans scaled (Nat.mul_le_mul_left _ wp))

theorem exterior (B outer v : Nat) (s : Slack (B*2^33) outer (p8.at v))
    (bad : ¬Transfer (p8.at v)) :
    (Clean (i v) ∧ NewDown (p8.at v) (i v) ∧ ¬Transfer (i v)) ∨
    ∃ j, Slack B outer j ∧ ¬Transfer j := by
  rcases failure v bad with b|b
  · exact Or.inl ⟨clean v,sourceRank v,b⟩
  · right
    obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer (m v) (by unfold m;omega) b
    refine ⟨j,?_,bj⟩
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (fallbackPrice v j hj)) s
end TailH200P8CleanV2
