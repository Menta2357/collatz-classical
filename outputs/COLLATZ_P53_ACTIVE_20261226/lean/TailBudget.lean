import TailPreLiveScope
namespace TailBudget
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open Q19Second (org)
set_option maxHeartbeats 1500000

def Slack (B a j : Nat) : Prop := 4096*B*newRank j <729*newRank a

def Fits (B H : Nat) : Prop := 4096*B*2^36*342*3^101 <729*30720*2^H

theorem initial (B t H d j : Nat) (fit : Fits B H) (hd : 0<d)
    (line : OriginJ5.RealLine t H d) (hj : j<171*(3^101*d-1+1)) :
    Slack B (org t) j := by
  have b := OriginJ5.scale t
  unfold OriginJ5.RealLine at line
  rw [←line] at b
  have wj := Nat.mul_le_mul_right (2*j+1) (TailSlack512.weightBound j)
  have wo := Nat.mul_le_mul_right (2*org t+1)
    (AutoRank.baseBound (fun g => decide (org t%g.m=g.r)) weights522)
  change 1*(2*org t+1)≤AutoRank.wt weights522 (org t)*(2*org t+1) at wo
  rw [Nat.one_mul] at wo
  have jj : 2*j+1≤342*3^101*d := by omega
  have lhs := Nat.mul_le_mul_left (4096*B*2^36) jj
  have hc := Nat.mul_lt_mul_of_pos_right fit hd
  have b0 : 120*(128*(2^H*d)) ≤ org t := by
    simpa only [Nat.mul_assoc] using b
  rw [←Nat.mul_assoc] at b0
  change 15360*(2^H*d)≤org t at b0
  have b1 : 30720*(2^H*d) ≤ 2*org t+1 := by omega
  have hr : 729*30720*2^H*d≤729*(2*org t+1) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 729 b1
  unfold Slack newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) wj)
    (Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using lhs)
      (Nat.lt_of_lt_of_le hc (Nat.le_trans hr (Nat.mul_le_mul_left 729 wo))))

theorem descend (B a j k : Nat) (s : Slack B a j) (down : NewDown j k) : Slack B a k := by
  have h : newRank k≤newRank j := by unfold NewDown at down; omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) h) s

theorem weaken (B a j : Nat) (b : 512≤B) (s : Slack B a j) : TailSlack512.Slack a j := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (Nat.mul_le_mul_left 4096 b)) s

theorem payDetour (B a j k : Nat) (s : Slack B a j) (price : newRank k≤B*newRank j) :
    NewDown a k := by
  unfold Slack at s
  unfold NewDown
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4096 price) s

theorem smallBad (B t H d : Nat) (hh : 200≤H) (fit : Fits B H) (ev : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d) (get : Get (org t))
    (bad : ¬Transfer (org t)) : ∃ j, Slack B (org t) j ∧ ¬Transfer j := by
  have nbad : ¬Converges (3^101*d-1) := fun c =>
    bad (TailCounterexampleOrigin.transferFromSmall t H d hh ev hd line get c)
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer (3^101*d-1) (by omega) nbad
  exact ⟨j,initial B t H d j fit hd line hj,bj⟩

#print axioms initial
#print axioms weaken
#print axioms smallBad
end TailBudget
