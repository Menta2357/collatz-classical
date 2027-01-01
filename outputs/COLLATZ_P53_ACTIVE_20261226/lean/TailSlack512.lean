import TailLevel41Scope
namespace TailSlack512
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open Q19Second (org)
set_option maxHeartbeats 1500000
def Slack (a j : Nat) : Prop := 4096*512*newRank j <729*newRank a

theorem weightBound (j : Nat) : AutoRank.wt weights522 j ≤ 2^36 := by
  have b := AutoRank.upper weights522 0 1 j
  simp only [Nat.one_mul,Nat.zero_add] at b
  exact Nat.le_trans b (by decide +kernel)

theorem initial (t H d j : Nat) (hh : 202≤H) (hd : 0<d)
    (line : OriginJ5.RealLine t H d) (hj : j<171*(3^101*d-1+1)) :
    Slack (org t) j := by
  have b := OriginJ5.scale t
  unfold OriginJ5.RealLine at line
  rw [←line] at b
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  change 2^202*d≤2^H*d at hp
  have wj := Nat.mul_le_mul_right (2*j+1) (weightBound j)
  have wo := Nat.mul_le_mul_right (2*org t+1)
    (AutoRank.baseBound (fun g => decide (org t%g.m=g.r)) weights522)
  change 1*(2*org t+1)≤AutoRank.wt weights522 (org t)*(2*org t+1) at wo
  rw [Nat.one_mul] at wo
  unfold Slack newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*512) wj)
    (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 729 wo))

theorem descend (a j k : Nat) (s : Slack a j) (down : NewDown j k) : Slack a k := by
  unfold Slack at *
  unfold NewDown at down
  omega

theorem down (a j : Nat) (s : Slack a j) : NewDown a j := by
  unfold Slack at s
  unfold NewDown
  omega

-- Pay a bounded detour directly from the original frozen rank.
theorem payDetour (a j k : Nat) (s : Slack a j) (b : newRank k≤512*newRank j) :
    NewDown a k := by
  unfold Slack at s
  unfold NewDown
  omega

theorem smallBad (t H d : Nat) (hh : 202≤H) (ev : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d) (get : Get (org t))
    (bad : ¬Transfer (org t)) : ∃ j, Slack (org t) j ∧ ¬Transfer j := by
  have nbad : ¬Converges (3^101*d-1) := fun c =>
    bad (TailCounterexampleOrigin.transferFromSmall t H d (by omega) ev hd line get c)
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer (3^101*d-1) (by omega) nbad
  exact ⟨j,initial t H d j hh hd line hj,bj⟩
theorem weaken (a j : Nat) (s : Slack a j) : TailSlack48.Slack a j := by
  unfold Slack at s
  unfold TailSlack48.Slack
  omega

#print axioms initial
#print axioms payDetour
#print axioms smallBad
end TailSlack512
