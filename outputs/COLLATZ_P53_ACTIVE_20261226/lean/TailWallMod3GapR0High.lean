import TailWallMod3GapR0
import TailRankCounterexample
namespace TailWallMod3GapR0High
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open TailWallMod3GapR0 (a i s)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def target (h d : Nat) := 2+2187*(3^h*d)
theorem growth (h : Nat) (hh : 104≤h) : 2^36*748980*3^h < 6144*4^h := by
  obtain ⟨r,rfl⟩ : ∃ r, h=104+r := ⟨h-104,by omega⟩
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  calc
    2^36*748980*3^104*3^r ≤ 2^36*748980*3^104*4^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3≤4) r)
    _ < 6144*4^104*4^r := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
theorem fallbackRank (h d j : Nat) (hh : 104≤h) (hd : 0<d)
    (hj : j<171*(target h d+1)) : newRank j<newRank (a (4^h*d)) := by
  have P : 0<3^h*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have size : 2*j+1≤748980*(3^h*d) := by
    unfold target at hj
    omega
  have wr : newRank j≤2^36*(2*j+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound j)
  have gr := Nat.mul_lt_mul_of_pos_right (growth h hh) hd
  have E : 6144*4^h*d=6144*(4^h*d) := by rw [Nat.mul_assoc]
  have F : 2^36*(748980*(3^h*d))=(2^36*748980*3^h)*d := by ac_rfl
  have raw : 2*a (4^h*d)+1≤newRank (a (4^h*d)) := by
    have H := Nat.mul_le_mul_right (2*a (4^h*d)+1)
      (AutoRank.baseBound (fun g => decide (a (4^h*d)%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  calc
    newRank j ≤ 2^36*(2*j+1) := wr
    _ ≤ 2^36*(748980*(3^h*d)) := Nat.mul_le_mul_left _ size
    _ < 6144*(4^h*d) := by rwa [F,←E]
    _ ≤ 2*a (4^h*d)+1 := by unfold a;omega
    _ ≤ newRank (a (4^h*d)) := raw
theorem high (h d : Nat) (hh : 104≤h) (hd : 0<d)
    (all : ∀ n, newRank n<newRank (a (4^h*d))→Transfer n) :
    Transfer (a (4^h*d)) := by
  have he : (4^h*d)%2=0 := by
    obtain ⟨k,e⟩ : ∃ k,h=k+1 := ⟨h-1,by omega⟩
    rw [e,Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (4^k) 4]
    simp
  apply TailWallMod3GapR0.bridge _ (all _ (TailWallMod3GapR0.lowerRank _ he))
  intro _
  have hx : Converges (target h d) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,hj,b⟩ := TailRankCounterexample.failedTransfer (target h d) (by unfold target;omega) bad
    exact b (all j (fallbackRank h d j hh hd hj))
  have e : s (4^h*d)=2+4^h*(729*d) := by
    unfold s
    rw [show 729*(4^h*d)=4^h*(729*d) by ac_rfl]
  obtain ⟨_,R⟩ := TailH200ZeroDyadic.jump h (729*d)
  have eq : 3*(2+3^h*(729*d))-4=target h d := by
    unfold target
    rw [show 3^h*(729*d)=729*(3^h*d) by ac_rfl]
    omega
  rw [e]
  apply (converges_shift _ (2*h)).mp
  rwa [R,eq]
end TailWallMod3GapR0High
