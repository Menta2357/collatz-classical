import TailWallMod3GapR0High
import TailTerminalGap3Normalize
namespace TailWallMod3GapR0SecondHigh
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open TailWallMod3GapR0 (a i s)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def t (v : Nat) := 2+4*v
def u (v : Nat) := 365+729*v
def target (h d : Nat) := 2+3*(3^h*d)
theorem physical (v : Nat) : orbit (3*s (t v)-4) 2=3*u v-1 := by
  let z := 3*u v-1
  have E : 3*s (t v)-4=4*z := by unfold z s t u;omega
  have H := meet_sound ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) z
  change orbit (0+4*z) 2=0+1*z at H
  rw [E]
  simpa only [Nat.zero_add,Nat.one_mul] using H
theorem growth (h : Nat) (hh : 99≤h) : 2^36*1040*3^h < 32*4^h := by
  obtain ⟨r,rfl⟩ : ∃ r,h=99+r := ⟨h-99,by omega⟩
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  calc
    2^36*1040*3^99*3^r ≤ 2^36*1040*3^99*4^r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3≤4) r)
    _ < 32*4^99*4^r := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
theorem fallbackRank (v h d j : Nat) (hh : 99≤h) (hd : 0<d)
    (eq : u v=1+4^h*d) (hj : j<171*(target h d+1)) :
    newRank j<newRank (a (t v)) := by
  have p : 81≤3^h*d := by
    have H := Nat.pow_le_pow_right (by decide : 0<3) (show 4≤h by omega)
    exact Nat.le_trans H (Nat.le_mul_of_pos_right _ hd)
  have size : 2*j+1≤1040*(3^h*d) := by unfold target at hj;omega
  have wr : newRank j≤2^36*(2*j+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound j)
  have gr := Nat.mul_lt_mul_of_pos_right (growth h hh) hd
  have F : 2^36*(1040*(3^h*d))=(2^36*1040*3^h)*d := by ac_rfl
  have E : 32*4^h*d=32*(4^h*d) := by rw [Nat.mul_assoc]
  have raw : 2*a (t v)+1≤newRank (a (t v)) := by
    have H := Nat.mul_le_mul_right (2*a (t v)+1)
      (AutoRank.baseBound (fun g => decide (a (t v)%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  calc
    newRank j ≤ 2^36*(2*j+1) := wr
    _ ≤ 2^36*(1040*(3^h*d)) := Nat.mul_le_mul_left _ size
    _ < 32*(4^h*d) := by rwa [F,←E]
    _ ≤ 2*a (t v)+1 := by unfold a t u at *;omega
    _ ≤ newRank (a (t v)) := raw
theorem high (v h d : Nat) (hh : 99≤h) (hd : 0<d)
    (eq : u v=1+4^h*d) (all : ∀ n,newRank n<newRank (a (t v))→Transfer n) :
    Transfer (a (t v)) := by
  have he : t v%2=0 := by unfold t;omega
  apply TailWallMod3GapR0.bridge _ (all _ (TailWallMod3GapR0.lowerRank _ he))
  intro _
  have hx : Converges (target h d) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,hj,b⟩ := TailRankCounterexample.failedTransfer (target h d) (by unfold target;omega) bad
    exact b (all j (fallbackRank v h d j hh hd eq hj))
  have J := (TailTerminalGap3Normalize.normalize h d).2
  change orbit (3*(1+4^h*d)-1) (2*h)=3*(1+3^h*d)-1 at J
  rw [←eq,show 3*(1+3^h*d)-1=target h d by unfold target;omega] at J
  have cm : Converges (3*u v-1) := (converges_shift _ (2*h)).mp (by rwa [J])
  exact (converges_shift _ 2).mp (by rwa [physical])
end TailWallMod3GapR0SecondHigh
