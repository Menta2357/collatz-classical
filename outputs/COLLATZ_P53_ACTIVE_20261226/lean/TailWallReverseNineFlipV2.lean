import TailWallMod3GapR0SecondHigh
namespace TailWallReverseNineFlipV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open TailWallMod3GapR0 (a i s)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def q (v : Nat) := 14+64*v
theorem physical (v : Nat) : orbit (9*q v+2) 6=3*(3*v)+2 ∧
    orbit (q v) 6=27*(3*v)+20 := by
  constructor
  · have H := meet_sound ⟨128,576⟩ 6 ⟨2,9⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [show 9*q v+2=128+576*v by unfold q;omega,show 3*(3*v)+2=2+9*v by omega]
    exact H
  · have H := meet_sound ⟨14,64⟩ 6 ⟨20,81⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at H
    rw [show q v=14+64*v by rfl,show 27*(3*v)+20=20+81*v by omega]
    exact H
theorem flip (v : Nat) : (Converges (9*q v+2)→Converges (q v)) ↔ Transfer (3*v) := by
  obtain ⟨L,R⟩ := physical v
  have E := (converges_shift (9*q v+2) 6).symm
  have F := (converges_shift (q v) 6).symm
  rw [L] at E
  rw [R] at F
  constructor
  · intro H c
    exact F.mp (H (E.mpr c))
  · intro H c
    exact F.mpr (H (E.mp c))
def t (m : Nat) := 7226+8192*m
def j (m : Nat) := 11574+13122*m
theorem rootEq (m : Nat) : a (t m)=22198274+25165824*m := by unfold a t;omega
theorem beforeFlip (m : Nat) : orbit (s (t m)) 6=9*q (3858+4374*m)+2 ∧
    orbit (3*s (t m)-4) 6=q (3858+4374*m) := by
  constructor
  · have H := meet_sound ⟨5267756,5971968⟩ 6 ⟨2222336,2519424⟩ 0 (by decide +kernel) m
    dsimp only [Prog.at] at H
    rw [show s (t m)=5267756+5971968*m by unfold s t;omega,
      show 9*q (3858+4374*m)+2=2222336+2519424*m by unfold q;omega]
    exact H
  · have H := meet_sound ⟨15803264,17915904⟩ 6 ⟨246926,279936⟩ 0 (by decide +kernel) m
    dsimp only [Prog.at] at H
    rw [show 3*s (t m)-4=15803264+17915904*m by unfold s t;omega,
      show q (3858+4374*m)=246926+279936*m by unfold q;omega]
    exact H
theorem secondRank (m : Nat) : newRank (j m)<newRank (a (t m)) := by
  have H := TailWallMod3GapR0.rawEven (j m) (by unfold j;omega)
  have L := Nat.mul_le_mul_right (2*a (t m)+1)
    (AutoRank.baseBound (fun g => decide (a (t m)%g.m=g.r)) weights522)
  have lo : 2*a (t m)+1≤newRank (a (t m)) := by
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using L
  exact Nat.lt_of_le_of_lt H (Nat.lt_of_lt_of_le (by unfold j a t;omega) lo)
theorem family (m : Nat) (all : ∀ n,newRank n<newRank (a (t m))→Transfer n) :
    Transfer (a (t m)) := by
  have e : t m%2=0 := by unfold t;omega
  apply TailWallMod3GapR0.bridge _ (all _ (TailWallMod3GapR0.lowerRank _ e))
  intro c
  obtain ⟨L,R⟩ := beforeFlip m
  have a1 := (converges_shift (s (t m)) 6).mpr c
  rw [L] at a1
  have B : Transfer (3*(3858+4374*m)) := by
    rw [show 3*(3858+4374*m)=j m by unfold j;omega]
    exact all _ (secondRank m)
  have c2 := (flip _).mpr B a1
  exact (converges_shift _ 6).mp (by rwa [R])
end TailWallReverseNineFlipV2
