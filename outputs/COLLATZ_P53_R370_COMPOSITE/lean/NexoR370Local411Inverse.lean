import NexoInverseMinimumFilter
namespace NexoR370Local411Inverse
open Pruned370 NexoReserveMinimalOneArm
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem smallerMeet (p q : Prog) (t u : Nat) (h : meet p t q u=true)
    (pos : 0<q.a) (a : q.a<p.a) (d : q.d≤p.d) (v : Nat) :
    ¬MinimalBad (p.eval v) := by
  rintro ⟨hp,bad,small⟩
  have P : 0<q.eval v := by unfold Prog.eval; omega
  have T := Nat.mul_le_mul_right v d
  have L : q.eval v<p.eval v := by unfold Prog.eval; omega
  have O := meet_sound p t q u h v
  apply bad
  apply (conv_shift (p.eval v) t).mp
  rw [O]
  exact (conv_shift (q.eval v) u).mpr (small _ P L)
def P : Prog := ⟨4428735,10616832⟩
def Q : Prog := ⟨3499247,8388608⟩
theorem excluded (v : Nat) : ¬MinimalBad (103359+131072*(33+81*v)) := by
  have H := smallerMeet P Q 8 14 (by decide +kernel) (by decide) (by decide) (by decide) v
  have E : P.eval v=103359+131072*(33+81*v) := by
    change 4428735+10616832*v=_
    omega
  rwa [E] at H
#print axioms smallerMeet
#print axioms excluded
end NexoR370Local411Inverse
