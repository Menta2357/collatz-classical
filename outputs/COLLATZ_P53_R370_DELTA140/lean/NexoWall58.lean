import NexoFilter53b
import K2T1Local
namespace NexoWall58
open NexoFilter53 NexoPrice52 NexoRest51 NexoMatch42 K2Period K2Origin112
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open TailBudget (Slack)
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
theorem alg (i a b u P R : Nat) (base:(9*i+7)*2^99=P*u+R)
    (lo :9*a*2^(99+529)<P) (hi:(9*(b+1)*2^529+7)*2^99<R) : Slack (2^490) i (a*u+b) := by
  have mul := Nat.mul_le_mul_right u (Nat.le_of_lt lo)
  rw [Nat.mul_right_comm (9*a) (2^(99+529)) u, Nat.mul_assoc 9 a u] at mul
  have ub : newRank (a*u+b) ≤ 2^36*(2*(a*u+b)+1) := Nat.mul_le_mul_right _ (TailSlack512.weightBound _)
  have lb : 1*(2*i+1) ≤ newRank i :=
    Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  unfold Slack
  omega
theorem jSlack (i z : Nat) (root : Root i z) : Slack (2^490) i (NexoCorridor50.J z) := by
  have h : (9*i+7)*2^99=NexoMatch42.C*NexoBase43.v z+NexoMatch42.D := by
    unfold Root at root
    rw [root,←Nat.pow_add,←NexoBase43.base]
    congr 1
    unfold K2Period.exp
    have hb : m0≥5335 := by decide +kernel
    omega
  exact NexoWall58.alg i NexoCorridor50.ja NexoCorridor50.jb (NexoBase43.v z) _ _ h
    (by decide +kernel) (by decide +kernel)

private theorem sizeAlg (i a b u P R : Nat) (base:(9*i+7)*2^99=P*u+R)
    (lo :9*a*2^(99+1645)<P) (hi:(9*(b+1)*2^1645+7)*2^99<R) :
    2^1645*(a*u+b+1)<i := by
  have mul := Nat.mul_le_mul_right u (Nat.le_of_lt lo)
  rw [Nat.mul_right_comm (9*a) (2^(99+1645)) u, Nat.mul_assoc 9 a u] at mul
  omega

theorem childSlack (i z j : Nat) (r : Root i z) (e : Child z j) : Slack (2^490) i j := by
  rcases e with eq | ⟨n,hn,eq⟩
  · rw [eq]; exact jSlack i z r
  rw [eq]
  have h := List.all_eq_true.mp NexoPrice52.allOK n hn
  simp only [NexoPrice52.valid,decide_eq_true_eq] at h
  have sm := sizeAlg i (row n).1 (row n).2 (NexoBase43.v z)
    NexoMatch42.C NexoMatch42.D (by
      unfold Root at r
      rw [r,←Nat.pow_add,←NexoBase43.base]
      congr 1
      unfold K2Period.exp
      have hb : m0≥5335 := by decide +kernel
      omega) h.1 h.2
  have gap := K2T1Local.rankGap i _ sm
  unfold Slack NexoMatch42.label
  omega
theorem obstruction (rem : Outside) (fail : ¬K2Golden149.Remaining) :
    ∃ i z, LiveNow i ∧ Root i z ∧ ¬Transfer i ∧ TailSmallOrbitFrontier.Boundary (2^490) i := by
  classical
  by_contra no
  apply fail
  have aux : ∀ b i, LiveNow i → Corridor i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i li ci hi
      obtain ⟨z,h⟩ := ci
      by_contra bad
      apply bad
      apply recover rem i z h
      · intro j lj cj lt
        exact ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      · intro j e v
        by_contra badj
        have low : Below Corridor i := fun j lj cj lt => ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
        exact no ⟨i,z,li,h,bad,TailSmallOrbitFrontier.finiteBoundary _ _
          (TailSmallOrbitPrior.fromSlack _ i j (by decide +kernel) (K2T1Local.get rem i low)
            (childSlack i z j h e) badj)⟩
  intro i li old
  by_cases ci : Corridor i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
end NexoWall58
