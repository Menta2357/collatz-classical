import NexoRootInverseFullLeaf
import NexoR370BoundedWitness
namespace NexoRootMinimumPartition
open Pruned370 NexoReserveMinimalOneArm NexoRootInverseFullLeaf
set_option maxHeartbeats 0
set_option maxRecDepth 8192
inductive Gate where
 | paid (r : NexoRootInverseFullLeaf.Route)
 | rest
 | fork (left right : Gate)
def ok (a d : Nat) : Gate → Bool
 | .paid r => decide (r.a=a ∧ r.d=d ∧ Good r)
 | .rest => true
 | .fork l r => ok a (2*d) l && ok (a+d) (2*d) r
def residual (a d : Nat) : Gate → List Prog
 | .paid _ => []
 | .rest => [⟨a,d⟩]
 | .fork l r => residual a (2*d) l ++ residual (a+d) (2*d) r
theorem locate (a d : Nat) (t : Gate) (valid : ok a d t=true) (v : Nat)
    (bad : MinimalBad (a+d*v)) :
    ∃ p ∈ residual a d t, ∃ w, a+d*v=p.eval w := by
  induction t generalizing a d v with
  | paid r =>
    have H := of_decide_eq_true valid
    change r.a=a ∧ r.d=d ∧ Good r at H
    have X := sound r H.2.2 v
    unfold target Prog.eval at X
    rw [H.1,H.2.1] at X
    exact (X bad).elim
  | rest =>
    exact ⟨⟨a,d⟩,by simp [residual],v,rfl⟩
  | fork l r il ir =>
    simp only [ok,Bool.and_eq_true] at valid
    by_cases e : v%2=0
    · have eq : a+d*v=a+(2*d)*(v/2) := by
        conv => lhs; rw [show v=2*(v/2) by omega]
        rw [←Nat.mul_assoc,Nat.mul_comm d 2]
      obtain ⟨p,hp,w,hw⟩ := il a (2*d) valid.1 (v/2) (by rwa [←eq])
      exact ⟨p,List.mem_append_left _ hp,w,eq.trans hw⟩
    · have eq : a+d*v=a+d+(2*d)*(v/2) := by
        conv => lhs; rw [show v=1+2*(v/2) by omega]
        rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
      obtain ⟨p,hp,w,hw⟩ := ir (a+d) (2*d) valid.2 (v/2) (by rwa [←eq])
      exact ⟨p,List.mem_append_right _ hp,w,eq.trans hw⟩
#print axioms locate
end NexoRootMinimumPartition
