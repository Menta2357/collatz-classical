import NexoR370ParameterProjection
namespace NexoR370ImageExpansion
open Pruned370 Selector370Data Selector370Good R370RemProjection
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def Complete (root : Index) : Nat → Prog → Bool
  | 0,_ => false
  | f+1,p =>
    match find root p with
    | none => false
    | some (.rest _) => true
    | some (.paid r _) => r.hs.all (fun h => Complete root f h.base)
def expand (root : Index) : Nat → Prog → List Prog
  | 0,_ => []
  | f+1,p =>
    match find root p with
    | none => []
    | some (.rest _) => [p]
    | some (.paid r _) => r.hs.flatMap (fun h =>
        (expand root f h.base).map (fun q => Reparam q h.u h.q))
theorem imageIn (root : Index) (f : Nat) (p : Prog) (v s : Nat)
    (ok : Complete root f p=true) (im : Image root p v s) :
    ∃ q ∈ expand root f p, s=q.eval v := by
  induction f generalizing p v s with
  | zero => simp [Complete] at ok
  | succ f ih =>
    cases im with
    | rest found =>
      exact ⟨p,by simp [expand,found],rfl⟩
    | @lower p v s r bank h found mem sub =>
      have hOK : Complete root f h.base=true := by
        simp only [Complete,found] at ok
        exact List.all_eq_true.mp ok h mem
      obtain ⟨q,hq,eq⟩ := ih h.base (h.u+h.q*v) s hOK sub
      refine ⟨Reparam q h.u h.q,?_,?_⟩
      · simp only [expand,found,List.mem_flatMap,List.mem_map]
        exact ⟨h,mem,q,hq,rfl⟩
      · rw [reparam_eval]
        exact eq
#print axioms imageIn
end NexoR370ImageExpansion
