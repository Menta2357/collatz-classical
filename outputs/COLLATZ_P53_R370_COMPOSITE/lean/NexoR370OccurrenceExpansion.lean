import NexoR370ImageExpansion
namespace NexoR370OccurrenceExpansion
open Pruned370 Selector370Data R370RemProjection NexoRootMinimumPartition
open NexoR370ParameterProjection NexoR370ImageExpansion
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Occurrences (a d : Nat) (g : Gate) (t : Tree) : List (Prog × Prog) :=
  match g,t with
  | .rest,.leaf r => r.path.flatMap (fun h => (expand root 3 h.param).map (fun q => (⟨a,d⟩,q)))
  | .fork gl gr,.fork tl tr => Occurrences a (2*d) gl tl ++ Occurrences (a+d) (2*d) gr tr
  | _,_ => []
theorem occur (a d : Nat) (g : Gate) (t : Tree) (n s : Nat)
    (complete : (seeds g t).all (Complete root 3)=true)
    (needed : NeededAt a d g t n s) :
    ∃ p q, (p,q) ∈ Occurrences a d g t ∧ ∃ v, n=p.eval v ∧ s=q.eval v := by
  induction g generalizing a d t with
  | paid r => cases t <;> simp [NeededAt] at needed
  | rest =>
    cases t with
    | fork => simp [NeededAt] at needed
    | leaf r =>
      obtain ⟨v,en,h,hm,im⟩ := needed
      have c : Complete root 3 h.param=true := by
        apply List.all_eq_true.mp complete h.param
        exact List.mem_map_of_mem hm
      obtain ⟨q,hq,eq⟩:=imageIn root 3 h.param v s c im
      refine ⟨⟨a,d⟩,q,?_,v,en,eq⟩
      simp only [Occurrences,List.mem_flatMap,List.mem_map]
      exact ⟨h,hm,q,hq,rfl⟩
  | fork gl gr il ir =>
    cases t with
    | leaf => simp [NeededAt] at needed
    | fork tl tr =>
      simp only [seeds,List.all_append,Bool.and_eq_true] at complete
      rcases needed with hl | hr
      · obtain ⟨p,q,m,v,e₁,e₂⟩:=il a (2*d) tl complete.1 hl
        exact ⟨p,q,List.mem_append_left _ m,v,e₁,e₂⟩
      · obtain ⟨p,q,m,v,e₁,e₂⟩:=ir (a+d) (2*d) tr complete.2 hr
        exact ⟨p,q,List.mem_append_right _ m,v,e₁,e₂⟩
def occurrences : List (Prog × Prog) := Occurrences 3 4 partition rootTree
theorem projectedIn (complete : selectedBank.all (Complete root 3)=true) (s : Nat) (h : Projected s) :
    ∃ p q, (p,q) ∈ occurrences ∧ ∃ v, NexoRootMinimumRefine2.Candidate (p.eval v) ∧ s=q.eval v := by
  obtain ⟨n,cn,needed⟩ := h
  obtain ⟨p,q,m,v,e₁,e₂⟩ := occur 3 4 partition rootTree n s complete needed
  exact ⟨p,q,m,v,e₁ ▸ cn,e₂⟩
#print axioms occur
#print axioms projectedIn
end NexoR370OccurrenceExpansion
