import R370RemProjection
import NexoRootMinimumRefine2
namespace NexoR370ParameterProjection
open Pruned370 Selector370Data Selector370Good
open NexoReserveMinimalOneArm NexoRootMinimumPartition R370RemProjection
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def NeededAt (a d : Nat) (g : Gate) (t : Tree) (n s : Nat) : Prop :=
  match g,t with
  | .rest,.leaf r => ∃ v, n=a+d*v ∧ ∃ h ∈ r.path, Image root h.param v s
  | .fork gl gr,.fork tl tr => NeededAt a (2*d) gl tl n s ∨ NeededAt (a+d) (2*d) gr tr n s
  | _,_ => False
theorem excludeAt (a d : Nat) (g : Gate) (t : Tree)
    (matchOK : aligned g t=true) (gateOK : ok a d g=true)
    (treeValid : treeOK a d t=true) (covered : covers root t=true) (v : Nat)
    (pay : ∀ s, NeededAt a d g t (a+d*v) s → Transfer (27*s)) :
    ¬MinimalBad (a+d*v) := by
  induction g generalizing a d t v with
  | paid r =>
    have H := of_decide_eq_true gateOK
    change r.a=a ∧ r.d=d ∧ NexoRootInverseFullLeaf.Good r at H
    have X := NexoRootInverseFullLeaf.sound r H.2.2 v
    unfold NexoRootInverseFullLeaf.target Prog.eval at X
    rwa [H.1,H.2.1] at X
  | rest =>
    cases t with
    | fork => simp [aligned] at matchOK
    | leaf r =>
      intro bad
      simp only [treeOK,rowOK,Bool.and_eq_true,decide_eq_true_eq] at treeValid
      obtain ⟨⟨hp,hl,_,hd⟩,path⟩ := treeValid
      apply bad.2.1
      apply path_sound ⟨a,d⟩ r.target r.last r.dest _ path v
      · intro h hm
        have hroot := List.all_eq_true.mp covered h hm
        exact transferViaImages root rootGood (NeededAt a d .rest (.leaf r) (a+d*v)) pay
          _ h.param v rfl hroot fun s hs => ⟨v,rfl,h,hm,hs⟩
      · exact bad.2.2 _ (by unfold Prog.eval; omega)
          (Nat.add_lt_add_of_lt_of_le hl (Nat.mul_le_mul_right v hd))
  | fork gl gr il ir =>
    cases t with
    | leaf => simp [aligned] at matchOK
    | fork tl tr =>
      simp only [aligned,ok,treeOK,covers,Bool.and_eq_true] at matchOK gateOK treeValid covered
      by_cases even : v%2=0
      · have eq : a+d*v=a+(2*d)*(v/2) := by
          conv => lhs; rw [show v=2*(v/2) by omega]
          rw [←Nat.mul_assoc,Nat.mul_comm d 2]
        rw [eq]
        exact il a (2*d) tl matchOK.1 gateOK.1 treeValid.1 covered.1 (v/2)
          (fun s hs => pay s (Or.inl (eq.symm ▸ hs)))
      · have eq : a+d*v=a+d+(2*d)*(v/2) := by
          conv => lhs; rw [show v=1+2*(v/2) by omega]
          rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
        rw [eq]
        exact ir (a+d) (2*d) tr matchOK.2 gateOK.2 treeValid.2 covered.2 (v/2)
          (fun s hs => pay s (Or.inr (eq.symm ▸ hs)))
def Projected (s : Nat) : Prop :=
  ∃ n, NexoRootMinimumRefine2.Candidate n ∧ NeededAt 3 4 partition rootTree n s
theorem classicalClosure (treeValid : treeOK 3 4 rootTree=true) (covered : covers root rootTree=true)
    (pay : ∀ s, Projected s → Transfer (27*s)) :
    ∀ n, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n := by
  apply NexoRootMinimumRefine2.classicalClosure
  intro n cand bad
  have H := NexoR370BoundedWitness.min_phase n bad
  have eq : n=3+4*(n/4) := by omega
  apply excludeAt 3 4 partition rootTree R370RemProjection.matchOK checked treeValid covered (n/4)
    (fun s hs => pay s ⟨n,cand,eq.symm ▸ hs⟩)
  rwa [←eq]
#print axioms excludeAt
#print axioms classicalClosure
end NexoR370ParameterProjection
