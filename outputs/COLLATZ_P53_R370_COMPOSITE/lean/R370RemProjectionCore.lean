import NexoRootMinimumCombined

namespace R370RemProjection
open Pruned370 Selector370Data Selector370Good
open NexoRootMinimumCombined NexoReserveMinimalOneArm NexoRootMinimumPartition
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Image (root : Index) : Prog → Nat → Nat → Prop
  | rest {p v} (h : find root p = some (.rest p)) :
      Image root p v (p.eval v)
  | lower {p v s r bank h} (found : find root p = some (.paid r bank))
      (mem : h ∈ r.hs) (sub : Image root h.base (h.u+h.q*v) s) :
      Image root p v s

theorem transferViaImages (root : Index) (ok : good root root = true)
    (test : Nat → Prop) (pay : ∀ s, test s → Transfer (27*s)) (n : Nat) :
    ∀ p v, n = p.eval v → has root p = true →
      (∀ s, Image root p v s → test s) → Transfer (27*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p v eq hp cover
    cases found : find root p with
    | none => simp [has,found] at hp
    | some e =>
      obtain ⟨key,valid⟩ := find_valid root root ok p e found
      cases e with
      | rest q =>
        change q=p at key
        subst q
        subst n
        exact pay _ (cover _ (Image.rest found))
      | paid r bank =>
        change r.p=p at key
        simp only [entryOK,Bool.and_eq_true] at valid
        subst n
        simp only [RouteOK,Bool.and_eq_true,List.all_eq_true] at valid
        intro hx
        have cx : Conv ((xp r.p).eval v) := by rwa [xp_eval, key]
        have cy := path_sound (yp r.p) (xp r.p) r.last r.dest
          (r.hs.map LowerHop.hop) valid.1.1 v (by
            intro h hm
            obtain ⟨g,gm,rfl⟩ := List.mem_map.mp hm
            obtain ⟨bm,he,ha,hd⟩ := by
              simpa only [lowerOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
                using valid.1.2 g gm
            rw [he,reparam_eval]
            have lt : g.hop.param.eval v < p.eval v := by
              rw [←key]
              exact (lower_valid bank r.p g (valid.1.2 g gm) v).2
            rw [he,reparam_eval] at lt
            exact ih _ lt g.base _ rfl (valid.2 _ bm) fun s sub =>
              cover s (Image.lower found gm sub)) cx
        rwa [yp_eval,key] at cy

def seeds : Gate → Tree → List Prog
  | .rest, .leaf r => r.path.map Hop.param
  | .fork gl gr, .fork tl tr => seeds gl tl ++ seeds gr tr
  | _, _ => []

def aligned : Gate → Tree → Bool
  | .paid _, .leaf _ => true
  | .rest, .leaf _ => true
  | .fork gl gr, .fork tl tr => aligned gl tl && aligned gr tr
  | _, _ => false

def Selected (bank : List Prog) (s : Nat) : Prop :=
  ∃ p ∈ bank, ∃ v, Image root p v s

theorem exclude (a d : Nat) (g : Gate) (t : Tree)
    (matchOK : aligned g t = true) (gateOK : ok a d g = true)
    (treeValid : treeOK a d t = true) (covered : covers root t = true)
    (pay : ∀ s, Selected (seeds g t) s → Transfer (27*s)) (v : Nat) :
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
        exact transferViaImages root rootGood (Selected (seeds .rest (.leaf r))) pay
          _ h.param v rfl hroot fun s hs => ⟨h.param,List.mem_map_of_mem hm,v,hs⟩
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
          rw [← Nat.mul_assoc,Nat.mul_comm d 2]
        rw [eq]
        exact il a (2*d) tl matchOK.1 gateOK.1 treeValid.1 covered.1
          (fun s ⟨p,hp,w,hs⟩ => pay s
            ⟨p,List.mem_append_left _ hp,w,hs⟩) (v/2)
      · have eq : a+d*v=a+d+(2*d)*(v/2) := by
          conv => lhs; rw [show v=1+2*(v/2) by omega]
          rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
        rw [eq]
        exact ir (a+d) (2*d) tr matchOK.2 gateOK.2 treeValid.2 covered.2
          (fun s ⟨p,hp,w,hs⟩ => pay s
            ⟨p,List.mem_append_right _ hp,w,hs⟩) (v/2)


end R370RemProjection
