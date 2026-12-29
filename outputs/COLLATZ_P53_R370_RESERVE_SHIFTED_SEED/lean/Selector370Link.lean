import Selector370Core
namespace Pruned370
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Entry where
 | rest (p : Prog)
 | paid (r : Route) (bank : List Prog)
def Entry.key : Entry → Prog
 | .rest p => p
 | .paid r _ => r.p
inductive Index where
 | nil
 | node (e : Entry) (l r : Index)
def less (p q : Prog) : Bool := decide (p.a < q.a ∨ (p.a = q.a ∧ p.d < q.d))
def find : Index → Prog → Option Entry
 | .nil, _ => none
 | .node e l r, p =>
   if p = e.key then some e else if less p e.key then find l p else find r p
def has (t : Index) (p : Prog) : Bool := (find t p).isSome
def Idom (t : Index) (s : Nat) : Prop := ∃ p v, has t p = true ∧ s = p.eval v

def entryOK (root : Index) : Entry → Bool
 | .rest _ => true
 | .paid r bank => RouteOK bank r && bank.all (has root)
def good (root : Index) : Index → Bool
 | .nil => true
 | .node e l r => entryOK root e && good root l && good root r

theorem find_valid (root t : Index) (ok : good root t = true)
 (p : Prog) (e : Entry) (found : find t p = some e) :
 e.key = p ∧ entryOK root e = true := by
 induction t with
 | nil => simp [find] at found
 | node f l r il ir =>
   simp only [good,Bool.and_eq_true] at ok
   simp only [find] at found
   split at found
   next hp =>
     simp only [Option.some.injEq] at found
     subst e
     exact ⟨hp.symm,ok.1.1⟩
   next =>
     split at found
     next => exact il ok.1.2 found
     next => exact ir ok.2 found

def Rem (root : Index) (s : Nat) : Prop := ∃ p v, find root p = some (.rest p) ∧ s = p.eval v

theorem reduce_index (root : Index) (ok : good root root = true)
 (test : ∀ s, Rem root s → Transfer (27*s)) :
 ∀ s, Idom root s → Transfer (27*s) := by
 intro s
 induction s using Nat.strongRecOn with
 | ind s ih =>
   rintro ⟨p,v,hp,eq⟩
   cases he : find root p with
   | none => simp [has,he] at hp
   | some e =>
     obtain ⟨ek,valid⟩ := find_valid root root ok p e he
     cases e with
     | rest q =>
       change q=p at ek
       subst q
       exact test s ⟨p,v,he,eq⟩
     | paid r bank =>
       change r.p=p at ek
       simp only [entryOK,Bool.and_eq_true,List.all_eq_true] at valid
       subst s
       rw [← ek]
       apply route_sound bank r valid.1 v
       intro t lt dom
       obtain ⟨b,bm,u,te⟩:=dom
       exact ih t (by rwa [ek] at lt) ⟨b,u,valid.2 b bm,te⟩

def covers (root : Index) : Tree → Bool
 | .leaf r => r.path.all (fun h => has root h.param)
 | .fork l r => covers root l && covers root r

theorem covers_sound (root : Index) (t : Tree) (ok : covers root t = true)
 (s : Nat) (used : TreeUses t s) : Idom root s := by
 induction t with
 | leaf r =>
   simp only [covers,List.all_eq_true] at ok
   obtain ⟨h,hm,v,eq⟩:=used
   exact ⟨h.param,v,ok h hm,eq⟩
 | fork l r il ir =>
   simp only [covers,Bool.and_eq_true] at ok
   rcases used with hl | hr
   · exact il ok.1 hl
   · exact ir ok.2 hr
end Pruned370
