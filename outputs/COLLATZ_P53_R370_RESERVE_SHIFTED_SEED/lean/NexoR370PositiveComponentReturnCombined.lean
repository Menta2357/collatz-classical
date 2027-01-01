import NexoR370PositiveComponentReturn
namespace NexoR370PositiveComponentReturnCombined
open Pruned370 Selector370Data
open NexoR370PositiveComponentUniform (Hit target bank route ok inRoot)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def NewRem (s : Nat) : Prop := Rem root s ∧ ¬Hit s ∧ ¬NexoR370PositiveComponentAdaptive.Hit s ∧ ¬NexoR370PositiveComponentReturn.Hit s
def Test : Prop := ∀s, NewRem s → Transfer (27*s)
theorem reduce (test : Test) : ∀ s, Idom root s → Transfer (27*s) := by
 intro s
 induction s using Nat.strongRecOn with
 | ind s ih =>
   rintro ⟨p,v,hp,eq⟩
   cases he : find root p with
   | none => simp [has,he] at hp
   | some e =>
     obtain ⟨ek,valid⟩ := find_valid root root Selector370Good.rootGood p e he
     cases e with
     | rest q =>
       change q=p at ek
       subst q
       by_cases h : Hit s
       · obtain ⟨w,ew⟩:=h
         have hh : Transfer (27*target.eval w) :=
           route_sound bank route ok w (fun t lt dom => by
             obtain ⟨b,bm,u,te⟩:=dom
             exact ih t (by rwa [ew]) ⟨b,u,List.all_eq_true.mp inRoot b bm,te⟩)
         rwa [←ew] at hh
       · by_cases h2 : NexoR370PositiveComponentAdaptive.Hit s
         · obtain ⟨z,g,ez⟩:=h2
           have Hp := NexoR370PositiveComponentAdaptive.pay z g (fun t lt dom => ih t (by rwa [ez]) dom)
           rwa [←ez] at Hp
         · by_cases h3 : NexoR370PositiveComponentReturn.Hit s
           · obtain ⟨z,g,ez⟩:=h3
             have Hp := NexoR370PositiveComponentReturn.pay z g (fun t lt dom => ih t (by rwa [ez]) dom)
             rwa [←ez] at Hp
           · exact test s ⟨⟨p,v,he,eq⟩,h,h2,h3⟩
     | paid r bank =>
       change r.p=p at ek
       simp only [entryOK,Bool.and_eq_true,List.all_eq_true] at valid
       subst s
       rw [← ek]
       apply route_sound bank r valid.1 v
       intro t lt dom
       obtain ⟨b,bm,u,te⟩:=dom
       exact ih t (by rwa [ek] at lt) ⟨b,u,valid.2 b bm,te⟩
theorem equivalent : Test ↔ Selector370Final.Test := by
 constructor
 · intro h s rem
   obtain ⟨p,v,found,eq⟩:=rem
   exact reduce h s ⟨p,v,by simp [has,found],eq⟩
 · intro h s rem
   exact h s rem.1

#print axioms equivalent
end NexoR370PositiveComponentReturnCombined
