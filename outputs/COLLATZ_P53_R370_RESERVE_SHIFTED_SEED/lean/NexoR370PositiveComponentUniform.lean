import Selector370Final
namespace NexoR370PositiveComponentUniform
open Pruned370 Selector370Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def target : Prog := ⟨229848,262144⟩
def s1 : Prog := ⟨27272,31104⟩
def s2 : Prog := ⟨40908,46656⟩
def bank : List Prog := [⟨8,128⟩,⟨12,192⟩]
def route : Route := ⟨target,0,0,[
  ⟨⟨s2,16,4,6,yp s1,7⟩,⟨12,192⟩,213,243⟩,
  ⟨⟨s1,0,0,0,xp target,11⟩,⟨8,128⟩,213,243⟩]⟩
theorem ok : RouteOK bank route = true := by decide +kernel
theorem inRoot : bank.all (has root)=true := by decide +kernel
def Hit (s : Nat) : Prop := ∃ v, s=target.eval v
def NewRem (s : Nat) : Prop := Rem root s ∧ ¬Hit s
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
       · exact test s ⟨⟨p,v,he,eq⟩,h⟩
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
#print axioms ok

#print axioms equivalent
end NexoR370PositiveComponentUniform
