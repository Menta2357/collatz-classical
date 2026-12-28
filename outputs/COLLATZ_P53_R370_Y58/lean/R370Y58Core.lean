import R370Y58Physical
import CentralBridge

namespace R370Y58
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

def Updated (prior : Nat → Prop) (i : Nat) : Prop := prior i ∨ Cut i
def Exterior (prior : Nat → Prop) : Prop := Rest (Updated prior)

theorem restore (prior : Nat → Prop)
    (live : ∀ t, LiveNow (j.at t))
    (retained : ∀ t, ¬prior (j.at t))
    (ext : Exterior prior) :
    Rest prior := by
  intro i hi old
  by_cases cut : Cut i
  · obtain ⟨t,rfl⟩ := cut
    exact transfer t (ext _ (live t) (fun h => h.elim (retained t) (sourceOutsideCut t)))
  · exact ext i hi (fun h => h.elim old cut)

theorem remaining_iff (prior : Nat → Prop)
    (live : ∀ t, LiveNow (j.at t))
    (retained : ∀ t, ¬prior (j.at t)) :
    Rest prior ↔ Exterior prior :=
  ⟨fun rem i hl hn => rem i hl (fun h => hn (.inl h)), restore prior live retained⟩

theorem delta_iff (prior : Nat → Prop)
    (fresh : ∀ t, LiveNow (a.at t) ∧ ¬prior (a.at t))
    (i : Nat) :
    (LiveNow i ∧ ¬prior i ∧ Updated prior i) ↔ Cut i := by
  constructor
  · rintro ⟨_,out,old|cut⟩
    · exact (out old).elim
    · exact cut
  · rintro ⟨t,rfl⟩
    exact ⟨(fresh t).1,(fresh t).2,.inr ⟨t,rfl⟩⟩

end R370Y58
