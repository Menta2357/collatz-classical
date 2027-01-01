import Phase85UnweightedCore
import CentralBridge
import NexoR370Job101ActualSource

namespace R370Y58232
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

def a : Prog := ⟨1131099875562376657917,1891079497931380752384⟩
def j : Prog := ⟨134207651250809339781,224381014647131602944⟩
def Cut (i : Nat) : Prop := ∃ t, i = a.at t
theorem transfer (t : Nat) (source : Transfer (j.at t)) : Transfer (a.at t) := by
  have x := meet_sound (xp a) 17 (xp j) 6 (by decide +kernel) t
  have y := meet_sound (yp j) 47 (yp a) 58 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  intro h
  have hx := (converges_shift (X (a.at t)) 17).mpr h
  rw [x] at hx
  have hy := (converges_shift (Y (j.at t)) 47).mpr
    (source ((converges_shift (X (j.at t)) 6).mp hx))
  rw [y] at hy
  exact (converges_shift (Y (a.at t)) 58).mp hy

theorem aPhase (t : Nat) : a.at t % 2048 = 1021 := by
  dsimp [a,Prog.at]; omega

theorem jPhase (t : Nat) : j.at t % 2048 = 1925 := by
  dsimp [j,Prog.at]; omega

theorem sourceOutsideCut (t : Nat) : ¬Cut (j.at t) := by
  rintro ⟨w,eq⟩
  have p := jPhase t
  rw [eq,aPhase] at p
  contradiction

end R370Y58232

namespace R370Y58232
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

end R370Y58232

namespace R370Y58232
open CentralBridge Phase85Unweighted

theorem originLive (t : Nat) : LiveNow (a.at t) := by
  exact (NexoPhase1021Live.livePhase a t (by decide +kernel) (by decide +kernel) (aPhase t)).1

theorem sourceHistory (t : Nat) :
    LiveNow (j.at t) ∧ ¬Joint1001.Candidate (j.at t) := by
  obtain ⟨neighbor, direct, favorable⟩ :=
    NexoR370Job101ActualSource.exclusions (j.at t) (jPhase t)
  exact NexoPhase1021Live.alive (p := j) (w := t) (by decide +kernel)
    (by decide +kernel) neighbor direct favorable

theorem sourceLive (t : Nat) : LiveNow (j.at t) := (sourceHistory t).1

end R370Y58232
