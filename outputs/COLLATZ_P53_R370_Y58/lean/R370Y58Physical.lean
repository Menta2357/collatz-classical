import Phase85UnweightedCore

namespace R370Y58
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

def a : Prog := ⟨41589053708906265597,630359832643793584128⟩
def j : Prog := ⟨4934638696906358661,74793671549043867648⟩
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

end R370Y58
