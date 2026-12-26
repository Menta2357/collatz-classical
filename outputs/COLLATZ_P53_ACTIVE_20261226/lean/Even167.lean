import Exit167
namespace Even167
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def t (w : Nat) := 1+2048*w
theorem terminal (w : Nat) : Transfer (Exit167.b (t w)) := by
  let f : Prog := ⟨18236498332269692580,24898898860148590184448⟩
  have m := shift_meet (xp f) 6 (yp f) 6 (by decide +kernel) w
  rw [xp_at,yp_at] at m
  rw [show Exit167.b (t w)=f.at w by dsimp [Exit167.b,t,f,Prog.at]; omega]
  exact fun h => m h
theorem reduced (w : Nat) (hc : Transfer (Exit167.c (t w))) :
    Transfer (Exit167.a (3+4096*w)) := by
  rw [show 3+4096*w=1+2*t w by unfold t; omega]
  exact Exit167.odd _ (terminal w) hc
end Even167
