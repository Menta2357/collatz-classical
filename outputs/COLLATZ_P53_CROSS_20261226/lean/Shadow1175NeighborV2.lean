import Shadow1175TerminalCompositionV2
import Offset2Expanded

namespace Shadow1175NeighborV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem bridge (r x y : Prog)
    (hx : meet (xp r) 24 x 0=true) (hy : meet (yp r) 24 y 0=true)
    (t : Nat) (pay : Converges (x.at t) → Converges (y.at t)) :
    Transfer (r.at t) := by
  have l := shift_meet (xp r) 24 x 0 hx t
  have R := meet_sound (yp r) 24 y 0 hy t
  rw [xp_at] at l
  rw [yp_at] at R
  intro start
  have C := pay (l start)
  apply (converges_shift _ 24).mp
  rw [R]
  exact C

def NeighborGuard (y : Nat) : Prop :=
  y%2=1 ∨ (y%2=0 ∧ ReverseQ64.GoodQ (y/2))

theorem reverseNeighbor (y : Nat) (guard : NeighborGuard y) :
    Converges (3*y+1) → Converges y := by
  rcases guard with odd|⟨even,g⟩
  · have H := shift_meet ⟨4,6⟩ 1 ⟨1,2⟩ 1 (by decide +kernel) (y/2)
    dsimp [Prog.at] at H
    rwa [show 4+6*(y/2)=3*y+1 by omega,show 1+2*(y/2)=y by omega] at H
  · have l := shift_meet ⟨1,6⟩ 1 ⟨2,9⟩ 0 (by decide +kernel) (y/2)
    have r := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) (y/2)
    dsimp [Prog.at] at l r
    rw [show 1+6*(y/2)=3*y+1 by omega] at l
    rw [show 0+1*(y/2)=y/2 by omega,show 0+2*(y/2)=y by omega] at r
    exact fun h => r (ReverseQ64.bridge _ g (by simpa only [Nat.add_comm] using l h))

theorem r9 (t : Nat) (g : NeighborGuard (2316074432620+7625597484987*t)) : Transfer (24372276526231+80244904034304*t) := by
  apply bridge (⟨24372276526231,80244904034304⟩ : Prog) ⟨6948223297861,22876792454961⟩ ⟨2316074432620,7625597484987⟩
    (by decide +kernel) (by decide +kernel) t
  change Converges (6948223297861+22876792454961*t) → Converges (2316074432620+7625597484987*t)
  rw [show 6948223297861+22876792454961*t=3*(2316074432620+7625597484987*t)+1 by omega]
  exact reverseNeighbor _ g

theorem r19 (t : Nat) (g : NeighborGuard (1566357882226+2541865828329*t)) : Transfer (49448809036951+80244904034304*t) := by
  apply bridge (⟨49448809036951,80244904034304⟩ : Prog) ⟨4699073646679,7625597484987⟩ ⟨1566357882226,2541865828329⟩
    (by decide +kernel) (by decide +kernel) t
  change Converges (4699073646679+7625597484987*t) → Converges (1566357882226+2541865828329*t)
  rw [show 4699073646679+7625597484987*t=3*(1566357882226+2541865828329*t)+1 by omega]
  exact reverseNeighbor _ g

theorem odd9 (t : Nat) (h : t%2=1) :
    Transfer (24372276526231+80244904034304*t) :=
  r9 t (Or.inl (by omega))

theorem odd19 (t : Nat) (h : t%2=1) :
    Transfer (49448809036951+80244904034304*t) :=
  r19 t (Or.inl (by omega))

end Shadow1175NeighborV2
