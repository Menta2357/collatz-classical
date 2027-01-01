import Job48CommonDeepDelta
namespace HistoricTargetGet167
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open JointGate92V7Last22Guard (target)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem uniform (t : Nat) (get : Rest28Triple.Get (target t)) : Transfer (target t)  := by
  have gp : Rest28Triple.Get (4098131463859197+11399736556781568*t) := get
  have hp : Transfer ((⟨34656115801363,96402615118848⟩ : Prog).at t) :=
    Rest28Triple.pay (a:=4098131463859197) (d:=11399736556781568) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) gp
  have hq : Transfer ((⟨109530440063571,304679870005248⟩ : Prog).at t) :=
    Rest28Triple.pay (a:=4098131463859197) (d:=11399736556781568) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) gp
  have e0 := shift_meet (xp ⟨4098131463859197,11399736556781568⟩) 41 (xp ⟨34656115801363,96402615118848⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨34656115801363,96402615118848⟩) 10 (xp ⟨109530440063571,304679870005248⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨109530440063571,304679870005248⟩) 7 (yp ⟨4098131463859197,11399736556781568⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (hq (e1 (hp (e0 hx))))
#print axioms uniform
end HistoricTargetGet167
