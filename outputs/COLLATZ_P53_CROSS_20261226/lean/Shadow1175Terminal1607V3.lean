import Shadow1175Cut19BarrierV2

namespace Shadow1175Terminal1607V3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175Cut19BarrierV2 (j root)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def low : Prog := ⟨587384205835,7625597484987⟩
def high : Prog := ⟨15859373557544,205891132094649⟩

theorem normalize (t : Nat) :
    orbit (xp j |>.at t) 20 = high.at t ∧
    orbit (yp j |>.at t) 20 = low.at t :=
  ⟨meet_sound (xp j) 20 high 0 (by decide +kernel) t,
    meet_sound (yp j) 20 low 0 (by decide +kernel) t⟩

theorem signature (t : Nat) : high.at t = 27*low.at t-1 := by
  dsimp [high,low,Prog.at]
  omega

def Guard (t : Nat) : Prop := orbit (high.at t) 16 = orbit (low.at t) 16

theorem leaf_of_meet (t k : Nat) (hit : orbit (high.at t) k = orbit (low.at t) k) :
    Transfer (j.at t) := by
  have l := shift_meet (xp j) 20 high 0 (by decide +kernel) t
  have r := shift_meet low 0 (yp j) 20 (by decide +kernel) t
  rw [xp_at] at l
  rw [yp_at] at r
  intro h
  have z := (converges_shift (high.at t) k).mpr (l h)
  rw [hit] at z
  exact r ((converges_shift (low.at t) k).mp z)

theorem transfer (t : Nat) (hit : Guard t) : Transfer (root.at t) :=
  Shadow1175Cut19BarrierV2.firstLink t (leaf_of_meet t 16 hit)

theorem original (t : Nat) (hit : Guard t) :
    Transfer (1803397266583+2507653251072*(19+256*t)) := by
  have eq : root.at t=1803397266583+2507653251072*(19+256*t) := by
    change 49448809036951+641959232274432*t=_
    omega
  rw [←eq]
  exact transfer t hit

theorem sample (t : Nat) : Guard (24+256*t) := by
  have h8 := meet_sound
    ⟨4957246543829120,52708129816230144⟩ 8
    ⟨183601723845523,1952152956156672⟩ 8 (by decide +kernel) t
  have hi : high.at (24+256*t) = 4957246543829120+52708129816230144*t := by
    dsimp [high,Prog.at]
    omega
  have lo : low.at (24+256*t) = 183601723845523+1952152956156672*t := by
    dsimp [low,Prog.at]
    omega
  unfold Guard
  rw [hi,lo]
  change orbit _ (8+8) = orbit _ (8+8)
  rw [orbit_add,orbit_add]
  exact congrArg (fun x => orbit x 8) h8

theorem witnessUncovered : ¬Guard 0 := by
  unfold Guard
  decide +kernel

theorem witnessCylinder (t : Nat) : ¬Guard (65536*t) := by
  have hi := meet_sound
    ⟨15859373557544,13493281232954916864⟩ 16
    ⟨176414235283,150094635296999121⟩ 0 (by decide +kernel) t
  have lo := meet_sound
    ⟨587384205835,499751156776108032⟩ 16
    ⟨58804745095,50031545098999707⟩ 0 (by decide +kernel) t
  unfold Guard
  dsimp [high,low,Prog.at] at *
  rw [show 15859373557544+205891132094649*(65536*t)=15859373557544+13493281232954916864*t by omega]
  rw [show 587384205835+7625597484987*(65536*t)=587384205835+499751156776108032*t by omega]
  rw [hi,lo]
  change 176414235283+150094635296999121*t ≠ 58804745095+50031545098999707*t
  omega
end Shadow1175Terminal1607V3
