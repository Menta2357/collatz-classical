import Shadow1175Terminal1607V3

namespace Shadow1175Inverse1607
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175Cut19BarrierV2 (j root)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def z : Prog := ⟨58804745095,50031545098999707⟩
def high : Prog := ⟨176414235283,150094635296999121⟩

theorem signature (v : Nat) : high.at v = 3*z.at v-2 := by
  dsimp [high,z,Prog.at]
  omega

def Hit (w : Nat) : Prop := orbit (3*w-2) 16 = orbit w 16

private theorem terminal (m : Nat) (ok : Hit (1+m)) :
    Converges (1+3*m) → Converges (1+m) := by
  unfold Hit at ok
  rw [show 3*(1+m)-2=1+3*m by omega] at ok
  intro h
  have H := (converges_shift (1+3*m) 16).mpr h
  rw [ok] at H
  exact (converges_shift (1+m) 16).mp H

theorem inverseNormalize (h b : Nat) (ok : Hit (1+3^h*b)) :
    Converges (1+3*(4^h*b)) → Converges (1+4^h*b) := by
  induction h generalizing b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at ok ⊢
    exact terminal b ok
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at ok ⊢
    have H := ih (3*b) ok
    have hl := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*b)
    have hr := shift_meet ⟨1,12⟩ 2 ⟨1,9⟩ 0 (by decide +kernel) (4^h*b)
    dsimp [Prog.at] at hl hr
    rw [show 4^h*(4*b)=4*(4^h*b) by ac_rfl]
    rw [show 3*(4*(4^h*b))=12*(4^h*b) by omega]
    have hn : 4^h*(3*b)=3*(4^h*b) := by ac_rfl
    rw [hn] at H
    rw [show 3*(3*(4^h*b))=9*(4^h*b) by omega] at H
    exact fun a => hl (H (hr a))

def Guard (v : Nat) : Prop :=
  ∃ h b : Nat, z.at v=1+4^h*b ∧ Hit (1+3^h*b)

theorem auxiliary (v : Nat) (g : Guard v) : Transfer (j.at (65536*v)) := by
  have l := shift_meet (xp ⟨10430608156231,135413275557888*65536⟩) 36 high 0
    (by decide +kernel) v
  have r := shift_meet z 0 (yp ⟨10430608156231,135413275557888*65536⟩) 36
    (by decide +kernel) v
  rw [xp_at] at l
  rw [yp_at] at r
  have E : (⟨10430608156231,135413275557888*65536⟩ : Prog).at v =
      j.at (65536*v) := by
    dsimp [Prog.at,j]
    omega
  rw [E,signature] at l
  rw [E] at r
  obtain ⟨h,b,eq,hg⟩ := g
  rw [eq,show 3*(1+4^h*b)-2=1+3*(4^h*b) by omega] at l
  rw [eq] at r
  exact fun H => r (inverseNormalize h b hg (l H))

theorem transfer (v : Nat) (g : Guard v) :
    Transfer (1803397266583+2507653251072*(19+256*(65536*v))) := by
  have eq : root.at (65536*v)=1803397266583+2507653251072*(19+256*(65536*v)) := by
    dsimp [root,Prog.at]
    omega
  rw [←eq]
  exact Shadow1175Cut19BarrierV2.firstLink _ (auxiliary v g)

-- The two comparison clocks are fixed. The normalization height is arbitrary.
theorem liftedSample (v : Nat) : Guard (146+131072*v) := by
  refine ⟨1,1826151410814675579+1639433669804022398976*v,?_,?_⟩
  · dsimp [z,Prog.at]
    omega
  · have H := meet_sound
      ⟨16435362697332080212,14754903028236201590784⟩ 15
      ⟨5478454232444026738,4918301009412067196928⟩ 15 (by decide +kernel) v
    unfold Hit
    have hl : 1+3^1*(1826151410814675579+1639433669804022398976*v) =
        5478454232444026738+4918301009412067196928*v := by omega
    rw [hl,show 3*(5478454232444026738+4918301009412067196928*v)-2=
        16435362697332080212+14754903028236201590784*v by omega]
    change orbit _ (15+1)=orbit _ (15+1)
    rw [orbit_add,orbit_add]
    exact congrArg (fun x => orbit x 1) H

theorem zeroVeto : ¬Guard 0 := by
  rintro ⟨h,b,e,H⟩
  have E : 58804745095=1+4^h*b := by simpa [z,Prog.at] using e
  cases h with
  | zero =>
      have B : b=58804745094 := by simp at E; omega
      subst b
      unfold Hit at H
      exact (by decide +kernel : ¬(orbit (3*(1+3^0*58804745094)-2) 16 =
        orbit (1+3^0*58804745094) 16)) H
  | succ h =>
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 4 b, ←Nat.mul_assoc] at E
      omega

end Shadow1175Inverse1607
