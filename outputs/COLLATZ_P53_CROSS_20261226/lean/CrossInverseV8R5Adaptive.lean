import CrossInverseV8R1Final
namespace CrossInverseV8R5Adaptive
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
def P (p : Nat) : Prop := Converges p → Converges (3*p+2)
theorem oddLift (n : Nat) (hyp : P (3*n+2)) : P (2*n+1) := by
  have H := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) n
  have L := shift_meet ⟨8,9⟩ 0 ⟨5,6⟩ 1 (by decide +kernel) n
  dsimp [Prog.at] at H L
  unfold P at hyp ⊢
  intro h
  have H' := H (by simpa only [Nat.add_comm] using h)
  have G := hyp (by simpa only [Nat.add_comm] using H')
  have G' : Converges (8+9*n) := by
    rwa [show 8+9*n=3*(3*n+2)+2 by omega]
  have Q := L G'
  rwa [show 3*(2*n+1)+2=5+6*n by omega]
theorem evenMeet (n : Nat) : P (4*n+2) := by
  have H := shift_meet ⟨2,4⟩ 2 ⟨8,12⟩ 2 (by decide +kernel) n
  dsimp [Prog.at] at H
  unfold P
  rw [show 3*(4*n+2)+2=8+12*n by omega]
  simpa only [Nat.add_comm] using H
theorem lift (h b : Nat) (hyp : P (3^h*(b+1)-1)) : P (2^h*(b+1)-1) := by
  induction h generalizing b with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using hyp
  | succ h ih =>
      have hp : 0<2^h*(b+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      have A : 2^(h+1)*(b+1)=2*(2^h*(b+1)) := by
        rw [Nat.pow_succ]
        ac_rfl
      have B : 3^(h+1)*(b+1)=3^h*(3*b+2+1) := by
        rw [Nat.pow_succ,Nat.mul_assoc,show 3*(b+1)=3*b+2+1 by omega]
      have C : 2^h*(3*b+2+1)=3*(2^h*(b+1)) := by
        rw [show 3*b+2+1=3*(b+1) by omega]
        ac_rfl
      rw [B] at hyp
      have L := ih (3*b+2) hyp
      rw [C,show 3*(2^h*(b+1))-1=3*(2^h*(b+1)-1)+2 by omega] at L
      have H := oddLift (2^h*(b+1)-1) L
      rwa [A,show 2*(2^h*(b+1))-1=2*(2^h*(b+1)-1)+1 by omega]
theorem direct (h b : Nat) (guard : (3^h*(b+1)-1)%4=2) : P (2^h*(b+1)-1) := by
  apply lift h b
  have eq : 3^h*(b+1)-1=4*((3^h*(b+1)-1)/4)+2 := by omega
  rw [eq]
  exact evenMeet _
def p (w : Nat) := 93809169112403861+150094635296999121*w
def root : Prog := ⟨210357250680494917711,336571521970697404416⟩
theorem bridge (w : Nat) (H : P (p w)) : Transfer (Shadow1175Cut19BarrierV2.root.at (65536*(5+8*w))) := by
  apply Shadow1175DifferenceFourProgression.bridge _
  have L := shift_meet ⟨750473352899230888,1200757082375992968⟩ 3 ⟨93809169112403861,150094635296999121⟩ 0 (by decide +kernel) w
  have R := shift_meet ⟨281427507337211585,450283905890997363⟩ 0 ⟨250157784299743630,400252360791997656⟩ 3 (by decide +kernel) w
  dsimp [Prog.at] at L R
  rw [show 3*Shadow1175Inverse1607.z.at (5+8*w)-2=750473352899230888+1200757082375992968*w by dsimp [Shadow1175Inverse1607.z,Prog.at]; omega]
  rw [show Shadow1175Inverse1607.z.at (5+8*w)=250157784299743630+400252360791997656*w by dsimp [Shadow1175Inverse1607.z,Prog.at]; omega]
  unfold P at H
  intro h
  have A := H (L h)
  unfold p at A
  exact R (by simpa only [show ∀ w : Nat, 3*(93809169112403861+150094635296999121*w)+2=281427507337211585+450283905890997363*w by intro w; omega] using A)
theorem pay (w h b : Nat) (eq : p w=2^h*(b+1)-1) (guard : (3^h*(b+1)-1)%4=2) :
    Transfer (Shadow1175Cut19BarrierV2.root.at (65536*(5+8*w))) := by
  apply bridge w
  rw [eq]
  exact direct h b guard
end CrossInverseV8R5Adaptive
