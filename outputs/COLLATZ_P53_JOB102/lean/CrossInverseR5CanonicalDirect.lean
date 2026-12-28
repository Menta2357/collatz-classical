import CrossInverseV8R5Adaptive
namespace CrossInverseR5CanonicalDirect
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open CrossInverseV8R5Adaptive
set_option maxHeartbeats 1500000
def guard (x : Nat) : Prop := meet ⟨x%4096,4096⟩ 12 ⟨9*(x%4096)+2,9*4096⟩ 12=true
instance (x : Nat) : Decidable (guard x) := by unfold guard; infer_instance
theorem hit (x : Nat) (G : guard x) : orbit x 12=orbit (9*x+2) 12 := by
  have H := meet_sound ⟨x%4096,4096⟩ 12 ⟨9*(x%4096)+2,9*4096⟩ 12 G (x/4096)
  dsimp [Prog.at] at H
  have E := Nat.mod_add_div x 4096
  rw [show x%4096+4096*(x/4096)=x by omega,
      show 9*(x%4096)+2+36864*(x/4096)=9*x+2 by omega] at H
  exact H
theorem fourLift (x : Nat) (H : Converges x → Converges (9*x+2)) : P (4*x) := by
  have L := shift_meet ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) x
  have R := shift_meet ⟨2,9⟩ 0 ⟨2,12⟩ 2 (by decide +kernel) x
  dsimp [Prog.at] at L R
  unfold P
  simp only [Nat.zero_add,Nat.one_mul] at L
  intro h
  have B := H (L h)
  have F := R (by simpa only [Nat.add_comm] using B)
  rwa [show 3*(4*x)+2=2+12*x by omega]
theorem pay (w h b x : Nat) (E : p w=2^h*(b+1)-1)
    (F : 3^h*(b+1)-1=4*x) (G : guard x) :
    Transfer (Shadow1175Cut19BarrierV2.root.at (65536*(5+8*w))) := by
  apply bridge w
  rw [E]
  apply lift h b
  rw [F]
  apply fourLift
  intro H
  have H' := (converges_shift x 12).mpr H
  rw [hit x G] at H'
  exact (converges_shift (9*x+2) 12).mp H'
end CrossInverseR5CanonicalDirect
