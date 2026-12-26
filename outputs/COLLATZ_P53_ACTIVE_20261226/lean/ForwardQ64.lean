import ReverseAdaptiveQ64
namespace ForwardQ64
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem terminal (d : Nat) (ok : ReverseQ64.Terminal d) : Converges (1+d) → Converges (2+3*d) := by
  unfold ReverseQ64.Terminal at ok
  rcases ok with h|h|h|h|h|h|h
  · have z := shift_meet ⟨3,64⟩ 6 ⟨8,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 8+192*(d/64)=2+3*d by omega, show 3+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨15,64⟩ 6 ⟨44,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 44+192*(d/64)=2+3*d by omega, show 15+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨19,64⟩ 6 ⟨56,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 56+192*(d/64)=2+3*d by omega, show 19+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨23,64⟩ 6 ⟨68,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 68+192*(d/64)=2+3*d by omega, show 23+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨35,64⟩ 6 ⟨104,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 104+192*(d/64)=2+3*d by omega, show 35+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨51,64⟩ 6 ⟨152,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 152+192*(d/64)=2+3*d by omega, show 51+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨55,64⟩ 6 ⟨164,192⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 164+192*(d/64)=2+3*d by omega, show 55+64*(d/64)=1+d by omega] at z
theorem descend (n d : Nat) (ok : ReverseQ64.Terminal (3^n*d)) :
    Converges (1+4^n*d) → Converges (2+3*(4^n*d)) := by
  induction n generalizing d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at ok ⊢
    exact terminal d ok
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at ok
    rw [Nat.pow_succ,Nat.mul_assoc,show 4^n*(4*d)=4*(4^n*d) by ac_rfl]
    have step := ih (3*d) ok
    rw [show 4^n*(3*d)=3*(4^n*d) by ac_rfl] at step
    have l := shift_meet ⟨2,9⟩ 0 ⟨2,12⟩ 2 (by decide +kernel) (4^n*d)
    have r := shift_meet ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) (4^n*d)
    dsimp [Prog.at] at l r
    rw [show 3*(4*(4^n*d))=12*(4^n*d) by omega]
    rw [show 3*(3*(4^n*d))=9*(4^n*d) by omega] at step
    exact fun a => l (step (r a))


def MinusGuard (u : Nat) : Prop := ∃ n d : Nat, u=1+4^n*d ∧ ReverseQ64.Terminal (3^n*d)
theorem minus (u : Nat) (g : MinusGuard u) : Converges u → Converges (3*u-1) := by
  obtain ⟨n,d,rfl,ok⟩ := g
  have H := descend n d ok
  rw [show 3*(1+4^n*d)-1=2+3*(4^n*d) by omega]
  exact H

def AdjGuard (u : Nat) : Prop :=
  (∃ q, u=2*q ∧ ReverseAdaptiveQ64.Guard q) ∨
  (∃ q, u=2*q+1 ∧ MinusGuard (q+1))
theorem adjacent (u : Nat) (g : AdjGuard u) : Converges (u+1) → Converges u := by
  rcases g with ⟨q,rfl,h⟩|⟨q,rfl,h⟩
  · have l := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 1+2*q=2*q+1 by omega,show 2+3*q=3*q+2 by omega] at l
    simp only [Nat.zero_add,Nat.one_mul] at r
    exact fun a => r (ReverseAdaptiveQ64.reverse q h (l a))
  · have l := shift_meet ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 2+2*q=(2*q+1)+1 by omega,show 1+1*q=q+1 by omega] at l
    rw [show 2+3*q=3*(q+1)-1 by omega,show 1+2*q=2*q+1 by omega] at r
    exact fun a => r (minus (q+1) h (l a))

def Before37 (u : Nat) : Prop := MinusGuard u ∨ ∃ q, u=2*q+1 ∧ AdjGuard (3*q+1)
theorem before37 (u : Nat) (g : Before37 u) : Converges u → Converges (3*u-1) := by
  rcases g with h|⟨q,rfl,h⟩
  · exact minus _ h
  · have l := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨1,3⟩ 0 ⟨2,6⟩ 1 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 1+2*q=2*q+1 by omega,show 2+3*q=3*q+1+1 by omega] at l
    rw [show 1+3*q=3*q+1 by omega,show 2+6*q=3*(2*q+1)-1 by omega] at r
    exact fun a => r (adjacent _ h (l a))

#print axioms terminal
#print axioms descend
#print axioms adjacent
#print axioms before37
end ForwardQ64
