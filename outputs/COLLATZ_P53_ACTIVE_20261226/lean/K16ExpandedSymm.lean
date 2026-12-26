import ShadowMacroSymm
namespace K16ExpandedSymm
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def StagePlus (p : Nat) : Prop :=
  ForwardQ64.Before37 p ∨ ∃ k, p=4*k+2 ∧ Offset2Expanded.Guard (3*k+2)
def StageGuard (p : Nat) : Prop := ∃ h m, p=1+4^h*m ∧ StagePlus (1+3^h*m)
theorem stagePlus (p : Nat) (g : StagePlus p) : Converges (3*p-1) → Converges p := by
  rcases g with h|⟨k,rfl,h⟩
  · exact ShadowMacroSymm.before37 _ h
  · have l := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) k
    have r := shift_meet ⟨5,12⟩ 2 ⟨4,9⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 2+4*k=4*k+2 by omega,show 2+3*k=3*k+2 by omega] at l
    rw [show 4+9*k=3*(3*k+2)-2 by omega,show 5+12*k=3*(4*k+2)-1 by omega] at r
    exact fun a => l (ShadowMacroSymm.expandedRule _ h (r a))
theorem stageNormalize (h m : Nat) (g : StagePlus (1+3^h*m)) :
    Converges (2+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := stagePlus (1+m) g
    rw [show 3*(1+m)-1=2+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem stageRule (p : Nat) (g : StageGuard p) : Converges (3*p-1) → Converges p := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-1=2+3*(4^h*m) by omega]
  exact stageNormalize h m hg

def EvenStageGuard (u : Nat) : Prop := ∃ h m q, u=1+4^h*m ∧ 1+3^h*m=2*q ∧ StageGuard q
theorem evenStageNormalize (h m q : Nat) (eq : 1+3^h*m=2*q) (g : StageGuard q) :
    Converges (1+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq ⊢
    have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
    dsimp [Prog.at] at l
    simp only [Nat.zero_add,Nat.one_mul] at l
    have hp : q>0 := by omega
    rw [show 2*q=1+m by omega] at l
    -- use direct even high arm 6q−2; represented with q−1, constant4.
    have r' := shift_meet ⟨4,6⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (q-1)
    -- output F(4+6(q−1))=2+3(q−1)=3q−1
    dsimp [Prog.at] at r'
    rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=1+3*m by omega] at r'
    exact fun a => l (stageRule q g (r' a))
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ⊢
    have step := ih (3*m) eq 
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,12⟩ 2 ⟨1,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem evenStageRule (u : Nat) (g : EvenStageGuard u) : Converges (3*u-2) → Converges u := by
  obtain ⟨h,m,q,rfl,e,g⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  exact evenStageNormalize h m q e g


theorem offset4Even (q : Nat) (g : Offset2Expanded.Guard q) : Converges (3*(2*q)-4) → Converges (2*q) := by
  by_cases hq : q=0
  · subst q; simp only [Nat.mul_zero, Nat.zero_sub]; exact fun a => a
  have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
  have r := shift_meet ⟨2,6⟩ 1 ⟨1,3⟩ 0 (by decide +kernel) (q-1)
  dsimp [Prog.at] at l r
  simp only [Nat.zero_add,Nat.one_mul] at l
  rw [show 1+3*(q-1)=3*q-2 by omega,show 2+6*(q-1)=3*(2*q)-4 by omega] at r
  exact fun a => l (ShadowMacroSymm.expandedRule q g (r a))

def OuterPlus (p : Nat) : Prop :=
  ForwardQ64.Before37 p ∨ (∃ k, p=4*k+2 ∧ EvenStageGuard (3*k+2)) ∨
    (∃ k q, p=16*k+12 ∧ 9*k+8=2*q ∧ Offset2Expanded.Guard q)
def OuterGuard (p : Nat) : Prop := ∃ h m, p=1+4^h*m ∧ OuterPlus (1+3^h*m)
theorem outerPlus (p : Nat) (g : OuterPlus p) : Converges (3*p-1) → Converges p := by
  rcases g with h|⟨k,rfl,h⟩|⟨k,q,rfl,e,h⟩
  · exact ShadowMacroSymm.before37 _ h
  · have l := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) k
    have r := shift_meet ⟨5,12⟩ 2 ⟨4,9⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 2+4*k=4*k+2 by omega,show 2+3*k=3*k+2 by omega] at l
    rw [show 4+9*k=3*(3*k+2)-2 by omega,show 5+12*k=3*(4*k+2)-1 by omega] at r
    exact fun a => l (evenStageRule _ h (r a))
  · have l := shift_meet ⟨8,9⟩ 0 ⟨12,16⟩ 4 (by decide +kernel) k
    have r := shift_meet ⟨35,48⟩ 4 ⟨20,27⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 12+16*k=16*k+12 by omega,show 8+9*k=2*q by omega] at l
    rw [show 20+27*k=3*(2*q)-4 by omega,show 35+48*k=3*(16*k+12)-1 by omega] at r
    exact fun a => l (offset4Even q h (r a))
theorem outerNormalize (h m : Nat) (g : OuterPlus (1+3^h*m)) :
    Converges (2+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := outerPlus (1+m) g
    rw [show 3*(1+m)-1=2+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem outerRule (p : Nat) (g : OuterGuard p) : Converges (3*p-1) → Converges p := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-1=2+3*(4^h*m) by omega]
  exact outerNormalize h m hg


#print axioms stageRule
#print axioms outerRule
end K16ExpandedSymm
