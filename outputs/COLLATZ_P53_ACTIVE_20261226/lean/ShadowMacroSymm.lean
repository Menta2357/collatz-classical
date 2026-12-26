import Offset2Expanded
namespace ShadowMacroSymm
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
theorem bridge (q : Nat) (hq : ReverseQ64.GoodQ q) : Converges q → Converges (9*q+2) := by
  obtain ⟨s,n,d,rfl,e,ok⟩ := hq
  have f := ForwardQ64.descend n d ok
  rw [← e] at f
  have l := shift_meet ⟨5,9⟩ 0 ⟨20,36⟩ 2 (by decide +kernel) s
  have r := shift_meet ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) s
  dsimp [Prog.at] at l r
  rw [show 2+3*(1+3*s)=5+9*s by omega,show 1+(1+3*s)=2+3*s by omega] at f
  rw [show 9*(2+4*s)+2=20+36*s by omega]
  exact fun a => l (f (r a))

theorem adaptiveForward (h u m : Nat) (eq : u+1=2^h*m) (ok : ReverseAdaptiveQ64.Terminal (3^h*m)) :
    Converges u → Converges (3*u+2) := by
  induction h generalizing u m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq ok
    rcases ok with a|⟨a,e,g⟩
    · have z := shift_meet ⟨2,4⟩ 2 ⟨8,12⟩ 2 (by decide +kernel) (u/4)
      dsimp [Prog.at] at z
      rwa [show 8+12*(u/4)=3*u+2 by omega, show 2+4*(u/4)=u by omega] at z
    · have l := shift_meet ⟨2,9⟩ 0 ⟨2,12⟩ 2 (by decide +kernel) a
      have r := shift_meet ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) a
      dsimp [Prog.at] at l r
      rw [show 2+12*a=3*u+2 by omega] at l
      rw [show 0+4*a=u by omega] at r
      rw [show 2+9*a=9*a+2 by omega] at l
      simp only [Nat.zero_add,Nat.one_mul] at r
      exact fun hu => l (bridge a g (r hu))
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ok
    rw [show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at eq
    have step := ih (3*(u/2)+2) (3*m) (by
      rw [show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
      omega) ok
    have l := shift_meet ⟨8,9⟩ 0 ⟨5,6⟩ 1 (by decide +kernel) (u/2)
    have r := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (u/2)
    dsimp [Prog.at] at l r
    rw [show 5+6*(u/2)=3*u+2 by omega,
        show 8+9*(u/2)=3*(3*(u/2)+2)+2 by omega] at l
    rw [show 1+2*(u/2)=u by omega, show 2+3*(u/2)=3*(u/2)+2 by omega] at r
    exact fun a => l (step (r a))
theorem adaptiveRule (u : Nat) (g : ReverseAdaptiveQ64.Guard u) : Converges u → Converges (3*u+2) := by
  obtain ⟨h,m,e,hg⟩ := g
  exact adaptiveForward h u m e hg

theorem minus (u : Nat) (g : ForwardQ64.MinusGuard u) : Converges (3*u-1) → Converges u := by
  obtain ⟨n,d,rfl,ok⟩ := g
  have H := ReverseQ64.descend n d ok
  rw [show 3*(1+4^n*d)-1=2+3*(4^n*d) by omega]
  exact H

theorem adjacent (u : Nat) (g : ForwardQ64.AdjGuard u) : Converges u → Converges (u+1) := by
  rcases g with ⟨q,rfl,h⟩|⟨q,rfl,h⟩
  · have l := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) q
    have r := shift_meet ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 1+2*q=2*q+1 by omega,show 2+3*q=3*q+2 by omega] at l
    simp only [Nat.zero_add,Nat.one_mul] at r
    exact fun a => l (adaptiveRule q h (r a))
  · have l := shift_meet ⟨1,1⟩ 0 ⟨2,2⟩ 1 (by decide +kernel) q
    have r := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 2+2*q=(2*q+1)+1 by omega,show 1+1*q=q+1 by omega] at l
    rw [show 2+3*q=3*(q+1)-1 by omega,show 1+2*q=2*q+1 by omega] at r
    exact fun a => l (minus (q+1) h (r a))

theorem before37 (u : Nat) (g : ForwardQ64.Before37 u) : Converges (3*u-1) → Converges u := by
  rcases g with h|⟨q,rfl,h⟩
  · exact minus _ h
  · have l := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) q
    have r := shift_meet ⟨2,6⟩ 1 ⟨1,3⟩ 0 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 1+2*q=2*q+1 by omega,show 2+3*q=3*q+1+1 by omega] at l
    rw [show 1+3*q=3*q+1 by omega,show 2+6*q=3*(2*q+1)-1 by omega] at r
    exact fun a => l (adjacent _ h (r a))


theorem evenNormalize (h m q : Nat) (eq : 1+3^h*m=2*q) (g : ForwardQ64.Before37 q) :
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
    exact fun a => l (before37 q g (r' a))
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
theorem evenRule (u : Nat) (g : EvenOffsetMacro.Guard u) : Converges (3*u-2) → Converges u := by
  obtain ⟨h,m,q,rfl,e,g⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  exact evenNormalize h m q e g

theorem plus (p : Nat) (g : Lift37Q64.PlusGuard p) : Converges (3*p-1) → Converges p := by
  rcases g with h|⟨k,rfl,h⟩
  · exact before37 _ h
  · have l := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) k
    have r := shift_meet ⟨5,12⟩ 2 ⟨4,9⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 2+4*k=4*k+2 by omega,show 2+3*k=3*k+2 by omega] at l
    rw [show 4+9*k=3*(3*k+2)-2 by omega,show 5+12*k=3*(4*k+2)-1 by omega] at r
    exact fun a => l (evenRule _ h (r a))
theorem liftNormalize (h m : Nat) (g : Lift37Q64.PlusGuard (1+3^h*m)) :
    Converges (2+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := plus (1+m) g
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
theorem liftRule (p : Nat) (g : Lift37Q64.Guard p) : Converges (3*p-1) → Converges p := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-1=2+3*(4^h*m) by omega]
  exact liftNormalize h m hg

theorem offset4Rule (p : Nat) (g : Offset4Macro.Guard p) : Converges (3*p-4) → Converges p := by
  rcases g with ⟨q,rfl,h⟩|⟨a,rfl,h⟩
  · by_cases hq : q=0
    · subst q
      simp only [Nat.mul_zero, Nat.zero_sub]
      exact fun a => a
    have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
    have r := shift_meet ⟨2,6⟩ 1 ⟨1,3⟩ 0 (by decide +kernel) (q-1)
    dsimp [Prog.at] at l r
    simp only [Nat.zero_add,Nat.one_mul] at l
    rw [show 1+3*(q-1)=3*q-2 by omega,show 2+6*(q-1)=3*(2*q)-4 by omega] at r
    exact fun a => l (evenRule q h (r a))
  · have l := shift_meet ⟨2,9⟩ 0 ⟨3,16⟩ 4 (by decide +kernel) a
    have r := shift_meet ⟨5,48⟩ 4 ⟨1,9⟩ 0 (by decide +kernel) a
    dsimp [Prog.at] at l r
    rw [show 3+16*a=16*a+3 by omega,show 2+9*a=9*a+1+1 by omega] at l
    rw [show 1+9*a=9*a+1 by omega,show 5+48*a=3*(16*a+3)-4 by omega] at r
    exact fun c => l (adjacent (9*a+1) h (r c))

theorem expandedTerminal (p : Nat) (g : Offset2Expanded.Terminal p) : Converges (3*p-2) → Converges p := by
  rcases g with ⟨q,rfl,h⟩|⟨q,rfl,h⟩
  · by_cases hq : q=0
    · subst q; simp only [Nat.mul_zero,Nat.zero_sub]; exact fun a => a
    have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
    have r := shift_meet ⟨4,6⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (q-1)
    dsimp [Prog.at] at l r
    simp only [Nat.zero_add,Nat.one_mul] at l
    rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=3*(2*q)-2 by omega] at r
    exact fun a => l (liftRule q h (r a))
  · have l := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) q
    have r := shift_meet ⟨1,6⟩ 1 ⟨2,9⟩ 0 (by decide +kernel) q
    dsimp [Prog.at] at l r
    rw [show 1+2*q=2*q+1 by omega,show 2+3*q=3*q+2 by omega] at l
    rw [show 2+9*q=3*(3*q+2)-4 by omega,show 1+6*q=3*(2*q+1)-2 by omega] at r
    exact fun a => l (offset4Rule _ h (r a))
theorem expandedNormalize (h m : Nat) (g : Offset2Expanded.Terminal (1+3^h*m)) :
    Converges (1+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := expandedTerminal (1+m) g
    rw [show 3*(1+m)-2=1+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,12⟩ 2 ⟨1,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem expandedRule (p : Nat) (g : Offset2Expanded.Guard p) : Converges (3*p-2) → Converges p := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  exact expandedNormalize h m hg

#print axioms adaptiveRule
#print axioms before37
#print axioms expandedRule
end ShadowMacroSymm
