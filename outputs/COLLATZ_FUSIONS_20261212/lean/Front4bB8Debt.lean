import Front4bAM2A4BAOneCapture
import A2LongDosePhysicalWordBridge

namespace CollatzCharacterBridge.Front4bB8Debt

open StagedCylinder (Segment compose)
open A2FirstCrossingFusion (Paid)
open TwosCompression (Twos)

set_option maxHeartbeats 800000

def Admitted (N Y : Nat) : Prop :=
  N≤Y ∧ Y<8*N ∧ Y%2=1 ∧ Y%9=2

/-- Shortest odd inverse at exponent five, with the exact one-return
    source book. At stronger exponents the same height gives descent. -/
theorem fromStrongCut {N K Q j S B e : Nat}
    (live : 6≤K) (height : K<16*N+5)
    (origin : Segment N K j S B) (last : Segment K Q 1 e 1)
    (strong : 5≤e) (qp : 0<Q) (qo : Q%2=1) :
    Paid N := by
  have q : 2^e*Q=3*K+1 := last.book
  have history := compose origin last
  by_cases five : e=5
  · subst e
    change 32*Q=3*K+1 at q
    let w := (K-5)/16
    have ws : 2*Q=3*w+1 ∧ 0<w ∧ w%2=1 ∧ w<N := by
      dsimp [w]
      omega
    have source : Segment w Q 1 1 1 := ⟨A2Header.Physical.edge
      ws.2.1 ws.2.2.1 qp qo (by decide) ws.1.symm,ws.1⟩
    exact Or.inr ⟨w,Q,_,_,_,_,_,_,ws.2.1,ws.2.2.1,ws.2.2.2,qp,qo,history,source⟩
  · have power : 64≤2^e := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 6≤e)
    have bound := Nat.mul_le_mul_right Q power
    rw [q] at bound
    exact Or.inl ⟨Q,_,_,_,qp,qo,by omega,history⟩

/-- The original weak valuation one followed by a real exponent at
    least five. Original and auxiliary clocks remain independent. -/
theorem afterOneStrong {N Y K Q j S B e : Nat} (live : 6≤K)
    (guard : Admitted N Y) (origin : Segment N Y j S B)
    (one : Segment Y K 1 1 1) (last : Segment K Q 1 e 1)
    (strong : 5≤e) (qp : 0<Q) (qo : Q%2=1) :
    Paid N := by
  obtain ⟨above,width,_,_⟩ := guard
  have h : 2*K=3*Y+1 := one.book
  exact fromStrongCut live (by omega) (compose origin one) last strong qp qo

/-- B,(1,1,2) breaks the old domain. Its terminal is still low enough
    to buy a different inverse at the next crossing of valuation five. -/
theorem afterBOneOneTwoStrong {N Y L Q j S B e : Nat} (large : 4831≤N)
    (guard : Admitted N Y) (origin : Segment N Y j S B)
    (weak : Segment Y L 5 7 341) (last : Segment L Q 1 e 1)
    (strong : 5≤e) (qp : 0<Q) (qo : Q%2=1) :
    Paid N := by
  obtain ⟨above,width,_,_⟩ := guard
  have bound : 128*L=243*Y+341 := weak.book
  exact fromStrongCut (by omega) (by omega) (compose origin weak) last strong qp qo

private theorem twoTail (Y p : Nat) (run : Twos Y (p+2)) :
    orbit Y (p+2)≤orbit Y 2 ∧ orbit Y (p+2)%9=1 := by
  induction p with
  | zero =>
    have first := run 0 (by decide)
    have second := run 1 (by decide)
    change 3*Y+1=4*orbit Y 1 at first
    change 3*orbit Y 1+1=4*orbit Y 2 at second
    have book : 16*orbit Y 2=9*Y+7 := by omega
    exact ⟨Nat.le_refl _,by change orbit Y 2%9=1; omega⟩
  | succ p ih =>
    have h := ih (fun i hi => run i (by omega))
    have next := run (p+2) (by omega)
    have live : 0<orbit Y (p+2) := step_pos _
    rw [show p+2+1=p+1+2 by omega] at next
    exact ⟨by omega,by omega⟩

/-- After at least two physical twos, a real one either descends below N or
    returns to the same domain, with rank Y−N strictly lowered. -/
theorem afterTwosOne {N Y Q p j S B : Nat} (large : 4831≤N) (guard : Admitted N Y)
    (origin : Segment N Y j S B) (twos : Twos Y (p+2))
    (one : Segment (orbit Y (p+2)) Q 1 1 1) (qp : 0<Q) (qo : Q%2=1) :
    A2CertifiedLanding.Descended N ∨
      (Admitted N Q ∧ Q-N<Y-N ∧
        Segment N Q (j+(p+2)+1) (S+2*(p+2)+1)
          (3*(3^(p+2)*B+2^S*(4^(p+2)-3^(p+2)))+2^(S+2*(p+2)))) := by
  obtain ⟨above,width,yo,_⟩ := guard
  have h := twoTail Y p twos
  have f := twos 0 (by omega)
  have g := twos 1 (by omega)
  change 3*Y+1=4*orbit Y 1 at f
  change 3*orbit Y 1+1=4*orbit Y 2 at g
  have q : 2*Q=3*orbit Y (p+2)+1 := one.book
  have upper : 32*Q≤27*Y+37 := by omega
  have smaller : Q<Y := by omega
  have phase : Q%9=2 := by omega
  have run := A2LongDosePhysicalWordBridge.twos_segment_of_word (by omega : 0<Y) yo twos
  have history := compose (compose origin run) one
  simp only [Nat.pow_one,Nat.mul_one] at history
  by_cases below : Q<N
  · exact Or.inl ⟨Q,_,_,_,qp,qo,below,history⟩
  · exact Or.inr ⟨⟨by omega,by omega,qo,phase⟩,by omega,history⟩

private theorem afterFirstTwo (Y p : Nat) (run : Twos Y (p+1)) :
    orbit Y (p+1)≤orbit Y 1 := by
  induction p with
  | zero => exact Nat.le_refl _
  | succ p ih =>
    have h := ih (fun i hi => run i (by omega))
    have next := run (p+1) (by omega)
    have live : 0<orbit Y (p+1) := step_pos _
    exact by omega

/-- An even reserve ends at a strong physical rupture. After at least one
    two, that terminal is below the old pivot and in the three-N window. -/
theorem afterTwosStrong {N Y Q p j S B a : Nat} (guard : Admitted N Y)
    (origin : Segment N Y j S B) (twos : Twos Y (p+1))
    (last : Segment (orbit Y (p+1)) Q 1 a 1) (strong : 3≤a) :
    Q<Y ∧ Q<3*N ∧
      Segment N Q (j+(p+1)+1) (S+2*(p+1)+a)
        (3*(3^(p+1)*B+2^S*(4^(p+1)-3^(p+1)))+2^(S+2*(p+1))) := by
  obtain ⟨above,width,yo,_⟩ := guard
  have h := afterFirstTwo Y p twos
  have f := twos 0 (by omega)
  change 3*Y+1=4*orbit Y 1 at f
  have q : 2^a*Q=3*orbit Y (p+1)+1 := last.book
  have power : 8≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
  have bound := Nat.mul_le_mul_right Q power
  rw [q] at bound
  have run := A2LongDosePhysicalWordBridge.twos_segment_of_word (by omega : 0<Y) yo twos
  have history := compose (compose origin run) last
  simp only [Nat.pow_one,Nat.mul_one] at history
  exact ⟨by omega,by omega,history⟩

/-- A renewal with a single expanding B followed by two twos and a one
    has a smaller pivot in the same domain. -/
theorem afterBTwoTwosOne {N Y Q j S B : Nat} (large : 4831≤N) (guard : Admitted N Y)
    (origin : Segment N Y j S B) (tail : Segment Y Q 5 8 485)
    (qp : 0<Q) (qo : Q%2=1) : A2CertifiedLanding.Descended N ∨
      (Admitted N Q ∧ Q-N<Y-N ∧ Segment N Q (j+5) (S+8) (243*B+2^S*485)) := by
  obtain ⟨above,width,_,_⟩ := guard
  have book : 256*Q=243*Y+485 := tail.book
  have smaller : Q<Y := by omega
  have phase : Q%9=2 := by omega
  have full := compose origin tail
  by_cases below : Q<N
  · exact Or.inl ⟨Q,_,_,_,qp,qo,below,full⟩
  · exact Or.inr ⟨⟨by omega,by omega,qo,phase⟩,by omega,full⟩

#print axioms Admitted
#print axioms fromStrongCut
#print axioms afterOneStrong
#print axioms afterBOneOneTwoStrong
#print axioms afterTwosStrong
#print axioms afterTwosOne
#print axioms afterBTwoTwosOne

end CollatzCharacterBridge.Front4bB8Debt
