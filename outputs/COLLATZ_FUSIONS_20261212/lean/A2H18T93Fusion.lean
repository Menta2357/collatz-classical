import A2MixedExitHeight
import A2SecondOne

namespace CollatzCharacterBridge.A2H18T93Fusion

open A2MixedWordSeparation (Run run_segment)
open StagedCylinder (Segment compose)

theorem first_break_bound {word : List Bool} {V Q0 z Q : Nat}
    (large : 1000≤V) (oddV : V%2=1)
    (lead : Segment V Q0 6 8 881) (run : Run word Q0 z) (len : word.length=18)
    (six : Segment z Q 1 6 1) : 8*Q<9*V := by
  have oddQ0 := orbit_odd V oddV 6
  rw [A2Header.physical_endpoint lead.physical] at oddQ0
  have upper := A2MixedExitHeight.upper_height oddQ0 run
  rw [len] at upper
  have entry : 256*(Q0+7)=729*V+2673 := by
    have head : 256*Q0=729*V+881 := lead.book
    omega
  have tail : 64*Q+20=3*(z+7) := by
    have last : 64*Q=3*z+1 := six.book
    omega
  have scale : (256*8^18)*(64*Q+20)≤(3*9^18)*(729*V+2673) := by
    calc
      _ = (3*256)*(8^18*(z+7)) := by rw [tail]; ac_rfl
      _ ≤ (3*256)*(9^18*(Q0+7)) := Nat.mul_le_mul_left _ upper
      _ = _ := by rw [←entry]; ac_rfl
  simp only [Nat.reducePow,Nat.reduceMul,Nat.mul_add] at scale
  have floor : 1000≤V := large
  omega

theorem first_weak_tail {Q P Y W : Nat}
    (one : Segment Q P 1 1 1) (two : Segment P Y 1 2 1) (last : Segment Y W 1 1 1) :
    Segment Q W 3 4 23 :=
  compose (compose one two) last

theorem quarter_phase {Q W R b : Nat} (tail : Segment Q W 3 4 23)
    (phase : Q%128=59) (next : Segment W R 1 b 1) : 3≤b := by
  have eq : 16*W=27*Q+23 := tail.book
  have ow : W%2=1 := by omega
  have ro := orbit_odd W ow 1
  rw [A2Header.physical_endpoint next.physical] at ro
  have last : 2^b*R=3*W+1 := next.book
  by_cases strong : 3≤b
  · exact strong
  · have cases : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp only [Nat.reducePow,Nat.one_mul] at last <;> omega

/-- Four exterior arithmetical books are joined to the original segment.
    The final source has its own clock and additive. -/
theorem captured_books {word : List Bool} {N V Q0 z Q W R j s B b : Nat}
    (large : 1000≤V) (oddV : V%2=1) (window : V<2*N+1)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1)
    (tail : Segment Q W 3 4 23) (phase : Q%128=59) (next : Segment W R 1 b 1) :
    R<V ∧ ∃ C w, w=(W-1)/4 ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment N W (j+46) (s+72) C ∧
      Segment N R (j+47) (s+72+b) (3*C+2^(s+72)) ∧ Segment w R 1 (b-2) 1 := by
  have qheight := first_break_bound large oddV lead run len six
  have book : 16*W=27*Q+23 := tail.book
  have height : W<4*N+1 := by omega
  have under : 3*W+1<8*V := by omega
  have strong := quarter_phase tail phase next
  have power : 8≤(2:Nat)^b := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
  have mul := Nat.mul_le_mul_right R power
  have lastBook : 2^b*R=3*W+1 := next.book
  rw [lastBook] at mul
  have hist := compose (compose (compose (compose origin lead) (run_segment run)) six) tail
  have history : ∃ C, Segment N W (j+46) (s+72) C := by
    exact ⟨_, by simpa only [len,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using hist⟩
  obtain ⟨C,pre⟩ := history
  have endpoint : step W=R := A2Header.physical_endpoint next.physical
  have factor : 3*W+1=2^b*step W := by rw [endpoint]; exact lastBook.symm
  have paid := A2SecondOne.quarter_capture pre height strong factor
  rw [endpoint] at paid
  obtain ⟨pos,odd,small,original,source,_⟩ := paid
  exact ⟨by omega,C,(W-1)/4,rfl,pos,odd,small,pre,original,source⟩

theorem paid_meeting {word : List Bool} {N V Q0 z Q W R j s B b : Nat}
    (large : 1000≤V) (oddV : V%2=1) (window : V<2*N+1)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1)
    (tail : Segment Q W 3 4 23) (phase : Q%128=59) (next : Segment W R 1 b 1) :
    R<V ∧ A2CertifiedLanding.PaidMeeting N := by
  obtain ⟨cross,_,w,_,pos,odd,small,_,main,aux⟩ :=
    captured_books large oddV window origin lead run len six tail phase next
  have oddW : W%2=1 := by
    have book : 16*W=27*Q+23 := tail.book
    omega
  have oddR := orbit_odd W oddW 1
  rw [A2Header.physical_endpoint next.physical] at oddR
  exact ⟨cross,w,R,_,_,_,_,_,_,pos,odd,small,by omega,oddR,main,aux⟩

end CollatzCharacterBridge.A2H18T93Fusion
