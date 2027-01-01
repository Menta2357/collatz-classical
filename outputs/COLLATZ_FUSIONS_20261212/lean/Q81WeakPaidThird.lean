import Front4bQ81C7Next
import P5J131EarlyCapture

namespace CollatzCharacterBridge.Q81WeakPaidThird

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (B67 X xAffine pivotHistory)
open A2SecondSwitchWordCompiler (ValWord total cost compile_word)
open A2CertifiedLanding (PaidMeeting)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

/-- A meeting above the incumbent X. Both real books retain their own origin. -/
def PaidThird (t C : Nat) : Prop :=
  ∃ Q w, X t<Q ∧ w=(2*Q-1)/3 ∧ 0<w ∧ w%2=1 ∧ w<seed t ∧
    Segment (X t) Q 7 11 C ∧
    Segment (seed t) Q 74 117 (3^7*B67+2^106*C) ∧
    Segment w Q 1 1 1 ∧ PaidMeeting (seed t)

private theorem paidThirdFromWord {t C : Nat} (word : List Nat)
    (valid : ValWord word) (returns : word.length=7) (clock : total word=11)
    (additive : cost word=C) (bound : C≤3511) (phase : C%3=1)
    (residue : (2187*X t+C)%4096=2048) : PaidThird t C := by
  obtain ⟨large,above,high,phaseX,history⟩ := pivotHistory t
  let Q := (2187*X t+C)/2048
  have book : 2048*Q=2187*X t+C := by dsimp only [Q]; omega
  have later : X t<Q := by omega
  have oddQ : Q%2=1 := by dsimp only [Q]; omega
  have mod3Q : Q%3=2 := by omega
  have price : 2*Q<3*seed t+1 := by omega
  have tail : Segment (X t) Q 7 11 C := by
    have compiled := compile_word word (by omega : 0<X t) (by omega : X t%2=1)
      (by omega : 0<Q) oddQ valid (by simpa only [returns,clock,additive] using book)
    simpa only [returns,clock,additive] using compiled
  have whole : Segment (seed t) Q 74 117 (3^7*B67+2^106*C) := compose history tail
  have ⟨pos,odd,below,source,paid⟩ :=
    P5J131EarlyCapture.paid_one_return whole oddQ mod3Q price
  exact ⟨Q,(2*Q-1)/3,later,rfl,pos,odd,below,tail,whole,source,paid⟩

/-- The weak branch (1,1) followed by physical valuations (2,3). -/
theorem capture225 {h : Nat} (guard : h%256=225) : PaidThird (3+4*h) 3031 := by
  have xMod : X (3+4*h)%4096=155 := by rw [xAffine]; omega
  exact paidThirdFromWord [1,2,1,1,1,2,3] (by simp [ValWord]) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega)

/-- The weak branch (1,2) followed by physical valuations (1,3). -/
theorem capture181 {h : Nat} (guard : h%256=181) : PaidThird (3+4*h) 3223 := by
  have xMod : X (3+4*h)%4096=1627 := by rw [xAffine]; omega
  exact paidThirdFromWord [1,2,1,1,2,1,3] (by simp [ValWord]) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega)

/-- The weak branch (2,1) followed by physical valuations (1,3). -/
theorem capture243 {h : Nat} (guard : h%256=243) : PaidThird (3+4*h) 3511 := by
  have xMod : X (3+4*h)%4096=3835 := by rw [xAffine]; omega
  exact paidThirdFromWord [1,2,1,2,1,1,3] (by simp [ValWord]) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega)

end CollatzCharacterBridge.Q81WeakPaidThird
