import Front4bVariable131
import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bNR65ExitWords

open A2CertifiedLanding (PaidMeeting)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open Front4bVariable131 (additive)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 400000

private theorem powPhase {b : Nat} (phase : b%6=1) : (2:Nat)^(1+b)%9=4 := by
  have exponent : 1+b=6*(b/6)+2 := by omega
  have period (t : Nat) : (64:Nat)^t%9=1 := by
    rw [Nat.pow_mod]
    simp
  rw [exponent,Nat.pow_add 2 (6*(b/6)) 2,Nat.pow_mul 2 6 (b/6)]
  change (64^(b/6)*4)%9=4
  rw [Nat.mul_mod (64^(b/6)) 4 9,period]

theorem terminalPhase {y Y b : Nat} (cycle : b%6=1) (word : Segment y Y 2 (1+b) 5) :
    Y%9=8 := by
  have eq := congrArg (fun n : Nat => n%9) word.book
  change (2^(1+b)*Y)%9=(9*y+5)%9 at eq
  rw [Nat.mul_mod (2^(1+b)) Y 9,powPhase cycle] at eq
  omega

/-- The physical exit `(1,b)` with b congruent to one modulo six
    admits the NR65 two-ones source when its price is strict. -/
theorem afterOneThen {N y Y j S B b : Nat} (odd : y%2=1) (cycle : b%6=1)
    (origin : Segment N y j S B) (exit : Segment y Y 2 (1+b) 5)
    (price : 4*(Y+1)<9*(N+1)) :
    let w := 4*((Y+1)/9)-1
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Y (j+2) (S+(1+b)) (9*B+2^S*5) ∧
      Segment w Y 2 2 5 ∧ PaidMeeting N := by
  let w := 4*((Y+1)/9)-1
  have yLive : 0<y := by omega
  have terminal := A2Header.physical_endpoint exit.physical
  have yp : 0<Y := by rw [←terminal]; exact orbit_pos _ yLive _
  have yo : Y%2=1 := by rw [←terminal]; exact orbit_odd _ odd _
  have phase := terminalPhase cycle exit
  have wData : 0<w ∧ w%2=1 ∧ w<N ∧ 4*Y=9*w+5 := by
    change 0<4*((Y+1)/9)-1 ∧ (4*((Y+1)/9)-1)%2=1 ∧ 4*((Y+1)/9)-1<N ∧
      4*Y=9*(4*((Y+1)/9)-1)+5
    omega
  obtain ⟨wp,wo,smaller,book⟩ := wData
  have source : Segment w Y 2 2 5 := compile_word [1,1] wp wo yp yo (by simp [ValWord]) book
  have history : Segment N Y (j+2) (S+(1+b)) (9*B+2^S*5) := compose origin exit
  exact ⟨wp,wo,smaller,history,source,⟨w,Y,_,_,_,_,_,_,wp,wo,smaller,yp,yo,history,source⟩⟩

theorem oneSevenPrice {N y Y : Nat} (exit : Segment y Y 2 8 5) :
    4*(Y+1)<9*(N+1) ↔ y<64*N+35 := by
  have book : 256*Y=9*y+5 := exit.book
  omega

/-- An exact height guard for this source, with the earlier history
    still measured from N. -/
theorem afterOneSeven {N y Y j S B : Nat} (odd : y%2=1) (height : y<64*N+35)
    (origin : Segment N y j S B) (exit : Segment y Y 2 8 5) :
    let w := (y+29)/64-1
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Y (j+2) (S+8) (9*B+2^S*5) ∧
      Segment w Y 2 2 5 ∧ PaidMeeting N := by
  obtain ⟨wp,wo,smaller,history,source,paid⟩ :=
    afterOneThen (b:=7) odd (by decide) origin exit ((oneSevenPrice exit).2 height)
  have phase := terminalPhase (b:=7) (by decide) exit
  have book : 256*Y=9*y+5 := exit.book
  have same : 4*((Y+1)/9)-1=(y+29)/64-1 := by omega
  rw [←same]
  exact ⟨wp,wo,smaller,history,source,paid⟩

/-- After the first real U₂ or U₃, the first `(1,7)` exit pays for
    every seed in the stated initial height band. -/
theorem afterFirstShortRenewal {N Q y Y j S B h : Nat} (odd : Q%2=1)
    (height : Q<27*N+2) (length : h=2 ∨ h=3) (origin : Segment N Q j S B)
    (renew : Segment Q y (h+2) (h+4) (additive h)) (exit : Segment y Y 2 8 5) :
    PaidMeeting N := by
  have yo := orbit_odd Q odd (h+2)
  rw [A2Header.physical_endpoint renew.physical] at yo
  have cap : y<64*N+35 := by
    rcases length with length|length
    · subst h
      have book : 64*y=81*Q+89 := renew.book
      omega
    · subst h
      have book : 128*y=243*Q+259 := renew.book
      omega
  exact (afterOneSeven yo cap (compose origin renew) exit).2.2.2.2.2

end CollatzCharacterBridge.Front4bNR65ExitWords

#print axioms CollatzCharacterBridge.Front4bNR65ExitWords.terminalPhase
#print axioms CollatzCharacterBridge.Front4bNR65ExitWords.afterOneThen
#print axioms CollatzCharacterBridge.Front4bNR65ExitWords.oneSevenPrice
#print axioms CollatzCharacterBridge.Front4bNR65ExitWords.afterOneSeven
#print axioms CollatzCharacterBridge.Front4bNR65ExitWords.afterFirstShortRenewal
