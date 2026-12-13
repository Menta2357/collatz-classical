import CollatzResidualBase0Rank0Q12Lift1
import Base0Direct27

/-! A local physical return for the ordered pair `(M, 9*M+2)`.
    This module makes no assertion that a later return is activated. -/
namespace Base0K1117EvenReturn

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Direct27 (Book oddCost oddPrefix)

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem fromPath {x j z s B : Nat} {w : String}
    (p : Path x j z s B w) : Book x j z s B :=
  ⟨p.1, p.2.1, p.2.2.1⟩

private theorem composeBook {x y z j k s t B D : Nat}
    (p : Book x j y s B) (q : Book y k z t D) :
    Book x (j+k) z (s+t) (3^t*B+2^j*D) := by
  obtain ⟨hx, hxs, hxB⟩ := p
  obtain ⟨hy, hys, hyB⟩ := q
  exact ⟨by rw [orbit_add, hx, hy], by rw [oddCount_add, hx, hxs, hys],
    by rw [additive_add, hx, hys, hxB, hyB]⟩

private theorem lowerPrefix (m : Nat) :
    Path (14+16*m) 3 (17+18*m) 2 10 "EOO" := by
  have p : Path 14 3 17 2 10 "EOO" := by unfold Path; decide +kernel
  exact liftAffine (z:=2) p (by decide) (by decide) m

private theorem upperPrefix (m : Nat) :
    Path (128+144*m) 3 (16+18*m) 0 0 "EEE" := by
  have p : Path 128 3 16 0 0 "EEE" := by unfold Path; decide +kernel
  exact liftAffine (z:=18) p (by decide) (by decide) m

private theorem upperEven (m : Nat) :
    Path (16+18*m) 1 (8+9*m) 0 0 "E" := by
  have p : Path 16 1 8 0 0 "E" := by unfold Path; decide +kernel
  exact liftAffine (z:=9) p (by decide) (by decide) m

private theorem meetLowerTail (j : Nat) :
    Path (8+12*j) 2 (2+3*j) 0 0 "EE" := by
  have p : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  exact liftAffine (z:=3) p (by decide) (by decide) j

private theorem meetUpperTail (j : Nat) :
    Path (2+4*j) 2 (2+3*j) 1 2 "EO" := by
  have p : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) p (by decide) (by decide) j

private theorem returnLowerTail (j : Nat) :
    Path (2+12*j) 2 (2+9*j) 1 2 "EO" := by
  have p : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (z:=3) p (by decide) (by decide) j

private theorem returnUpperTail (j : Nat) :
    Path (4*j) 2 j 0 0 "EE" := by
  have p : Path 0 2 0 0 0 "EE" := by unfold Path; decide +kernel
  simpa using (liftAffine (da:=4) (db:=1) (z:=1) p
    (by decide) (by decide) j)

private theorem middle (h m v : Nat) (hv : 0<v) (hm : m+1=2^h*v) :
    let S := 9*3^h*v
    Book (14+16*m) (h+4) (3*S-1) (h+3)
      (3^(h+1)*10+8*oddCost (h+1)) ∧
    Book (128+144*m) (h+4) (S-1) h (16*oddCost h) := by
  dsimp only
  have lowStart : 17+18*m = 2^(h+1)*(9*v)-1 := by
    have eq : 2^(h+1)*(9*v) = 18*(m+1) := by
      calc
        2^(h+1)*(9*v) = 18*(2^h*v) := by
          rw [Nat.pow_succ, show (18:Nat)=2*9 by decide]
          ac_rfl
        _ = 18*(m+1) := by rw [hm]
    omega
  have highStart : 8+9*m = 2^h*(9*v)-1 := by
    have eq : 2^h*(9*v) = 9*(m+1) := by rw [hm]; ac_rfl
    omega
  have lowEnd : 3^(h+1)*(9*v)-1 = 3*(9*3^h*v)-1 := by
    have eq : 3^(h+1)*(9*v) = 3*(9*3^h*v) := by
      rw [Nat.pow_succ]
      ac_rfl
    omega
  have highEnd : 3^h*(9*v)-1 = 9*3^h*v-1 := by
    have eq : 3^h*(9*v) = 9*3^h*v := by ac_rfl
    omega
  have plow := lowerPrefix m
  have phigh := upperPrefix m
  have even := upperEven m
  have onesLow := oddPrefix (h+1) (9*v) (by omega)
  have onesHigh := oddPrefix h (9*v) (by omega)
  rw [← lowStart, lowEnd] at onesLow
  rw [← highStart, highEnd] at onesHigh
  have lo := composeBook (fromPath plow) (fromPath onesLow)
  have hi := composeBook (fromPath phigh)
    (composeBook (fromPath even) (fromPath onesHigh))
  constructor
  · simpa only [show 3+(h+1)=h+4 by omega,
      show 2+(h+1)=h+3 by omega,
      show (2:Nat)^3=8 by decide, Nat.mul_zero, Nat.zero_add] using lo
  · simpa only [show 3+(1+h)=h+4 by omega,
      show 0+(0+h)=h by omega,
      show (2:Nat)^3=8 by decide, show (2:Nat)^1=2 by decide,
      Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.add_zero,
      show 8*(2*oddCost h)=16*oddCost h by omega] using hi

/-- If the post-run value is `3 mod 4`, the two physical arms meet. -/
theorem meetCore (h m v : Nat) (hv : 0<v) (hm : m+1=2^h*v)
    (phase : (9*3^h*v)%4=3) :
    let S := 9*3^h*v
    let T := (3*S-1)/4
    Book (14+16*m) (h+6) T (h+3)
      (3^(h+1)*10+8*oddCost (h+1)) ∧
    Book (128+144*m) (h+6) T (h+1)
      (48*oddCost h+2^(h+4)*2) := by
  dsimp only
  let S := 9*3^h*v
  let j := S/4
  have form : S=4*j+3 := by dsimp [S, j]; omega
  obtain ⟨low, high⟩ := middle h m v hv hm
  have lowTail := meetLowerTail j
  have highTail := meetUpperTail j
  rw [show 8+12*j=3*S-1 by omega,
      show 2+3*j=(3*S-1)/4 by omega] at lowTail
  rw [show 2+4*j=S-1 by omega,
      show 2+3*j=(3*S-1)/4 by omega] at highTail
  have a := composeBook low (fromPath lowTail)
  have b := composeBook high (fromPath highTail)
  constructor
  · simpa only [show (h+4)+2=h+6 by omega, Nat.add_zero,
      show (3:Nat)^0=1 by decide, Nat.one_mul, Nat.mul_zero] using a
  · simpa only [show (h+4)+2=h+6 by omega, show h+1=h+1 by rfl,
      show (3:Nat)^1=3 by decide,
      show 3*(16*oddCost h)=48*oddCost h by omega] using b

/-- Otherwise the same two clocks return the pair with its order exchanged. -/
theorem returnCore (h m v : Nat) (hv : 0<v) (hm : m+1=2^h*v)
    (phase : (9*3^h*v)%4=1) :
    let S := 9*3^h*v
    let M' := (S-1)/4
    Book (14+16*m) (h+6) (9*M'+2) (h+4)
      (3*(3^(h+1)*10+8*oddCost (h+1))+2^(h+4)*2) ∧
    Book (128+144*m) (h+6) M' h (16*oddCost h) := by
  dsimp only
  let S := 9*3^h*v
  let j := S/4
  have form : S=4*j+1 := by dsimp [S, j]; omega
  obtain ⟨low, high⟩ := middle h m v hv hm
  have lowTail := returnLowerTail j
  have highTail := returnUpperTail j
  rw [show 2+12*j=3*S-1 by omega,
      show 2+9*j=9*((S-1)/4)+2 by omega] at lowTail
  rw [show 4*j=S-1 by omega,
      show j=(S-1)/4 by omega] at highTail
  have a := composeBook low (fromPath lowTail)
  have b := composeBook high (fromPath highTail)
  constructor
  · simpa only [show (h+4)+2=h+6 by omega, show (h+3)+1=h+4 by omega,
      show (3:Nat)^1=3 by decide] using a
  · simpa only [show (h+4)+2=h+6 by omega, Nat.add_zero,
      show (3:Nat)^0=1 by decide, Nat.one_mul, Nat.mul_zero] using b

theorem exponentNormalForm {M e v : Nat} (he : 3≤e) (hv : 0<v)
    (entry : M+2=2^(e+1)*v) :
    ∃ h m, e=h+3 ∧ M=14+16*m ∧ m+1=2^h*v ∧
      3^(e-1)*v=9*3^h*v := by
  let h := e-3
  let q := 2^h*v
  let m := q-1
  have heq : e=h+3 := by dsimp [h]; omega
  have powTwo : 2^(e+1)=16*2^h := by
    rw [heq, show h+3+1=h+4 by omega, Nat.pow_add,
      show (2:Nat)^4=16 by decide]
    ac_rfl
  have powThree : 3^(e-1)*v=9*3^h*v := by
    rw [heq, show h+3-1=h+2 by omega, Nat.pow_add,
      show (3:Nat)^2=9 by decide]
    ac_rfl
  have qpos : 0<q := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have meq : m+1=q := by dsimp [m]; omega
  have total : M+2=16*q := by rw [entry, powTwo]; dsimp [q]; ac_rfl
  have MForm : M=14+16*m := by omega
  exact ⟨h,m,heq,MForm,by simpa [q] using meq,powThree⟩

/-- Physical meeting from the original exponent guard, with both full books. -/
theorem meet (M e v : Nat) (he : 3≤e) (hv : 0<v) (_odd : v%2=1)
    (entry : M+2=2^(e+1)*v) (phase : (3^(e-1)*v)%4=3) :
    let S := 3^(e-1)*v
    let T := (3*S-1)/4
    Book M (e+3) T e
      (3^(e-2)*10+8*oddCost (e-2)) ∧
    Book (9*M+2) (e+3) T (e-2)
      (48*oddCost (e-3)+2^(e+1)*2) := by
  dsimp only
  obtain ⟨h,m,heq,MForm,hm,powThree⟩ := exponentNormalForm he hv entry
  have pairEq : 9*M+2=128+144*m := by omega
  have phaseH : (9*3^h*v)%4=3 := by rw [← powThree]; exact phase
  have core := meetCore h m v hv hm phaseH
  dsimp only at core
  have clock : h+6=e+3 := by omega
  have oddsLow : h+3=e := by omega
  have oddsHigh : h+1=e-2 := by omega
  rw [← MForm, ← pairEq, ← powThree, clock, oddsLow, oddsHigh] at core
  have hEq : e-3=h := by omega
  have hPlus : e-2=h+1 := by omega
  have hClock : e+1=h+4 := by omega
  simpa only [hEq, hPlus, hClock] using core

/-- A physical return has the opposite ordering; no transfer is inverted. -/
theorem returned (M e v : Nat) (he : 3≤e) (hv : 0<v) (_odd : v%2=1)
    (entry : M+2=2^(e+1)*v) (phase : (3^(e-1)*v)%4=1) :
    let S := 3^(e-1)*v
    let M' := (S-1)/4
    Book M (e+3) (9*M'+2) (e+1)
      (3*(3^(e-2)*10+8*oddCost (e-2))+2^(e+1)*2) ∧
    Book (9*M+2) (e+3) M' (e-3) (16*oddCost (e-3)) := by
  dsimp only
  obtain ⟨h,m,heq,MForm,hm,powThree⟩ := exponentNormalForm he hv entry
  have pairEq : 9*M+2=128+144*m := by omega
  have phaseH : (9*3^h*v)%4=1 := by rw [← powThree]; exact phase
  have core := returnCore h m v hv hm phaseH
  dsimp only at core
  have clock : h+6=e+3 := by omega
  have oddsLow : h+4=e+1 := by omega
  have oddsHigh : h=e-3 := by omega
  rw [← MForm, ← pairEq, ← powThree, clock, oddsLow, oddsHigh] at core
  have hEq : e-3=h := by omega
  have hPlus : e-2=h+1 := by omega
  have hClock : e+1=h+4 := by omega
  simpa only [hEq, hPlus, hClock] using core

theorem meetingPhase {e v : Nat} (he : 1≤e)
    (phase : (3^e*v)%4=1) : (3^(e-1)*v)%4=3 := by
  have power : 3^e*v=3*(3^(e-1)*v) := by
    calc
      3^e*v = 3^((e-1)+1)*v :=
        congrArg (fun n : Nat => 3^n*v) (by omega)
      _ = 3*(3^(e-1)*v) := by rw [Nat.pow_succ]; ac_rfl
  rw [power] at phase
  omega

theorem returningPhase {e v : Nat} (he : 1≤e)
    (phase : (3^e*v)%4=3) : (3^(e-1)*v)%4=1 := by
  have power : 3^e*v=3*(3^(e-1)*v) := by
    calc
      3^e*v = 3^((e-1)+1)*v :=
        congrArg (fun n : Nat => 3^n*v) (by omega)
      _ = 3*(3^(e-1)*v) := by rw [Nat.pow_succ]; ac_rfl
  rw [power] at phase
  omega

/-- The same meeting books when the input pair is presented in reverse order. -/
theorem meetReversed (M e v : Nat) (he : 3≤e) (hv : 0<v) (odd : v%2=1)
    (entry : M+2=2^(e+1)*v) (phase : (3^(e-1)*v)%4=3) :
    let S := 3^(e-1)*v
    let T := (3*S-1)/4
    Book (9*M+2) (e+3) T (e-2)
      (48*oddCost (e-3)+2^(e+1)*2) ∧
    Book M (e+3) T e
      (3^(e-2)*10+8*oddCost (e-2)) := by
  obtain ⟨low, high⟩ := meet M e v he hv odd entry phase
  exact ⟨high, low⟩

/-- Reversed input order preserves source books and returns canonical order. -/
theorem returnedReversed (M e v : Nat) (he : 3≤e) (hv : 0<v) (odd : v%2=1)
    (entry : M+2=2^(e+1)*v) (phase : (3^(e-1)*v)%4=1) :
    let S := 3^(e-1)*v
    let M' := (S-1)/4
    Book (9*M+2) (e+3) M' (e-3) (16*oddCost (e-3)) ∧
    Book M (e+3) (9*M'+2) (e+1)
      (3*(3^(e-2)*10+8*oddCost (e-2))+2^(e+1)*2) := by
  obtain ⟨low, high⟩ := returned M e v he hv odd entry phase
  exact ⟨high, low⟩

end Base0K1117EvenReturn
