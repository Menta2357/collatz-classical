import Front4bNR65Calendar
import Front4bNR65Terminal
import Front4bNR65R1Entry

namespace CollatzCharacterBridge.Front4bNR65Transfer

open A2CertifiedLanding (Descended PaidMeeting)
open A2PairFiveHigh (pairEnd pairCost)
open Front4bNR65Calendar (reserve mCost calendar)
open Front4bNR65Terminal (terminalReturn)
open Front4bNR65R1Entry (xAt uAt vAt mAt entryGuards reserveEquation gateEquation quotientEquation priceBook)
open StagedCylinder (Segment compose)

private theorem actualThreshold {a b y m : Nat} (odd : y%2=1) (book : 2^a*y=2^b*m) :
    b≤a ∧ y≤m := by
  have enough : b≤a := by
    by_cases order : b≤a
    · exact order
    · obtain ⟨d,shift⟩ := Nat.exists_eq_add_of_le (by omega : a≤b)
      have positive : 1≤d := by omega
      rw [shift,Nat.pow_add,Nat.mul_assoc] at book
      have reduced := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(2:Nat))) book
      have divisor : 2∣2^d := Nat.pow_dvd_pow 2 positive
      have even : 2∣y := by rw [reduced]; exact Nat.dvd_mul_right_of_dvd divisor _
      have parity := Nat.mod_eq_zero_of_dvd even
      omega
  have compare := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) enough)
  rw [book] at compare
  exact ⟨enough,Nat.le_of_mul_le_mul_left compare (Nat.pow_pos (by decide))⟩

/-- Entry-only closure on the Front4b core. The old history ends at x.
    The new history includes the M-prefix, the P-tail and the actual
    terminal valuation, while the descent or source still compares to N. -/
theorem closeFromEntry {N x j S B R L k u v m : Nat} (long : 4≤L) (live : 0<v)
    (origin : Segment N x j S B) (entry : reserve x=2048^R*u)
    (gate : 2187^R*u=3072+834*8^L*v) (terminal : 18*9^L*v=14+2^(2*k+1)*m)
    (exponent : 4^k%9=7) (height : m<2*N) :
    let z := pairEnd L (3*v)
    let J := j+(7*R+2*L)
    let D := S+(11*R+3*L)
    let C := 3^(7*R+2*L)*B+2^S*(3^(2*L)*mCost R+2^(11*R)*pairCost L)
    ∃ e y a, (∀ w, ¬Segment e w 7 11 3767) ∧
      Segment x e (7*R) (11*R) (mCost R) ∧ Segment e z (2*L) (3*L) (pairCost L) ∧
      Segment z y 1 a 1 ∧ Segment N y (J+1) (D+a) (3*C+2^D) ∧ 2*k+1≤a ∧ y≤m ∧
      (Descended N ∨ PaidMeeting N) := by
  dsimp only
  obtain ⟨e,endM,_,first,pairs,history,shift⟩ := calendar long live origin entry gate
  have index : 2*L=(2*L-1)+1 := by omega
  have zp : 0<pairEnd L (3*v) := by
    rw [←A2Header.physical_endpoint pairs.physical,index]
    exact step_pos _
  have zo : (pairEnd L (3*v))%2=1 := by
    rw [←A2Header.physical_endpoint pairs.physical,index]
    exact step_odd _
  have phase : (pairEnd L (3*v)+5)%3=0 := by
    rw [shift]
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨2*9^L*v,?_⟩
    change (3*2)*9^L*v=3*(2*9^L*v)
    ac_rfl
  have scaled : 3*(pairEnd L (3*v)+5)=18*9^L*v := by
    rw [shift,←Nat.mul_assoc,←Nat.mul_assoc]
  have factor : 3*pairEnd L (3*v)+1=2^(2*k+1)*m := by
    rw [terminal,Nat.mul_add] at scaled
    omega
  obtain ⟨y,a,last,complete,outcome⟩ := terminalReturn zp zo history factor height (fun _ => ⟨phase,exponent⟩)
  have liveY : y%2=1 := by rw [←A2Header.physical_endpoint last.physical]; exact step_odd _
  obtain ⟨threshold,small⟩ := actualThreshold liveY (last.book.trans factor)
  exact ⟨e,y,a,endM,first,pairs,last,complete,threshold,small,outcome⟩

private theorem r1Charge (S B C : Nat) :
    3*(3^59*B+2^S*C)+2^(S+89)=3^60*B+2^S*(3*C+2^89) := by
  rw [Nat.mul_add 3,Nat.mul_add (2^S),Nat.pow_add 2 S 89]
  change 3*(3^59*B)+3*(2^S*C)+2^S*2^89=(3^59*3)*B+(2^S*(3*C)+2^S*2^89)
  ac_rfl

/-- One natural residue class and an explicit height band produce all
    NR65 entry guards. The terminal valuation is left to the true orbit. -/
theorem r1Close {N j S B t : Nat} (large : 4831≤N)
    (lower : 32*N≤xAt t) (upper : xAt t<34*N) (origin : Segment N (xAt t) j S B) :
    ∃ y a, 11≤a ∧ Segment N y (j+60) (S+89+a)
      (3^60*B+2^S*262835541792196376770137829493) ∧ (Descended N ∨ PaidMeeting N) := by
  obtain ⟨_,long,live,ternary,entry,gate,factor,_,height⟩ := entryGuards large lower upper
  have r : reserve (xAt t)=2048^1*uAt t := by
    simpa only [reserve,Nat.pow_one] using entry
  have g : 2187^1*uAt t=3072+834*8^26*vAt t := by simpa only [Nat.pow_one] using gate
  obtain ⟨_,y,a,_,_,_,_,history,valuation,_,outcome⟩ :=
    closeFromEntry (R:=1) (L:=26) (k:=5) long live origin r g factor ternary height
  have charge : 3*(3^(2*26)*mCost 1+2^(11*1)*pairCost 26)+2^89=262835541792196376770137829493 := by decide
  change Segment N y (j+59+1) (S+89+a)
    (3*(3^59*B+2^S*(3^(2*26)*mCost 1+2^(11*1)*pairCost 26))+2^(S+89)) at history
  rw [r1Charge,charge,Nat.add_assoc] at history
  exact ⟨y,a,valuation,history,outcome⟩

private theorem r1LowPrice {N t : Nat} (large : 4831≤N) (upper : xAt t<28*N) : mAt t<N := by
  have gap : 262835541792196376770137829493<(2^100-3^60*28)*N :=
    Nat.lt_of_lt_of_le (by decide : 262835541792196376770137829493<(2^100-3^60*28)*4831)
      (Nat.mul_le_mul_left _ large)
  have scale : (3:Nat)^60*28+(2^100-3^60*28)=2^100 := by decide
  have bound : 2^100*mAt t<2^100*N := calc
    _ = 3^60*xAt t+262835541792196376770137829493 := priceBook t
    _ ≤ 3^60*(28*N)+262835541792196376770137829493 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt upper)) _
    _ = (3^60*28)*N+262835541792196376770137829493 := by rw [Nat.mul_assoc]
    _ < (3^60*28)*N+(2^100-3^60*28)*N := Nat.add_lt_add_left gap _
    _ = _ := by rw [←Nat.add_mul,scale]
  exact Nat.lt_of_mul_lt_mul_left bound

/-- At the same residue but smaller height the entire quotient is below N,
    so the corridor ends in strict descent for either quotient parity. -/
theorem r1LowClose {N j S B t : Nat} (large : 4831≤N)
    (upper : xAt t<28*N) (origin : Segment N (xAt t) j S B) : Descended N := by
  have small := r1LowPrice large upper
  have live : 0<vAt t := by unfold vAt; omega
  have r : reserve (xAt t)=2048^1*uAt t := by simpa only [reserve,Nat.pow_one] using reserveEquation t
  have g : 2187^1*uAt t=3072+834*8^26*vAt t := by simpa only [Nat.pow_one] using gateEquation t
  have price : mAt t<2*N := by omega
  obtain ⟨_,y,_,_,_,_,tail,history,_,last,_⟩ := closeFromEntry (R:=1) (L:=26) (k:=5)
    (by decide) live origin r g (quotientEquation t) (by decide) price
  have yp : 0<y := by rw [←A2Header.physical_endpoint tail.physical]; exact step_pos _
  have yo : y%2=1 := by rw [←A2Header.physical_endpoint tail.physical]; exact step_odd _
  exact ⟨y,_,_,_,yp,yo,Nat.lt_of_le_of_lt last small,history⟩

/-- The weak (1,3) exit may lose the first guard. If its true terminal
    has the R1 residue, the same corridor now forces a descent. -/
theorem closeAfterOneThree {N x j S B t : Nat} (large : 4831≤N) (height : x<34*N)
    (origin : Segment N x j S B) (tail : Segment x (xAt t) 2 4 5) : Descended N := by
  have b : 16*xAt t=9*x+5 := tail.book
  have lower : xAt t<28*N := by omega
  exact r1LowClose large lower (compose origin tail)

end CollatzCharacterBridge.Front4bNR65Transfer

#print axioms CollatzCharacterBridge.Front4bNR65Transfer.closeFromEntry
#print axioms CollatzCharacterBridge.Front4bNR65Transfer.r1Close
#print axioms CollatzCharacterBridge.Front4bNR65Transfer.r1LowClose
#print axioms CollatzCharacterBridge.Front4bNR65Transfer.closeAfterOneThree
