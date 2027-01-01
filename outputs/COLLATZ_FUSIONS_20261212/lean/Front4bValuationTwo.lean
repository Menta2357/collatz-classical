import CogenticTruncation
import A2CertifiedLanding

namespace CollatzCharacterBridge.Front4bValuationTwo

open StagedCylinder (Segment compose)
open A2Header (physical_endpoint)
open A2CertifiedLanding (Descended PaidMeeting)
open A2SecondSwitchWordCompiler (compile_word ValWord)

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private theorem powTwoMod {e period r modulus : Nat} (phase : e%period=r)
    (cycle : 2^period%modulus=1) (wide : 1<modulus) : 2^e%modulus=2^r%modulus := by
  have shape := Nat.mod_add_div e period
  rw [phase,Nat.add_comm] at shape
  have expand : 2^e=(2^period)^(e/period)*2^r := by
    calc
      2^e=2^(period*(e/period)+r) := congrArg (fun x : Nat => 2^x) shape.symm
      _=(2^period)^(e/period)*2^r := by rw [Nat.pow_add,Nat.pow_mul]
  rw [expand,Nat.mul_mod,Nat.pow_mod,cycle,Nat.one_pow,Nat.mod_eq_of_lt wide,Nat.one_mul,Nat.mod_mod]

private theorem residue81 {V R : Nat} (book : 64*R=81*V+73) : R%81=10 := by
  have shape : R=81*(19*V+17-15*R)+10 := by omega
  have residue := congrArg (fun x : Nat => x%81) shape
  change R%81=(81*(19*V+17-15*R)+10)%81 at residue
  rw [Nat.add_mod,Nat.mul_mod 81, Nat.mod_self,Nat.zero_mul,Nat.zero_add] at residue
  exact residue

private theorem residue9 {R : Nat} (phase : R%81=10) : R%9=1 := by
  have nested := Nat.mod_mod_of_dvd R (by decide : 9∣81)
  rw [phase] at nested
  exact nested.symm

private theorem nextBook {N V Q R T j S B e : Nat}
    (history : Segment N V j S B) (interrupt : Segment V Q 3 4 19)
    (two : Segment Q R 1 2 1) (next : Segment R T 1 e 1) :
    Segment N T (j+5) (S+6+e) (243*B+2^S*283) := by
  have tail : Segment V T 5 (6+e) 283 := compose (compose interrupt two) next
  simpa only [Nat.add_assoc] using compose history tail

/-- The valuation-two exit retains the original seed and gives the exact
ternary phase and A2 height threshold. -/
theorem valuationTwoHistory {N V Q R j S B : Nat}
    (history : Segment N V j S B) (interrupt : Segment V Q 3 4 19)
    (two : Segment Q R 1 2 1) :
    Segment N R (j+4) (S+6) (81*B+2^S*73) ∧ R%81=10 ∧
      (R<2*N+1 ↔ 81*V+9<128*N) := by
  have tail : Segment V R 4 6 73 := compose interrupt two
  have ledger : 64*R=81*V+73 := tail.book
  exact ⟨compose history tail,residue81 ledger,by omega⟩

/-- The physical suffix `(2,e)` supplies the two-one source in the
valuation class `e ≡ 5 (mod 6)`. The price is relative to the original seed. -/
theorem captureTwoOnes {N V Q R T j S B e : Nat}
    (history : Segment N V j S B) (interrupt : Segment V Q 3 4 19)
    (two : Segment Q R 1 2 1) (next : Segment R T 1 e 1)
    (phase : e%6=5) (price : Q<2^e*N) :
    let w := Q/2^e
    T%9=8 ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment N T (j+5) (S+6+e) (243*B+2^S*283) ∧
      Segment w T 2 2 5 ∧ PaidMeeting N := by
  let w := Q/2^e
  have rPhase := residue9 (valuationTwoHistory history interrupt two).2.1
  have powPhase : (2:Nat)^e%9=5 :=
    powTwoMod phase (by decide : (2:Nat)^6%9=1) (by decide)
  have oddT : T%2=1 := (physical_endpoint next.physical) ▸ step_odd R
  have positiveT : 0<T := (physical_endpoint next.physical) ▸ step_pos R
  have tPhase : T%9=8 := by
    have factor : 2^e*T=3*R+1 := next.book
    have residues := congrArg (fun x : Nat => x%9) factor
    change (2^e*T)%9=(3*R+1)%9 at residues
    rw [Nat.mul_mod (2^e) T 9,powPhase,Nat.add_mod (3*R) 1 9,Nat.mul_mod 3 R 9,rPhase] at residues
    simp only [Nat.reduceMod,Nat.mul_one,Nat.reduceAdd] at residues
    clear factor rPhase history interrupt two next phase price
    omega
  have reserve : 3^2 ∣ T+1 := ⟨(T+1)/9,by change T+1=9*((T+1)/9); omega⟩
  have historyQ : Segment N Q (j+3) (S+4) (27*B+2^S*19) := compose history interrupt
  have suffix : Segment Q T 2 (2+e) 7 := compose two next
  have budget : Q<2^(2+e-2)*N := by
    simpa only [Nat.add_sub_cancel_left] using price
  obtain ⟨wp,wo,wl,_,source,_⟩ :=
    CogenticTruncation.paid_with_history historyQ suffix oddT reserve budget
  have source : Segment w T 2 2 5 := by
    simpa only [Nat.add_sub_cancel_left,Nat.reducePow,Nat.reduceSub,w] using source
  have original := nextBook history interrupt two next
  have sourcePrice : 0<w ∧ w%2=1 ∧ w<N := by
    simpa only [Nat.add_sub_cancel_left,w] using And.intro wp (And.intro wo wl)
  exact ⟨tPhase,sourcePrice.1,sourcePrice.2.1,sourcePrice.2.2,original,source,
    ⟨w,T,_,_,_,_,_,_,sourcePrice.1,sourcePrice.2.1,sourcePrice.2.2,
      positiveT,oddT,original,source⟩⟩

/-- An odd next valuation can pay in one return at its own strict price. -/
theorem captureOneOdd {N V Q R T j S B e : Nat}
    (history : Segment N V j S B) (interrupt : Segment V Q 3 4 19)
    (two : Segment Q R 1 2 1) (next : Segment R T 1 e 1)
    (phase : e%2=1) (price : 3*R+1<2^(e-1)*(3*N+1)) :
    let w := (2*T-1)/3
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N T (j+5) (S+6+e) (243*B+2^S*283) ∧
      Segment w T 1 1 1 ∧ PaidMeeting N := by
  let w := (2*T-1)/3
  have r81 := (valuationTwoHistory history interrupt two).2.1
  have rPhase : R%3=1 := by
    have nested := Nat.mod_mod_of_dvd R (by decide : 3∣81)
    rw [r81] at nested
    exact nested.symm
  have powPhase : (2:Nat)^e%3=2 :=
    powTwoMod phase (by decide : (2:Nat)^2%3=1) (by decide)
  have oddT : T%2=1 := (physical_endpoint next.physical) ▸ step_odd R
  have positiveT : 0<T := (physical_endpoint next.physical) ▸ step_pos R
  have factor : 2^e*T=3*R+1 := next.book
  have tPhase : T%3=2 := by
    have residues := congrArg (fun x : Nat => x%3) factor
    change (2^e*T)%3=(3*R+1)%3 at residues
    rw [Nat.mul_mod (2^e) T 3,powPhase,Nat.add_mod (3*R) 1 3,Nat.mul_mod 3 R 3,rPhase] at residues
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add] at residues
    omega
  have sourceBook : 3*w+1=2*T := by dsimp only [w]; omega
  have split : 2^e=2^(e-1)*2 := by rw [←Nat.pow_succ,show (e-1).succ=e by omega]
  have tPrice : 2*T<3*N+1 := by
    rw [←factor,split,Nat.mul_assoc] at price
    exact Nat.lt_of_mul_lt_mul_left price
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wl : w<N := by omega
  have original := nextBook history interrupt two next
  have source : Segment w T 1 1 1 :=
    compile_word [1] wp wo positiveT oddT (by simp [ValWord]) sourceBook.symm
  exact ⟨wp,wo,wl,original,source,⟨w,T,_,_,_,_,_,_,wp,wo,wl,positiveT,oddT,original,source⟩⟩

/-- A paid landing or an A2 remainder strictly below the earlier pivot.
The numerical height guard alone does not assert payment. -/
theorem valuationTwoLanding {N X V Q R j S B : Nat}
    (large : 1<N) (pivot : 2*N<X) (history : Segment N V j S B)
    (interrupt : Segment V Q 3 4 19) (two : Segment Q R 1 2 1)
    (price : 81*V+9<128*N) :
    Segment N R (j+4) (S+6) (81*B+2^S*73) ∧
      (Descended N ∨ PaidMeeting N ∨ A2BoundedReducer.RemainingBelow N X) := by
  obtain ⟨book,_,window⟩ := valuationTwoHistory history interrupt two
  have inside := window.mpr price
  have rp : 0<R := (physical_endpoint two.physical) ▸ step_pos Q
  have ro : R%2=1 := (physical_endpoint two.physical) ▸ step_odd Q
  rcases A2CertifiedLanding.reduce_window_certified large book rp ro inside with d|pay|rest
  · exact ⟨book,Or.inl d⟩
  · exact ⟨book,Or.inr (Or.inl pay)⟩
  · exact ⟨book,Or.inr (Or.inr (A2BoundedReducer.remaining_strict rest (by omega)))⟩

end CollatzCharacterBridge.Front4bValuationTwo
