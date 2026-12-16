import Front4bShortConnectorsFusion

namespace CollatzCharacterBridge.Front4bOverrunVariableCapture

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word cost total cost_snoc total_snoc)
open A2CertifiedLanding (PaidMeeting)

set_option maxHeartbeats 950000
set_option maxRecDepth 16000

private def sourceWord : Nat → List Nat
  | 0 => []
  | q+1 => (sourceWord q ++ [2]) ++ [1]

private theorem sourceWordLength (q : Nat) : (sourceWord q).length=2*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [sourceWord,List.length_append,List.length_singleton,ih]
    omega

private theorem sourceWordTotal (q : Nat) : total (sourceWord q)=3*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [sourceWord,total_snoc,ih]
    omega

private theorem sourceWordValid (q : Nat) : ValWord (sourceWord q) := by
  intro a member
  induction q with
  | zero => simp [sourceWord] at member
  | succ q ih =>
    simp only [sourceWord,List.mem_append,List.mem_singleton] at member
    rcases member with (member | rfl) | rfl
    · exact ih member
    · decide
    · decide

private theorem binaryBank (q : Nat) : 2^(3*q)=8^q := by
  rw [Nat.pow_mul]

private theorem ternaryBank (q : Nat) : 3^(2*q)=9^q := by
  rw [Nat.pow_mul]

private theorem bankGap (q : Nat) : 8^q≤9^q :=
  Nat.pow_le_pow_left (by decide : (8:Nat)≤9) q

private theorem sourceWordCost (q : Nat) : cost (sourceWord q)=7*(9^q-8^q) := by
  have balance : cost (sourceWord q)+7*8^q=7*9^q := by
    induction q with
    | zero => rfl
    | succ q ih =>
      simp only [sourceWord,cost_snoc,total_snoc,sourceWordTotal,Nat.pow_succ,
        Nat.pow_add,binaryBank]
      omega
  have gap := Nat.sub_add_cancel (bankGap q)
  have scale := congrArg (fun x : Nat => 7*x) gap
  change 7*(9^q-8^q+8^q)=7*9^q at scale
  rw [Nat.mul_add] at scale
  omega

/-- The source depends only on the overrun cut, and its price is relative
to the original N. The modulo-eight input also pays the parity of the source. -/
theorem sourcePrice {N W : Nat} (large : 32≤N) (low : 14*N<W) (high : W<15*N)
    (phaseEight : W%8=3) (phaseNine : W%9=4) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<N ∧ W+5=18*(w+7) := by
  let w := (W+5)/18-7
  have book : W+5=18*(w+7) := by dsimp only [w]; omega
  exact ⟨w,by dsimp only [w]; omega,by omega,by omega,book⟩

private theorem modEightBank (q : Nat) : 8^q%9=1 ∨ 8^q%9=8 := by
  induction q with
  | zero => exact Or.inl rfl
  | succ q ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with a | b
    · rw [a]; exact Or.inr (by decide)
    · rw [b]; exact Or.inl (by decide)

/-- A physical bank with the A^q book transports the source through
the physical word (2,1)^q, using the shifted coordinates at both ends. -/
theorem bankTransport {W U w q : Nat} (wide : 126<W) (wp : 0<w) (wo : w%2=1)
    (source : W+5=18*(w+7)) (phaseU : U%8=3)
    (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q))) :
    ∃ H, 0<H ∧ H%2=1 ∧ U=18*H+121 ∧
      Segment w H (2*q) (3*q) (7*(9^q-8^q)) := by
  have order := bankGap q
  have exactGap := Nat.sub_add_cancel order
  have book : 8^q*U=9^q*W+5*(9^q-8^q) := by
    simpa only [binaryBank,ternaryBank] using bank.book
  have five := congrArg (fun x : Nat => 5*x) exactGap
  change 5*(9^q-8^q+8^q)=5*9^q at five
  rw [Nat.mul_add] at five
  have shifted : 8^q*(U+5)=9^q*(W+5) := by
    rw [Nat.mul_add,Nat.mul_add,book,Nat.mul_comm (8^q) 5,Nat.mul_comm (9^q) 5]
    omega
  have higher : W≤U := by
    by_cases lower : W≤U
    · exact lower
    have h := Nat.mul_lt_mul_of_pos_left (by omega : U+5<W+5)
      (Nat.pow_pos (by decide : 0<(8:Nat)) (n := q))
    have b := Nat.mul_le_mul_right (W+5) order
    omega
  have zero : (8^q*(U+5))%9=0 := by
    rw [shifted,source,Nat.mul_mod (9^q) (18*(w+7)),Nat.mul_mod 18 (w+7)]
    simp
  have multiple : (U+5)%9=0 := by
    rw [Nat.mul_mod] at zero
    rcases modEightBank q with a | b
    · rw [a] at zero; omega
    · rw [b] at zero; omega
  let H := (U+5)/18-7
  have hBook : U+5=18*(H+7) := by dsimp only [H]; omega
  have hp : 0<H := by dsimp only [H]; omega
  have ho : H%2=1 := by omega
  have scaled : 8^q*(H+7)=9^q*(w+7) := by
    rw [source,hBook] at shifted
    have regroup : ∀ (x y : Nat), x*(18*y)=18*(x*y) := by intros; ac_rfl
    rw [regroup,regroup] at shifted
    omega
  have seven := congrArg (fun x : Nat => 7*x) exactGap
  change 7*(9^q-8^q+8^q)=7*9^q at seven
  rw [Nat.mul_add] at seven
  have auxBook : 8^q*H=9^q*w+7*(9^q-8^q) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (8^q) 7,Nat.mul_comm (9^q) 7] at scaled
    omega
  have physical : Segment w H (2*q) (3*q) (7*(9^q-8^q)) := by
    simpa only [sourceWordLength,sourceWordTotal,sourceWordCost] using
      compile_word (sourceWord q) wp wo hp ho (sourceWordValid q) (by
        simpa only [sourceWordLength,sourceWordTotal,sourceWordCost,binaryBank,ternaryBank]
          using auxBook)
  exact ⟨H,hp,ho,by omega,physical⟩

/-- The suffix (1,3,1,2,2,a) meets (4,1,1,1,2,2,1,a-4). -/
theorem mixedSuffix {U H Q a : Nat} (strong : 5≤a) (hp : 0<H) (ho : H%2=1)
    (relation : U=18*H+121) (tail : Segment U Q 6 (9+a) 2021) :
    Segment H Q 8 (8+a) 45115 := by
  have book : 2^(9+a)*Q=729*U+2021 := tail.book
  have expanded : 2*(2^(8+a)*Q)=729*U+2021 := by
    rw [show 9+a=1+(8+a) by omega,Nat.pow_add,Nat.mul_assoc] at book
    exact book
  have source : 2^(8+a)*Q=6561*H+45115 := by rw [relation] at expanded; omega
  have qBits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical,show (6:Nat)=5+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  let word := [4,1,1,1,2,2,1,a-4]
  have clock : total word=8+a := by simp [word,total]; omega
  have additive : cost word=45115 := by simp [word,cost]
  have len : word.length=8 := rfl
  have valid : ValWord word := by
    intro x member
    simp only [word,List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  simpa only [len,clock,additive] using
    compile_word word hp ho qBits.1 qBits.2 valid (by simpa only [len,clock,additive] using source)

/-- Preserve both complete books and pay the meeting below the same original N. -/
theorem capture {N W U Q j S B q a : Nat} (large : 32≤N)
    (low : 14*N<W) (high : W<15*N) (phaseEight : W%8=3) (phaseNine : W%9=4)
    (history : Segment N W j S B) (bank : Segment W U (2*q) (3*q) (5*(9^q-8^q)))
    (tail : Segment U Q 6 (9+a) 2021) (strong : 5≤a) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<N ∧ W+5=18*(w+7) ∧
      Segment N Q (j+(2*q+6)) (S+(3*q+(9+a)))
        (3^(2*q+6)*B+2^S*(3645*(9^q-8^q)+2^(3*q)*2021)) ∧
      Segment w Q (2*q+8) (3*q+(8+a)) (45927*(9^q-8^q)+2^(3*q)*45115) ∧ PaidMeeting N := by
  obtain ⟨w,wp,wo,price,relation⟩ := sourcePrice large low high phaseEight phaseNine
  have book : 2^(9+a)*Q=729*U+2021 := tail.book
  rw [show 9+a=3+(6+a) by omega,Nat.pow_add,Nat.mul_assoc] at book
  have phaseU : U%8=3 := by omega
  obtain ⟨H,hp,ho,hRelation,hBank⟩ := bankTransport (by omega) wp wo relation phaseU bank
  have auxTail := mixedSuffix strong hp ho hRelation tail
  have original : Segment N Q (j+(2*q+6)) (S+(3*q+(9+a)))
      (3^(2*q+6)*B+2^S*(3645*(9^q-8^q)+2^(3*q)*2021)) := by
    have scale : 3^6*(5*(9^q-8^q))=3645*(9^q-8^q) := by rw [←Nat.mul_assoc]
    simpa only [scale] using compose history (compose bank tail)
  have auxiliary : Segment w Q (2*q+8) (3*q+(8+a))
      (45927*(9^q-8^q)+2^(3*q)*45115) := by
    have scale : 3^8*(7*(9^q-8^q))=45927*(9^q-8^q) := by rw [←Nat.mul_assoc]
    simpa only [scale] using compose hBank auxTail
  have qBits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical,show (6:Nat)=5+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  exact ⟨w,wp,wo,price,relation,original,auxiliary,
    ⟨w,Q,_,_,_,_,_,_,wp,wo,price,qBits.1,qBits.2,original,auxiliary⟩⟩

end CollatzCharacterBridge.Front4bOverrunVariableCapture
