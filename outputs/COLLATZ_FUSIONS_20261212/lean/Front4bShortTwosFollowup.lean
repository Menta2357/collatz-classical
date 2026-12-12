import Front4bWideETwo
import Front4bB8Weak
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bShortTwosFollowup

open StagedCylinder (Segment compose)
open A2CertifiedLanding (Descended)
open Front4bB8Weak (Outcome consumeUnderThree)
open Front4bB8Debt (Admitted)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open TwosCompression (Twos)

def original (h : Nat) : Nat := Front4bWideETwo.seed (49+256*h)

def firstCut (h : Nat) : Nat :=
  500128786005695299213960810146814584711821221212421+2*3^100*h

def firstCost : Nat := 956153639572164836028014560493087021220485298691

theorem firstCutHistory (h : Nat) :
    32≤original h ∧ 1863*original h<256*firstCut h ∧
      firstCut h<8*original h ∧ firstCut h%9=1 ∧ firstCut h%2=1 ∧
      Segment (original h) (firstCut h) 99 154 firstCost := by
  let t := 49+256*h
  obtain ⟨eqN,affine,low,high,phaseZ,_,_,origin⟩ := Front4bWideETwo.history t
  have size : 32≤original h := by
    change 32≤Front4bWideETwo.seed t
    rw [eqN]
    unfold Front4bRuptureThree.seed
    omega
  have book : 256*firstCut h=81*Front4bWideETwo.terminal t+157 := by
    rw [affine]
    simp only [firstCut,t,Nat.reducePow,Nat.reduceMul]
    omega
  have odd : firstCut h%2=1 := by
    simp only [firstCut,Nat.reducePow,Nat.reduceMul]
    omega
  have phase : firstCut h%9=1 := by omega
  have tail : Segment (Front4bWideETwo.terminal t) (firstCut h) 4 8 157 :=
    compile_word [1,3,2,2] (by omega) (by omega) (by omega) odd
      (by simp [ValWord]) book
  exact ⟨size,by change 1863*Front4bWideETwo.seed t<_; omega,
    by change _<8*Front4bWideETwo.seed t; omega,phase,odd,compose origin tail⟩

theorem zeroTwos {h : Nat} (branch : h%2=1) :
    ∃ R, 8*original h<R ∧ R<12*original h+1 ∧ R%9=2 ∧ R%2=1 ∧
      Segment (firstCut h) R 1 1 1 ∧ Segment (original h) R 100 155
        2891296881799789866180976256990452985843579842057 := by
  obtain ⟨large,low,high,phase,odd,origin⟩ := firstCutHistory h
  have mod : firstCut h%4=3 := by
    simp only [firstCut,Nat.reducePow,Nat.reduceMul]
    omega
  let R := (3*firstCut h+1)/2
  have book : 2*R=3*firstCut h+1 := by dsimp only [R]; omega
  have ro : R%2=1 := by omega
  have edge : Segment (firstCut h) R 1 1 1 :=
    compile_word [1] (by omega) odd (by omega) ro (by simp [ValWord]) book
  exact ⟨R,by omega,by omega,by omega,ro,edge,compose origin edge⟩

theorem oneTwo {h : Nat} (branch : h%8=2) :
    ∃ R, 8*original h<R ∧ R<9*original h+1 ∧ R%9=2 ∧ R%2=1 ∧
      Segment (firstCut h) R 2 3 7 ∧ Segment (original h) R 101 157
        (9*firstCost+7*2^154) := by
  obtain ⟨large,low,high,phase,odd,origin⟩ := firstCutHistory h
  have mod : firstCut h%16=9 := by
    simp only [firstCut,Nat.reducePow,Nat.reduceMul]
    omega
  let R := (9*firstCut h+7)/8
  have book : 8*R=9*firstCut h+7 := by dsimp only [R]; omega
  have ro : R%2=1 := by omega
  have tail : Segment (firstCut h) R 2 3 7 :=
    compile_word [2,1] (by omega) odd (by omega) ro (by simp [ValWord]) book
  refine ⟨R,by omega,by omega,by omega,ro,tail,?_⟩
  have original := compose origin tail
  simpa only [Nat.mul_comm (2^154) 7] using original

private theorem boundedEdge {R Q a : Nat} (last : Segment R Q 1 a 1) {k : Nat}
    (atLeast : k≤a) : 2^k*Q≤3*R+1 := by
  have h := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) atLeast)
  exact last.book ▸ h

private theorem endBits {R Q a : Nat} (last : Segment R Q 1 a 1) : 0<Q ∧ Q%2=1 := by
  rw [←A2Header.physical_endpoint last.physical]
  exact ⟨step_pos _,step_odd _⟩

/-- Every next valuation at least three pays or reaches a certified
    consumer or a B8 entry below the previous physical cut Y. -/
theorem firstStrong {N Y R Q j S B a : Nat} (large : 32≤N) (yLow : 7*N<Y)
    (rLow : 8*N<R) (rHigh : R<12*N+1) (rPhase : R%9=2)
    (origin : Segment N R j S B) (last : Segment R Q 1 a 1) (strong : 3≤a) :
    Segment N Q (j+1) (S+a) (3*B+2^S) ∧ Q<Y ∧
      (Outcome N Y ∨ Admitted N Q) := by
  have whole : Segment N Q (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one, Nat.mul_one] using compose origin last
  obtain ⟨qp,qo⟩ := endBits last
  have bound : 8*Q≤3*R+1 := boundedEdge last strong
  have below : Q<Y := by omega
  refine ⟨whole,below,?_⟩
  by_cases five : 5≤a
  · exact Or.inl (Or.inl (Front4bB8Debt.fromStrongCut
      (by omega) (by omega) origin last five qp qo))
  · by_cases three : a=3
    · subst a
      have book : 8*Q=3*R+1 := last.book
      exact Or.inr ⟨by omega,by omega,qo,by omega⟩
    · have width : 16*Q≤3*R+1 := boundedEdge last (by omega : 4≤a)
      exact Or.inl (consumeUnderThree large below (by omega) qp qo whole)

/-- The valuation-five branch in the narrower one-two exit already
    descends, as does every stronger continuation. -/
theorem narrowDescent {N R Q j S B a : Nat} (large : 32≤N) (high : R<9*N+1)
    (origin : Segment N R j S B) (last : Segment R Q 1 a 1) (strong : 5≤a) :
    Descended N := by
  have bound : 32*Q≤3*R+1 := boundedEdge last strong
  obtain ⟨qp,qo⟩ := endBits last
  exact ⟨Q,_,_,_,qp,qo,by omega,compose origin last⟩

/-- A weak valuation one followed by three restores the B8 phase
    below Y on both short branches. -/
theorem lowOneThree {N Y R Q j S B : Nat} (large : 32≤N)
    (yHigh : Y<8*N) (rLow : 8*N<R) (relative : 2*R≤3*Y+1)
    (origin : Segment N R j S B) (tail : Segment R Q 2 4 5) :
    Segment N Q (j+2) (S+4) (9*B+2^S*5) ∧ Q<Y ∧ Admitted N Q := by
  have book : 16*Q=9*R+5 := tail.book
  have odd : Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical]
    exact step_odd _
  exact ⟨compose origin tail,by omega,by omega,by omega,odd,by omega⟩

/-- Two actual returns with enough binary divisions reach A2 on
    both branches. A further division pays by strict descent. -/
theorem lowPairSum {N Y R Q j S B d C : Nat} (large : 32≤N) (yLow : 7*N<Y)
    (high : R<12*N+1) (cost : C≤7) (history : Segment N R j S B)
    (tail : Segment R Q 2 d C) (deep : 6≤d) :
    Segment N Q (j+2) (S+d) (9*B+2^S*C) ∧ Q<Y ∧
      Outcome N Y ∧ (7≤d → Q<N) := by
  have localBook : 2^d*Q=9*R+C := tail.book
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical]
    exact ⟨step_pos _,step_odd _⟩
  have six := Nat.mul_le_mul_right Q
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) deep)
  rw [localBook] at six
  have below : Q<Y := by omega
  have whole : Segment N Q (j+2) (S+d) (9*B+2^S*C) := compose history tail
  refine ⟨whole,below,consumeUnderThree large below (by omega) bits.1 bits.2 whole,?_⟩
  intro seven
  have bound := Nat.mul_le_mul_right Q
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) seven)
  rw [localBook] at bound
  omega

private theorem twosDecreasing {R k s : Nat} (run : Twos R s) (kBound : k≤s) :
    orbit R s≤orbit R k := by
  induction s with
  | zero =>
    have same : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ s ih =>
    by_cases earlier : k≤s
    · have h := ih (fun i hi => run i (by omega)) earlier
      have edge := run s (by omega)
      exact Nat.le_trans (by omega : orbit R (s+1)≤orbit R s) h
    · have same : k=s+1 := by omega
      subst k
      exact Nat.le_refl _

private theorem twosRestore {R s : Nat} (phase : R%9=2) (run : Twos R s)
    (two : 2≤s) : orbit R s%9=1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases earlier : 2≤s
    · have h := ih (fun i hi => run i (by omega)) earlier
      have edge := run s (by omega)
      omega
    · have same : s=1 := by omega
      subst s
      have first := run 0 (by decide)
      have second := run 1 (by decide)
      change 3*R+1=4*orbit R 1 at first
      omega

private theorem consumeTwosExit {N Y R Q j S B s a : Nat} (large : 32≤N) (yHigh : Y<8*N)
    (phase : R%9=2) (rp : 0<R) (ro : R%2=1)
    (origin : Segment N R j S B) (run : Twos R s) (two : 2≤s)
    (last : Segment (orbit R s) Q 1 a 1) (live : 1≤a) (different : a≠2)
    (cap : 3*orbit R s+1<2*Y) :
    Segment N Q (j+(s+1)) (S+(2*s+a))
      (3^(s+1)*B+2^S*(3*(4^s-3^s)+2^(2*s))) ∧ Q<Y ∧
      (Outcome N Y ∨ Admitted N Q) := by
  have block := A2LongDosePhysicalWordBridge.twos_segment_of_word rp ro run
  have tail : Segment R Q (s+1) (2*s+a) (3*(4^s-3^s)+2^(2*s)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose block last
  have whole := compose origin tail
  obtain ⟨qp,qo⟩ := endBits last
  have upper : 2*Q≤3*orbit R s+1 := boundedEdge last live
  have below : Q<Y := by omega
  refine ⟨whole,below,?_⟩
  by_cases one : a=1
  · subst a
    have book : 2*Q=3*orbit R s+1 := last.book
    have restore := twosRestore phase run two
    by_cases small : Q<N
    · exact Or.inl (Or.inl (Or.inl ⟨Q,_,_,_,qp,qo,small,whole⟩))
    · exact Or.inr ⟨by omega,by omega,qo,by omega⟩
  · have width : 8*Q≤3*orbit R s+1 := boundedEdge last (by omega : 3≤a)
    exact Or.inl (consumeUnderThree large below (by omega) qp qo whole)

/-- In the zero-two branch, a non-two exit after at least three new
    twos reaches a certified outcome or B8 below Y. -/
theorem zeroTwosRenewal {N Y R Q j S B s a : Nat} (large : 32≤N) (yHigh : Y<8*N)
    (lead : Segment Y R 1 1 1) (phase : R%9=2)
    (origin : Segment N R j S B) (run : Twos R s) (three : 3≤s)
    (last : Segment (orbit R s) Q 1 a 1) (live : 1≤a) (different : a≠2) :
    Segment N Q (j+(s+1)) (S+(2*s+a))
      (3^(s+1)*B+2^S*(3*(4^s-3^s)+2^(2*s))) ∧ Q<Y ∧
      (Outcome N Y ∨ Admitted N Q) := by
  have leadBook : 2*R=3*Y+1 := lead.book
  have clip : Twos R 3 := fun i hi => run i (by omega)
  have book : 64*orbit R 3=27*R+37 :=
    A2LongDosePhysicalWordBridge.twos_ledger_of_word clip
  have bound := twosDecreasing run three
  obtain ⟨rp,ro⟩ := endBits lead
  exact consumeTwosExit large yHigh phase rp ro origin run (by omega)
    last live different (by omega)

/-- The one-two branch reaches the same bound after only two new twos. -/
theorem oneTwoRenewal {N Y R Q j S B s a : Nat} (large : 32≤N) (yHigh : Y<8*N)
    (lead : Segment Y R 2 3 7) (phase : R%9=2)
    (origin : Segment N R j S B) (run : Twos R s) (two : 2≤s)
    (last : Segment (orbit R s) Q 1 a 1) (live : 1≤a) (different : a≠2) :
    Segment N Q (j+(s+1)) (S+(2*s+a))
      (3^(s+1)*B+2^S*(3*(4^s-3^s)+2^(2*s))) ∧ Q<Y ∧
      (Outcome N Y ∨ Admitted N Q) := by
  have leadBook : 8*R=9*Y+7 := lead.book
  have clip : Twos R 2 := fun i hi => run i (by omega)
  have book : 16*orbit R 2=9*R+7 :=
    A2LongDosePhysicalWordBridge.twos_ledger_of_word clip
  have bound := twosDecreasing run two
  have bits : 0<R ∧ R%2=1 := by
    rw [←A2Header.physical_endpoint lead.physical]
    exact ⟨step_pos _,step_odd _⟩
  exact consumeTwosExit large yHigh phase bits.1 bits.2 origin run two
    last live different (by omega)

/-- A sufficiently long unbroken run of twos descends before it breaks. -/
theorem twosDescent {N R j S B s : Nat} (large : 32≤N) (rp : 0<R) (ro : R%2=1)
    (origin : Segment N R j S B) (run : Twos R s)
    (price : (R<12*N+1 ∧ 9≤s) ∨ (R<9*N+1 ∧ 8≤s)) :
    Descended N := by
  have below : orbit R s<N := by
    rcases price with ⟨upper,steps⟩ | ⟨upper,steps⟩
    · have clip : Twos R 9 := fun i hi => run i (by omega)
      have book : 262144*orbit R 9=19683*R+242461 :=
        A2LongDosePhysicalWordBridge.twos_ledger_of_word clip
      have lower := twosDecreasing run steps
      omega
    · have clip : Twos R 8 := fun i hi => run i (by omega)
      have book : 65536*orbit R 8=6561*R+58975 :=
        A2LongDosePhysicalWordBridge.twos_ledger_of_word clip
      have lower := twosDecreasing run steps
      omega
  exact ⟨orbit R s,_,_,_,orbit_pos R rp s,orbit_odd R ro s,below,
    compose origin (A2LongDosePhysicalWordBridge.twos_segment_of_word rp ro run)⟩

private theorem nextNonTwo {R n : Nat} (rp : 0<R) (ro : R%2=1)
    (initial : Twos R n) (budget : Nat) :
    Twos R (n+budget) ∨
      ∃ s a, n≤s ∧ s<n+budget ∧ 1≤a ∧ a≠2 ∧ Twos R s ∧
        Segment (orbit R s) (step (orbit R s)) 1 a 1 := by
  induction budget with
  | zero => exact Or.inl initial
  | succ budget ih =>
    rcases ih with twos | ⟨s,a,low,high,live,different,twos,last⟩
    · let i := n+budget
      have odd := orbit_odd R ro i
      obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor (orbit R i) odd
      by_cases same : a=2
      · rw [same] at factor
        left
        intro k hk
        by_cases earlier : k<n+budget
        · exact twos k earlier
        · have endIndex : k=i := by dsimp only [i]; omega
          subst k
          exact factor
      · exact Or.inr ⟨i,a,by dsimp only [i]; omega,by dsimp only [i]; omega,live,same,
          twos,P5R3S5.step_segment _ a (orbit_pos R rp i) odd live factor⟩
    · exact Or.inr ⟨s,a,low,by omega,live,different,twos,last⟩

/-- Once there are enough actual leading twos, no later break needs
    to be assumed. The proof consumes the first non-two or a descent. -/
theorem afterEnoughTwos {N Y R j S B : Nat} (large : 32≤N) (yHigh : Y<8*N)
    (phase : R%9=2) (origin : Segment N R j S B)
    (branch : (Segment Y R 1 1 1 ∧ Twos R 3) ∨ (Segment Y R 2 3 7 ∧ Twos R 2)) :
    Outcome N Y ∨ ∃ Q k D C, Q<Y ∧ Segment N Q k D C ∧ Admitted N Q := by
  have forward {Q k D C : Nat} (historical : Segment N Q k D C) (strict : Q<Y)
      (result : Outcome N Y ∨ Admitted N Q) :
      Outcome N Y ∨ ∃ Q k D C, Q<Y ∧ Segment N Q k D C ∧ Admitted N Q := by
    rcases result with paid | admitted
    · exact Or.inl paid
    · exact Or.inr ⟨Q,k,D,C,strict,historical,admitted⟩
  rcases branch with ⟨lead,twos⟩ | ⟨lead,twos⟩
  · have book : 2*R=3*Y+1 := lead.book
    obtain ⟨rp,ro⟩ := endBits lead
    rcases nextNonTwo rp ro twos 6 with long | ⟨s,a,low,_,live,different,run,last⟩
    · exact Or.inl (Or.inl (Or.inl (twosDescent large rp ro origin long
        (Or.inl ⟨by omega,by decide⟩))))
    · obtain ⟨whole,strict,result⟩ :=
        zeroTwosRenewal large yHigh lead phase origin run low last live different
      exact forward whole strict result
  · have book : 8*R=9*Y+7 := lead.book
    have bits : 0<R ∧ R%2=1 := by
      rw [←A2Header.physical_endpoint lead.physical]
      exact ⟨step_pos _,step_odd _⟩
    rcases nextNonTwo bits.1 bits.2 twos 6 with long | ⟨s,a,low,_,live,different,run,last⟩
    · exact Or.inl (Or.inl (Or.inl (twosDescent large bits.1 bits.2 origin long
        (Or.inr ⟨by omega,by decide⟩))))
    · obtain ⟨whole,strict,result⟩ :=
        oneTwoRenewal large yHigh lead phase origin run low last live different
      exact forward whole strict result

private theorem twosFromResidue {R n : Nat} (reserve : R%(2*4^n)=1) : Twos R n := by
  have split := Nat.mod_add_div R (2*4^n)
  rw [reserve] at split
  have start : R=TwosCompression.runStart n (R/(2*4^n)) := split.symm
  rw [start]
  exact (TwosCompression.two_prefix n (R/(2*4^n))).2

/-- Two entire arithmetic classes activate the finite producer with
    no assumption about the later length of the two-run. -/
theorem enoughTwosClasses (h : Nat) (guard : h%128=99 ∨ h%128=122) :
    Outcome (original h) (firstCut h) ∨ ∃ Q k D C, Q<firstCut h ∧
      Segment (original h) Q k D C ∧ Admitted (original h) Q := by
  obtain ⟨large,_,yHigh,_,_,_⟩ := firstCutHistory h
  have residue : firstCut h%256=(5+162*h)%256 := by
    unfold firstCut
    rw [Nat.add_mod 500128786005695299213960810146814584711821221212421 _ 256,
      Nat.mul_mod (2*3^100) h 256]
    rw [show 500128786005695299213960810146814584711821212421%256=5 by decide,
      show (2*3^100)%256=162 by decide, ← Nat.mul_mod 162 h 256,
      ← Nat.add_mod 5 (162*h) 256]
  rcases guard with zero | one
  · obtain ⟨R,_,_,phase,_,lead,origin⟩ := zeroTwos (h:=h) (by omega)
    have book : 2*R=3*firstCut h+1 := lead.book
    have reserve : R%(2*4^3)=1 := by change R%128=1; omega
    exact afterEnoughTwos large yHigh phase origin (Or.inl ⟨lead,twosFromResidue reserve⟩)
  · obtain ⟨R,_,_,phase,_,lead,origin⟩ := oneTwo (h:=h) (by omega)
    have book : 8*R=9*firstCut h+7 := lead.book
    have reserve : R%(2*4^2)=1 := by change R%32=1; omega
    exact afterEnoughTwos large yHigh phase origin (Or.inr ⟨lead,twosFromResidue reserve⟩)

end CollatzCharacterBridge.Front4bShortTwosFollowup
