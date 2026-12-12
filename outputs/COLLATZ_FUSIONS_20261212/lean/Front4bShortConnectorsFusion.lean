import Front4bShortTwosFollowup

namespace CollatzCharacterBridge.Front4bShortConnectorsFusion

open StagedCylinder (Segment compose)
open Front4bShortTwosFollowup (original firstCut firstCost firstCutHistory)
open Front4bB8Weak (Outcome consumeUnderThree)
open Front4bB8Debt (Admitted)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open TwosCompression (Twos)

set_option maxHeartbeats 950000
set_option maxRecDepth 16000

/-- The residual starts in one of these three disjoint physical classes. -/
theorem shortConnector121 {h : Nat} (branch : h%16=11) :
    ∃ R, 8*original h<R ∧ R<14*original h ∧ R%9=2 ∧ 16*R≤27*firstCut h+23 ∧
      Segment (firstCut h) R 3 4 23 ∧
      Segment (original h) R 102 158 (27*firstCost+2^154*23) := by
  obtain ⟨large,low,high,_phase,odd,history⟩ := firstCutHistory h
  have residue : firstCut h%32=27 := by
    simp only [firstCut,Nat.reducePow,Nat.reduceMul]
    omega
  let R := (27*firstCut h+23)/16
  have book : 16*R=27*firstCut h+23 := by dsimp [R]; omega
  have ro : R%2=1 := by omega
  have tail : Segment (firstCut h) R 3 4 23 :=
    compile_word [1,2,1] (by omega) odd (by omega) ro (by simp [ValWord]) book
  exact ⟨R,by omega,by omega,by omega,by omega,tail,compose history tail⟩

/-- Both longer connectors share the last physical one and its predecessor. -/
theorem shortConnectorLong {h C : Nat}
    (branch : (h%64=3 ∧ C=23) ∨ (h%64=26 ∧ C=29)) :
    ∃ P R, P<firstCut h ∧ 8*original h<R ∧ R<10*original h ∧ R%9=2 ∧
      16*R≤27*firstCut h+23 ∧
      Segment (firstCut h) P 3 5 C ∧ Segment P R 1 1 1 ∧
      Segment (original h) R 103 160 (81*firstCost+2^154*(3*C+32)) := by
  obtain ⟨large,low,high,_phase,odd,history⟩ := firstCutHistory h
  have residues : (firstCut h%128=107 ∧ C=23) ∨ (firstCut h%128=121 ∧ C=29) := by
    rcases branch with ⟨r,c⟩ | ⟨r,c⟩
    · left
      refine ⟨?_,c⟩
      simp only [firstCut,Nat.reducePow,Nat.reduceMul]
      omega
    · right
      refine ⟨?_,c⟩
      simp only [firstCut,Nat.reducePow,Nat.reduceMul]
      omega
  let P := (27*firstCut h+C)/32
  let R := (3*P+1)/2
  have pb : 32*P=27*firstCut h+C ∧ P%4=3 := by
    dsimp [P]
    omega
  have rb : 2*R=3*P+1 ∧ R%2=1 := by dsimp [R]; omega
  have hp : 0<P := by omega
  have head : Segment (firstCut h) P 3 5 C := by
    rcases residues with ⟨r,c⟩ | ⟨r,c⟩
    · subst C
      exact compile_word [1,2,2] (by omega) odd hp (by omega) (by simp [ValWord]) pb.1
    · subst C
      exact compile_word [2,1,2] (by omega) odd hp (by omega) (by simp [ValWord]) pb.1
  have last : Segment P R 1 1 1 :=
    compile_word [1] hp (by omega) (by omega) rb.2 (by simp [ValWord]) rb.1
  have tail : Segment (firstCut h) R 4 6 (3*C+32) := compose head last
  have book : 64*R=81*firstCut h+(3*C+32) := tail.book
  refine ⟨P,R,by omega,by omega,?_,by omega,by omega,head,last,compose history tail⟩
  -- The exact affine cylinder supplies the sharper 10N cutoff.
  have cap : 4*firstCut h<31*original h := by
    change 4*firstCut h<31*(66454686090409977798212283931043256094246770418503+
      2^147*3*(49+256*h))
    simp only [firstCut,Nat.mul_add,Nat.reducePow,Nat.reduceMul,Nat.mul_assoc]
    omega
  omega

private theorem endpointBits {R Q a : Nat} (last : Segment R Q 1 a 1) :
    0<Q ∧ Q%2=1 := by
  rw [←A2Header.physical_endpoint last.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem edgeBound {R Q a d : Nat} (last : Segment R Q 1 a 1)
    (valuation : d≤a) : 2^d*Q≤3*R+1 := by
  rw [←last.book]
  exact Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) valuation)

/-- A common physical consumer for any of the three high connectors. -/
theorem afterStrong {N Y R Q j S B a : Nat} (large : 32≤N) (yLow : 7*N<Y)
    (rLow : 8*N<R) (rHigh : R<14*N) (phase : R%9=2)
    (history : Segment N R j S B) (last : Segment R Q 1 a 1) (strong : 3≤a) :
    Segment N Q (j+1) (S+a) (3*B+2^S) ∧ Q<Y ∧
      (Outcome N Y ∨ Admitted N Q) := by
  obtain ⟨qp,qo⟩ := endpointBits last
  have threeBound : 8*Q≤3*R+1 := edgeBound last strong
  have whole : Segment N Q (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose history last
  refine ⟨whole,by omega,?_⟩
  by_cases five : 5≤a
  · exact Or.inl (Or.inl (Front4bB8Debt.fromStrongCut
      (by omega) (by omega) history last five qp qo))
  by_cases three : a=3
  · subst a
    have book : 8*Q=3*R+1 := last.book
    exact Or.inr ⟨by omega,by omega,qo,by omega⟩
  have fourBound : 16*Q≤3*R+1 := edgeBound last (by omega : 4≤a)
  exact Or.inl (consumeUnderThree large (by omega) (by omega) qp qo whole)

/-- Moving the terminal across the weak one and the following three
    restores both the phase and the price of admission. -/
theorem afterOneThree {N Y R Q j S B : Nat} (large : 32≤N)
    (yHigh : Y<8*N) (rLow : 8*N<R) (relative : 16*R≤27*Y+23)
    (history : Segment N R j S B) (tail : Segment R Q 2 4 5) :
    Segment N Q (j+2) (S+4) (9*B+2^S*5) ∧ Q<Y ∧ Admitted N Q := by
  have book : 16*Q=9*R+5 := tail.book
  have qo : Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical]
    exact step_odd _
  exact ⟨compose history tail,by omega,by omega,by omega,qo,by omega⟩

private theorem valuationFivePrice {N Y R Q : Nat} (large : 32≤N)
    (low : 1863*N<256*Y) (high : R<14*N) (rb : 16*R=27*Y+23)
    (qb : 32*Q=3*R+1) (qo : Q%2=1) :
    ∃ w, 0<Q ∧ N≤Q ∧ 2*Q=3*w+1 ∧ 0<w ∧ w%2=1 ∧ w<N := by
  have above : N≤Q := by
    clear high qo
    omega
  let w := (R-5)/16
  have source : 2*Q=3*w+1 ∧ 0<w ∧ w%2=1 ∧ w<N := by
    dsimp only [w]
    clear low rb
    omega
  exact ⟨w,by omega,above,source⟩

/-- A physical one-return source reaches T^103(N) in this whole class.
    The meeting is above N, and the original and source books stay separate. -/
theorem paid121Five {h : Nat} (branch : h%512=299) :
    ∃ Q w, 0<w ∧ w%2=1 ∧ w<original h ∧ original h≤Q ∧
      Segment (original h) Q 103 163 (81*firstCost+2^154*85) ∧
      Segment w Q 1 1 1 := by
  obtain ⟨large,low,_,_,_,initial⟩ := firstCutHistory h
  obtain ⟨R,rLow,rHigh,_,_,tail,_⟩ := shortConnector121 (by omega : h%16=11)
  have rb : 16*R=27*firstCut h+23 := tail.book
  have ro : R%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical]
    exact step_odd _
  have residue : firstCut h%1024=827 := by
    simp only [firstCut,Nat.reducePow,Nat.reduceMul]
    omega
  let Q := 131+162*(firstCut h/1024)
  have split := Nat.mod_add_div (firstCut h) 1024
  rw [residue] at split
  have qb : 32*Q=3*R+1 ∧ Q%2=1 := by
    dsimp only [Q]
    clear residue branch initial low ro tail rHigh rLow large
    omega
  obtain ⟨w,qp,above,wb,wp,wo,price⟩ := valuationFivePrice large low rHigh rb qb.1 qb.2
  have last : Segment R Q 1 5 1 :=
    compile_word [5] (Nat.lt_of_le_of_lt (Nat.zero_le _) rLow) ro qp qb.2
      (by simp [ValWord]) qb.1
  have meet : Segment w Q 1 1 1 :=
    compile_word [1] wp wo qp qb.2 (by simp [ValWord]) wb
  have localBook : Segment (firstCut h) Q 4 9 85 := compose tail last
  exact ⟨Q,w,wp,wo,price,above,compose initial localBook,meet⟩

/-- Codomain reused at a strictly larger earlier pivot on the same orbit. -/
theorem outcomeMono {N P Y : Nat} (strict : P<Y) (result : Outcome N P) : Outcome N Y := by
  rcases result with paid | rem | frontier
  · exact Or.inl paid
  · right; left
    obtain ⟨x,j,S,B,r,nx,xp,xo,width,hr,history,ones,factor⟩ := rem
    exact ⟨x,j,S,B,r,nx,by omega,xo,width,hr,history,ones,factor⟩
  · right; right
    obtain ⟨x,j,S,B,nx,xp,width,phase,front,history⟩ := frontier
    exact ⟨x,j,S,B,nx,by omega,width,phase,front,history⟩

/-- Use the actual predecessor P, below Y, as the pivot for the sealed
    three-dose producer. This consumes every continuation of that prefix. -/
theorem afterThreeTwos {N Y P R j S B : Nat} (large : 32≤N)
    (yHigh : Y<8*N) (earlier : P<Y) (phase : R%9=2)
    (history : Segment N R j S B) (up : Segment P R 1 1 1) (twos : Twos R 3) :
    Outcome N Y ∨ ∃ Q k D C, Q<P ∧ Segment N Q k D C ∧ Admitted N Q := by
  rcases Front4bShortTwosFollowup.afterEnoughTwos large (by omega : P<8*N)
      phase history (Or.inl ⟨up,twos⟩) with out | admitted
  · exact Or.inl (outcomeMono earlier out)
  · exact Or.inr admitted

/-- The narrower pair of connectors can absorb a pair with five divisions
    or a triple with seven. Costs are bounded using the exact weak prefix. -/
theorem afterNarrowPaidPair {N Y R Q j S B d C : Nat} (large : 32≤N)
    (yLow : 7*N<Y) (rHigh : R<10*N) (cost : C≤7)
    (rp : 0<R) (ro : R%2=1)
    (history : Segment N R j S B) (tail : Segment R Q 2 d C) (deep : 5≤d) :
    Segment N Q (j+2) (S+d) (9*B+2^S*C) ∧ Outcome N Y := by
  have bound := Nat.mul_le_mul_right Q
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) deep)
  rw [tail.book] at bound
  have whole := compose history tail
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical]
    exact ⟨orbit_pos R rp _,orbit_odd R ro _⟩
  exact ⟨whole,consumeUnderThree large (by omega) (by omega)
    bits.1 bits.2 whole⟩

/-- After two real twos, the next valuation at least three crosses below
    three times N, even if the first two cuts alone hit no consumer. -/
theorem afterNarrowTwosStrong {N Y R P Q j S B a : Nat} (large : 32≤N)
    (yLow : 7*N<Y) (rHigh : R<10*N) (history : Segment N R j S B)
    (head : Segment R P 2 4 7) (last : Segment P Q 1 a 1) (strong : 3≤a) :
    Segment N Q (j+3) (S+(4+a)) (27*B+2^S*37) ∧ Outcome N Y := by
  have pb : 16*P=9*R+7 := head.book
  have bound : 8*Q≤3*P+1 := edgeBound last strong
  obtain ⟨qp,qo⟩ := endpointBits last
  have tail : Segment R Q 3 (4+a) 37 := compose head last
  have whole := compose history tail
  exact ⟨whole,consumeUnderThree large (by omega) (by omega) qp qo whole⟩

end CollatzCharacterBridge.Front4bShortConnectorsFusion
