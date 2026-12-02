import Front4bB112Overflow
import Front4bOverflowBudget

namespace CollatzCharacterBridge.Front4bW46W3

open A2CertifiedLanding (Descended)
open A2FirstCrossingFusion (Paid)
open A2LongDosePhysicalWordBridge (twos_segment_of_word twos_ledger_of_word)
open Front4bB8B112Reentry (TwoDomain)
open Front4bB8Debt (Admitted fromStrongCut)
open Front4bB8Weak (Outcome consumeUnderThree)
open StagedCylinder (Segment compose)
open TwosCompression (Twos)

set_option maxHeartbeats 300000

def Anchor (N J : Nat) : Prop := 14*N<J

def CutDomain (N K : Nat) : Prop :=
  N≤K ∧ K<16*N ∧ K%8=1 ∧ K%9=4

private theorem upperAffine {N J K m p C gap : Nat} (large : 4831≤N) (height : J<15*N)
    (book : m*K=p*J+C) (positive : 0<p) (margin : p*15+gap=m*16)
    (base : C<gap*4831) : K<16*N := by
  have allowance := Nat.lt_of_lt_of_le base (Nat.mul_le_mul_left gap large)
  have bound : m*K<m*(16*N) := calc
    _ = p*J+C := book
    _ < p*(15*N)+C := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left height positive) C
    _ = (p*15)*N+C := by rw [Nat.mul_assoc]
    _ < (p*15)*N+gap*N := Nat.add_lt_add_left allowance _
    _ = m*(16*N) := by rw [←Nat.add_mul,margin,Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left bound

private theorem phaseOfBook {m p C J K : Nat} (den : m%9=7) (slope : p%9=0) (off : C%9=1)
    (book : m*K=p*J+C) : K%9=4 := by
  have reduced := congrArg (fun x : Nat => x%9) book
  change (m*K)%9=(p*J+C)%9 at reduced
  rw [Nat.mul_mod m K 9,Nat.add_mod (p*J) C 9,Nat.mul_mod p J 9,den,slope,off] at reduced
  have residue : (7*(K%9))%9=1 := by simpa using reduced
  clear reduced book den slope off m p C J
  omega

private theorem liftsAbove {N J K : Nat} (old : 14*N<J) (increase : J<K) : N≤K := by omega

/-- The exact W4^6 W3 book expands J into K but leaves K below 16N.
    The next valuation-two phase is supplied separately from the book. -/
theorem afterMacro {N J K j S B : Nat} (large : 4831≤N) (pivot : Anchor N J)
    (height : J<15*N) (phase : K%8=1) (origin : Segment N J j S B)
    (word : Segment J K 48 76 1774975334069907387106543) :
    Segment N K (j+48) (S+76) (3^48*B+2^S*1774975334069907387106543) ∧
      J<K ∧ CutDomain N K := by
  have book : 75557863725914323419136*K=79766443076872509863361*J+1774975334069907387106543 := by
    simpa only [Nat.reducePow] using word.book
  have width := upperAffine (gap:=12429173461541526755761) large height book
    (by decide) (by decide) (by decide)
  have drop : J<K := by
    apply Nat.lt_of_mul_lt_mul_left (a:=75557863725914323419136)
    rw [book]
    calc
      _ ≤ 79766443076872509863361*J := Nat.mul_le_mul_right J (by decide)
      _ < _ := Nat.lt_add_of_pos_right (by decide)
  have modEq := phaseOfBook (by decide) (by decide) (by decide) book
  exact ⟨compose origin word,drop,⟨liftsAbove pivot drop,width,phase,modEq⟩⟩

private theorem falling {K k i : Nat} (run : Twos K k) (within : i≤k) :
    orbit K k≤orbit K i := by
  induction k with
  | zero =>
    have same : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    by_cases last : i=k+1
    · rw [last]
      exact Nat.le_refl _
    · have prev := ih (fun t ht => run t (by omega)) (by omega)
      have edge := run k (by omega)
      have live : 0<orbit K (k+1) := step_pos _
      omega

private theorem endpointBits {U Q r s C : Nat} (word : Segment U Q r s C) (live : 0<r) :
    0<Q ∧ Q%2=1 := by
  rw [←A2Header.physical_endpoint word.physical,show r=(r-1)+1 by omega]
  exact ⟨step_pos _,step_odd _⟩

private theorem twosAtCut {N K k : Nat} (guard : CutDomain N K) (run : Twos K k) :
    Segment K (orbit K k) k (2*k) (4^k-3^k) := by
  have phase := guard.2.2.1
  exact twos_segment_of_word (by omega) (by omega) run

private theorem consumeLow {N J Q j S B : Nat} (large : 4831≤N) (pivot : Anchor N J)
    (width : Q<3*N) (positive : 0<Q) (odd : Q%2=1) (history : Segment N Q j S B) :
    Outcome N J := by
  change 14*N<J at pivot
  exact consumeUnderThree (Nat.le_trans (by decide) large) (by omega) width positive odd history

private theorem admitLow {N J Q j S B : Nat} (pivot : Anchor N J)
    (width : Q<8*N) (phase : Q%9=2) (positive : 0<Q) (odd : Q%2=1)
    (history : Segment N Q j S B) :
    Descended N ∨ (Admitted N Q ∧ Q-N<J-N) := by
  change 14*N<J at pivot
  by_cases below : Q<N
  · exact Or.inl ⟨Q,j,S,B,positive,odd,below,history⟩
  · have above : N≤Q := Nat.le_of_not_gt below
    exact Or.inr ⟨⟨above,width,odd,phase⟩,Nat.sub_lt_sub_right above (by omega)⟩

/-- At least four real twos followed by a one recover the lower domain
    below J, with the original seed and exact book. -/
theorem afterFourTwosOne {N J K Q j S B p : Nat} (large : 4831≤N)
    (pivot : Anchor N J) (guard : CutDomain N K) (origin : Segment N K j S B)
    (run : Twos K (p+4)) (one : Segment (orbit K (p+4)) Q 1 1 1) :
    let r := p+4
    Segment N Q (j+r+1) (S+2*r+1)
      (3*(3^r*B+2^S*(4^r-3^r))+2^(S+2*r)) ∧
      (Descended N ∨ (Admitted N Q ∧ Q-N<J-N)) := by
  dsimp only
  have four : Twos K 4 := fun i hi => run i (by omega)
  have book : 256*orbit K 4=81*K+175 := twos_ledger_of_word four
  have lower := falling run (by omega : 4≤p+4)
  have last : 2*Q=3*orbit K (p+4)+1 := one.book
  have finalTwo := run (p+3) (by omega)
  rw [show p+3+1=p+4 by omega] at finalTwo
  have height := guard.2.1
  have width : Q<8*N := by omega
  have phase : Q%9=2 := by omega
  obtain ⟨qp,qo⟩ := endpointBits one (by decide)
  have history := compose (compose origin (twosAtCut guard run)) one
  simp only [Nat.pow_one,Nat.mul_one] at history
  exact ⟨history,admitLow pivot width phase qp qo history⟩

/-- The strong return after the specified count of twos enters the
    three-N consumer below J. -/
theorem afterStrongBreak {N J K Q j S B k a : Nat} (large : 4831≤N)
    (pivot : Anchor N J) (guard : CutDomain N K) (origin : Segment N K j S B)
    (run : Twos K k) (tail : Segment (orbit K k) Q 1 a 1)
    (threshold : (1≤k ∧ 4≤a) ∨ (3≤k ∧ 3≤a)) :
    Segment N Q (j+k+1) (S+2*k+a)
      (3*(3^k*B+2^S*(4^k-3^k))+2^(S+2*k)) ∧ Q<3*N ∧ Outcome N J := by
  have book : 2^a*Q=3*orbit K k+1 := tail.book
  have height := guard.2.1
  have width : Q<3*N := by
    rcases threshold with ⟨hk,ha⟩ | ⟨hk,ha⟩
    · have first : 4*orbit K 1=3*K+1 := twos_ledger_of_word (K:=1) (fun i hi => run i (by omega))
      have lower := falling run hk
      have bound := Nat.mul_le_mul_right Q
        (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha)
      rw [book] at bound
      omega
    · have first : 64*orbit K 3=27*K+37 := twos_ledger_of_word (K:=3) (fun i hi => run i (by omega))
      have lower := falling run hk
      have bound := Nat.mul_le_mul_right Q
        (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha)
      rw [book] at bound
      omega
  have history := compose (compose origin (twosAtCut guard run)) tail
  simp only [Nat.pow_one,Nat.mul_one] at history
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  exact ⟨history,width,consumeLow large pivot width qp qo history⟩

/-- A physical valuation at least five pays directly from the widened
    band. The returned payment includes the original physical history. -/
theorem afterFiveBreak {N K Q j S B k a : Nat} (large : 4831≤N) (guard : CutDomain N K)
    (origin : Segment N K j S B) (run : Twos K k)
    (tail : Segment (orbit K k) Q 1 a 1) (strong : 5≤a) :
    Paid N := by
  have history := compose origin (twosAtCut guard run)
  have lower := falling run (Nat.zero_le k)
  change orbit K k≤K at lower
  have upper := guard.2.1
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  by_cases live : 6≤orbit K k
  · exact fromStrongCut live (by omega) history tail strong qp qo
  · have book : 2^a*Q=3*orbit K k+1 := tail.book
    have power : 1≤2^a := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have bound := Nat.mul_le_mul_right Q power
    rw [book] at bound
    exact Or.inl ⟨Q,_,_,_,qp,qo,by omega,compose history tail⟩

/-- A positive run of twos and the physical word (1,3) return below J to
    the lower mod-nine domain, or exhibit descent. -/
theorem afterTwosOneThree {N J K Q j S B k : Nat}
    (pivot : Anchor N J) (guard : CutDomain N K) (origin : Segment N K j S B)
    (run : Twos K k) (nonempty : 1≤k) (tail : Segment (orbit K k) Q 2 4 5) :
    Segment N Q (j+k+2) (S+2*k+4)
      (9*(3^k*B+2^S*(4^k-3^k))+2^(S+2*k)*5) ∧
      Q<8*N ∧ Q%9=2 ∧ (Descended N ∨ (Admitted N Q ∧ Q-N<J-N)) := by
  have first : 4*orbit K 1=3*K+1 := twos_ledger_of_word (K:=1) (fun i hi => run i (by omega))
  have lower := falling run nonempty
  have book : 16*Q=9*orbit K k+5 := tail.book
  have height := guard.2.1
  have width : Q<8*N := by omega
  have phase : Q%9=2 := by omega
  have history := compose (compose origin (twosAtCut guard run)) tail
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  exact ⟨history,width,phase,admitLow pivot width phase qp qo history⟩

/-- A positive run of twos and the physical word (1,2) give the old
    fourteen-N domain when the actual endpoint has next valuation two. -/
theorem afterTwosOneTwo {N J K Q j S B k : Nat}
    (pivot : Anchor N J) (guard : CutDomain N K) (origin : Segment N K j S B)
    (run : Twos K k) (nonempty : 1≤k) (tail : Segment (orbit K k) Q 2 3 5) :
    Segment N Q (j+k+2) (S+2*k+3)
      (9*(3^k*B+2^S*(4^k-3^k))+2^(S+2*k)*5) ∧
      Q<14*N ∧ Q%9=4 ∧
      (Descended N ∨ (N≤Q ∧ Q-N<J-N ∧ (Q%8=1 → TwoDomain N Q))) := by
  have first : 4*orbit K 1=3*K+1 := twos_ledger_of_word (K:=1) (fun i hi => run i (by omega))
  have lower := falling run nonempty
  have book : 8*Q=9*orbit K k+5 := tail.book
  have height := guard.2.1
  have width : Q<14*N := by omega
  have before : 14*N<J := pivot
  have phase9 : Q%9=4 := by omega
  have history := compose (compose origin (twosAtCut guard run)) tail
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  refine ⟨history,width,phase9,?_⟩
  by_cases below : Q<N
  · exact Or.inl ⟨Q,_,_,_,qp,qo,below,history⟩
  · have above : N≤Q := Nat.le_of_not_gt below
    exact Or.inr ⟨above,Nat.sub_lt_sub_right above (Nat.lt_trans width before),
      fun phase8 => ⟨above,width,phase8,phase9⟩⟩

end CollatzCharacterBridge.Front4bW46W3

#print axioms CollatzCharacterBridge.Front4bW46W3.afterMacro
#print axioms CollatzCharacterBridge.Front4bW46W3.afterFourTwosOne
#print axioms CollatzCharacterBridge.Front4bW46W3.afterStrongBreak
#print axioms CollatzCharacterBridge.Front4bW46W3.afterFiveBreak
#print axioms CollatzCharacterBridge.Front4bW46W3.afterTwosOneThree
#print axioms CollatzCharacterBridge.Front4bW46W3.afterTwosOneTwo
