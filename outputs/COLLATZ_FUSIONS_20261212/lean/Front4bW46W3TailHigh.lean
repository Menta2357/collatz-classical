import Front4bW46W3

namespace CollatzCharacterBridge.Front4bW46W3TailHigh

open A2CertifiedLanding (Descended)
open A2SecondSwitchWordCompiler (compile_word)
open Front4bW46W3 (Anchor afterMacro)
open StagedCylinder (Segment compose)

def entryCut (K : Nat) : Nat := 17+54*(K/32)

/-- The exact input residue realizes (2,1,1) with its odd terminal
    and local additive, independently of the absolute history. -/
theorem entryWord {K : Nat} (phase : K%32=9) :
    let Q := entryCut K
    Segment K Q 3 4 29 ∧ 16*Q=27*K+29 ∧ Q=(27*K+29)/16 ∧ Q%9=8 := by
  have start : K=9+32*(K/32) := by
    have qr := Nat.mod_add_div K 32
    rw [phase] at qr
    exact qr.symm
  dsimp only
  have book : 16*entryCut K=27*K+29 := by unfold entryCut; omega
  have path := compile_word [2,1,1] (by omega : 0<K) (by omega : K%2=1)
    (by unfold entryCut; omega) (by unfold entryCut; omega)
    (by intro a ha; simp at ha; omega) book
  exact ⟨path,book,by omega,by unfold entryCut; omega⟩

/-- Compose the expanding macro and the specified real word. The lower
    bound follows from K>J>14N, together with the exact (2,1,1) book. -/
theorem afterMacroEntry {N J K j S B : Nat} (large : 4831≤N) (pivot : Anchor N J)
    (height : J<15*N) (phase : K%32=9) (origin : Segment N J j S B)
    (macroWord : Segment J K 48 76 1774975334069907387106543) :
    let Q := entryCut K
    Segment N Q (j+51) (S+80)
      (27*(3^48*B+2^S*1774975334069907387106543)+2^(S+76)*29) ∧
      Q%9=8 ∧ 16*N<Q ∧ Q<27*N+2 := by
  have phase8 : K%8=1 := by
    have residue := Nat.mod_mul_right_mod K 8 4
    change (K%32)%8=K%8 at residue
    rw [phase] at residue
    exact residue.symm
  obtain ⟨macroHistory,increase,band⟩ := afterMacro large pivot height phase8 origin macroWord
  obtain ⟨tail,book,_,phaseQ⟩ := entryWord phase
  have before : 14*N<J := pivot
  have width := band.2.1
  have history := compose macroHistory tail
  exact ⟨history,phaseQ,by omega,by omega⟩

/-- Each supplied strong physical valuation after Q crosses below J.
    A valuation of at least four also reaches the band below eight N. -/
theorem afterHigh {N J Q R j S B a : Nat} (large : 4831≤N) (pivot : Anchor N J)
    (height : Q<27*N+2) (origin : Segment N Q j S B) (tail : Segment Q R 1 a 1)
    (strong : 3≤a) :
    Segment N R (j+1) (S+a) (3*B+2^S) ∧ R<J ∧
      (4≤a → R<8*N) ∧ (Descended N ∨ (N≤R ∧ R-N<J-N)) := by
  have book : 2^a*R=3*Q+1 := tail.book
  have bound := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong)
  rw [book] at bound
  have before : 14*N<J := pivot
  have lower : R<J := by omega
  have history : Segment N R (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose origin tail
  refine ⟨history,lower,?_,?_⟩
  · intro high
    have price := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) high)
    rw [book] at price
    omega
  · by_cases below : R<N
    · have rp : 0<R := by rw [←A2Header.physical_endpoint tail.physical]; exact step_pos Q
      have ro : R%2=1 := by rw [←A2Header.physical_endpoint tail.physical]; exact step_odd Q
      exact Or.inl ⟨R,_,_,_,rp,ro,below,history⟩
    · have above : N≤R := Nat.le_of_not_gt below
      exact Or.inr ⟨above,Nat.sub_lt_sub_right above lower⟩

end CollatzCharacterBridge.Front4bW46W3TailHigh

#print axioms CollatzCharacterBridge.Front4bW46W3TailHigh.entryWord
#print axioms CollatzCharacterBridge.Front4bW46W3TailHigh.afterMacroEntry
#print axioms CollatzCharacterBridge.Front4bW46W3TailHigh.afterHigh
