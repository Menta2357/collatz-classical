import Front4bB8B112Three

namespace CollatzCharacterBridge.Front4bB8B112Reentry

open A2CertifiedLanding (Descended)
open A2SecondSwitchWordCompiler (compile_word)
open StagedCylinder (Segment compose)

def TwoDomain (N L : Nat) : Prop :=
  N≤L ∧ L<14*N ∧ L%8=1 ∧ L%9=4

def reentryCut (L : Nat) : Nat := 769+1944*(L/4096)

/-- The exact residue realizes the five physical returns and the two
    residues needed at the next cut. -/
theorem reentryWord {L : Nat} (phase : L%4096=1617) :
    Segment L (reentryCut L) 5 9 797 ∧
      512*reentryCut L=243*L+797 ∧ (reentryCut L)%8=1 ∧ (reentryCut L)%9=4 := by
  have start : L=1617+4096*(L/4096) := by
    have qr := Nat.mod_add_div L 4096
    rwa [phase,eq_comm] at qr
  have lp : 0<L := by omega
  have lo : L%2=1 := by omega
  have jp : 0<reentryCut L := by unfold reentryCut; omega
  have jo : (reentryCut L)%2=1 := by unfold reentryCut; omega
  have book : 512*reentryCut L=243*L+797 := by unfold reentryCut; omega
  have physical := compile_word [2,3,1,1,2] lp lo jp jo
    (by intro a ha; simp at ha; omega) book
  exact ⟨physical,book,by unfold reentryCut; omega,by unfold reentryCut; omega⟩

private theorem halfOfBook {L J : Nat} (floor : 4831≤L) (book : 512*J=243*L+797) :
    2*J≤L := by omega

/-- The guarded word either descends or returns to the two-domain with
    smaller rank. The original history is extended by its full book. -/
theorem afterReentry {N L j S B : Nat} (large : 4831≤N) (above : N≤L)
    (width : L<14*N) (phase : L%4096=1617) (origin : Segment N L j S B) :
    let J := reentryCut L
    Segment N J (j+5) (S+9) (243*B+2^S*797) ∧ 2*J≤L ∧
      (Descended N ∨ (TwoDomain N J ∧ J-N<L-N)) := by
  dsimp only
  let J := reentryCut L
  obtain ⟨word,book,phase8,phase9⟩ := reentryWord phase
  have half := halfOfBook (Nat.le_trans large above) book
  have history := compose origin word
  have positive : 0<J := by change 0<reentryCut L; unfold reentryCut; omega
  have odd : J%2=1 := by change J%8=1 at phase8; omega
  have drop : J<L := by change 2*J≤L at half; omega
  refine ⟨history,half,?_⟩
  by_cases small : J<N
  · exact Or.inl ⟨J,_,_,_,positive,odd,small,history⟩
  · have live : N≤J := Nat.le_of_not_gt small
    exact Or.inr ⟨⟨live,Nat.lt_trans drop width,phase8,phase9⟩,
      Nat.sub_lt_sub_right live drop⟩

end CollatzCharacterBridge.Front4bB8B112Reentry

#print axioms CollatzCharacterBridge.Front4bB8B112Reentry.reentryWord
#print axioms CollatzCharacterBridge.Front4bB8B112Reentry.afterReentry
