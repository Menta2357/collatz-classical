import Rest28Odd
import K16Rest28VariableUnion

namespace K16Rest28OddUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0

def Candidate (i : Nat) : Prop := K16Rest28VariableUnion.Candidate i ∨ Rest28Odd.Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem oddFresh (i : Nat) (h : Rest28Odd.Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨w,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh w

private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

private theorem odd_phase {i : Nat} (h : Rest28Odd.Extra i) : i%2048=1021 := by
  obtain ⟨w,_,rfl⟩ := h
  unfold Rest28Shadow34.a Rest28Shadow34.ad
  omega

theorem oddOutsidePrevious (i : Nat) (h : Rest28Odd.Extra i) :
    ¬K16Rest28VariableUnion.Candidate i := by
  rintro (((old|k|triple)|recursive)|varCut)
  · exact (oddFresh i h).2 old
  · have hk := k16_phase k
    have hr := odd_phase h
    omega
  · exact (Rest28Odd.disjoint h).2.1 triple
  · exact (Rest28Odd.disjoint h).2.2.1 recursive
  · exact (Rest28Odd.disjoint h).2.2.2 varCut

theorem retained (i : Nat) (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|oddCut)
  · exact K16Rest28VariableUnion.retained i old off167 off1021 prev
  · exact off1021 (odd_phase oddCut)

private theorem localK16 (i : Nat) (h : K16Rest28Union.K16 i)
    (get : ExpandedK16.BelowParent i) : Transfer i := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩
  · exact ExpandedK16.transfer u h a b t dom get
  · exact ThirdK16.transfer u h a b t l dom get
  · exact TerminalK16.transfer u h a b t dom get

theorem restore (rem : RemainingCandidate) : K17FirstTwo.Remaining0 := by
  have pay : ∀ r : Nat, ∀ i, newRank i = r → LiveNow i →
      ¬K17FirstTwo.Candidate i → Transfer i := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih i eq live outside
    have lookup (j : Nat) (lj : LiveNow j) (oj : ¬K17FirstTwo.Candidate j)
        (down : NewDown i j) : Transfer j := by
      have lt : newRank j < r := by
        unfold NewDown at down
        omega
      exact ih (newRank j) lt j rfl lj oj
    by_cases k : K16Rest28Union.K16 i
    · exact localK16 i k (fun j lj oj _ down => lookup j lj oj down)
    by_cases r28 : Rest28Triple.Extra i
    · obtain ⟨w,g,rfl⟩ := r28
      exact Rest28Triple.route w (Rest28Triple.bridge g)
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases rec : Rest28Recursive.Extra i
    · obtain ⟨w,g,rfl⟩ := rec
      exact Rest28Recursive.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases varCut : Rest28Variable.Extra i
    · obtain ⟨w,g,rfl⟩ := varCut
      exact Rest28Variable.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases oddCut : Rest28Odd.Extra i
    · obtain ⟨w,g,rfl⟩ := oddCut
      exact Rest28Odd.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    exact rem i live (fun h => h.elim
      (fun p => p.elim
        (fun prev => prev.elim (fun old => old.elim outside (fun e => e.elim k r28)) rec)
        varCut) oddCut)
  exact fun i live outside => pay (newRank i) i rfl live outside


theorem after_previous : K16Rest28VariableUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28VariableUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28VariableUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔
      ((K16Rest28Union.Extra i ∨ Rest28Recursive.Extra i) ∨ Rest28Variable.Extra i) ∨
      Rest28Odd.Extra i := by
  constructor
  · rintro ⟨live,out,old|oddCut⟩
    · exact .inl ((K16Rest28VariableUnion.exact_delta i).mp ⟨live,out,old⟩)
    · exact .inr oddCut
  · rintro (old|oddCut)
    · obtain ⟨live,out,cand⟩ := (K16Rest28VariableUnion.exact_delta i).mpr old
      exact ⟨live,out,.inl cand⟩
    · exact ⟨(oddFresh i oddCut).1,(oddFresh i oddCut).2,.inr oddCut⟩

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28VariableUnion.Candidate i ∧ Candidate i) ↔
      Rest28Odd.Extra i := by
  constructor
  · rintro ⟨_,out,old|oddCut⟩
    · exact (out old).elim
    · exact oddCut
  · intro oddCut
    exact ⟨(oddFresh i oddCut).1,oddOutsidePrevious i oddCut,.inr oddCut⟩

theorem vetoShadow34 {i : Nat} (h : Rest28Odd.Extra i) : ¬Rest28Shadow34.Extra i :=
  (Rest28Odd.disjoint h).1

end K16Rest28OddUnion
