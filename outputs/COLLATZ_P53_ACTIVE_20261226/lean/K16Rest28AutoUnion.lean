import Rest28Auto
import K16Rest28MergeUnion

namespace K16Rest28AutoUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0

def Candidate (i : Nat) : Prop := K16Rest28MergeUnion.Candidate i ∨ Rest28Auto.Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem autoFresh (i : Nat) (h : Rest28Auto.Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨w,_,rfl⟩ := h
  exact Rest28Auto.fresh w

private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

private theorem auto_phase {i : Nat} (h : Rest28Auto.Extra i) : i%2048=1021 := by
  obtain ⟨w,_,rfl⟩ := h
  unfold Rest28Shadow34.a Rest28Shadow34.ad
  omega

theorem autoOutsidePrevious (i : Nat) (h : Rest28Auto.Extra i) :
    ¬K16Rest28MergeUnion.Candidate i := by
  rintro ((((((old|k|triple)|recursive)|varCut)|oddCut)|mixedCut)|mergeCut)
  · exact (autoFresh i h).2 old
  · have hk := k16_phase k
    have hr := auto_phase h
    omega
  · exact (Rest28Auto.disjoint h).2.1 triple
  · exact (Rest28Auto.disjoint h).2.2.1 recursive
  · exact (Rest28Auto.disjoint h).2.2.2.1 varCut
  · exact (Rest28Auto.disjoint h).2.2.2.2.1 oddCut
  · exact (Rest28Auto.disjoint h).2.2.2.2.2.1 mixedCut
  · exact (Rest28Auto.disjoint h).2.2.2.2.2.2 mergeCut

theorem retained (i : Nat) (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|autoCut)
  · exact K16Rest28MergeUnion.retained i old off167 off1021 prev
  · exact off1021 (auto_phase autoCut)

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
    by_cases mixedCut : Rest28Mixed.Extra i
    · obtain ⟨w,g,rfl⟩ := mixedCut
      exact Rest28Mixed.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases mergeCut : Rest28Merge.Extra i
    · obtain ⟨w,g,rfl⟩ := mergeCut
      exact Rest28Merge.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases autoCut : Rest28Auto.Extra i
    · obtain ⟨w,g,rfl⟩ := autoCut
      exact Rest28Auto.transfer w g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    exact rem i live (fun h => h.elim
      (fun p => p.elim
        (fun merged => merged.elim
          (fun mixed => mixed.elim
            (fun odd => odd.elim
              (fun prior => prior.elim (fun old => old.elim outside (fun e => e.elim k r28)) rec)
              varCut) oddCut) mixedCut) mergeCut) autoCut)
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28MergeUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28MergeUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28MergeUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔
      (((((K16Rest28Union.Extra i ∨ Rest28Recursive.Extra i) ∨ Rest28Variable.Extra i) ∨
      Rest28Odd.Extra i) ∨ Rest28Mixed.Extra i) ∨ Rest28Merge.Extra i) ∨ Rest28Auto.Extra i := by
  constructor
  · rintro ⟨live,out,old|autoCut⟩
    · exact .inl ((K16Rest28MergeUnion.exact_delta i).mp ⟨live,out,old⟩)
    · exact .inr autoCut
  · rintro (old|autoCut)
    · obtain ⟨live,out,cand⟩ := (K16Rest28MergeUnion.exact_delta i).mpr old
      exact ⟨live,out,.inl cand⟩
    · exact ⟨(autoFresh i autoCut).1,(autoFresh i autoCut).2,.inr autoCut⟩

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28MergeUnion.Candidate i ∧ Candidate i) ↔
      Rest28Auto.Extra i := by
  constructor
  · rintro ⟨_,out,old|autoCut⟩
    · exact (out old).elim
    · exact autoCut
  · intro autoCut
    exact ⟨(autoFresh i autoCut).1,autoOutsidePrevious i autoCut,.inr autoCut⟩

theorem vetoShadow34 {i : Nat} (h : Rest28Auto.Extra i) : ¬Rest28Shadow34.Extra i :=
  (Rest28Auto.disjoint h).1

end K16Rest28AutoUnion
