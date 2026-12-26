import Rest28Triple
import K16TerminalUnion
import Rest28OddShadow39

namespace K16Rest28Union
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0

def parameter (w : Nat) := 28955518313+34359738368*w

theorem tripleFresh (w : Nat) :
    LiveNow (Rest28Shadow34.a+Rest28Shadow34.ad*w) ∧
      ¬K17FirstTwo.Candidate (Rest28Shadow34.a+Rest28Shadow34.ad*w) := by
  rw [show Rest28Shadow34.a+Rest28Shadow34.ad*w =
      JointGate92V7Last22Guard.edge22 (28+32*parameter w) by
    unfold Rest28Shadow34.a Rest28Shadow34.ad JointGate92V7Last22Guard.edge22 parameter
    omega]
  exact Rest28OddShadow39.freshOfOdd _ (by unfold parameter; omega)

theorem triple_exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Rest28Triple.Candidate i) ↔
      Rest28Triple.Extra i := by
  constructor
  · exact fun h => ((Rest28Triple.exact_delta i).mp h).2.2
  · rintro ⟨w,g,rfl⟩
    exact ⟨(tripleFresh w).1,(tripleFresh w).2,.inr ⟨w,g,rfl⟩⟩

def K16 (i : Nat) : Prop := K16ThirdUnion.Extra i ∨ K16TerminalUnion.Terminal i
def Extra (i : Nat) : Prop := K16 i ∨ Rest28Triple.Extra i
def Candidate (i : Nat) : Prop := K17FirstTwo.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

private theorem k16_phase {i : Nat} (h : K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

private theorem triple_phase {i : Nat} (h : Rest28Triple.Extra i) : i%2048=1021 := by
  obtain ⟨w,_,rfl⟩ := h
  unfold Rest28Shadow34.a Rest28Shadow34.ad
  omega

theorem disjoint {i : Nat} (h : K16 i) (g : Rest28Triple.Extra i) : False := by
  have one := k16_phase h
  have two := triple_phase g
  omega

theorem retained (i : Nat) (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (h|k|r)
  · exact old h
  · exact off167 (k16_phase k)
  · exact off1021 (triple_phase r)

theorem k16_leaf_phases (u : Nat) :
    (K16Q64.B.at u)%2048=2003 ∧ (K16Q64.I.at u)%2048=1757 ∧
      (K16Q64.J.at u)%2048=211 ∧ (K16Q64.P.at u)%2048=437 := by
  dsimp [K16Q64.B,K16Q64.I,K16Q64.J,K16Q64.P,Prog.at]
  omega

theorem triple_leaf_phases (u : Nat) :
    (4516947740573549761372019295+5359984957120804898281095168*u)%2048=607 ∧
    (4578573654552741734949698079+5433112651056743003744894976*u)%2048=543 ∧
    (24419059490947955919731723091+28976600805635962686639439872*u)%2048=851 ∧
    (2379297575281540615043697403+2823366561775568012263292928*u)%2048=763 ∧
    (119099208003404144098676289+141327728361583722903896064*u)%2048=1601 := by
  omega

private theorem localK16 (i : Nat) (h : K16 i) (get : ExpandedK16.BelowParent i) :
    Transfer i := by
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
    by_cases k : K16 i
    · exact localK16 i k (fun j lj oj _ down => lookup j lj oj down)
    by_cases r28 : Rest28Triple.Extra i
    · obtain ⟨w,g,rfl⟩ := r28
      exact Rest28Triple.route w (Rest28Triple.bridge g)
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    exact rem i live (fun h => h.elim outside (fun e => e.elim k r28))
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

private theorem k16_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ K16TerminalUnion.Candidate i) ↔ K16 i :=
  K16TerminalUnion.exact_delta i

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,old|extra⟩
    · exact (out old).elim
    · exact extra
  · intro h
    have fresh : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
      rcases h with k|r
      · obtain ⟨live,out,_⟩ := (k16_delta i).mpr k
        exact ⟨live,out⟩
      · obtain ⟨w,_,rfl⟩ := r
        exact tripleFresh w
    exact ⟨fresh.1,fresh.2,.inr h⟩

theorem exact_delta_after_K16 (i : Nat) :
    (LiveNow i ∧ ¬K16TerminalUnion.Candidate i ∧ Candidate i) ↔ Rest28Triple.Extra i := by
  constructor
  · rintro ⟨live,out,old|k|r⟩
    · exact (out (.inl (.inl old))).elim
    · exact (out ((k16_delta i).mpr k).2.2).elim
    · exact r
  · intro r
    obtain ⟨live,old,cand⟩ := (exact_delta i).mpr (.inr r)
    refine ⟨live,?_,cand⟩
    intro h
    exact disjoint ((k16_delta i).mp ⟨live,old,h⟩) r

theorem vetoShadow34 {i : Nat} (h : Rest28Triple.Extra i) : ¬Rest28Shadow34.Extra i :=
  Rest28Triple.disjoint h

end K16Rest28Union
