import Productive
import K16Rest28DirectEntryHUnion

namespace K16Rest28ProductiveUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Extra (i : Nat) : Prop := ∃ w, Productive.Guard w ∧ i=a+ad*w

def Candidate (i : Nat) : Prop := K16Rest28DirectEntryHUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨w,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh w

private theorem phase {i : Nat} (h : Extra i) : i%2048=1021 := by
  obtain ⟨w,_,rfl⟩ := h
  unfold a ad
  omega

theorem retained (i : Nat) (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|added)
  · exact K16Rest28DirectEntryHUnion.retained i old off167 off1021 prev
  · exact off1021 (phase added)

theorem retained_library_leaf (v : Nat) (old : ¬K17FirstTwo.Candidate (ShadowSignature.lib.at v)) :
    ¬Candidate (ShadowSignature.lib.at v) := by
  have hp : ShadowSignature.lib.at v%2048=1995 := by dsimp only [ShadowSignature.lib,Prog.at]; omega
  exact retained _ old (by omega) (by omega)

theorem retained_entry_source (v : Nat) (old : ¬K17FirstTwo.Candidate (EntryHeights.src.at v)) :
    ¬Candidate (EntryHeights.src.at v) := by
  have hp : EntryHeights.src.at v%2048=631 := by dsimp only [EntryHeights.src,Prog.at]; omega
  exact retained _ old (by omega) (by omega)

private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega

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
    by_cases shadow : ShadowPort.Extra i
    · obtain ⟨u,rfl⟩ := shadow
      exact ShadowPort.transfer u
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases heights : ShadowHeights.Extra i
    · obtain ⟨w,⟨H,K,B,_,hk,dom⟩,rfl⟩ := heights
      exact ShadowHeights.transfer hk dom
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases sister : ShadowSister.Extra i
    · obtain ⟨w,g,rfl⟩ := sister
      exact ShadowSister.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases qOdd : ShadowQOdd.Extra i
    · obtain ⟨w,g,rfl⟩ := qOdd
      exact ShadowQOdd.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases qEven : ShadowQEven.Extra i
    · obtain ⟨w,g,rfl⟩ := qEven
      exact ShadowQEven.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases low : ShadowLow.Extra i
    · obtain ⟨w,g,rfl⟩ := low
      exact ShadowLow.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases val3 : ShadowVal3.Extra i
    · obtain ⟨w,g,rfl⟩ := val3
      exact ShadowVal3.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases changeCut : ShadowChange.Extra i
    · obtain ⟨w,g,rfl⟩ := changeCut
      exact ShadowChange.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases directCut : K16Rest28DirectEntryHUnion.DirectCut i
    · obtain ⟨w,g,rfl⟩ := directCut
      exact ShadowDirect.transfer g.1
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases entryCut : K16Rest28DirectEntryHUnion.EntryCut i
    · obtain ⟨w,g,rfl⟩ := entryCut
      exact EntryHeights.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases productiveCut : Extra i
    · obtain ⟨w,g,rfl⟩ := productiveCut
      exact Productive.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro (((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28DirectEntryHUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28DirectEntryHUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28DirectEntryHUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28DirectEntryHUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28DirectEntryHUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩

def witnessW : Nat := 7082810741969955059197554016435024309294590581005116003
def witness : Nat := a+ad*witnessW
private def root : Nat := m witnessW

theorem witness_index :
    witness = 1420431391322762331864925944546450912774539365712794794938437829552232118704331385853 :=
  by decide +kernel

theorem witness_cert : Productive.Cert 17 17 25 181 [ShadowChain.pos,ShadowChain.pos] := by
  refine ⟨by decide +kernel,by decide +kernel,by simp,by decide +kernel,?_⟩
  decide +kernel

private theorem witness_extra : Extra witness := by
  refine ⟨witnessW,⟨17,17,25,181,[ShadowChain.pos,ShadowChain.pos],0,
    137287860629286638675160847283317354760513621056006568479348482518480221561159833,
    4976917168701349057935385,witness_cert,by decide,by decide +kernel,by decide +kernel⟩,rfl⟩

private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

theorem noSynchronousMeeting (k : Nat) :
    orbit root k ≠ orbit (3*root-2) k := by
  intro h
  have first : orbit root 1498=2 := by decide +kernel
  have second : orbit (3*root-2) 1498=1 := by decide +kernel
  by_cases hk : k≤1498
  · have h' := congrArg (fun x => orbit x (1498-k)) h
    change orbit (orbit root k) (1498-k) = orbit (orbit (3*root-2) k) (1498-k) at h'
    rw [←orbit_add,←orbit_add,show k+(1498-k)=1498 by omega,first,second] at h'
    contradiction
  · rw [show k=1498+(k-1498) by omega,orbit_add,orbit_add,first,second] at h
    exact cycles _ h.symm

private theorem height_zero {H B : Nat} (e : m witnessW=1+4^H*B) : H=0 := by
  have hp : m witnessW%2=0 := by decide +kernel
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

theorem witness_outside_baseline : ¬K16Rest28DirectEntryHUnion.Candidate witness := by
  have ws (v : Nat) (eq : witness=a+ad*v) : v=witnessW := by
    unfold witness a ad at eq
    omega
  rintro (change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)
  · exact K16Rest28DirectEntryHUnion.outside_change witnessW (by decide +kernel) change
  · have hv := ws v eq
    subst v
    have hz := height_zero e
    subst H
    change root=1+4^0*B at e
    have rootEq : 1+3^0*B=root := by simpa only [Nat.pow_zero,Nat.one_mul] using e.symm
    rw [rootEq] at path
    have rel : QAutomaton.Rel ShadowDirect.start root (3*root-2) := by
      change ((3*root-2:Nat):Int)=3*(root:Int)-2
      have positive : 0<root := by decide +kernel
      omega
    exact noSynchronousMeeting _ (QAutomaton.meet rel path ok)
  · have hv := ws v eq
    subst v
    have hz := height_zero e
    subst H
    have residue : m witnessW%8388608=154 := by decide +kernel
    simp only [Nat.pow_zero,Nat.one_mul] at e rem
    omega

theorem witness_delta :
    LiveNow witness ∧ ¬K16Rest28DirectEntryHUnion.Candidate witness ∧ Candidate witness :=
  (exact_delta_after_previous witness).mpr ⟨witness_extra,witness_outside_baseline⟩

end K16Rest28ProductiveUnion
