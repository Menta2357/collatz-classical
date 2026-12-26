import ShadowDirect
import EntryHeights
import K16Rest28ChangeUnion

namespace K16Rest28DirectEntryHUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def DirectCut (i : Nat) : Prop := ∃ w, ShadowDirect.Extra w ∧ i=a+ad*w
def EntryCut (i : Nat) : Prop := ∃ w, EntryHeights.Guard w ∧ i=a+ad*w
def Extra (i : Nat) : Prop := DirectCut i ∨ EntryCut i

def Candidate (i : Nat) : Prop := K16Rest28ChangeUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  rcases h with ⟨w,_,rfl⟩|⟨w,_,rfl⟩ <;> exact K16Rest28Union.tripleFresh w

private theorem phase {i : Nat} (h : Extra i) : i%2048=1021 := by
  rcases h with ⟨w,_,rfl⟩|⟨w,_,rfl⟩ <;> unfold a ad <;> omega

theorem retained (i : Nat) (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|added)
  · exact K16Rest28ChangeUnion.retained i old off167 off1021 prev
  · exact off1021 (phase added)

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
    by_cases directCut : DirectCut i
    · obtain ⟨w,g,rfl⟩ := directCut
      exact ShadowDirect.transfer g.1
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases entryCut : EntryCut i
    · obtain ⟨w,g,rfl⟩ := entryCut
      exact EntryHeights.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro ((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en)) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28ChangeUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28ChangeUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28ChangeUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28ChangeUnion.Candidate i ∧ Candidate i) ↔
      (DirectCut i ∨ EntryCut i) ∧ ¬K16Rest28ChangeUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩

private theorem height_zero {w H B : Nat} (hm : m w%8=2) (e : m w=1+4^H*B) :
    H=0 := by
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

private theorem outside_normalized {w H B : Nat}
    (hm : m w%8=2) (e : m w=1+4^H*B) (norm : 3^H*B%8=7) : False := by
  have hz := height_zero hm e
  subst H
  simp only [Nat.pow_zero,Nat.one_mul] at e norm
  omega

private theorem outside_anchor {w H B s : Nat}
    (hm : m w%8=2) (e : m w=1+4^H*B) (norm : 3^H*B=8*s-1) : False := by
  have hz := height_zero hm e
  subst H
  simp only [Nat.pow_zero,Nat.one_mul] at e norm
  omega

private theorem outside_sister {w H B t : Nat}
    (hm : m w%8=2) (e : m w=1+4^H*B) (d : 1+3^H*B=ShadowSister.y.at t) : False := by
  apply outside_normalized hm e
  dsimp only [ShadowSister.y, Prog.at] at d
  omega

theorem outside_change (w : Nat) (hm : m w%8=2) :
    ¬K16Rest28ChangeUnion.Candidate (a+ad*w) := by
  have base := (K16Rest28Union.tripleFresh w).2
  have hp : (a+ad*w)%2048=1021 := by unfold a ad; omega
  have same (v : Nat) (e : a+ad*w=a+ad*v) : w=v :=
    Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
  rintro (((((((((((((((old|k|triple)|recursive)|varCut)|oddCut)|mixedCut)|mergeCut)|autoCut)|shadow)|heightCut)|sisterCut)|oddQ)|evenQ)|low)|val3)|changeCut)
  · exact base old
  · have hk := k16_phase k
    omega
  · obtain ⟨v,⟨J,D,e,c⟩,eq⟩ := triple
    have hv := same v eq
    subst v
    exact outside_normalized hm e (by omega)
  · obtain ⟨v,⟨J,n,D,t,_,e,c,_⟩,eq⟩ := recursive
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,ls,D,t,_,e,c,_⟩,eq⟩ := varCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,l,h,ls,D,t,e,c,_⟩,eq⟩ := oddCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,b,ys,D,t,_,e,c,_⟩,eq⟩ := mixedCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,ys,D,t,e,c,_⟩,eq⟩ := mergeCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨v,⟨J,bs,D,t,e,c,_⟩,eq⟩ := autoCut
    have hv := same v eq
    subst v
    exact outside_anchor hm e c
  · obtain ⟨u,eq⟩ := shadow
    have e := same _ eq
    have h := ShadowPort.corridor u
    rw [← e] at h
    omega
  · obtain ⟨v,⟨J,K,D,hJ,_,e,_⟩,eq⟩ := heightCut
    have hv := same v eq
    subst v
    exact (Nat.ne_of_gt hJ) (height_zero hm e)
  · obtain ⟨v,⟨J,D,t,e,d,_⟩,eq⟩ := sisterCut
    have hv := same v eq
    subst v
    exact outside_sister hm e d
  · obtain ⟨v,⟨J,D,t,e,d,_⟩,eq⟩ := oddQ
    have hv := same v eq
    subst v
    exact outside_sister hm e d
  · obtain ⟨v,⟨J,D,t,e,d,_⟩,eq⟩ := evenQ
    have hv := same v eq
    subst v
    exact outside_sister hm e d
  · obtain ⟨v,⟨J,D,t,d,_⟩,eq⟩ := low
    have hv := same v eq
    subst v
    apply outside_normalized hm d.1
    have h := ShadowLow.four d
    omega
  · obtain ⟨v,⟨J,D,t,d,_⟩,eq⟩ := val3
    have hv := same v eq
    subst v
    apply outside_normalized hm d.1
    have h := ShadowVal3.three d
    omega
  · obtain ⟨v,⟨J,D,t,e,d⟩,eq⟩ := changeCut
    have hv := same v eq
    subst v
    apply outside_normalized hm e
    dsimp only [ShadowChange.y, Prog.at] at d
    omega

theorem entry_zero_exact_gain (u : Nat) :
    let i := a+ad*(3+8388608*u)
    LiveNow i ∧ ¬K16Rest28ChangeUnion.Candidate i ∧ Candidate i := by
  let w := 3+8388608*u
  have hg : EntryHeights.Guard w := ⟨0,(EntryHeights.zero w).mpr ⟨u,rfl⟩⟩
  have hm : m w%8=2 := by dsimp [w,m]; omega
  exact (exact_delta_after_previous (a+ad*w)).mpr
    ⟨Or.inr ⟨w,hg,rfl⟩,outside_change w hm⟩

end K16Rest28DirectEntryHUnion
