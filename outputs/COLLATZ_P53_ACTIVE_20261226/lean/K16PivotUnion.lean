import K16Pivot
import K16Rest28Q19GoodUnion

namespace K16PivotUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

open K16Q64 (A B I J P z)

def parameter (v : Nat) : Nat := 9062+32768*v
def index (v : Nat) : Nat := A.at (parameter v)
def Extra (i : Nat) : Prop := ∃ v, i=index v

def Candidate (i : Nat) : Prop := K16Rest28Q19GoodUnion.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨v,rfl⟩ := h
  exact K16ExpandedFresh.fresh (parameter v)

private theorem phase (v : Nat) : index v%2048=167 := by
  dsimp only [index, A, Prog.at]
  omega

private theorem previous_cases (i : Nat) :
    K16Rest28Q19GoodUnion.Candidate i →
      K17FirstTwo.Candidate i ∨ K16Rest28Union.K16 i ∨ i%2048=1021 := by
  rintro (((((((((((((((((((old|kk|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨u,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|⟨w,_,rfl⟩)|(⟨w,_,rfl⟩|⟨w,_,rfl⟩))|⟨w,_,rfl⟩)|⟨u,_,rfl⟩)|⟨t,_,rfl⟩) <;>
    first
    | exact .inl old
    | exact .inr (.inl kk)
    | exact .inr (.inr (show (a+ad*_)%2048=1021 by unfold a ad; omega))

private theorem first_factor_absent (v h b : Nat)
    (e : 243*z.at (parameter v)+86=2^(5+2*h)*b) : False := by
  have dv : 16 ∣ 243*z.at (parameter v)+86 := by
    rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4≤5+2*h by omega)) (Nat.dvd_mul_right _ _)
  have hz := Nat.mod_eq_zero_of_dvd dv
  dsimp only [z,Prog.at,parameter] at hz
  omega

theorem outside_previous (v : Nat) : ¬K16Rest28Q19GoodUnion.Candidate (index v) := by
  intro prev
  rcases previous_cases _ prev with old|k16|other
  · exact (K16ExpandedFresh.fresh (parameter v)).2 old
  · have eq_index (u : Nat) (e : index v=A.at u) : u=parameter v := by
      dsimp only [index,A,Prog.at] at e
      omega
    rcases k16 with (⟨u,h,s,b,t,e,_,f,_⟩|⟨u,h,s,b,t,l,e,_,_,f,_⟩)|⟨u,h,s,b,t,e,_,f,_⟩ <;>
      have hu := eq_index u e <;> subst u <;> exact first_factor_absent v h b f
  · have hp := phase v
    omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨v,rfl⟩)
  · rcases previous_cases i prev with oldHit|k16|other
    · exact old oldHit
    · apply off167
      rcases k16 with (⟨u,h,s,b,t,rfl,_⟩|⟨u,h,s,b,t,l,rfl,_⟩)|⟨u,h,s,b,t,rfl,_⟩ <;>
        dsimp only [A,Prog.at] <;> omega
    · exact off1021 other
  · exact off167 (phase v)

theorem retained_leaves (u : Nat) :
    (¬K17FirstTwo.Candidate (B.at u) → ¬Candidate (B.at u)) ∧
    (¬K17FirstTwo.Candidate (I.at u) → ¬Candidate (I.at u)) ∧
    (¬K17FirstTwo.Candidate (J.at u) → ¬Candidate (J.at u)) ∧
    (¬K17FirstTwo.Candidate (P.at u) → ¬Candidate (P.at u)) := by
  obtain ⟨hb,hi,hj,hp⟩ := K16Rest28Union.k16_leaf_phases u
  exact ⟨fun old => retained old (by omega) (by omega),fun old => retained old (by omega) (by omega),
    fun old => retained old (by omega) (by omega),fun old => retained old (by omega) (by omega)⟩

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
    by_cases productiveCut : K16Rest28ProductiveUnion.Extra i
    · obtain ⟨w,g,rfl⟩ := productiveCut
      exact Productive.transfer g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases q19 : K16Rest28Q19PointUnion.Extra i
    · obtain ⟨u,g,rfl⟩ := q19
      exact Q19Point.transfer u g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases qgood : K16Rest28Q19GoodUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := qgood
      exact (Q19Good.combined t g).2.2
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases pivot : Extra i
    · obtain ⟨v,rfl⟩ := pivot
      exact K16Pivot.family v (fun j lj oj _ down => lookup j lj oj down)
    apply rem i live
    rintro ((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28Q19GoodUnion.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19GoodUnion.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28Q19GoodUnion.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19GoodUnion.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28Q19GoodUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩

theorem family_exact_gain (v : Nat) :
    LiveNow (index v) ∧ ¬K16Rest28Q19GoodUnion.Candidate (index v) ∧ Candidate (index v) :=
  (exact_delta_after_previous (index v)).mpr ⟨⟨v,rfl⟩,outside_previous v⟩

theorem index_affine (v : Nat) :
    index v=13725807380653900869707943+49629490343711156465565696*v := by
  dsimp only [index,parameter,A,Prog.at]
  omega

theorem witness_delta :
    LiveNow 13725807380653900869707943 ∧
      ¬K16Rest28Q19GoodUnion.Candidate 13725807380653900869707943 ∧
      Candidate 13725807380653900869707943 := by
  simpa only [index_affine,Nat.mul_zero,Nat.add_zero] using family_exact_gain 0

end K16PivotUnion
