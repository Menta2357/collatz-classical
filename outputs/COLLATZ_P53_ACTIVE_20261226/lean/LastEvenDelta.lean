import LastEvenRows
import FreshLastEven
import FreshLastEvenHoldout

namespace LastEvenDelta
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
open K16Rest28Q19LastThreeOneUnion
set_option maxHeartbeats 0
set_option maxRecDepth 32768

/-- All previously retained cases, with a reusable extra case discharged only
    by the same strict rank induction. The active source stays unchanged. -/
private theorem localK16 (i : Nat) (h : K16Rest28Union.K16 i)
    (get : ExpandedK16.BelowParent i) : Transfer i := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩
  · exact ExpandedK16.transfer u h a b t dom get
  · exact ThirdK16.transfer u h a b t l dom get
  · exact TerminalK16.transfer u h a b t dom get

theorem restoreWith (ext : Nat → Prop)
    (payExt : ∀ i, ext i → Rest28Triple.Get i → Transfer i)
    (rem : Rest (fun i => Candidate i ∨ ext i)) : K17FirstTwo.Remaining0 := by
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
    by_cases pivot : K16PivotUnion.Extra i
    · obtain ⟨v,rfl⟩ := pivot
      exact K16Pivot.family v (fun j lj oj _ down => lookup j lj oj down)
    by_cases second : K16Rest28Q19SecondUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := second
      exact Q19Second.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases evenCut : K16Rest28Q19EvenUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := evenCut
      exact Q19Even.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases z1 : K16Rest28Q19Z1Union.Extra i
    · obtain ⟨t,g,rfl⟩ := z1
      exact Q19Z1.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases add : K16Rest28Q19PreRecUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := add
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      exact g.elim (fun pre => Q19Pre.transfer t pre get) (fun rec => Q19Rec.transfer t rec get)
    by_cases returned : K16Q19RecUnion.Extra i
    · obtain ⟨u,h,s,b,t,rfl,g⟩ := returned
      exact Rec167.transfer u h s b t g
        (fun j lj oj _ down => lookup j lj oj down)
    by_cases combined : K16Rest28Q19C1AllLowUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := combined
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      rcases g with c1|all|low
      · exact Q19C1.transfer t c1 get
      · exact Q19All.transfer t all.1 get
      · exact Q19Low.transfer t (Q19Low.extraGuard low) get
    by_cases added : K16Rest28Q19LastC3Union.Extra i
    · obtain ⟨t,g,rfl⟩ := added
      have get : Rest28Triple.Get (Q19Second.org t) :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      exact g.elim (fun h => Q19Last.transfer_last t h get) (fun h => (C3Direct.transfer t h).2.2 get)
    by_cases trim : K16Rest28Q19LastTrimUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := trim
      exact (LastTrim.result t g.1).2.2
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases selectCut : K16Rest28Q19SelectUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := selectCut
      exact Q19Select.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases c3even : K16Rest28Q19C3EvenUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := c3even
      exact K16Rest28Q19C3EvenUnion.transfer t g
        (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases c3new : K16Rest28Q19C3Third497Union.Extra i
    · obtain ⟨t,g,rfl⟩ := c3new
      exact K16Rest28Q19C3Third497Union.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases pairHeight : K16Rest28Q19PairHeightUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := pairHeight
      exact K16Rest28Q19PairHeightUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases asyncCut : K16Rest28Q19AsyncRestoreUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := asyncCut
      exact K16Rest28Q19AsyncRestoreUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases directCut : K16Rest28Q19AsyncDirectUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := directCut
      exact K16Rest28Q19AsyncDirectUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases highCut : K16Rest28Q19HighThreeUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := highCut
      exact K16Rest28Q19HighThreeUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases gapCut : K16Rest28Q19GapSixUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := gapCut
      exact K16Rest28Q19GapSixUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases smallCut : K16Rest28Q19GapSixSmallUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := smallCut
      exact K16Rest28Q19GapSixSmallUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases neighborCut : K16Rest28Q19GapSixNeighborUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := neighborCut
      exact K16Rest28Q19GapSixNeighborUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases thirdCut : K16Rest28Q19Third29Union.Extra i
    · obtain ⟨t,g,rfl⟩ := thirdCut
      exact K16Rest28Q19Third29Union.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases repairCut : K16Rest28Q19ThreeRepairUnion.Extra i
    · obtain ⟨t,g,rfl⟩ := repairCut
      exact K16Rest28Q19ThreeRepairUnion.transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases lastCut : Extra i
    · obtain ⟨t,g,rfl⟩ := lastCut
      exact transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    by_cases newCut : ext i
    · exact payExt i newCut (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro (prior|add)
    · revert prior
      rintro (((((((((((((((((((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt)|new)|lc)|ltm)|sel)|evC3)|newC3)|pair)|asyncCut)|directCut)|highCut)|gapCut)|smallCut)|neighborCut)|thirdCut)|repairCut)|lastCut) <;>
        contradiction
    · exact newCut add
  exact fun i live outside => pay (newRank i) i rfl live outside


def Added (i : Nat) := ∃ t, LastEvenRows.Guard t ∧ i=Q19Second.org t
def Updated (i : Nat) := Candidate i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem paid (i : Nat) (add : Added i) (get : Rest28Triple.Get i) : Transfer i := by
  obtain ⟨t,g,rfl⟩ := add
  exact LastEvenRows.transfer t g get

theorem inclusion (i : Nat) (add : Added i) : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,g,rfl⟩ := add
  exact ⟨(LastEvenRows.result _ g).1,(LastEvenRows.result _ g).2.1⟩

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 :=
  restoreWith Added paid rem

theorem after_active : RemainingCandidate ↔ RemainingCandidateLocal :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19LastThreeOneUnion.remaining_iff.mp (restore_local rem)⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  K16Rest28Q19LastThreeOneUnion.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Candidate i ∧ Updated i) ↔ (Added i ∧ ¬Candidate i) := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(inclusion i added).1,out,.inr added⟩

theorem retain {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬ Updated i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact K16Rest28Q19LastThreeOneUnion.retained old off167 off1021 prev
  · exact off1021 (by unfold Q19Second.org Q19Mask.org Rest28Shadow34.a Rest28Shadow34.ad; omega)

theorem witness3 :
    LiveNow (Q19Second.org 72591808450) ∧ ¬Candidate (Q19Second.org 72591808450) ∧
    Updated (Q19Second.org 72591808450) :=
  (exact_delta_after_active _).mpr ⟨⟨_,LastEvenRows.witness3 0,rfl⟩,NexoLastEvenFresh.witness3.2⟩

theorem witness4 :
    LiveNow (Q19Second.org 600722400250) ∧ ¬Candidate (Q19Second.org 600722400250) ∧
    Updated (Q19Second.org 600722400250) :=
  (exact_delta_after_active _).mpr ⟨⟨_,LastEvenRows.witness4 0,rfl⟩,NexoLastEvenFresh.witness4.2⟩

theorem witness5 :
    LiveNow (Q19Second.org 1977989688106) ∧ ¬Candidate (Q19Second.org 1977989688106) ∧
    Updated (Q19Second.org 1977989688106) :=
  (exact_delta_after_active _).mpr ⟨⟨_,LastEvenRows.witness5 0,rfl⟩,NexoLastEvenFresh.witness5.2⟩

theorem witnessHoldout :
    LiveNow (Q19Second.org 2308424275906) ∧ ¬Candidate (Q19Second.org 2308424275906) ∧
    Updated (Q19Second.org 2308424275906) :=
  (exact_delta_after_active _).mpr ⟨⟨_,LastEvenRows.witnessHoldout 0,rfl⟩,NexoLastEvenHoldoutFresh.witness3.2⟩

end LastEvenDelta
