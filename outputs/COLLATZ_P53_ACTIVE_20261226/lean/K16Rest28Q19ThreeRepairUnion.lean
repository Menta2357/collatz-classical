import Q19ThreeRepairLocal
import Q19ThreeFull
import K16Rest28Q19Third29Union

namespace K16Rest28Q19ThreeRepairUnion
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)

def Narrow (t : Nat) : Prop :=
  (∃ q, t=NexoQ19ThreeRepairH3.idx q) ∨
  (∃ q, t=NexoQ19ThreeRepairH4.idx q) ∨
  (∃ q, t=NexoQ19ThreeRepairH5.idx q)

def Full (t : Nat) : Prop :=
  (∃ q, t=NexoQ19ThreeFullH3.idx q) ∨
  (∃ q, t=NexoQ19ThreeFullH4.idx q) ∨
  (∃ q, t=NexoQ19ThreeFullH5.idx q)

def Guard (t : Nat) : Prop := Narrow t ∨ Full t

theorem overlap (t : Nat) :
    Narrow t ∧ Full t ↔ ∃ q, t=NexoQ19ThreeRepairH3.idx (q+1) := by
  constructor
  · rintro ⟨(⟨p,hp⟩|⟨p,hp⟩|⟨p,hp⟩),(⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩)⟩
    all_goals dsimp [NexoQ19ThreeRepairH3.idx,NexoQ19ThreeRepairH4.idx,NexoQ19ThreeRepairH5.idx,
      NexoQ19ThreeFullH3.idx,NexoQ19ThreeFullH4.idx,NexoQ19ThreeFullH5.idx] at hp hq
    · exact ⟨p-1,by dsimp [NexoQ19ThreeRepairH3.idx]; omega⟩
    all_goals omega
  · rintro ⟨q,rfl⟩
    refine ⟨Or.inl ⟨q+1,rfl⟩,Or.inl ⟨8*q+2,?_⟩⟩
    dsimp [NexoQ19ThreeRepairH3.idx,NexoQ19ThreeFullH3.idx]; omega

theorem transfer (t : Nat) (g : Guard t) (get : Rest28Triple.Get (Q19Second.org t)) :
    Transfer (Q19Second.org t) := by
  rcases g with (⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩)|(⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩)
  · exact (NexoQ19ThreeRepairH3.result q).2.2 get
  · exact (NexoQ19ThreeRepairH4.result q).2.2 get
  · exact (NexoQ19ThreeRepairH5.result q).2.2 get
  · exact (NexoQ19ThreeFullH3.result q).2.2 get
  · exact (NexoQ19ThreeFullH4.result q).2.2 get
  · exact (NexoQ19ThreeFullH5.result q).2.2 get

def Extra (i : Nat) : Prop := ∃ t, Guard t ∧ i=Q19Second.org t

def Candidate (i : Nat) : Prop := K16Rest28Q19Third29Union.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem fresh (i : Nat) (h : Extra i) :
    LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,_,rfl⟩ := h
  exact K16Rest28Union.tripleFresh (Q19Mask.w (Q19Second.u t))

private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

theorem retained {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Candidate i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact K16Rest28Q19Third29Union.retained old off167 off1021 prev
  · exact off1021 (origin_phase _)

theorem retained_first (t : Nat)
    (old : ¬K17FirstTwo.Candidate (Q19Mask.firstP.at (Q19Second.u t))) :
    ¬Candidate (Q19Mask.firstP.at (Q19Second.u t)) := by
  apply retained old <;> dsimp only [Q19Mask.firstP,Prog.at] <;> omega

theorem retained_mid (t : Nat)
    (old : ¬K17FirstTwo.Candidate (Q19Mask.mid.at (Q19Second.u t))) :
    ¬Candidate (Q19Mask.mid.at (Q19Second.u t)) := by
  apply retained old <;> dsimp only [Q19Mask.mid,Prog.at] <;> omega

theorem retained_source (t : Nat) (old : ¬K17FirstTwo.Candidate (Q19Second.j.at t)) :
    ¬Candidate (Q19Second.j.at t) := by
  have hp := (Q19Second.phase t).1
  exact retained old (by omega) (by omega)

theorem retained_rule {r : Q19Select.Rule} {t : Nat} (p : Q19Select.Pass r t)
    (old : ¬K17FirstTwo.Candidate (r.src.at t)) : ¬Candidate (r.src.at t) :=
  retained old p.2.2.1 p.2.2.2.1

theorem retained_pair (v : Nat)
    (left : ¬K17FirstTwo.Candidate (Q19PairHeight.left.at v))
    (right : ¬K17FirstTwo.Candidate (Q19PairHeight.right.at v)) :
    ¬Candidate (Q19PairHeight.left.at v) ∧ ¬Candidate (Q19PairHeight.right.at v) := by
  obtain ⟨p,q⟩ := Q19PairHeight.phase v
  exact ⟨retained left (by omega) (by omega),retained right (by omega) (by omega)⟩

theorem retained_restore (v : Nat)
    (l : ¬K17FirstTwo.Candidate (Q19AsyncRestore.L.at v))
    (m : ¬K17FirstTwo.Candidate (Q19AsyncRestore.M.at v)) :
    ¬Candidate (Q19AsyncRestore.L.at v) ∧ ¬Candidate (Q19AsyncRestore.M.at v) := by
  constructor
  · apply retained l <;> dsimp [Q19AsyncRestore.L,Prog.at] <;> omega
  · apply retained m <;> dsimp [Q19AsyncRestore.M,Prog.at] <;> omega

theorem retained_gap (v : Nat)
    (j : ¬K17FirstTwo.Candidate (GapSixLocal.j.at v))
    (k : ¬K17FirstTwo.Candidate (GapSixLocal.k.at v)) :
    ¬Candidate (GapSixLocal.j.at v) ∧ ¬Candidate (GapSixLocal.k.at v) := by
  constructor
  · apply retained j <;> dsimp [GapSixLocal.j,Prog.at] <;> omega
  · apply retained k <;> dsimp [GapSixLocal.k,Prog.at] <;> omega

theorem retained_small (v : Nat)
    (j : ¬K17FirstTwo.Candidate (GapSixSmallLocal.j.at v))
    (k : ¬K17FirstTwo.Candidate (GapSixSmallLocal.k.at v)) :
    ¬Candidate (GapSixSmallLocal.j.at v) ∧ ¬Candidate (GapSixSmallLocal.k.at v) := by
  constructor
  · apply retained j <;> dsimp [GapSixSmallLocal.j,Prog.at] <;> omega
  · apply retained k <;> dsimp [GapSixSmallLocal.k,Prog.at] <;> omega

theorem retained_neighbor (v : Nat)
    (j : ¬K17FirstTwo.Candidate (GapSixNeighborLocal.j.at v))
    (u : ¬K17FirstTwo.Candidate (GapSixNeighborLocal.u.at v)) :
    ¬Candidate (GapSixNeighborLocal.j.at v) ∧ ¬Candidate (GapSixNeighborLocal.u.at v) := by
  constructor
  · apply retained j <;> dsimp [GapSixNeighborLocal.j,Prog.at] <;> omega
  · apply retained u <;> dsimp [GapSixNeighborLocal.u,Prog.at] <;> omega

theorem retained_third29 (v : Nat)
    (j : ¬K17FirstTwo.Candidate (Third29.j.at v))
    (k : ¬K17FirstTwo.Candidate (Third29.k.at v)) :
    ¬Candidate (Third29.j.at v) ∧ ¬Candidate (Third29.k.at v) := by
  constructor
  · apply retained j <;> dsimp [Third29.j,Prog.at] <;> omega
  · apply retained k <;> dsimp [Third29.k,Prog.at] <;> omega

theorem retained_full {r : Nat} {p : Prog} (safe : ThreeRepairFull.Safe r p) (v : Nat)
    (out : ¬K17FirstTwo.Candidate (p.at v)) : ¬Candidate (p.at v) := by
  obtain ⟨_,_,p167,p1021,_⟩ := safe
  exact retained out (Q19Exact.notPhase v p167) (Q19Exact.notPhase v p1021)

theorem retained_All28_J (v : Nat) (out : ¬K17FirstTwo.Candidate (NexoThreeRepair.All28.J.at v)) :
    ¬Candidate (NexoThreeRepair.All28.J.at v) := by
  apply retained out <;> dsimp [NexoThreeRepair.All28.J,Prog.at] <;> omega

theorem retained_All28_K (v : Nat) (out : ¬K17FirstTwo.Candidate (NexoThreeRepair.All28.K.at v)) :
    ¬Candidate (NexoThreeRepair.All28.K.at v) := by
  apply retained out <;> dsimp [NexoThreeRepair.All28.K,Prog.at] <;> omega

theorem retained_All28_L (v : Nat) (out : ¬K17FirstTwo.Candidate (NexoThreeRepair.All28.L.at v)) :
    ¬Candidate (NexoThreeRepair.All28.L.at v) := by
  apply retained out <;> dsimp [NexoThreeRepair.All28.L,Prog.at] <;> omega

theorem retained_One29_J (v : Nat) (out : ¬K17FirstTwo.Candidate (NexoThreeRepair.One29.J.at v)) :
    ¬Candidate (NexoThreeRepair.One29.J.at v) := by
  apply retained out <;> dsimp [NexoThreeRepair.One29.J,Prog.at] <;> omega

theorem retained_One29_K (v : Nat) (out : ¬K17FirstTwo.Candidate (NexoThreeRepair.One29.K.at v)) :
    ¬Candidate (NexoThreeRepair.One29.K.at v) := by
  apply retained out <;> dsimp [NexoThreeRepair.One29.K,Prog.at] <;> omega

theorem retained_One29_L (v : Nat) (out : ¬K17FirstTwo.Candidate (NexoThreeRepair.One29.L.at v)) :
    ¬Candidate (NexoThreeRepair.One29.L.at v) := by
  apply retained out <;> dsimp [NexoThreeRepair.One29.L,Prog.at] <;> omega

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
    by_cases repairCut : Extra i
    · obtain ⟨t,g,rfl⟩ := repairCut
      exact transfer t g (fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down)
    apply rem i live
    rintro ((((((((((((((((((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt)|new)|lc)|ltm)|sel)|evC3)|newC3)|pair)|asyncCut)|directCut)|highCut)|gapCut)|smallCut)|neighborCut)|thirdCut)|repairCut) <;>
      contradiction
  exact fun i live outside => pay (newRank i) i rfl live outside

theorem after_previous : K16Rest28Q19Third29Union.RemainingCandidate ↔ RemainingCandidate :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => K16Rest28Q19Third29Union.remaining_iff.mp (restore rem)⟩

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate :=
  K16Rest28Q19Third29Union.remaining_iff.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19Third29Union.Candidate i ∧ Candidate i) ↔
      Extra i ∧ ¬K16Rest28Q19Third29Union.Candidate i := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(fresh i added).1,out,.inr added⟩



theorem after_active : K16Rest28Q19GapSixNeighborUnion.RemainingCandidate ↔ RemainingCandidate :=
  K16Rest28Q19Third29Union.after_previous.trans after_previous

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬K16Rest28Q19GapSixNeighborUnion.Candidate i ∧ Candidate i) ↔
      (K16Rest28Q19Third29Union.Extra i ∨ Extra i) ∧ ¬K16Rest28Q19GapSixNeighborUnion.Candidate i := by
  constructor
  · rintro ⟨_,out,(prev|third)|repair⟩
    · exact (out prev).elim
    · exact ⟨Or.inl third,out⟩
    · exact ⟨Or.inr repair,out⟩
  · rintro ⟨third|repair,out⟩
    · exact ⟨(K16Rest28Q19Third29Union.fresh i third).1,out,Or.inl (Or.inr third)⟩
    · exact ⟨(fresh i repair).1,out,Or.inr repair⟩

theorem repair3_witness_delta :
    LiveNow (Q19Second.org (NexoQ19ThreeRepairH3.idx 0)) ∧
      ¬K16Rest28Q19Third29Union.Candidate (Q19Second.org (NexoQ19ThreeRepairH3.idx 0)) ∧
      Candidate (Q19Second.org (NexoQ19ThreeRepairH3.idx 0)) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,Or.inl (Or.inl ⟨0,rfl⟩),rfl⟩,NexoQ19ThreeRepairH3.actual_new.2⟩

theorem repair4_witness_delta :
    LiveNow (Q19Second.org (NexoQ19ThreeRepairH4.idx 0)) ∧
      ¬K16Rest28Q19Third29Union.Candidate (Q19Second.org (NexoQ19ThreeRepairH4.idx 0)) ∧
      Candidate (Q19Second.org (NexoQ19ThreeRepairH4.idx 0)) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,Or.inl (Or.inr (Or.inl ⟨0,rfl⟩)),rfl⟩,NexoQ19ThreeRepairH4.actual_new.2⟩

theorem repair5_witness_delta :
    LiveNow (Q19Second.org (NexoQ19ThreeRepairH5.idx 0)) ∧
      ¬K16Rest28Q19Third29Union.Candidate (Q19Second.org (NexoQ19ThreeRepairH5.idx 0)) ∧
      Candidate (Q19Second.org (NexoQ19ThreeRepairH5.idx 0)) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,Or.inl (Or.inr (Or.inr ⟨0,rfl⟩)),rfl⟩,NexoQ19ThreeRepairH5.actual_new.2⟩

theorem full3_witness_delta :
    LiveNow (Q19Second.org (NexoQ19ThreeFullH3.idx 0)) ∧
      ¬K16Rest28Q19Third29Union.Candidate (Q19Second.org (NexoQ19ThreeFullH3.idx 0)) ∧
      Candidate (Q19Second.org (NexoQ19ThreeFullH3.idx 0)) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,Or.inr (Or.inl ⟨0,rfl⟩),rfl⟩,NexoQ19ThreeFullH3.actual_new.2⟩

theorem full4_witness_delta :
    LiveNow (Q19Second.org (NexoQ19ThreeFullH4.idx 0)) ∧
      ¬K16Rest28Q19Third29Union.Candidate (Q19Second.org (NexoQ19ThreeFullH4.idx 0)) ∧
      Candidate (Q19Second.org (NexoQ19ThreeFullH4.idx 0)) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,Or.inr (Or.inr (Or.inl ⟨0,rfl⟩)),rfl⟩,NexoQ19ThreeFullH4.actual_new.2⟩

theorem full5_witness_delta :
    LiveNow (Q19Second.org (NexoQ19ThreeFullH5.idx 0)) ∧
      ¬K16Rest28Q19Third29Union.Candidate (Q19Second.org (NexoQ19ThreeFullH5.idx 0)) ∧
      Candidate (Q19Second.org (NexoQ19ThreeFullH5.idx 0)) :=
  (exact_delta_after_previous _).mpr ⟨⟨_,Or.inr (Or.inr (Or.inr ⟨0,rfl⟩)),rfl⟩,NexoQ19ThreeFullH5.actual_new.2⟩

end K16Rest28Q19ThreeRepairUnion
