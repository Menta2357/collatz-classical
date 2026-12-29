import Job100Phase1021Gap6Delta
import NexoStrictCone
namespace NexoStrictLegacy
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

theorem restoreWith (origin : Nat) (ext : Nat → Prop)
    (payExt : ∀ i, ext i → Rest28Triple.Get i → Transfer i)
    (rem : NexoStrictCone.Cone newRank LiveNow (fun i => Candidate i ∨ ext i) Transfer origin) :
    NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer origin := by
  have pay : ∀ r : Nat, ∀ i, newRank i = r → LiveNow i →
      ¬K17FirstTwo.Candidate i → newRank i < newRank origin → Transfer i := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih i eq live outside downOrigin
    have lookup (j : Nat) (lj : LiveNow j) (oj : ¬K17FirstTwo.Candidate j)
        (down : NewDown i j) : Transfer j := by
      have lt : newRank j < r := by
        unfold NewDown at down
        omega
      have trans : newRank j < newRank origin := by
        unfold NewDown at down
        omega
      exact ih (newRank j) lt j rfl lj oj trans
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
    apply rem i live ?_ downOrigin
    rintro (prior|add)
    · revert prior
      rintro (((((((((((((((((((((((((((((((((((((((((old|kk|tr)|rr)|vv)|oo)|mm)|mg)|aa)|sp)|hh)|ss)|qo)|qe)|sl)|sv)|sc)|(di|en))|prod)|qpt)|qgd)|pv)|scd)|evn)|newZ)|pr)|rt)|new)|lc)|ltm)|sel)|evC3)|newC3)|pair)|asyncCut)|directCut)|highCut)|gapCut)|smallCut)|neighborCut)|thirdCut)|repairCut)|lastCut) <;>
        contradiction
    · exact newCut add
  exact fun i live outside down => pay (newRank i) i rfl live outside down


private def Extension (i : Nat) : Prop :=
  LastEvenDelta.Added i ∨
  NexoR7Delta.Added i ∨
  RepairDelta.Added i ∨
  CompressionDelta.Added i ∨
  Forward1037Delta.Added i ∨
  Forward471Delta.Added i ∨
  ForwardDyadicDelta.Added i ∨
  ForwardDyadicComplementDelta.Added i ∨
  ForwardDyadic471Delta.Added i ∨
  Forward1175ThreeDelta.Added i ∨
  Forward1175NeighborDelta.Added i ∨
  Forward1175T24Delta.Added i ∨
  Forward1175V146Delta.Added i ∨
  Forward1175PointDelta.Added i ∨
  Forward1175V80Delta.Added i ∨
  Forward1175DifferenceFourSelectorDelta.Added i ∨
  BurdaThreeDelta.Added i ∨
  Forward1175DifferenceFourAdaptiveDelta.Added i ∨
  Forward1175DifferenceFourMinusDelta.Added i ∨
  BurdaAdjacentDelta.Added i ∨
  Forward1175InverseNineDelta.Added i ∨
  BurdaAdjacentEvenDelta.Added i ∨
  Nine1175H8Delta.Added i ∨
  BurdaRational13Delta.Added i ∨ BurdaHistorical13Delta.Added i ∨ BurdaCheap13Delta.Added i ∨ BurdaLow13Delta.Added i ∨
  Nine1175HighDelta.Added i ∨
  Nine1175TableDelta.Added i ∨
  Nine1175ReverseDelta.Added i ∨
  Nine1175EvenDelta.Added i ∨
  Nine1175Odd1Delta.Added i ∨
  BurdaDirectLowDelta.Added i ∨
  OddAllDyadicDelta.Added i ∨
  DyadicEvenOddDelta.Added i ∨
  MergeDyadicDelta.Added i ∨
  Q4EvenEndDelta.Added i ∨
  MultiOddBothDelta.Added i ∨
  Q8TripleDelta.Added i ∨
  QuadOddBothDelta.Added i ∨
  Q16EdgeDelta.Added i ∨
  GapBothDelta.Added i ∨
  GapMeetDelta.Added i ∨
  Q32Gap4Delta.Added i ∨
  Q64Gap4Delta.Added i ∨
  DyadicInverseDelta.Added i ∨
  WholeQ128Delta.Added i ∨
  EvenReturnMod1Delta.Added i ∨
  Mod3Mod16Delta.Added i ∨
  SignedBridge19Delta.Added i ∨
  SignedBridge19AdaptiveDelta.Added i ∨
  FacundoGapZeroDelta.Added i ∨
  SignedUniversalDelta.Added i ∨
  CrossInverse31Delta.Added i ∨
  CrossInverseV8Delta.Added i ∨
  CrossInverseR1R5Delta.Added i ∨
  CrossInverseR5FullDelta.Added i ∨
  Holdout81Delta.Added i ∨
  Bank108Delta.Added i ∨
  Signature340Delta.Added i ∨
  Refined201240Delta.Added i ∨
  CommonCore238Delta.Added i ∨
  Independent469Delta.Added i ∨
  Job20H200Delta.Added i ∨
  Job21Wide145Delta.Added i ∨
  Job22Wide198Delta.Added i ∨
  Job24Gap6DirectDelta.Added i ∨
  Job25Chain83Delta.Added i ∨
  Job26Gap6OddInverseDelta.Added i ∨
  Job27Wide64Delta.Added i ∨
  Job28AstraBankDelta.Added i ∨
  Job29R39AdjacentDelta.Added i ∨
  Job30R39TerminalBankDelta.Added i ∨
  Job31R39ShadowSourceDelta.Added i ∨
  Job32Shadow17BridgeDelta.Added i ∨
  Job33Charge20EndpointsDelta.Added i ∨
  Job34to36CrossCycleDelta.Added i ∨
  Job37CrossCycleChain229Delta.Added i ∨
  Job38Positive2Delta.Added i ∨
  Job39HighShadowDelta.Added i ∨
  Job40HighShadow13Delta.Added i ∨
  Job41HighShadow9Delta.Added i ∨
  Job42HighShadow167H9Delta.Added i ∨
  Job43MixedEven167Delta.Added i ∨
  Job44Low43Delta.Added i ∨
  Job45CommonLow167Delta.Added i ∨
  Job46Red19Delta.Added i ∨
  Job47Common75Delta.Added i ∨
  Job48CommonDeepDelta.Added i ∨
  Job49CommonHistoricDelta.Added i ∨
  Job50ExceptTwoDelta.Added i ∨
  Job51AllDelta.Added i ∨
  Job53T45Delta1021.Added i ∨
  Job54Offset17Delta1021.Added i ∨
  Job55Gap54Delta1021.Added i ∨
  Job56Gap47Delta1021.Added i ∨
  Job57Gap14Delta1021.Added i ∨
  Job58Gap8Delta1021.Added i ∨
  Job59Run2Delta1021.Added i ∨
  Job60ExtraEvenDelta1021.Added i ∨
  Job61RedV41Delta1021.Added i ∨
  Job62ThreeEvenDelta1021.Added i ∨
  Job63ThreeEvenOddDelta1021.Added i ∨
  Job64RedV43Delta1021.Added i ∨
  Job65H9RationalDelta.Added i ∨
  Job66RedV44Delta1021.Added i ∨
  Job67RationalHeightDelta.Added i ∨
  Job68RedV45Delta1021.Added i ∨
  Job69RedRecutDelta1021.Added i ∨
  Job70RedV47Delta1021.Added i ∨
  Job71RedV47JointDelta1021.Added i ∨
  Job72RedV48Delta1021.Added i ∨
  Job73RedV49Delta1021.Added i ∨
  Job74RedV50Delta1021.Added i ∨
  Job75RedV51Delta1021.Added i ∨
  Job76RedV52Delta1021.Added i ∨
  Job77V73DirectDelta1021.Added i ∨
  Job78V75DirectDelta1021.Added i ∨
  Job79V76WideDelta1021.Added i ∨
  Job80V77UnionDelta1021.Added i ∨
  Job81V78GapTwoDelta1021.Added i ∨
  Job82V79HeightDelta1021.Added i ∨
  Job83V80MinusDelta1021.Added i ∨
  Job84V81ReverseDelta1021.Added i ∨
  Job85V82SevenDelta1021.Added i ∨
  Job86V83FiveDelta1021.Added i ∨
  Job87EarlyAnchor75Delta1021.Added i ∨
  Job88Early75MaxDelta1021.Added i ∨
  Job89AnchorX50Inv3MaxDelta1021.Added i ∨
  Job90OddRest28Anchor33Delta1021.Added i ∨
  Job91OddRest28W23Delta1021.Added i ∨
  Job92Shared14BankDelta1021.Added i ∨
  Job93Shared29BankDelta1021.Added i ∨
  Job94PaletteChainDelta1021.Added i ∨
  Job95PaletteHistory63Delta1021.Added i ∨
  Job96PaletteGuardedIx2Delta1021.Added i ∨
  Job97UniformIx2TripleDelta1021.Added i ∨
  Job98WholeOddRest28Delta1021.Added i ∨
  Job99WholeEvenRest28Delta1021.Added i ∨
  Job100Phase1021Gap6Delta.Added i

theorem restoreJob100 (origin : Nat)
    (rem : NexoStrictCone.Cone newRank LiveNow Job100Phase1021Gap6Delta.Updated Transfer origin) :
    NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer origin := by
  apply NexoStrictLegacy.restoreWith origin Extension
  · intro i hit get
    rcases hit with a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20 | a21 | a22 | a23 | historical | cheap | low | extra0 | extra1 | extra2 | extra3 | extra4 | extra5 | extra6 | extra7 | extra8 | extra9 | extra10 | extra11 | extra12 | extra13 | extra14 | extra15 | extra16 | extra17 | extra18 | extra19 | extra20 | extra21 | signed | adaptive | gapZero | universal | cross31 | bankV8 | r15 | full5 | holdout | bank108 | signatures | refined | common | independent | job20 | job21 | job22 | gap6 | chain83 | inverse | wide64 | astra | r39 | terminal | shadow | shadow17 | charge20 | crossBatch | job37 | job38 | job39 | job40 | job41 | job42 | job43 | job44 | job45 | job46 | job47 | job48 | job49 | job50 | job51 | job53 | job54 | job55 | job56 | job57 | job58 | job59 | job60 | job61 | job62 | job63 | job64 | job65 | job66 | job67 | job68 | job69 | job70 | job71 | job72 | job73 | job74 | job75 | job76 | job77 | job78 | job79 | job80 | job81 | job82 | job83 | job84 | job85 | job86 | job87 | job88 | job89 | job90 | job91 | job92 | job93 | job94 | job95 | job96 | job97 | job98 | job99 | new
    · exact LastEvenDelta.paid i a0 get
    · exact NexoR7Delta.paid i a1 get
    · exact RepairDelta.paid i a2 get
    · exact CompressionDelta.paid i a3 get
    · obtain ⟨t,rfl⟩ := a4
      exact (Forward1037Delta.net t).2.2
    · exact Forward471Delta.paid i a5 get
    · exact ForwardDyadicDelta.paid i a6
    · exact ForwardDyadicComplementDelta.paid i a7
    · exact ForwardDyadic471Delta.paid i a8 get
    · exact Forward1175ThreeDelta.paid i a9
    · exact Forward1175NeighborDelta.paid i a10
    · exact Forward1175T24Delta.paid i a11
    · exact Forward1175V146Delta.paid i a12
    · exact Forward1175PointDelta.paid i a13
    · exact Forward1175V80Delta.paid i a14
    · exact Forward1175DifferenceFourSelectorDelta.paid i a15
    · exact BurdaThreeDelta.paid i a16
    · exact Forward1175DifferenceFourAdaptiveDelta.paid i a17
    · exact Forward1175DifferenceFourMinusDelta.paid i a18
    · exact BurdaAdjacentDelta.paid i a19
    · exact Forward1175InverseNineDelta.paid i a20
    · exact BurdaAdjacentEvenDelta.paid i a21
    · exact Nine1175H8Delta.paid i a22
    · exact BurdaRational13Delta.paid i a23
    · exact BurdaHistorical13Delta.paid i historical get
    · exact BurdaCheap13Delta.paid i cheap get
    · exact BurdaLow13Delta.paid i low get
    · exact Nine1175HighDelta.paid i extra0
    · exact Nine1175TableDelta.paid i extra1
    · exact Nine1175ReverseDelta.paid i extra2
    · exact Nine1175EvenDelta.paid i extra3
    · exact Nine1175Odd1Delta.paid i extra4
    · exact BurdaDirectLowDelta.paid i extra5
    · exact OddAllDyadicDelta.paid i extra6
    · exact DyadicEvenOddDelta.paid i extra7
    · exact MergeDyadicDelta.paid i extra8
    · exact Q4EvenEndDelta.paid i extra9
    · exact MultiOddBothDelta.paid i extra10
    · exact Q8TripleDelta.paid i extra11
    · exact QuadOddBothDelta.paid i extra12
    · exact Q16EdgeDelta.paid i extra13
    · exact GapBothDelta.paid i extra14
    · exact GapMeetDelta.paid i extra15
    · exact Q32Gap4Delta.paid i extra16
    · exact Q64Gap4Delta.paid i extra17
    · exact DyadicInverseDelta.paid i extra18
    · exact WholeQ128Delta.paid i extra19
    · exact EvenReturnMod1Delta.paid i extra20
    · exact Mod3Mod16Delta.paid i extra21
    · exact SignedBridge19Delta.paid i signed get
    · exact SignedBridge19AdaptiveDelta.paid i adaptive get
    · exact FacundoGapZeroDelta.paid i gapZero
    · exact SignedUniversalDelta.paid i universal
    · exact CrossInverse31Delta.paid i cross31 get
    · exact CrossInverseV8Delta.paid i bankV8 get
    · exact CrossInverseR1R5Delta.paid i r15 get
    · exact CrossInverseR5FullDelta.paid i full5 get
    · exact Holdout81Delta.paid i holdout get
    · exact Bank108Delta.paid i bank108 get
    · exact Signature340Delta.paid i signatures get
    · exact Refined201240Delta.paid i refined get
    · exact CommonCore238Delta.paid i common get
    · exact Independent469Delta.paid i independent get
    · exact Job20H200Delta.paid i job20 get
    · exact Job21Wide145Delta.paid i job21 get
    · exact Job22Wide198Delta.paid i job22 get
    · exact Job24Gap6DirectDelta.paid i gap6 get
    · exact Job25Chain83Delta.paid i chain83 get
    · exact Job26Gap6OddInverseDelta.paid i inverse get
    · exact Job27Wide64Delta.paid i wide64 get
    · exact Job28AstraBankDelta.paid i astra get
    · exact Job29R39AdjacentDelta.paid i r39 get
    · exact Job30R39TerminalBankDelta.paid i terminal get
    · exact Job31R39ShadowSourceDelta.paid i shadow get
    · exact Job32Shadow17BridgeDelta.paid i shadow17 get
    · exact Job33Charge20EndpointsDelta.paid i charge20 get
    · exact Job34to36CrossCycleDelta.paid i crossBatch get
    · exact Job37CrossCycleChain229Delta.paid i job37 get
    · exact Job38Positive2Delta.paid i job38 get
    · exact Job39HighShadowDelta.paid i job39 get
    · exact Job40HighShadow13Delta.paid i job40 get
    · exact Job41HighShadow9Delta.paid i job41 get
    · exact Job42HighShadow167H9Delta.paid i job42 get
    · exact Job43MixedEven167Delta.paid i job43 get
    · exact Job44Low43Delta.paid i job44 get
    · exact Job45CommonLow167Delta.paid i job45 get
    · exact Job46Red19Delta.paid i job46 get
    · exact Job47Common75Delta.paid i job47 get
    · exact Job48CommonDeepDelta.paid i job48 get
    · exact Job49CommonHistoricDelta.paid i job49 get
    · exact Job50ExceptTwoDelta.paid i job50 get
    · exact Job51AllDelta.paid i job51 get
    · exact Job53T45Delta1021.paid i job53 get
    · exact Job54Offset17Delta1021.paid i job54 get
    · exact Job55Gap54Delta1021.paid i job55 get
    · exact Job56Gap47Delta1021.paid i job56 get
    · exact Job57Gap14Delta1021.paid i job57 get
    · exact Job58Gap8Delta1021.paid i job58 get
    · exact Job59Run2Delta1021.paid i job59 get
    · exact Job60ExtraEvenDelta1021.paid i job60 get
    · exact Job61RedV41Delta1021.paid i job61 get
    · exact Job62ThreeEvenDelta1021.paid i job62 get
    · exact Job63ThreeEvenOddDelta1021.paid i job63 get
    · exact Job64RedV43Delta1021.paid i job64 get
    · exact Job65H9RationalDelta.paid i job65 get
    · exact Job66RedV44Delta1021.paid i job66 get
    · exact Job67RationalHeightDelta.paid i job67 get
    · exact Job68RedV45Delta1021.paid i job68 get
    · exact Job69RedRecutDelta1021.paid i job69 get
    · exact Job70RedV47Delta1021.paid i job70 get
    · exact Job71RedV47JointDelta1021.paid i job71 get
    · exact Job72RedV48Delta1021.paid i job72 get
    · exact Job73RedV49Delta1021.paid i job73 get
    · exact Job74RedV50Delta1021.paid i job74 get
    · exact Job75RedV51Delta1021.paid i job75 get
    · exact Job76RedV52Delta1021.paid i job76 get
    · exact Job77V73DirectDelta1021.paid i job77 get
    · exact Job78V75DirectDelta1021.paid i job78 get
    · exact Job79V76WideDelta1021.paid i job79 get
    · exact Job80V77UnionDelta1021.paid i job80 get
    · exact Job81V78GapTwoDelta1021.paid i job81 get
    · exact Job82V79HeightDelta1021.paid i job82 get
    · exact Job83V80MinusDelta1021.paid i job83 get
    · exact Job84V81ReverseDelta1021.paid i job84 get
    · exact Job85V82SevenDelta1021.paid i job85 get
    · exact Job86V83FiveDelta1021.paid i job86 get
    · exact Job87EarlyAnchor75Delta1021.paid i job87 get
    · exact Job88Early75MaxDelta1021.paid i job88 get
    · exact Job89AnchorX50Inv3MaxDelta1021.paid i job89 get
    · exact Job90OddRest28Anchor33Delta1021.paid i job90 get
    · exact Job91OddRest28W23Delta1021.paid i job91 get
    · exact Job92Shared14BankDelta1021.paid i job92 get
    · exact Job93Shared29BankDelta1021.paid i job93 get
    · exact Job94PaletteChainDelta1021.paid i job94 get
    · exact Job95PaletteHistory63Delta1021.paid i job95 get
    · exact Job96PaletteGuardedIx2Delta1021.paid i job96 get
    · exact Job97UniformIx2TripleDelta1021.paid i job97 get
    · exact Job98WholeOddRest28Delta1021.paid i job98 get
    · exact Job99WholeEvenRest28Delta1021.paid i job99 get
    · exact Job100Phase1021Gap6Delta.paid i new get
  · intro i live out down
    exact rem i live (fun hit => out ((Job100Phase1021Gap6Delta.preserve_all_cuts i).mp hit)) down

end NexoStrictLegacy
#print axioms NexoStrictLegacy.restoreWith
#print axioms NexoStrictLegacy.restoreJob100
