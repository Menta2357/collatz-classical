import Job99WholeEvenRest28Delta1021
import NexoPhase1021Gap6Direct
import NexoPhase1021Gap6Fresh99
namespace Job100Phase1021Gap6Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def origin (g : NexoPhase1021Gap6Direct.Row) (v : Nat) := (NexoPhase1021Gap6Direct.O g).at v
def Support (i : Nat) := ∃ g, g∈NexoPhase1021Gap6Direct.bank ∧ ∃ v, i=origin g v
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job99WholeEvenRest28Delta1021.Updated i
def Updated (i : Nat) := Job99WholeEvenRest28Delta1021.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem paid (i : Nat) (hit : Added i) (_get : Rest28Triple.Get i) : Transfer i := by
  obtain ⟨g,hg,v,rfl⟩:=hit.1
  exact NexoPhase1021Gap6Direct.paid g hg v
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
  Added i

theorem preserve_all_cuts (i : Nat) :
    Updated i ↔ K16Rest28Q19LastThreeOneUnion.Candidate i ∨ Extension i := by
  simp only [Updated, Extension, or_assoc, Job99WholeEvenRest28Delta1021.Updated, Job98WholeOddRest28Delta1021.Updated, Job97UniformIx2TripleDelta1021.Updated, Job96PaletteGuardedIx2Delta1021.Updated, Job95PaletteHistory63Delta1021.Updated, Job94PaletteChainDelta1021.Updated, Job93Shared29BankDelta1021.Updated, Job92Shared14BankDelta1021.Updated, Job91OddRest28W23Delta1021.Updated, Job90OddRest28Anchor33Delta1021.Updated, Job89AnchorX50Inv3MaxDelta1021.Updated, Job88Early75MaxDelta1021.Updated, Job87EarlyAnchor75Delta1021.Updated, Job86V83FiveDelta1021.Updated, Job85V82SevenDelta1021.Updated, Job84V81ReverseDelta1021.Updated, Job83V80MinusDelta1021.Updated, Job82V79HeightDelta1021.Updated, Job81V78GapTwoDelta1021.Updated, Job80V77UnionDelta1021.Updated, Job79V76WideDelta1021.Updated, Job78V75DirectDelta1021.Updated, Job77V73DirectDelta1021.Updated, Job76RedV52Delta1021.Updated, Job75RedV51Delta1021.Updated, Job74RedV50Delta1021.Updated, Job73RedV49Delta1021.Updated, Job72RedV48Delta1021.Updated, Job71RedV47JointDelta1021.Updated, Job70RedV47Delta1021.Updated, Job69RedRecutDelta1021.Updated, Job68RedV45Delta1021.Updated, Job67RationalHeightDelta.Updated, Job66RedV44Delta1021.Updated, Job65H9RationalDelta.Updated, Job64RedV43Delta1021.Updated, Job63ThreeEvenOddDelta1021.Updated, Job62ThreeEvenDelta1021.Updated, Job61RedV41Delta1021.Updated, Job60ExtraEvenDelta1021.Updated, Job59Run2Delta1021.Updated, Job58Gap8Delta1021.Updated, Job57Gap14Delta1021.Updated, Job56Gap47Delta1021.Updated, Job55Gap54Delta1021.Updated, Job54Offset17Delta1021.Updated, Job53T45Delta1021.Updated, Job51AllDelta.Updated, Job50ExceptTwoDelta.Updated, Job49CommonHistoricDelta.Updated, Job48CommonDeepDelta.Updated, Job47Common75Delta.Updated, Job46Red19Delta.Updated, Job45CommonLow167Delta.Updated, Job44Low43Delta.Updated, Job43MixedEven167Delta.Updated, Job42HighShadow167H9Delta.Updated, Job41HighShadow9Delta.Updated, Job40HighShadow13Delta.Updated, Job39HighShadowDelta.Updated, Job38Positive2Delta.Updated, Job37CrossCycleChain229Delta.Updated, Job34to36CrossCycleDelta.Updated, Job33Charge20EndpointsDelta.Updated, Job32Shadow17BridgeDelta.Updated, Job31R39ShadowSourceDelta.Updated, Job30R39TerminalBankDelta.Updated, Job29R39AdjacentDelta.Updated, Job28AstraBankDelta.Updated, Job27Wide64Delta.Updated, Job26Gap6OddInverseDelta.Updated, Job25Chain83Delta.Updated, Job24Gap6DirectDelta.Updated, Job22Wide198Delta.Updated, Job21Wide145Delta.Updated, Job20H200Delta.Updated, Independent469Delta.Updated,
    CommonCore238Delta.Updated,
    Refined201240Delta.Updated,
    Signature340Delta.Updated,
    Bank108Delta.Updated,
    Holdout81Delta.Updated,
    CrossInverseR5FullDelta.Updated,
    CrossInverseR1R5Delta.Updated,
    CrossInverseV8Delta.Updated,
    CrossInverse31Delta.Updated,
    SignedUniversalDelta.Updated, FacundoGapZeroDelta.Updated, SignedBridge19AdaptiveDelta.Updated,
    SignedBridge19Delta.Updated,
    Mod3Mod16Delta.Updated,
    EvenReturnMod1Delta.Updated,
    WholeQ128Delta.Updated,
    DyadicInverseDelta.Updated,
    Q64Gap4Delta.Updated,
    Q32Gap4Delta.Updated,
    GapMeetDelta.Updated,
    GapBothDelta.Updated,
    Q16EdgeDelta.Updated,
    QuadOddBothDelta.Updated,
    Q8TripleDelta.Updated,
    MultiOddBothDelta.Updated,
    Q4EvenEndDelta.Updated,
    MergeDyadicDelta.Updated,
    DyadicEvenOddDelta.Updated,
    OddAllDyadicDelta.Updated,
    BurdaDirectLowDelta.Updated,
    Nine1175Odd1Delta.Updated,
    Nine1175EvenDelta.Updated,
    Nine1175ReverseDelta.Updated,
    Nine1175TableDelta.Updated,
    Nine1175HighDelta.Updated,
    BurdaLow13Delta.Updated,
    LastEvenDelta.Updated,
    NexoR7Delta.Updated,
    RepairDelta.Updated,
    CompressionDelta.Updated,
    Forward1037Delta.Updated,
    Forward471Delta.Updated,
    ForwardDyadicDelta.Updated,
    ForwardDyadicComplementDelta.Updated,
    ForwardDyadic471Delta.Updated,
    Forward1175ThreeDelta.Updated,
    Forward1175NeighborDelta.Updated,
    Forward1175T24Delta.Updated,
    Forward1175V146Delta.Updated,
    Forward1175PointDelta.Updated,
    Forward1175V80Delta.Updated,
    Forward1175DifferenceFourSelectorDelta.Updated,
    BurdaThreeDelta.Updated,
    Forward1175DifferenceFourAdaptiveDelta.Updated,
    Forward1175DifferenceFourMinusDelta.Updated,
    BurdaAdjacentDelta.Updated,
    Forward1175InverseNineDelta.Updated,
    BurdaAdjacentEvenDelta.Updated,
    Nine1175H8Delta.Updated,
    BurdaRational13Delta.Updated, BurdaHistorical13Delta.Updated, BurdaCheap13Delta.Updated]

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply LastEvenDelta.restoreWith Extension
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
    · exact paid i new get
  · intro i live out
    exact rem i live (fun hit => out ((preserve_all_cuts i).mp hit))

theorem restore (rem : RemainingCandidateLocal) : Job99WholeEvenRest28Delta1021.RemainingCandidateLocal :=
  Job99WholeEvenRest28Delta1021.convergence_iff_remaining.mp
    (K17FirstTwo.convergence_iff_remaining.mpr (restore_local rem))

theorem after_active : Job99WholeEvenRest28Delta1021.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job99WholeEvenRest28Delta1021.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job99WholeEvenRest28Delta1021.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩

theorem witness : Added (origin ⟨29,7,7,7⟩ 1) := by
  refine ⟨⟨⟨29,7,7,7⟩,by decide +kernel,1,rfl⟩,?_⟩
  rw [show origin ⟨29,7,7,7⟩ 1 = NexoPhase1021Gap6Fresh99.i by decide +kernel]
  exact NexoPhase1021Gap6Fresh99.after99
#print axioms witness
#print axioms convergence_iff_remaining
#print axioms exact_delta_after_active
end Job100Phase1021Gap6Delta
