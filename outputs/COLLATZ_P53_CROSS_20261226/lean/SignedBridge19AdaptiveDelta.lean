import SignedBridge19Delta
import ShadowBurdaDyadicSignedBridge19AdaptiveFamilies
import ShadowBurdaDyadicSignedBridge19AdaptiveDistinct

namespace SignedBridge19AdaptiveDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)
set_option maxRecDepth 8192

def Added := ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.Guard
def Updated (i : Nat) := SignedBridge19Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem certificate (i : Nat) (hit : Added i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧
    ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ ¬ShadowBurdaDyadicEvenNet.Guard i ∧ ¬ShadowBurdaDyadicOddNet.Guard i ∧
    ¬ShadowBurdaDyadicOddOneNet.Guard i ∧ ¬ShadowBurdaDyadicSingleOddNet.Guard i ∧
    ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard i ∧
    ¬ShadowBurdaDyadicMultiOddNetV2.Guard i ∧ ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard i ∧
    ¬ShadowBurdaDyadicTripleOddNet.Guard i ∧ ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard i ∧
    ¬ShadowBurdaDyadicQuadOddNet.Guard i ∧ ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard i ∧
    ¬ShadowBurdaDyadicGapNet.Guard i ∧ ¬ShadowBurdaDyadicGapEvenNet.Guard i ∧
    ¬ShadowBurdaDyadicGapMeetNet.Guard i ∧ ¬ShadowBurdaDyadicInverseNet.Guard i ∧
    ¬ShadowBurdaDyadicInverseWholeNetV2.Guard i ∧
    ¬ShadowBurdaDyadicEvenReturnNet.Guard i ∧ ¬ShadowBurdaDyadicMod1NetV2.Guard i ∧
    ¬ShadowBurdaDyadicMod3Net.Guard i ∧ ¬ShadowBurdaDyadicMod16ThreeNet.Guard i ∧
    ¬ShadowBurdaDyadicSignedBridge19Net.Guard i :=
  ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.net i hit

theorem fresh (i : Nat) (g : Added i) : LiveNow i ∧ ¬SignedBridge19Delta.Updated i := by
  obtain ⟨live,old,p1037,p1663,p471,p1175,offBank,offOdd,offEven,noDirect,noCheap,noLow,
    noDirectLow,noDyadic,noEven,noOdd,noOne,noSingle,noEvenEnd,noMulti,noNegative,noTriple,noTripleNegative,noQuad,noQuadNegative,noGap,noGapEven,noGapMeet,noInverse,noWhole,noEvenReturn,noMod1,noMod3,noMod16,noSigned⟩ := certificate i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion) | q4Even) | prevMulti) | q8Triple) | quad) | q16) | gap) | meet) | q32) | q64) | inverse) | prior) | evenMod1) | mod3Mod16) | signed)
  · exact old h
  · obtain ⟨t, rfl⟩ := original1037
    exact p1037 (by omega)
  · obtain ⟨t, rfl⟩ := original471
    exact p471 (by unfold Forward471Delta.a; omega)
  · rcases dyadic with ⟨v, _, _, rfl⟩ | ⟨v, _, rfl⟩
    · exact p1037 (by omega)
    · exact p1663 (by omega)
  · rcases complement with ⟨v, _, _, rfl⟩ | ⟨v, _, _, rfl⟩
    · exact p1037 (by omega)
    · exact p1663 (by omega)
  · obtain ⟨v, _, _, _, rfl⟩ := wide471
    exact p471 (by unfold ForwardDyadic471Delta.a; omega)
  · obtain ⟨u, _, eq⟩ := three
    exact off u eq
  · obtain ⟨u, _, eq⟩ := neighbor
    exact off u eq
  · obtain ⟨t, _, eq⟩ := t24
    exact off _ eq
  · obtain ⟨v, _, eq⟩ := v146
    exact off _ eq
  · exact off 19 point
  · obtain ⟨v, _, eq⟩ := v80
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := selector
    exact off _ eq
  · exact offBank bank
  · obtain ⟨w, _, eq⟩ := adaptive
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := minus
    exact off _ eq
  · exact offOdd adjacent
  · obtain ⟨k, _, _, eq⟩ := inverseNine
    exact off _ eq
  · exact offEven even
  · obtain ⟨t, eq⟩ := h8
    exact off _ eq

  · exact noDirect rational
  · obtain ⟨h3,h54,e,em,t,q,u,z,r,hq,E,R⟩ := historical.1
    exact noCheap ⟨h3,h54,e,em,t,q,u,z,r,by omega,E,R⟩
  · exact noCheap cheap.1
  · exact noLow low.1
  · obtain ⟨k, _, _, _, _, _, eq⟩ := high
    exact off _ eq

  · obtain ⟨k,_,eq⟩ := table
    exact off _ eq
  · obtain ⟨k,_,eq⟩ := reverse
    exact off _ eq
  · obtain ⟨k,_,_,_,eq⟩ := prevEven
    exact off _ eq
  · obtain ⟨n,eq⟩ := odd1
    exact off _ eq

  · exact noDirectLow directLow

  · rcases union with ⟨k,_,eq⟩ | dyadic
    · exact off _ eq
    · exact noDyadic dyadic
  · exact prevDyadic.elim noEven noOdd

  · rcases mergeUnion with ⟨k,_,eq⟩ | oddOne | singleOdd
    · exact off _ eq
    · exact noOne oddOne
    · exact noSingle singleOdd

  · rcases q4Even with ⟨n,eq⟩ | evenEnd
    · exact off _ eq
    · exact noEvenEnd evenEnd
  · exact prevMulti.elim noMulti noNegative
  · rcases q8Triple with ⟨n,eq⟩ | triple
    · exact off _ eq
    · exact triple.elim noTriple noTripleNegative

  · exact quad.elim noQuad noQuadNegative
  · obtain ⟨n,eq⟩ := q16
    exact off _ eq

  · exact gap.elim noGap noGapEven

  · exact noGapMeet meet
  · obtain ⟨n,eq⟩ := q32
    exact off _ eq
  · obtain ⟨n,eq⟩ := q64
    exact off _ eq

  · exact noInverse inverse

  · rcases prior with whole | ⟨n,eq⟩
    · exact noWhole whole
    · exact off _ eq

  · exact evenMod1.elim noEvenReturn noMod1

  · exact mod3Mod16.elim noMod3 noMod16

  · exact noSigned signed

theorem paid (i : Nat) (g : Added i) (get : Rest28Triple.Get i) : Transfer i :=
  ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.pay i g get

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
  Added i

theorem preserve_all_cuts (i : Nat) :
    Updated i ↔ K16Rest28Q19LastThreeOneUnion.Candidate i ∨ Extension i := by
  simp only [Updated, Extension, or_assoc,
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
    rcases hit with a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20 | a21 | a22 | a23 | historical | cheap | low | extra0 | extra1 | extra2 | extra3 | extra4 | extra5 | extra6 | extra7 | extra8 | extra9 | extra10 | extra11 | extra12 | extra13 | extra14 | extra15 | extra16 | extra17 | extra18 | extra19 | extra20 | extra21 | signed | new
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
    · exact paid i new get
  · intro i live out
    exact rem i live (fun hit => out ((preserve_all_cuts i).mp hit))

theorem restore (rem : RemainingCandidateLocal) : SignedBridge19Delta.RemainingCandidateLocal :=
  SignedBridge19Delta.convergence_iff_remaining.mp
    (K17FirstTwo.convergence_iff_remaining.mpr (restore_local rem))

theorem after_active : SignedBridge19Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  SignedBridge19Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬SignedBridge19Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witness : ∃ i : Nat, Added i := by
  let row : ShadowBurdaDyadicAdjacent.Row := ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩
  have member : row ∈ ShadowBurdaDyadicAdjacent.entries := by
    simp [row, ShadowBurdaDyadicAdjacent.entries]
  obtain ⟨t,_,_,w,_,hit⟩ :=
    ShadowBurdaDyadicSignedBridge19AdaptiveFamilies.families row member 6 0 (Or.inl rfl)
  exact ⟨_, hit⟩
end SignedBridge19AdaptiveDelta
