import CrossInverseR1R5Delta
import CrossInverseR5TwoLeavesV2

namespace CrossInverseR5FullDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
set_option maxRecDepth 8192

def Support (i : Nat) := ∃ w : Nat, i = CrossInverseR5TwoLeavesV2.root.at w
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬CrossInverseR1R5Delta.Updated i
def Updated (i : Nat) := CrossInverseR1R5Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem index_eq {a b : Nat} (eq : index a = index b) : a = b := by
  unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at eq
  omega

theorem outsideAdaptive (h b : Nat)
    (eq : CrossInverseV8R5Adaptive.p 0 = 2^h*(b+1)-1)
    (guard : (3^h*(b+1)-1)%4=2) : False := by
  have E : 93809169112403862 = 2^h*(b+1) := by
    have pos := Nat.pow_pos (a := 2) (n := h) (by decide)
    simp only [CrossInverseV8R5Adaptive.p, Nat.mul_zero, Nat.add_zero] at eq
    have positive : 0 < 2^h*(b+1) := Nat.mul_pos pos (by omega)
    omega
  rcases h with _ | _ | h
  · simp only [Nat.pow_zero, Nat.one_mul] at E guard
    omega
  · simp only [Nat.pow_one] at E guard
    omega
  · rw [show h+1+1=h+2 by omega, Nat.pow_add] at E
    have four : (2^h * 2^2) * (b+1) = 4*(2^h*(b+1)) := by
      rw [show (2:Nat)^2=4 by decide, Nat.mul_comm (2^h) 4, Nat.mul_assoc]
    rw [four] at E
    omega

theorem fresh5 : LiveNow (index 5) ∧ ¬CrossInverseR1R5Delta.Updated (index 5) := by
  obtain ⟨live,earlier⟩ := Forward1175V146Delta.fresh 5
  have p : index 5 % 2048 = 1175 := Forward1175ThreeDelta.phase _
  have off8 (w : Nat) (eq : index 5 = index (8*w)) : False := by
    have same := index_eq eq
    omega
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion) | q4Even) | multiOdd) | q8Triple) | quad) | q16) | gap) | meet) | q32) | q64) | inverse) | wholeQ128) | evenMod1) | mod3Mod16) | signed) | adaptiveSigned) | gapZero) | universal) | cross31) | bankV8) | r15)
  · rcases old with ((((((((early | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent)
    · exact earlier early
    · obtain ⟨v,res,eq⟩ := v146
      have same := index_eq eq
      omega
    · change index 5 = index 0 at point
      have same := index_eq point
      omega
    · obtain ⟨v,res,eq⟩ := v80
      have same := index_eq eq
      omega
    · obtain ⟨w,_,_,eq⟩ := selector
      exact off8 w eq
    · exact (ShadowBurdaThreeBank.net _ bank).2.2.2.2.2.1 p
    · obtain ⟨w,_,eq⟩ := adaptive
      exact off8 w eq
    · obtain ⟨w,_,_,eq⟩ := minus
      exact off8 w eq
    · exact (ShadowBurdaAdjacentAdaptiveV3.net _ adjacent).2.2.2.2.2.1 p
  · obtain ⟨k,_,_,eq⟩ := nine
    exact off8 _ eq
  · exact (ShadowBurdaAdjacentEvenV2.net _ even).2.2.2.2.2.1 p
  · obtain ⟨t,eq⟩ := h8
    exact off8 _ eq
  · exact (ShadowBurdaRational13NetV2.net _ rat).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13HistoricalNet.net _ hist.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13CheapNet.net _ cheap.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13LowNetV2.net _ low.1).2.2.2.2.2.1 p
  · obtain ⟨k,h,b,hh,E,P,eq⟩ := high
    exact off8 _ eq
  · obtain ⟨k,_,eq⟩ := table
    exact off8 _ eq
  · obtain ⟨k,_,eq⟩ := reverse
    exact off8 _ eq
  · obtain ⟨k,_,_,_,eq⟩ := prevEven
    exact off8 _ eq
  · obtain ⟨m,eq⟩ := odd1
    exact off8 _ eq
  · exact (ShadowBurdaDirectLowV2.net _ directLow).2.2.2.2.2.1 p
  · rcases union with ⟨k,_,eq⟩ | dyadic
    · exact off8 _ eq
    · exact (ShadowBurdaDyadicAdjacentNet.net _ dyadic).2.2.2.2.2.1 p
  · rcases prevDyadic with even | odd
    · exact (ShadowBurdaDyadicEvenNet.net _ even).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicOddNet.net _ odd).2.2.2.2.2.1 p
  · rcases mergeUnion with ⟨k,_,eq⟩ | one | single
    · exact off8 _ eq
    · exact (ShadowBurdaDyadicOddOneNet.net _ one).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicSingleOddNet.net _ single).2.2.2.2.2.1 p
  · rcases q4Even with ⟨m,eq⟩ | evenEnd
    · exact off8 _ eq
    · exact (ShadowBurdaDyadicSingleOddEvenEndNet.net _ evenEnd).2.2.2.2.2.1 p
  · rcases multiOdd with positive | negative
    · exact (ShadowBurdaDyadicMultiOddNetV2.net _ positive).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicMultiOddNegativeNet.net _ negative).2.2.2.2.2.1 p
  · rcases q8Triple with ⟨m,eq⟩ | triple
    · exact off8 _ eq
    · rcases triple with positive | negative
      · exact (ShadowBurdaDyadicTripleOddNet.net _ positive).2.2.2.2.2.1 p
      · exact (ShadowBurdaDyadicTripleOddNegativeNet.net _ negative).2.2.2.2.2.1 p
  · rcases quad with positive | negative
    · exact (ShadowBurdaDyadicQuadOddNet.net _ positive).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicQuadOddNegativeNetV4.netOld _ negative).2.2.2.2.2.1 p
  · obtain ⟨m,eq⟩ := q16
    exact off8 _ eq
  · rcases gap with odd | even
    · exact (ShadowBurdaDyadicGapNet.net _ odd).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicGapEvenNet.net _ even).2.2.2.2.2.1 p
  · exact (ShadowBurdaDyadicGapMeetNet.net _ meet).2.2.2.2.2.1 p
  · obtain ⟨m,eq⟩ := q32
    exact off8 _ eq
  · obtain ⟨m,eq⟩ := q64
    exact off8 _ eq
  · exact (ShadowBurdaDyadicInverseNet.net _ inverse).2.2.2.2.2.1 p
  · rcases wholeQ128 with whole | ⟨m,eq⟩
    · exact (ShadowBurdaDyadicInverseWholeNetV2.net _ whole).2.2.2.2.2.1 p
    · exact off8 _ eq
  · rcases evenMod1 with even | mod1
    · exact (ShadowBurdaDyadicEvenReturnNet.net _ even).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicMod1NetV2.net _ mod1).2.2.2.2.2.1 p
  · rcases mod3Mod16 with mod3 | mod16
    · exact (ShadowBurdaDyadicMod3Net.net _ mod3).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicMod16ThreeNet.net _ mod16).2.2.2.2.2.1 p
  · exact (ShadowBurdaDyadicSignedBridge19Net.net _ signed).2.2.2.2.2.1 p
  · exact (ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.net _ adaptiveSigned).2.2.2.2.2.1 p
  · exact (FacundoSignedRationalGapZeroNetV2.net _ gapZero).2.2.2.2.2.1 p
  · exact (SignedRationalUniversalDirectNetV2.net _ universal).2.2.2.2.2.1 p
  · obtain ⟨⟨k,eq⟩,_,_⟩ := cross31
    rw [Nine1175CrossInverse31V3.rootEq] at eq
    exact off8 _ eq

  · rcases bankV8.1 with ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩
    · change 210357250680494914711 = DifferenceFourCrossInverse27V2.root.at w at eq
      simp only [DifferenceFourCrossInverse27V2.root, Phase85Unweighted.Prog.at] at eq
      omega
    · change 210357250680494914711 = CrossInverseV8R2V2.root.at w at eq
      simp only [CrossInverseV8R2V2.root, Phase85Unweighted.Prog.at] at eq
      omega
    · change 210357250680494914711 = CrossInverseV8R3V2.root.at w at eq
      simp only [CrossInverseV8R3V2.root, Phase85Unweighted.Prog.at] at eq
      omega
    · change 210357250680494914711 = CrossInverseV8R4V2.root.at w at eq
      simp only [CrossInverseV8R4V2.root, Phase85Unweighted.Prog.at] at eq
      omega
    · change 210357250680494914711 = CrossInverseV8R6V2.root.at w at eq
      simp only [CrossInverseV8R6V2.root, Phase85Unweighted.Prog.at] at eq
      omega
    · change 210357250680494914711 = CrossInverseV8R7V2.root.at w at eq
      simp only [CrossInverseV8R7V2.root, Phase85Unweighted.Prog.at] at eq
      omega

  · rcases r15.1 with ⟨w,eq⟩ | ⟨w,h,b,E,G,eq⟩
    · change 210357250680494914711 = CrossInverseV8R1Final.root.at w at eq
      simp only [CrossInverseV8R1Final.root, Phase85Unweighted.Prog.at] at eq
      omega
    · rw [CrossInverseR1R5Delta.r5_target] at eq
      change 210357250680494914711 = 210357250680494914711 + 336571521970697404416*w at eq
      have zero : w = 0 := by omega
      subst w
      exact outsideAdaptive h b E G

theorem paid (i : Nat) (hit : Added i) (get : Rest28Triple.Get i) : Transfer i := by
  obtain ⟨⟨w,rfl⟩,_,_⟩ := hit
  exact CrossInverseR5TwoLeavesV2.pay w get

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
  Added i

theorem preserve_all_cuts (i : Nat) :
    Updated i ↔ K16Rest28Q19LastThreeOneUnion.Candidate i ∨ Extension i := by
  simp only [Updated, Extension, or_assoc,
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
    rcases hit with a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20 | a21 | a22 | a23 | historical | cheap | low | extra0 | extra1 | extra2 | extra3 | extra4 | extra5 | extra6 | extra7 | extra8 | extra9 | extra10 | extra11 | extra12 | extra13 | extra14 | extra15 | extra16 | extra17 | extra18 | extra19 | extra20 | extra21 | signed | adaptive | gapZero | universal | cross31 | bankV8 | r15 | new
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
    · exact paid i new get
  · intro i live out
    exact rem i live (fun hit => out ((preserve_all_cuts i).mp hit))

theorem restore (rem : RemainingCandidateLocal) : CrossInverseR1R5Delta.RemainingCandidateLocal :=
  CrossInverseR1R5Delta.convergence_iff_remaining.mp
    (K17FirstTwo.convergence_iff_remaining.mpr (restore_local rem))

theorem after_active : CrossInverseR1R5Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  CrossInverseR1R5Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬CrossInverseR1R5Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩

theorem witness : Added 210357250680494914711 := by
  exact ⟨⟨0,rfl⟩, fresh5⟩
end CrossInverseR5FullDelta
