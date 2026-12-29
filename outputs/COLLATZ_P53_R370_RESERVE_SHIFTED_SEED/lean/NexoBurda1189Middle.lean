import Independent469Delta
namespace NexoBurda1189Middle
open CentralBridge Phase85Unweighted
set_option maxHeartbeats 6000000
def Phase (i : Nat) := i%2048=1189
private theorem dyadicCheck (r : ShadowBurdaDyadicAdjacent.Row) (rm : r∈ShadowBurdaDyadicAdjacent.entries) (n i : Nat)
    (E : i=r.e.root.at n) : ¬Phase i := by
  have B : ShadowBurdaDyadicAdjacent.entries.all (fun r => decide (r.e.root.a≠1189))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B r rm)
  intro Q
  unfold Phase at Q
  rw [E,ShadowBurdaDyadicAdjacentNet.phase r rm n] at Q
  exact H Q
theorem no_ShadowBurdaDyadicAdjacentNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicAdjacentNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicEvenNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicEvenNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicOddOneNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicOddOneNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicSingleOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSingleOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicSingleOddEvenEndNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMultiOddNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMultiOddNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMultiOddNegativeNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicTripleOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicTripleOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicTripleOddNegativeNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicQuadOddNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicQuadOddNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicQuadOddNegativeNetV4 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicGapNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicGapNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicGapEvenNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicGapEvenNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicGapMeetNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicGapMeetNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicInverseNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicInverseNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicInverseWholeNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicInverseWholeNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicEvenReturnNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicEvenReturnNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMod1NetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMod1NetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMod3Net (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMod3Net.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicMod16ThreeNet (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicMod16ThreeNet.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_ShadowBurdaDyadicSignedBridge19AdaptiveNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_FacundoSignedRationalGapZeroNetV2 (i : Nat) (P : Phase i) : ¬FacundoSignedRationalGapZeroNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem no_SignedRationalUniversalDirectNetV2 (i : Nat) (P : Phase i) : ¬SignedRationalUniversalDirectNetV2.Guard i := by
  rintro ⟨_, _, r, rm, t, _, _, _, _, _, eq, _⟩
  exact dyadicCheck r rm t i eq P
theorem noSigned (i : Nat) (P : Phase i) : ¬ShadowBurdaDyadicSignedBridge19Net.Guard i := by
  rintro ⟨w,eq⟩
  unfold Phase at P
  rw [eq] at P
  simp only [ShadowBurdaDyadicSignedBridge19V2.root,Prog.at] at P
  omega
private theorem not1175 (i : Nat) (P : Phase i) : i%2048≠1175 := by unfold Phase at P; omega
private theorem offWide (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175ThreeDelta.a v) : False := by
  apply not1175 i P; rw [eq]; exact Forward1175ThreeDelta.phase v
private theorem off19 (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175ThreeDelta.a (19+256*v)) : False :=
  offWide i P _ eq
theorem off8 (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175V146Delta.index v) : False :=
  off19 i P (65536*v) eq
theorem beforeMiddle (i : Nat) (P : Phase i) (G : SignedUniversalDelta.Updated i) : BurdaDirectLowDelta.Updated i := by
  rcases G with ((((((((((((((((((((old|union)|prevDyadic)|mergeUnion)|q4Even)|multiOdd)|q8Triple)|quad)|q16)|gap)|meet)|q32)|q64)|inverse)|wholeQ128)|evenMod1)|mod3Mod16)|signed)|adaptiveSigned)|gapZero)|universal)
  · exact old
  · rcases union with ⟨k,_,eq⟩ | dyadic
    · exact False.elim (off8 i P _ eq)
    · exact False.elim (no_ShadowBurdaDyadicAdjacentNet i P dyadic)
  · rcases prevDyadic with even | odd
    · exact False.elim (no_ShadowBurdaDyadicEvenNet i P even)
    · exact False.elim (no_ShadowBurdaDyadicOddNet i P odd)
  · rcases mergeUnion with ⟨k,_,eq⟩ | one | single
    · exact False.elim (off8 i P _ eq)
    · exact False.elim (no_ShadowBurdaDyadicOddOneNet i P one)
    · exact False.elim (no_ShadowBurdaDyadicSingleOddNet i P single)
  · rcases q4Even with ⟨m,eq⟩ | evenEnd
    · exact False.elim (off8 i P _ eq)
    · exact False.elim (no_ShadowBurdaDyadicSingleOddEvenEndNet i P evenEnd)
  · rcases multiOdd with positive | negative
    · exact False.elim (no_ShadowBurdaDyadicMultiOddNetV2 i P positive)
    · exact False.elim (no_ShadowBurdaDyadicMultiOddNegativeNet i P negative)
  · rcases q8Triple with ⟨m,eq⟩ | triple
    · exact False.elim (off8 i P _ eq)
    · rcases triple with positive | negative
      · exact False.elim (no_ShadowBurdaDyadicTripleOddNet i P positive)
      · exact False.elim (no_ShadowBurdaDyadicTripleOddNegativeNet i P negative)
  · rcases quad with positive | negative
    · exact False.elim (no_ShadowBurdaDyadicQuadOddNet i P positive)
    · exact False.elim (no_ShadowBurdaDyadicQuadOddNegativeNetV4 i P negative)
  · obtain ⟨m,eq⟩ := q16
    exact False.elim (off8 i P _ eq)
  · rcases gap with odd | even
    · exact False.elim (no_ShadowBurdaDyadicGapNet i P odd)
    · exact False.elim (no_ShadowBurdaDyadicGapEvenNet i P even)
  · exact False.elim (no_ShadowBurdaDyadicGapMeetNet i P meet)
  · obtain ⟨m,eq⟩ := q32
    exact False.elim (off8 i P _ eq)
  · obtain ⟨m,eq⟩ := q64
    exact False.elim (off8 i P _ eq)
  · exact False.elim (no_ShadowBurdaDyadicInverseNet i P inverse)
  · rcases wholeQ128 with whole | ⟨m,eq⟩
    · exact False.elim (no_ShadowBurdaDyadicInverseWholeNetV2 i P whole)
    · exact False.elim (off8 i P _ eq)
  · rcases evenMod1 with even | mod1
    · exact False.elim (no_ShadowBurdaDyadicEvenReturnNet i P even)
    · exact False.elim (no_ShadowBurdaDyadicMod1NetV2 i P mod1)
  · rcases mod3Mod16 with mod3 | mod16
    · exact False.elim (no_ShadowBurdaDyadicMod3Net i P mod3)
    · exact False.elim (no_ShadowBurdaDyadicMod16ThreeNet i P mod16)
  · exact False.elim (noSigned i P signed)
  · exact False.elim (no_ShadowBurdaDyadicSignedBridge19AdaptiveNetV2 i P adaptiveSigned)
  · exact False.elim (no_FacundoSignedRationalGapZeroNetV2 i P gapZero)
  · exact False.elim (no_SignedRationalUniversalDirectNetV2 i P universal)
end NexoBurda1189Middle
#print axioms NexoBurda1189Middle.beforeMiddle
