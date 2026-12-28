import Independent469Delta
namespace MinYRecCommonMiddleFresh
open CentralBridge Phase85Unweighted
set_option maxHeartbeats 6000000
def Phase (i : Nat) := i%2048=167 ∨ i%2048=1021
private theorem dyadicCheck (r : ShadowBurdaDyadicAdjacent.Row) (rm : r∈ShadowBurdaDyadicAdjacent.entries) (n i : Nat)
    (E : i=r.e.root.at n) : ¬Phase i := by
  have B : ShadowBurdaDyadicAdjacent.entries.all (fun r => decide (r.e.root.a≠167 ∧ r.e.root.a≠1021))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B r rm)
  intro Q
  unfold Phase at Q
  rw [E,ShadowBurdaDyadicAdjacentNet.phase r rm n] at Q
  exact Q.elim H.1 H.2
private theorem rationalCheck (r : ShadowBurdaRational13.Row) (rm : r∈ShadowBurdaRational13.entries) (n i : Nat)
    (E : i=r.root.at n) : ¬Phase i := by
  have B : ShadowBurdaRational13.entries.all (fun r => decide (r.phase≠167 ∧ r.phase≠1021))=true := by decide +kernel
  have H := of_decide_eq_true (List.all_eq_true.mp B r rm)
  intro Q
  unfold Phase at Q
  rw [E,ShadowBurdaRational13NetV2.phase r rm n] at Q
  exact Q.elim H.1 H.2
private theorem adjacentCheck (e : ShadowBurdaGenericGroup.Entry) (em : e∈ShadowBurdaAdjacentAdaptiveV3.entries) (n i : Nat)
    (E : i=e.root.at n) : ¬Phase i := by
  have B : ShadowBurdaAdjacentAdaptiveV3.entries.all (fun e => decide (e.root.a<2048 ∧ e.root.d=2048 ∧ e.root.a≠167 ∧ e.root.a≠1021))=true := by decide +kernel
  obtain ⟨A,D,E1,E2⟩:=of_decide_eq_true (List.all_eq_true.mp B e em)
  intro Q; unfold Phase at Q
  rw [E] at Q
  simp only [Prog.at,D] at Q
  omega
theorem noThree (i : Nat) (P : Phase i) : ¬ShadowBurdaThreeBank.Guard i := by
  rintro ⟨_,_,b,bm,e,em,r,rm,w,eq⟩
  have B : ShadowBurdaThreeBank.banks.all (fun b => (ShadowBurdaThreeBank.safeEntries b).all
    (fun e => decide (e.root.a<2048 ∧ e.root.d=2048 ∧ e.root.a≠167 ∧ e.root.a≠1021)))=true := by decide +kernel
  obtain ⟨A,D,E1,E2⟩:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp B b bm) e em)
  unfold Phase at P
  rw [eq] at P
  simp only [ShadowBurdaGenericCheck.cylinder,Prog.at,D] at P
  omega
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
theorem no_ShadowBurdaRational13NetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaRational13NetV2.Guard i := by
  rintro ⟨_,_,r,rm,t,_,_,_,eq,_⟩
  exact rationalCheck r rm t i eq P
theorem no_ShadowBurdaRational13HistoricalNet (i : Nat) (P : Phase i) : ¬ShadowBurdaRational13HistoricalNet.Guard i := by
  rintro ⟨_,_,r,rm,t,_,_,_,eq,_⟩
  exact rationalCheck r rm t i eq P
theorem no_ShadowBurdaRational13CheapNet (i : Nat) (P : Phase i) : ¬ShadowBurdaRational13CheapNet.Guard i := by
  rintro ⟨_,_,r,rm,t,_,_,_,eq,_⟩
  exact rationalCheck r rm t i eq P
theorem no_ShadowBurdaRational13LowNetV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaRational13LowNetV2.Guard i := by
  rintro ⟨_,_,r,rm,t,_,_,_,eq,_⟩
  exact rationalCheck r rm t i eq P
theorem no_ShadowBurdaDirectLowV2 (i : Nat) (P : Phase i) : ¬ShadowBurdaDirectLowV2.Guard i := by
  rintro ⟨_,_,r,rm,t,_,_,_,eq,_⟩
  exact rationalCheck r rm t i eq P
theorem noAdj (i : Nat) (P : Phase i) : ¬ShadowBurdaAdjacentAdaptiveV3.Guard i := by
  rintro ⟨_,_,e,em,t,_,_,_,eq,_⟩
  exact adjacentCheck e em t i eq P
theorem noAdjEven (i : Nat) (P : Phase i) : ¬ShadowBurdaAdjacentEvenV2.Guard i := by
  rintro ⟨_,_,e,em,t,_,_,eq,_⟩
  exact adjacentCheck e em t i eq P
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
private theorem off8 (i : Nat) (P : Phase i) (v : Nat) (eq : i=Forward1175V146Delta.index v) : False :=
  off19 i P (65536*v) eq
private theorem beforeDyadic (i : Nat) (P : Phase i) (G : ForwardDyadic471Delta.Updated i) : CompressionDelta.Updated i := by
  rcases G with (((((old | original1037) | original471) | dyadic) | complement) | wide471)
  · exact old
  · obtain ⟨v,e⟩:=original1037
    unfold Phase at P; omega
  · obtain ⟨v,e⟩:=original471
    unfold Forward471Delta.a at e
    unfold Phase at P; omega
  · rcases dyadic with ⟨v, _, _, e⟩ | ⟨v, _, e⟩ <;> unfold Phase at P <;> omega
  · rcases complement with ⟨v, _, _, e⟩ | ⟨v, _, _, e⟩ <;> unfold Phase at P <;> omega
  · obtain ⟨v,_,_,_,e⟩:=wide471
    unfold ForwardDyadic471Delta.a at e
    unfold Phase at P; omega
theorem beforeMiddle (i : Nat) (P : Phase i) (G : SignedUniversalDelta.Updated i) :
    CompressionDelta.Updated i := by
  rcases G with (((((((((((((((((((((((((((((((((old|nine)|even)|h8)|rat)|hist)|cheap)|low)|high)|table)|reverse)|prevEven)|odd1)|directLow)|union)|prevDyadic)|mergeUnion)|q4Even)|multiOdd)|q8Triple)|quad)|q16)|gap)|meet)|q32)|q64)|inverse)|wholeQ128)|evenMod1)|mod3Mod16)|signed)|adaptiveSigned)|gapZero)|universal)
  · rcases old with ((((((((early | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent)
    · rcases early with ((before|three)|neighbor) | ⟨v,res,eq⟩
      · exact beforeDyadic i P before
      · obtain ⟨u,_,eq⟩ := three
        exact False.elim (offWide i P u eq)
      · obtain ⟨u,_,eq⟩ := neighbor
        exact False.elim (offWide i P u eq)
      · exact False.elim (off19 i P v eq)
    · obtain ⟨v,res,eq⟩ := v146
      exact False.elim (off8 i P v eq)
    · change i=Forward1175V146Delta.index 0 at point
      exact False.elim (off8 i P 0 point)
    · obtain ⟨v,res,eq⟩ := v80
      exact False.elim (off8 i P v eq)
    · obtain ⟨w,_,_,eq⟩ := selector
      exact False.elim (off8 i P _ eq)
    · exact False.elim (noThree i P bank)
    · obtain ⟨w,_,eq⟩ := adaptive
      exact False.elim (off8 i P _ eq)
    · obtain ⟨w,_,_,eq⟩ := minus
      exact False.elim (off8 i P _ eq)
    · exact False.elim (noAdj i P adjacent)
  · obtain ⟨k,_,_,eq⟩ := nine
    exact False.elim (off8 i P _ eq)
  · exact False.elim (noAdjEven i P even)
  · obtain ⟨t,eq⟩ := h8
    exact False.elim (off8 i P _ eq)
  · exact False.elim (no_ShadowBurdaRational13NetV2 i P rat)
  · exact False.elim (no_ShadowBurdaRational13HistoricalNet i P hist.1)
  · exact False.elim (no_ShadowBurdaRational13CheapNet i P cheap.1)
  · exact False.elim (no_ShadowBurdaRational13LowNetV2 i P low.1)
  · obtain ⟨k,h,b,hh,E,P0,eq⟩ := high
    exact False.elim (off8 i P _ eq)
  · obtain ⟨k,_,eq⟩ := table
    exact False.elim (off8 i P _ eq)
  · obtain ⟨k,_,eq⟩ := reverse
    exact False.elim (off8 i P _ eq)
  · obtain ⟨k,_,_,_,eq⟩ := prevEven
    exact False.elim (off8 i P _ eq)
  · obtain ⟨m,eq⟩ := odd1
    exact False.elim (off8 i P _ eq)
  · exact False.elim (no_ShadowBurdaDirectLowV2 i P directLow)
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
#print axioms beforeMiddle
end MinYRecCommonMiddleFresh
