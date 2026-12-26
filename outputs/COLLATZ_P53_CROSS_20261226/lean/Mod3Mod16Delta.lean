import EvenReturnMod1Delta
import ShadowBurdaDyadicMod3NetFamilies
import ShadowBurdaDyadicMod16ThreeNetFamilies

namespace Mod3Mod16Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)
set_option maxRecDepth 8192

def Added (i : Nat) :=
  ShadowBurdaDyadicMod3Net.Guard i ∨ ShadowBurdaDyadicMod16ThreeNet.Guard i

def Updated (i : Nat) := EvenReturnMod1Delta.Updated i ∨ Added i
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
    ¬ShadowBurdaDyadicEvenReturnNet.Guard i ∧ ¬ShadowBurdaDyadicMod1NetV2.Guard i ∧ Transfer i := by
  rcases hit with mod3 | mod16
  · exact ShadowBurdaDyadicMod3Net.net i mod3
  · obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,_,pay⟩ := ShadowBurdaDyadicMod16ThreeNet.net i mod16
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,pay⟩

theorem disjoint (i : Nat) (mod3 : ShadowBurdaDyadicMod3Net.Guard i)
    (mod16 : ShadowBurdaDyadicMod16ThreeNet.Guard i) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := ShadowBurdaDyadicMod16ThreeNet.net i mod16
  exact out mod3

theorem fresh (i : Nat) (g : Added i) : LiveNow i ∧ ¬EvenReturnMod1Delta.Updated i := by
  obtain ⟨live,old,p1037,p1663,p471,p1175,offBank,offOdd,offEven,noDirect,noCheap,noLow,
    noDirectLow,noDyadic,noEven,noOdd,noOne,noSingle,noEvenEnd,noMulti,noNegative,noTriple,noTripleNegative,noQuad,noQuadNegative,noGap,noGapEven,noGapMeet,noInverse,noWhole,noEvenReturn,noMod1,_⟩ := certificate i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion) | q4Even) | prevMulti) | q8Triple) | quad) | q16) | gap) | meet) | q32) | q64) | inverse) | prior) | evenMod1)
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

theorem paid (i : Nat) (g : Added i) : Transfer i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pay⟩ := certificate i g
  exact pay

theorem restore (rem : RemainingCandidateLocal) : EvenReturnMod1Delta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : EvenReturnMod1Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  EvenReturnMod1Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬EvenReturnMod1Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witnessMod3 : Added 3987132781 := .inl ShadowBurdaDyadicMod3Net.witness
theorem witnessMod16 : Added 1948969718125 := .inr ShadowBurdaDyadicMod16ThreeNet.witness
end Mod3Mod16Delta
