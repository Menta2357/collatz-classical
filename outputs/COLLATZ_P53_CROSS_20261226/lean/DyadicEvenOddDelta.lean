import OddAllDyadicDelta
import ShadowBurdaDyadicOddNet

namespace DyadicEvenOddDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxRecDepth 8192

def Added (i : Nat) := ShadowBurdaDyadicEvenNet.Guard i ∨ ShadowBurdaDyadicOddNet.Guard i
def Updated (i : Nat) := OddAllDyadicDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem certificate (i : Nat) (hit : Added i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧
    ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧
    ¬ShadowBurdaRational13LowNetV2.Guard i ∧ ¬ShadowBurdaDirectLowV2.Guard i ∧
    ¬ShadowBurdaDyadicAdjacentNet.Guard i ∧ Transfer i := by
  rcases hit with even | odd
  · exact ShadowBurdaDyadicEvenNet.net i even
  · obtain ⟨live, old, a,b,c,d,three,adj,adjEven,rat,cheap,low,direct,initial,_,pay⟩ :=
      ShadowBurdaDyadicOddNet.net i odd
    exact ⟨live,old,a,b,c,d,three,adj,adjEven,rat,cheap,low,direct,initial,pay⟩

theorem disjoint (i : Nat) (even : ShadowBurdaDyadicEvenNet.Guard i)
    (odd : ShadowBurdaDyadicOddNet.Guard i) : False :=
  (ShadowBurdaDyadicOddNet.net i odd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 even

theorem fresh (i : Nat) (g : Added i) : LiveNow i ∧ ¬OddAllDyadicDelta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, noDirect, noCheap, noLow, noDirectLow, noDyadic, _⟩ :=
    certificate i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union)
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

theorem paid (i : Nat) (g : Added i) : Transfer i :=
  (certificate i g).2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem restore (rem : RemainingCandidateLocal) : OddAllDyadicDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : OddAllDyadicDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  OddAllDyadicDelta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬OddAllDyadicDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witnessEven : ShadowBurdaDyadicEvenNet.Guard 3517 := by
  let r : ShadowBurdaDyadicAdjacent.Row := ⟨1,⟨⟨1469,2048⟩,⟨4708,6561⟩,false⟩⟩
  let f : ShadowBurdaGroup1Minus1.PairRow := ⟨⟨769,2048⟩,11,⟨92,243⟩⟩
  have rm : r ∈ ShadowBurdaDyadicAdjacent.entries := by simp [r,ShadowBurdaDyadicAdjacent.entries]
  have fm : f ∈ ShadowBurdaAdjacentEvenV2.rows := by
    apply List.mem_filter.mpr
    exact ⟨by simp [f,ShadowBurdaGroup1Minus1.pairs], by decide⟩
  refine ⟨by decide,by decide,r,rm,1,0,2817,?_,?_,f,fm,1,?_⟩
  · change 3517=1469+2048*1
    omega
  · change 4708+6561*1+1=2^1*(1+2*(4^0*2817))
    omega
  · change 3^0*2817=769+2048*1
    omega

theorem witnessOdd : ShadowBurdaDyadicOddNet.Guard 3319 := by
  let r : ShadowBurdaDyadicAdjacent.Row := ⟨1,⟨⟨1271,2048⟩,⟨12223,19683⟩,false⟩⟩
  let raw : ShadowBurdaGroup1Minus4.PairRow := ⟨⟨378,512⟩,9,⟨182,243⟩⟩
  let f : ShadowBurdaGenericGroup.PairRow := ⟨raw.root,raw.k,raw.terminal⟩
  have rm : r ∈ ShadowBurdaDyadicAdjacent.entries := by simp [r,ShadowBurdaDyadicAdjacent.entries]
  have fm : f ∈ ShadowBurdaDyadicOddPort.rows := by
    change f ∈ ShadowBurdaGroup1Minus4.pairs.map (fun x => ⟨x.root,x.k,x.terminal⟩)
    exact List.mem_map.mpr ⟨raw,by simp [raw,ShadowBurdaGroup1Minus4.pairs],rfl⟩
  refine ⟨by decide,by decide,r,rm,1,7976,?_,?_,f,fm,46,?_⟩
  · change 3319=1271+2048*1
    omega
  · change 12223+19683*1+1=2^(1-1)*(4*7976+3)
    omega
  · change 3*7976+2=378+512*46
    omega
end DyadicEvenOddDelta
