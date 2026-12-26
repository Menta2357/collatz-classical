import DyadicInverseDelta
import ShadowBurdaDyadicInverseWholeNetFamilies
import Nine1175Q128Gap3

namespace WholeQ128Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)
set_option maxRecDepth 8192

def WholeCut := ShadowBurdaDyadicInverseWholeNetV2.Guard
def Q128Cut (i : Nat) := ∃ n : Nat, i = Q8TripleDelta.origin (Nine1175Q128Gap3.k n)
def Added (i : Nat) := WholeCut i ∨ Q128Cut i
def Updated (i : Nat) := DyadicInverseDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem certificate (i : Nat) (hit : WholeCut i) :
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
    ¬ShadowBurdaDyadicGapMeetNet.Guard i ∧ ¬ShadowBurdaDyadicInverseNet.Guard i ∧ Transfer i :=
  ShadowBurdaDyadicInverseWholeNetV2.net i hit

theorem freshWhole (i : Nat) (g : WholeCut i) : LiveNow i ∧ ¬DyadicInverseDelta.Updated i := by
  obtain ⟨live,old,p1037,p1663,p471,p1175,offBank,offOdd,offEven,noDirect,noCheap,noLow,
    noDirectLow,noDyadic,noEven,noOdd,noOne,noSingle,noEvenEnd,noMulti,noNegative,noTriple,noTripleNegative,noQuad,noQuadNegative,noGap,noGapEven,noGapMeet,noInverse,_⟩ := certificate i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion) | q4Even) | prevMulti) | q8Triple) | quad) | q16) | gap) | meet) | q32) | q64) | inverse)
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

def origin := Q8TripleDelta.origin

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin Q8TripleDelta.origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem freshQ128 (i : Nat) (added : Q128Cut i) : LiveNow i ∧ ¬DyadicInverseDelta.Updated i := by
  obtain ⟨n,rfl⟩ := added
  let k := Nine1175Q128Gap3.k n
  have noNine := Nine1175Q128Gap3.outsideNine16 n
  have noFour := Nine1175Q128Gap3.outsideFour16 n
  have phaseQ : Nine1175Fast.q k % 256 = 128 := Nine1175Q128Gap3.qPhase n
  have noQ2 : ¬ (∃ v, Nine1175Fast.q k = 2*v ∧ v%2=1) := by
    rintro ⟨v, eq, odd⟩
    omega
  have noOdd (g : ∃ h b, 3*Nine1175Fast.q k+1=2*(1+4^h*b)) : False := by
    obtain ⟨h,b,eq⟩ := g
    have even : Nine1175Fast.q k%2=0 := by omega
    omega
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh k noFour
  have p : origin k % 2048 = 1175 := Forward1175ThreeDelta.phase _
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion) | q4Even) | multiOdd) | q8Triple) | quad) | q16) | gap) | meet) | q32) | q64) | inverse)
  · exact prior old
  · obtain ⟨l,hit,_,same⟩ := nine
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    rcases hit with zero | hit
    · exact (by dsimp [k,Nine1175Q128Gap3.k] at zero; omega)
    · exact noNine hit
  · exact (ShadowBurdaAdjacentEvenV2.net _ even).2.2.2.2.2.1 p
  · obtain ⟨t,same⟩ := h8
    have kl : k = Nine1175H8.k t := k_eq same
    exact noOdd ⟨8,Nine1175H8.b t,by rw [kl]; exact Nine1175H8.equation t⟩
  · exact (ShadowBurdaRational13NetV2.net _ rat).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13HistoricalNet.net _ hist.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13CheapNet.net _ cheap.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13LowNetV2.net _ low.1).2.2.2.2.2.1 p
  · obtain ⟨l,j,c,hj,E,P,same⟩ := high
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    exact noOdd ⟨j,c,E⟩
  · obtain ⟨l,hit,same⟩ := table
    have kl := k_eq same
    subst l
    obtain ⟨h,b,_,eq,_⟩ := hit
    exact noOdd ⟨h,b,eq⟩
  · obtain ⟨l,hit,same⟩ := reverse
    have kl := k_eq same
    subst l
    obtain ⟨h,b,_,_,_,_,_,_,eq,_,_,_⟩ := hit
    exact noOdd ⟨h,b,eq⟩

  · obtain ⟨l,hit,_,_,same⟩ := prevEven
    have kl := k_eq same
    subst l
    obtain ⟨v,_,eq,odd,_⟩ := hit
    exact noQ2 ⟨v,eq,odd⟩
  · obtain ⟨m,same⟩ := odd1
    have kl := k_eq same
    have ng := Nine1175Odd1.kResidue m
    have kg := Nine1175Q128Gap3.kResidue n
    change Nine1175Q128Gap3.k n = Nine1175Odd1.k m at kl
    omega
  · exact (ShadowBurdaDirectLowV2.net _ directLow).2.2.2.2.2.1 p

  · rcases union with ⟨l,hit,same⟩ | dyadic
    · have kl := k_eq same
      subst l
      obtain ⟨v,_,_,_,eq,odd,_⟩ := hit.1
      exact noQ2 ⟨v,eq,odd⟩
    · exact (ShadowBurdaDyadicAdjacentNet.net _ dyadic).2.2.2.2.2.1 p
  · rcases prevDyadic with even | odd
    · exact (ShadowBurdaDyadicEvenNet.net _ even).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicOddNet.net _ odd).2.2.2.2.2.1 p

  · rcases mergeUnion with ⟨l,hit,same⟩ | one | single
    · have kl := k_eq same
      subst l
      obtain ⟨v,_,eq,odd,_⟩ := hit.1
      exact noQ2 ⟨v,eq,odd⟩
    · exact (ShadowBurdaDyadicOddOneNet.net _ one).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicSingleOddNet.net _ single).2.2.2.2.2.1 p

  · rcases q4Even with ⟨m,same⟩ | evenEnd
    · have kl : k=Nine1175Q4Port.k m := k_eq same
      have mR := Nine1175Q4Port.kResidue m
      have nR := Nine1175Q128Gap3.kResidue n
      change Nine1175Q128Gap3.k n = Nine1175Q4Port.k m at kl
      omega
    · exact (ShadowBurdaDyadicSingleOddEvenEndNet.net _ evenEnd).2.2.2.2.2.1 p
  · rcases multiOdd with positive | negative
    · exact (ShadowBurdaDyadicMultiOddNetV2.net _ positive).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicMultiOddNegativeNet.net _ negative).2.2.2.2.2.1 p

  · rcases q8Triple with ⟨m,same⟩ | triple
    · have kl := k_eq same
      have mR := Nine1175Q8H3.kResidue m
      have nR := Nine1175Q128Gap3.kResidue n
      change Nine1175Q128Gap3.k n = Nine1175Q8H3.k m at kl
      omega
    · rcases triple with positive | negative
      · exact (ShadowBurdaDyadicTripleOddNet.net _ positive).2.2.2.2.2.1 p
      · exact (ShadowBurdaDyadicTripleOddNegativeNet.net _ negative).2.2.2.2.2.1 p
  · rcases quad with positive | negative
    · exact (ShadowBurdaDyadicQuadOddNet.net _ positive).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicQuadOddNegativeNetV4.netOld _ negative).2.2.2.2.2.1 p

  · obtain ⟨m,same⟩ := q16
    have kl := k_eq same
    have mR := Nine1175Q16Edge.kResidue m
    have nR := Nine1175Q128Gap3.kResidue n
    change Nine1175Q128Gap3.k n = Nine1175Q16Edge.k m at kl
    omega
  · rcases gap with odd | even
    · exact (ShadowBurdaDyadicGapNet.net _ odd).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicGapEvenNet.net _ even).2.2.2.2.2.1 p
  · exact (ShadowBurdaDyadicGapMeetNet.net _ meet).2.2.2.2.2.1 p

  · obtain ⟨m,same⟩ := q32
    have kl := k_eq same
    have mR := Nine1175Q32Gap4.qPhase m
    change Nine1175Q128Gap3.k n = Nine1175Q32Gap4.k m at kl
    change Nine1175Fast.q (Nine1175Q128Gap3.k n) % 256 = 128 at phaseQ
    rw [← kl] at mR
    omega

  · obtain ⟨m,same⟩ := q64
    have kl := k_eq same
    have mR := Nine1175Q64Gap4.qPhase m
    change Nine1175Q128Gap3.k n = Nine1175Q64Gap4.k m at kl
    change Nine1175Fast.q (Nine1175Q128Gap3.k n) % 256 = 128 at phaseQ
    rw [← kl] at mR
    omega
  · exact (ShadowBurdaDyadicInverseNet.net _ inverse).2.2.2.2.2.1 p

theorem disjoint (i : Nat) (whole : WholeCut i) (q128 : Q128Cut i) : False := by
  obtain ⟨n,rfl⟩ := q128
  exact (certificate _ whole).2.2.2.2.2.1 (Forward1175ThreeDelta.phase _)

theorem fresh (i : Nat) (g : Added i) : LiveNow i ∧ ¬DyadicInverseDelta.Updated i :=
  g.elim (freshWhole i) (freshQ128 i)

theorem paid (i : Nat) (g : Added i) : Transfer i := by
  rcases g with whole | ⟨n,rfl⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pay⟩ := certificate i whole
    exact pay
  · exact Nine1175Q128Gap3.samplePay n

theorem restore (rem : RemainingCandidateLocal) : DyadicInverseDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : DyadicInverseDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  DyadicInverseDelta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬DyadicInverseDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witnessWhole : Added 28375751278957 :=
  .inl ShadowBurdaDyadicInverseWholeNetV2.witness

theorem witnessQ128 : Added (origin 3982143606432) := .inr ⟨0,rfl⟩
end WholeQ128Delta
