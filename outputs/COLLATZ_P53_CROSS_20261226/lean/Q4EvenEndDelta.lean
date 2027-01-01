import MergeDyadicDelta
import Nine1175Q4Fresh
import ShadowBurdaDyadicSingleOddEvenEndAllV3

namespace Q4EvenEndDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)
set_option maxRecDepth 8192

def origin (k : Nat) := index (8*w k)
def Q4Cut (i : Nat) := ∃ n : Nat, i=origin (Nine1175Q4Port.k n)
def Added (i : Nat) := Q4Cut i ∨ ShadowBurdaDyadicSingleOddEvenEndNet.Guard i
def Updated (i : Nat) := MergeDyadicDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem freshEvenEnd (i : Nat) (g : ShadowBurdaDyadicSingleOddEvenEndNet.Guard i) :
    LiveNow i ∧ ¬MergeDyadicDelta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, noDirect, noCheap,
    noLow, noDirectLow, noDyadic, noEven, noOdd, noOne, noSingle, _⟩ :=
    ShadowBurdaDyadicSingleOddEvenEndNet.net i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion)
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

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem freshQ4 (i : Nat) (added : Q4Cut i) : LiveNow i ∧ ¬MergeDyadicDelta.Updated i := by
  obtain ⟨n,rfl⟩ := added
  let k := Nine1175Q4Port.k n
  obtain ⟨_,noNine,noFour,noQ2,noOdd,noPoint⟩ := Nine1175Q4Port.sampleAll n
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh k noFour
  have p : origin k % 2048 = 1175 := Forward1175ThreeDelta.phase _
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion)
  · exact prior old
  · obtain ⟨l,hit,_,same⟩ := nine
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    rcases hit with zero | hit
    · exact noPoint (by change w k=6; rw [zero]; rfl)
    · exact noNine hit
  · exact (ShadowBurdaAdjacentEvenV2.net _ even).2.2.2.2.2.1 p
  · obtain ⟨t,same⟩ := h8
    have kl := k_eq same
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
    have kg := Nine1175Q4Port.kResidue n
    change Nine1175Q4Port.k n = Nine1175Odd1.k m at kl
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

theorem disjoint (i : Nat) (q4 : Q4Cut i)
    (evenEnd : ShadowBurdaDyadicSingleOddEvenEndNet.Guard i) : False := by
  obtain ⟨n,rfl⟩ := q4
  exact (ShadowBurdaDyadicSingleOddEvenEndNet.net _ evenEnd).2.2.2.2.2.1 (Forward1175ThreeDelta.phase _)

theorem fresh (i : Nat) (hit : Added i) : LiveNow i ∧ ¬MergeDyadicDelta.Updated i :=
  hit.elim (freshQ4 i) (freshEvenEnd i)

theorem paid (i : Nat) (hit : Added i) : Transfer i := by
  rcases hit with ⟨n,rfl⟩ | g
  · exact (Nine1175Q4Port.sampleAll n).1
  · exact (ShadowBurdaDyadicSingleOddEvenEndNet.net i g).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem restore (rem : RemainingCandidateLocal) : MergeDyadicDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : MergeDyadicDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  MergeDyadicDelta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬MergeDyadicDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witnessQ4 : Q4Cut (origin 147844) := ⟨0,rfl⟩
theorem witnessEvenEnd : ShadowBurdaDyadicSingleOddEvenEndNet.Guard 432235 :=
  ShadowBurdaDyadicSingleOddEvenEndAllV3.witnessOdd
end Q4EvenEndDelta
