import BurdaDirectLowDelta
import Nine1175Odd2Fresh
import ShadowBurdaDyadicAdjacentNet

namespace OddAllDyadicDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxRecDepth 8192

open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)
def origin (k : Nat) := index (8*w k)
def OddCut (i : Nat) := ∃ k : Nat, Nine1175OddAll.FreshOdd k ∧ i=origin k
def Added (i : Nat) := OddCut i ∨ ShadowBurdaDyadicAdjacentNet.Guard i
def Updated (i : Nat) := BurdaDirectLowDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem freshDyadic (i : Nat) (g : ShadowBurdaDyadicAdjacentNet.Guard i) :
    LiveNow i ∧ ¬BurdaDirectLowDelta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, noDirect, noCheap, noLow, noDirectLow, _⟩ := ShadowBurdaDyadicAdjacentNet.net i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro (((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow)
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

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem freshOdd (i : Nat) (added : OddCut i) : LiveNow i ∧ ¬BurdaDirectLowDelta.Updated i := by
  obtain ⟨k,⟨g,noNine,noFour,noOdd1⟩,rfl⟩ := added
  have noOdd : ¬∃ h b, 3*Nine1175Fast.q k+1=2*(1+4^h*b) := by
    obtain ⟨s,l,h,ls,eq,odd,derives⟩ := g
    rintro ⟨j,b,E⟩
    rw [eq] at E
    omega
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh k noFour
  have p : origin k % 2048 = 1175 := Forward1175ThreeDelta.phase _
  refine ⟨live, ?_⟩
  rintro (((((((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow)
  · exact prior old
  · obtain ⟨l,hit,_,same⟩ := nine
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    rcases hit with zero | hit
    · obtain ⟨s,_,_,_,e,odd,_⟩ := g
      rw [zero] at e
      unfold Nine1175Fast.q q at e
      omega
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
    exact Nine1175OddAll.notEven k g hit
  · obtain ⟨n,same⟩ := odd1
    exact noOdd1 n (k_eq same)
  · exact (ShadowBurdaDirectLowV2.net _ directLow).2.2.2.2.2.1 p

theorem disjoint (i : Nat) (odd : OddCut i) (dyadic : ShadowBurdaDyadicAdjacentNet.Guard i) : False := by
  obtain ⟨k,_,rfl⟩ := odd
  exact (ShadowBurdaDyadicAdjacentNet.net _ dyadic).2.2.2.2.2.1 (Forward1175ThreeDelta.phase _)

theorem fresh (i : Nat) (hit : Added i) : LiveNow i ∧ ¬BurdaDirectLowDelta.Updated i :=
  hit.elim (freshOdd i) (freshDyadic i)

theorem paid (i : Nat) (hit : Added i) : Transfer i := by
  rcases hit with ⟨k,g,rfl⟩ | dyadic
  · exact Nine1175OddAll.payFresh k g
  · exact (ShadowBurdaDyadicAdjacentNet.net i dyadic).2.2.2.2.2.2.2.2.2.2.2.2.2

theorem restore (rem : RemainingCandidateLocal) : BurdaDirectLowDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : BurdaDirectLowDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  BurdaDirectLowDelta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬BurdaDirectLowDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witnessOdd : OddCut (origin 10382790) :=
  ⟨10382790,(Nine1175OddAll.sampleAll 0).2.2,rfl⟩

theorem witnessDyadic : ShadowBurdaDyadicAdjacentNet.Guard 3163 := by
  let r : ShadowBurdaDyadicAdjacent.Row := ⟨1,⟨⟨1115,2048⟩,⟨3574,6561⟩,false⟩⟩
  have rm : r ∈ ShadowBurdaDyadicAdjacent.entries := by
    simp [r,ShadowBurdaDyadicAdjacent.entries]
  refine ⟨by decide,by decide,r,rm,1,2534,0,2535,?_,?_,?_,by decide,by decide⟩
  · change 3163=1115+2048*1
    omega
  · change 3574+6561*1+1=2^1*(2*2534)
    decide
  · decide
end OddAllDyadicDelta
