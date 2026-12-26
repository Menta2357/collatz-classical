import Q32Gap4Delta
import Nine1175Q64Gap4

namespace Q64Gap4Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)
set_option maxRecDepth 8192

def origin := Q8TripleDelta.origin
def Added (i : Nat) := ∃ n : Nat, i = origin (Nine1175Q64Gap4.k n)
def Updated (i : Nat) := Q32Gap4Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin Q8TripleDelta.origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬Q32Gap4Delta.Updated i := by
  obtain ⟨n,rfl⟩ := added
  let k := Nine1175Q64Gap4.k n
  have noNine := Nine1175Q64Gap4.outsideNine16 n
  have noFour := Nine1175Q64Gap4.outsideFour16 n
  have phaseQ : Nine1175Fast.q k % 128 = 64 := Nine1175Q64Gap4.qPhase n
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
  rintro ((((((((((((((((((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1) | directLow) | union) | prevDyadic) | mergeUnion) | q4Even) | multiOdd) | q8Triple) | quad) | q16) | gap) | meet) | q32)
  · exact prior old
  · obtain ⟨l,hit,_,same⟩ := nine
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    rcases hit with zero | hit
    · exact (by dsimp [k,Nine1175Q64Gap4.k] at zero; omega)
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
    have kg := Nine1175Q64Gap4.kResidue n
    change Nine1175Q64Gap4.k n = Nine1175Odd1.k m at kl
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
      have nR := Nine1175Q64Gap4.kResidue n
      change Nine1175Q64Gap4.k n = Nine1175Q4Port.k m at kl
      omega
    · exact (ShadowBurdaDyadicSingleOddEvenEndNet.net _ evenEnd).2.2.2.2.2.1 p
  · rcases multiOdd with positive | negative
    · exact (ShadowBurdaDyadicMultiOddNetV2.net _ positive).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicMultiOddNegativeNet.net _ negative).2.2.2.2.2.1 p

  · rcases q8Triple with ⟨m,same⟩ | triple
    · have kl := k_eq same
      have mR := Nine1175Q8H3.kResidue m
      have nR := Nine1175Q64Gap4.kResidue n
      change Nine1175Q64Gap4.k n = Nine1175Q8H3.k m at kl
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
    have nR := Nine1175Q64Gap4.kResidue n
    change Nine1175Q64Gap4.k n = Nine1175Q16Edge.k m at kl
    omega
  · rcases gap with odd | even
    · exact (ShadowBurdaDyadicGapNet.net _ odd).2.2.2.2.2.1 p
    · exact (ShadowBurdaDyadicGapEvenNet.net _ even).2.2.2.2.2.1 p
  · exact (ShadowBurdaDyadicGapMeetNet.net _ meet).2.2.2.2.2.1 p

  · obtain ⟨m,same⟩ := q32
    have kl := k_eq same
    have mR := Nine1175Q32Gap4.qPhase m
    change Nine1175Q64Gap4.k n = Nine1175Q32Gap4.k m at kl
    change Nine1175Fast.q (Nine1175Q64Gap4.k n) % 128 = 64 at phaseQ
    rw [← kl] at mR
    omega

theorem paid (i : Nat) (hit : Added i) : Transfer i := by
  obtain ⟨n,rfl⟩ := hit
  exact Nine1175Q64Gap4.samplePay n

theorem restore (rem : RemainingCandidateLocal) : Q32Gap4Delta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : Q32Gap4Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Q32Gap4Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Q32Gap4Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem originResidues (n : Nat) :
    origin (Nine1175Q64Gap4.k n) % 3 = 1 ∧ origin (Nine1175Q64Gap4.k n) % 54 = 25 := by
  have eq : origin (Nine1175Q64Gap4.k n) =
      8528330761059658063330447359127 + 46258037748130906312921791332352*n := by
    unfold origin Q8TripleDelta.origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w Nine1175Q64Gap4.k
    omega
  rw [eq]
  omega

theorem witness : Added (origin 1583677280) := ⟨0,rfl⟩
end Q64Gap4Delta
