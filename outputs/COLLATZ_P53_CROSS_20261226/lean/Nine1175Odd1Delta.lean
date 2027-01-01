import Nine1175EvenDelta
import Nine1175Odd1Fresh

namespace Nine1175Odd1Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)

def origin (k : Nat) := index (8*w k)
def Added (i : Nat) : Prop := ∃ n : Nat, i=origin (Nine1175Odd1.k n)
def Updated (i : Nat) := Nine1175EvenDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬Nine1175EvenDelta.Updated i := by
  obtain ⟨n,rfl⟩ := added
  let k := Nine1175Odd1.k n
  obtain ⟨_, noNine, noFour, noEven, noOdd⟩ := Nine1175Odd1.all n
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh k noFour
  have p : origin k % 2048 = 1175 := Forward1175ThreeDelta.phase _
  refine ⟨live, ?_⟩
  rintro (((((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high) | table) | reverse) | prevEven)
  · exact prior old
  · obtain ⟨l,hit,_,same⟩ := nine
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    rcases hit with zero | hit
    · dsimp [k,Nine1175Odd1.k] at zero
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
    have kl : k=l := k_eq same
    subst l
    exact noEven hit

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨n,rfl⟩ := added
  exact (Nine1175Odd1.all n).1
theorem restore (rem : RemainingCandidateLocal) : Nine1175EvenDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : Nine1175EvenDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Nine1175EvenDelta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Nine1175EvenDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witness : Added (origin 17301958) := ⟨0,rfl⟩
end Nine1175Odd1Delta
