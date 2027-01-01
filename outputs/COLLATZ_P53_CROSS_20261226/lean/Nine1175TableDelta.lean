import Nine1175HighDelta
import Nine1175Sample5V2

namespace Nine1175TableDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)

def origin (k : Nat) := index (8*w k)
def Added (i : Nat) : Prop := ∃ k : Nat, Nine1175Table.New k ∧ i=origin k
def Updated (i : Nat) := Nine1175HighDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬Nine1175HighDelta.Updated i := by
  obtain ⟨k,g,rfl⟩ := added
  obtain ⟨h,b,hh,eq,ph⟩ := g
  obtain ⟨_, noNine, noFour⟩ := Nine1175Table.cylinder k h b hh eq ph
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh k noFour
  have p : origin k % 2048 = 1175 := Forward1175ThreeDelta.phase _
  refine ⟨live, ?_⟩
  rintro ((((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low) | high)
  · exact prior old
  · obtain ⟨l,hit,_,same⟩ := nine
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    rcases hit with zero | hit
    · obtain ⟨u,qu⟩ := Nine1175Fast.normalIndex k h b hh eq
      rw [zero] at qu
      unfold Nine1175Fast.q q at qu
      omega
    · exact noNine hit
  · exact (ShadowBurdaAdjacentEvenV2.net _ even).2.2.2.2.2.1 p
  · obtain ⟨t,same⟩ := h8
    exact Nine1175Table.freshH8 k ⟨h,b,hh,eq,ph⟩ t (k_eq same)
  · exact (ShadowBurdaRational13NetV2.net _ rat).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13HistoricalNet.net _ hist.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13CheapNet.net _ cheap.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13LowNetV2.net _ low.1).2.2.2.2.2.1 p
  · obtain ⟨l,j,c,hj,E,P,same⟩ := high
    change origin k=origin l at same
    have kl := k_eq same
    subst l
    exact Nine1175Table.disjoint37 k ⟨h,b,hh,eq,ph⟩ ⟨j,c,hj,E,P⟩

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨k,⟨h,b,hh,eq,ph⟩,rfl⟩ := added
  exact (Nine1175Table.cylinder k h b hh eq ph).1
theorem restore (rem : RemainingCandidateLocal) : Nine1175HighDelta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : Nine1175HighDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Nine1175HighDelta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Nine1175HighDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witness : Added (origin 8306883) :=
  ⟨8306883,Nine1175Table.sample5New 0,rfl⟩
end Nine1175TableDelta
