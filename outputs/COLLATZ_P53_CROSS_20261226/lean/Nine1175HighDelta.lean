import BurdaLow13Delta
import Nine1175Fast

namespace Nine1175HighDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175V146Delta (index)
open Shadow1175InverseNineV2 (w q)

def origin (k : Nat) := index (8*w k)
def Added (i : Nat) : Prop := ∃ k h b : Nat, 9≤h ∧ 3*q k+1=2*(1+4^h*b) ∧
  (3^h*b)%256=37 ∧ i=origin k
def Updated (i : Nat) := BurdaLow13Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

private theorem k_eq {k l : Nat} (eq : origin k = origin l) : k=l := by
  unfold origin index Forward1175ThreeDelta.a Forward1175T24Delta.u w at eq
  omega

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬BurdaLow13Delta.Updated i := by
  obtain ⟨k,h,b,hh,eq,ph,rfl⟩ := added
  obtain ⟨_, noNine, noFour⟩ := Nine1175Fast.highCylinder k h b hh eq ph
  obtain ⟨live, prior⟩ := Forward1175InverseNineDelta.fresh k noFour
  have p : origin k % 2048 = 1175 := Forward1175ThreeDelta.phase _
  refine ⟨live, ?_⟩
  rintro (((((((old | nine) | even) | h8) | rat) | hist) | cheap) | low)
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
    exact Nine1175Fast.outsideH8 k h b hh eq t (k_eq same)
  · exact (ShadowBurdaRational13NetV2.net _ rat).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13HistoricalNet.net _ hist.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13CheapNet.net _ cheap.1).2.2.2.2.2.1 p
  · exact (ShadowBurdaRational13LowNetV2.net _ low.1).2.2.2.2.2.1 p

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨k,h,b,hh,eq,ph,rfl⟩ := added
  exact (Nine1175Fast.highCylinder k h b hh eq ph).1
theorem restore (rem : RemainingCandidateLocal) : BurdaLow13Delta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : BurdaLow13Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  BurdaLow13Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬BurdaLow13Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witness : Added (origin 25084099) :=
  ⟨25084099,9,Nine1175Fast.b9 0,by decide,by decide,by decide,rfl⟩
end Nine1175HighDelta
