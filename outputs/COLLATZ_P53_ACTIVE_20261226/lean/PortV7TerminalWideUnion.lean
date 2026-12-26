import PortV7TerminalBlind2
import PortV7Veto205Blind2
import PortV7WideMain
namespace PortV7TerminalWideUnion
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge
set_option maxHeartbeats 15000000

def Candidate (i : Nat) : Prop :=
  PortV7TerminalBlind2.Candidate i ∨ PortV7WideMain.Candidate i

def Cut (i : Nat) : Prop := Blind2.Removed i ∨ Candidate i

theorem candidatePhase (i : Nat) (h : Candidate i) : i%2048=1021 := by
  rcases h with h | h
  · exact PortV7TerminalBlind2.candidatePhase i h
  · exact PortV7WideMain.candidatePhase i h

theorem transferExterior (ext : PortV7WideMain.Exterior)
    (i : Nat) (h : Candidate i) : Transfer i := by
  rcases h with h | ⟨r,m,t,hm,rfl⟩
  · exact PortV7TerminalBlind2.transferExterior (fun j hj ho ph => ext j hj ho (by omega)) i h
  · exact PortV7WideMain.transferFamily ext r m t hm

theorem remaining_iff : Rest Blind2.Removed ↔ Rest Cut := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (Or.inl h))
  · intro ext i live old
    by_cases h : Candidate i
    · apply transferExterior _ i h
      intro j hj ho ph
      exact ext j hj (fun e => e.elim ho (fun c => ph (candidatePhase j c)))
    · exact ext i live (fun e => e.elim old h)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Blind2.Removed i ∧ Cut i) ↔ Candidate i := by
  constructor
  · rintro ⟨_,hn,h⟩
    exact h.resolve_left hn
  · intro h
    have H : LiveNow i ∧ ¬Blind2.Removed i := by
      rcases h with l | r
      · have d := (PortV7TerminalBlind2.exact_delta i).mpr l
        exact ⟨d.1,d.2.1⟩
      · have d := (PortV7WideMain.exact_delta i).mpr r
        exact ⟨d.1,d.2.1⟩
    exact ⟨H.1,H.2,Or.inr h⟩
theorem includesOriginal (i : Nat) (h : PortV7Veto205Blind2.Candidate i) :
    Candidate i := by
  obtain ⟨w,rfl⟩ := h
  refine Or.inr ⟨13,16,2*w,by decide +kernel,?_⟩
  unfold PortV7WideMainChecks.AA PortV7Veto205Blind2.srcOrigin
  omega

end PortV7TerminalWideUnion
