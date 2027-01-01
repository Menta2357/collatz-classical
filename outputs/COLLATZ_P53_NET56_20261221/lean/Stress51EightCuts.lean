import Stress51ThreeCuts
import Stress51TerminalRepair
import Stress51R15

namespace Nexo51EightCuts
open P53Balance (Live)
open CollatzCharacterBridge.CoberturaInverted
open R107Adaptive (Added135)
open Nexo51Shadow (AddedShadow)
open Nexo51Expand205 (AddedExpand205)
open Nexo51Expand27 (Added27)
set_option maxHeartbeats 32000000

def New (i : Nat) : Prop := (∃ t, i=Nexo51R15.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R7.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R11.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R23.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R31.a t)
def Covered (i : Nat) : Prop := (∃ t, i=Nexo51Shadow.a t) ∨ (∃ t, i=Nexo51Expand205.a t) ∨ (∃ t, i=Nexo51Expand27.a t) ∨ (∃ t, i=Nexo51R15.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R7.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R11.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R23.a t) ∨ (∃ t, i=Nexo51TerminalRepair.R31.a t)
def Residual : Prop := ∀ i, Live i → ¬Added135 i →
  ¬AddedShadow i → ¬AddedExpand205 i → ¬Added27 i → ¬New i → Transfer i

theorem newPhase {i : Nat} (h : New i) : i%2048=51 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  · unfold Nexo51R15.a; omega
  · unfold Nexo51TerminalRepair.R7.a; omega
  · unfold Nexo51TerminalRepair.R11.a; omega
  · unfold Nexo51TerminalRepair.R23.a; omega
  · unfold Nexo51TerminalRepair.R31.a; omega

theorem coveredResidues {i : Nat} (h : Covered i) :
    i%4294967296=2416101427 ∨ i%4294967296=2550319155 ∨ i%4294967296=3624060979 ∨ i%4294967296=2013448243 ∨ i%4294967296=939706419 ∨ i%4294967296=1476577331 ∨ i%4294967296=3087190067 ∨ i%4294967296=4160931891 := by
  rcases h with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  · have h : Nexo51Shadow.a t%4294967296=2416101427 := by unfold Nexo51Shadow.a; omega
    exact Or.inl h
  · have h : Nexo51Expand205.a t%4294967296=2550319155 := by unfold Nexo51Expand205.a; omega
    exact Or.inr (Or.inl h)
  · have h : Nexo51Expand27.a t%4294967296=3624060979 := by unfold Nexo51Expand27.a; omega
    exact Or.inr (Or.inr (Or.inl h))
  · have h : Nexo51R15.a t%4294967296=2013448243 := by unfold Nexo51R15.a; omega
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have h : Nexo51TerminalRepair.R7.a t%4294967296=939706419 := by unfold Nexo51TerminalRepair.R7.a; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have h : Nexo51TerminalRepair.R11.a t%4294967296=1476577331 := by unfold Nexo51TerminalRepair.R11.a; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · have h : Nexo51TerminalRepair.R23.a t%4294967296=3087190067 := by unfold Nexo51TerminalRepair.R23.a; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · have h : Nexo51TerminalRepair.R31.a t%4294967296=4160931891 := by unfold Nexo51TerminalRepair.R31.a; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem coveredUnique (i : Nat) (r s : Nat)
    (hr : r = i%4294967296) (hs : s = i%4294967296) : r = s :=
  hr.trans hs.symm

private theorem closeNew (h : Residual) {i : Nat} (hi : New i) : Transfer i := by
  rcases hi with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩
  · apply Nexo51R15.pays t
    · exact h _ (Nexo51R15.livec t) (Nexo51R15.keptc t)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51R15.c Nexo51Shadow.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51R15.c Nexo51Expand205.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51R15.c Nexo51Expand27.a at hv; omega)
        (fun hh => by have hp := newPhase hh; unfold Nexo51R15.c at hp; omega)
    · exact h _ (Nexo51R15.lived t) (Nexo51R15.keptd t)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51R15.d Nexo51Shadow.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51R15.d Nexo51Expand205.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51R15.d Nexo51Expand27.a at hv; omega)
        (fun hh => by have hp := newPhase hh; unfold Nexo51R15.d at hp; omega)
  · apply Nexo51TerminalRepair.R7.pays t
    · exact h _ (Nexo51TerminalRepair.R7.liveC t) (Nexo51TerminalRepair.R7.keptC t)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R7.c Nexo51Shadow.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R7.c Nexo51Expand205.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R7.c Nexo51Expand27.a at hv; omega)
        (fun hh => by have hp := newPhase hh; unfold Nexo51TerminalRepair.R7.c at hp; omega)
  · apply Nexo51TerminalRepair.R11.pays t
    · exact h _ (Nexo51TerminalRepair.R11.liveC t) (Nexo51TerminalRepair.R11.keptC t)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R11.c Nexo51Shadow.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R11.c Nexo51Expand205.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R11.c Nexo51Expand27.a at hv; omega)
        (fun hh => by have hp := newPhase hh; unfold Nexo51TerminalRepair.R11.c at hp; omega)
  · exact Nexo51TerminalRepair.R23.pays t
  · apply Nexo51TerminalRepair.R31.pays t
    · exact h _ (Nexo51TerminalRepair.R31.liveC t) (Nexo51TerminalRepair.R31.keptC t)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R31.c Nexo51Shadow.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R31.c Nexo51Expand205.a at hv; omega)
        (fun hh => by obtain ⟨v,hv⟩ := hh; unfold Nexo51TerminalRepair.R31.c Nexo51Expand27.a at hv; omega)
        (fun hh => by have hp := newPhase hh; unfold Nexo51TerminalRepair.R31.c at hp; omega)

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _ _ _ _
    exact h i hi h135
  · intro h
    apply Nexo51ThreeCuts.residual_iff.mpr
    intro i hi h135 hs he h27
    by_cases hn : New i
    · exact closeNew h hn
    · exact h i hi h135 hs he h27 hn

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51EightCuts
