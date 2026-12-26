import Nine1175Fast
import VariableK16

namespace Nine1175Even
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem terminalEven (s : Nat) (pos : 0<s) (hq : RecursiveK16.Q s) :
    Converges (9*(2*s)-1) → Converges (2*s) := by
  let n := s-1
  have se : s=1+n := by dsimp [n]; omega
  have A := shift_meet ⟨17,18⟩ 1 ⟨26,27⟩ 0 (by decide +kernel) n
  have B := shift_meet ⟨26,27⟩ 0 ⟨11,12⟩ 2 (by decide +kernel) n
  have D := shift_meet ⟨4,4⟩ 2 ⟨1,1⟩ 0 (by decide +kernel) n
  have E := shift_meet ⟨1,1⟩ 0 ⟨2,2⟩ 1 (by decide +kernel) n
  dsimp [Prog.at] at A B D E
  simp only [Nat.one_mul] at D E
  rw [show 17+18*n=9*(2*s)-1 by omega,
      show 26+27*n=27*s-1 by omega] at A
  rw [show 26+27*n=27*s-1 by omega,
      show 11+12*n=12*s-1 by omega] at B
  rw [show 4+4*n=4*s by omega,
      show 1+n=s by omega] at D
  rw [show 1+n=s by omega,
      show 2+2*n=2*s by omega] at E
  unfold RecursiveK16.Q RecursiveK16.E at hq
  rw [show 3*(4*s)-1=12*s-1 by omega] at hq
  exact fun H => E (D (hq.mp (B (A H))))

def Guard (k : Nat) : Prop := ∃ s ls,
  Nine1175Fast.q k=2*s ∧ s%2=1 ∧ VariableK16.Derives ls s

theorem pay (k : Nat) (g : Guard k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨s,ls,eq,odd,derives⟩ := g
  have pos : 0<s := by omega
  have hq := VariableK16.sound derives
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  exact terminalEven s pos hq

theorem outsideOddQ (k : Nat) (g : Guard k) :
    ¬∃ h b, 3*Nine1175Fast.q k+1=2*(1+4^h*b) := by
  obtain ⟨s,ls,eq,odd,derives⟩ := g
  rintro ⟨h,b,he⟩
  rw [eq] at he
  omega

end Nine1175Even
