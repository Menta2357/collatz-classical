import Nine1175Fast

namespace Nine1175Q4Port
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

def Meet (s : Nat) : Prop := ∃ j, orbit (27*s-1) j=orbit s j

theorem terminal (s : Nat) (phase : s%4=1) (hm : Meet s) :
    Converges (36*s-1) → Converges (4*s) := by
  let u := s/4
  have se : s=1+4*u := by dsimp [u]; omega
  obtain ⟨j,eq⟩ := hm
  have A := shift_meet ⟨35,144⟩ 4 ⟨26,108⟩ 2 (by decide +kernel) u
  have C := shift_meet ⟨1,4⟩ 0 ⟨4,16⟩ 2 (by decide +kernel) u
  dsimp [Prog.at] at A C
  rw [show 35+144*u=36*s-1 by omega,
      show 26+108*u=27*s-1 by omega] at A
  rw [show 1+4*u=s by omega,
      show 4+16*u=4*s by omega] at C
  intro H
  have H' := A H
  have T := (converges_shift (27*s-1) j).mpr H'
  rw [eq] at T
  exact C ((converges_shift s j).mp T)

def Guard (k : Nat) : Prop := ∃ s,
  Nine1175Fast.q k=4*s ∧ s%4=1 ∧ Meet s

theorem pay (k : Nat) (g : Guard k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨s,eq,phase,hm⟩ := g
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  rw [show 9*(4*s)-1=36*s-1 by omega]
  exact terminal s phase hm

end Nine1175Q4Port
