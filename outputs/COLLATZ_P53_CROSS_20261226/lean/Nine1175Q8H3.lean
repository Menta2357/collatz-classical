import Nine1175Q4Port
import J22Rest28Phase33Q64

namespace Nine1175Q8H3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

def Guard (s : Nat) : Prop := ∃ u,
  s=9+16*u ∧ ReverseQ64.GoodQ (182+324*u) ∧ Nine1175Q4Port.Meet s

theorem terminal (s : Nat) (g : Guard s) :
    Converges (72*s-1) → Converges (8*s) := by
  obtain ⟨u,se,good,hm⟩ := g
  have A := shift_meet ⟨647,1152⟩ 3 ⟨2186,3888⟩ 0 (by decide +kernel) u
  have B := shift_meet ⟨2186,3888⟩ 2 ⟨1640,2916⟩ 0 (by decide +kernel) u
  have C := shift_meet ⟨182,324⟩ 0 ⟨728,1296⟩ 2 (by decide +kernel) u
  have D := shift_meet ⟨728,1296⟩ 2 ⟨242,432⟩ 2 (by decide +kernel) u
  have E := shift_meet ⟨9,16⟩ 0 ⟨72,128⟩ 3 (by decide +kernel) u
  dsimp [Prog.at] at A B C D E
  rw [show 647+1152*u=72*s-1 by omega] at A
  rw [show 242+432*u=27*s-1 by omega] at D
  rw [show 9+16*u=s by omega,
      show 72+128*u=8*s by omega] at E
  have bridge := ReverseQ64.bridge (182+324*u) good
  rw [show 9*(182+324*u)+2=1640+2916*u by omega] at bridge
  have meet : Converges (27*s-1) → Converges s := by
    obtain ⟨j,eq⟩ := hm
    intro H
    have T := (converges_shift (27*s-1) j).mpr H
    rw [eq] at T
    exact (converges_shift s j).mp T
  exact fun H => E (meet (D (C (bridge (B (A H))))))

def IndexGuard (k : Nat) : Prop := ∃ s,
  Nine1175Fast.q k=8*s ∧ Guard s

theorem pay (k : Nat) (g : IndexGuard k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨s,eq,gs⟩ := g
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  rw [show 9*(8*s)-1=72*s-1 by omega]
  exact terminal s gs

end Nine1175Q8H3
