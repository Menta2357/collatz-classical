import ShadowBurdaDyadicOddReturn
namespace ShadowBurdaDyadicGapReturnV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def Gap (c p : Nat) : Prop := Converges (p+c) → Converges p
theorem gapReturn (v : Nat) : Gap 3 (8*v+3) ↔ Gap 4 (9*v+4) := by
  have A := eqConv ⟨3,8⟩ ⟨4,9⟩ 3 0 (by decide +kernel) v
  have B := eqConv ⟨6,8⟩ ⟨8,9⟩ 3 0 (by decide +kernel) v
  dsimp only [Prog.at] at A B
  unfold Gap
  rw [show 8*v+3=3+8*v by omega,
      show 3+8*v+3=6+8*v by omega,
      show 9*v+4=4+9*v by omega,
      show 4+9*v+4=8+9*v by omega, A, B]
theorem route0 (w : Nat) : Gap 3 (32*w+3) ↔ Gap 1 (9*w+1) := by
  have H := gapReturn (4*w)
  rw [show 8*(4*w)+3=32*w+3 by omega,show 9*(4*w)+4=36*w+4 by omega] at H
  have A := eqConv ⟨4,36⟩ ⟨1,9⟩ 2 0 (by decide +kernel) w
  have B := eqConv ⟨8,36⟩ ⟨2,9⟩ 2 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  have E : Gap 4 (36*w+4) ↔ Gap 1 (9*w+1) := by
    unfold Gap
    rw [show 36*w+4=4+36*w by omega,show 4+36*w+4=8+36*w by omega,
        show 9*w+1=1+9*w by omega,show 1+9*w+1=2+9*w by omega,A,B]
  exact H.trans E
theorem route1 (w : Nat) : Gap 3 (32*w+11) ↔ Gap 3 (27*w+10) := by
  have H := gapReturn (4*w+1)
  rw [show 8*(4*w+1)+3=32*w+11 by omega,show 9*(4*w+1)+4=36*w+13 by omega] at H
  have A := eqConv ⟨13,36⟩ ⟨10,27⟩ 2 0 (by decide +kernel) w
  have B := eqConv ⟨17,36⟩ ⟨13,27⟩ 2 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  have E : Gap 4 (36*w+13) ↔ Gap 3 (27*w+10) := by
    unfold Gap
    rw [show 36*w+13=13+36*w by omega,show 13+36*w+4=17+36*w by omega,
        show 27*w+10=10+27*w by omega,show 10+27*w+3=13+27*w by omega,A,B]
  exact H.trans E
theorem route2 (w : Nat) : Gap 3 (32*w+19) ↔ Gap 3 (27*w+17) := by
  have H := gapReturn (4*w+2)
  rw [show 8*(4*w+2)+3=32*w+19 by omega,show 9*(4*w+2)+4=36*w+22 by omega] at H
  have A := eqConv ⟨22,36⟩ ⟨17,27⟩ 2 0 (by decide +kernel) w
  have B := eqConv ⟨26,36⟩ ⟨20,27⟩ 2 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  have E : Gap 4 (36*w+22) ↔ Gap 3 (27*w+17) := by
    unfold Gap
    rw [show 36*w+22=22+36*w by omega,show 22+36*w+4=26+36*w by omega,
        show 27*w+17=17+27*w by omega,show 17+27*w+3=20+27*w by omega,A,B]
  exact H.trans E
theorem route3 (w : Nat) : Gap 3 (32*w+27) ↔ Gap 9 (81*w+71) := by
  have H := gapReturn (4*w+3)
  rw [show 8*(4*w+3)+3=32*w+27 by omega,show 9*(4*w+3)+4=36*w+31 by omega] at H
  have A := eqConv ⟨31,36⟩ ⟨71,81⟩ 2 0 (by decide +kernel) w
  have B := eqConv ⟨35,36⟩ ⟨80,81⟩ 2 0 (by decide +kernel) w
  dsimp only [Prog.at] at A B
  have E : Gap 4 (36*w+31) ↔ Gap 9 (81*w+71) := by
    unfold Gap
    rw [show 36*w+31=31+36*w by omega,show 31+36*w+4=35+36*w by omega,
        show 81*w+71=71+81*w by omega,show 71+81*w+9=80+81*w by omega,A,B]
  exact H.trans E
theorem solve (other : ∀ p : Nat, p%8≠3 → Gap 3 p)
    (adj : ∀ w : Nat, Gap 1 (9*w+1))
    (nine : ∀ w : Nat, Gap 9 (81*w+71)) (p : Nat) : Gap 3 p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases H : p%8=3
    · let w := p/32
      have split : p%32=3 ∨ p%32=11 ∨ p%32=19 ∨ p%32=27 := by omega
      rcases split with A|A|A|A
      · rw [show p=32*w+3 by dsimp [w]; omega]
        exact (route0 w).mpr (adj w)
      · rw [show p=32*w+11 by dsimp [w]; omega]
        exact (route1 w).mpr (ih (27*w+10) (by dsimp [w]; omega))
      · rw [show p=32*w+19 by dsimp [w]; omega]
        exact (route2 w).mpr (ih (27*w+17) (by dsimp [w]; omega))
      · rw [show p=32*w+27 by dsimp [w]; omega]
        exact (route3 w).mpr (nine w)
    · exact other p H
end ShadowBurdaDyadicGapReturnV2
