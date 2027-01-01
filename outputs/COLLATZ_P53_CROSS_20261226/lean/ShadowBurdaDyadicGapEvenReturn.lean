import ShadowBurdaDyadicGapWitness
namespace ShadowBurdaDyadicGapEvenReturn
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapReturnV2 (Gap)
set_option maxHeartbeats 1000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pair (v : Nat) : Gap 3 (8*v+6) ↔ Gap 3 (9*v+8) := by
  have A := eqConv ⟨6,8⟩ ⟨8,9⟩ 3 0 (by decide +kernel) v
  have B := eqConv ⟨9,8⟩ ⟨11,9⟩ 3 0 (by decide +kernel) v
  dsimp only [Prog.at] at A B
  unfold Gap
  rw [show 8*v+6=6+8*v by omega,show 6+8*v+3=9+8*v by omega,
      show 9*v+8=8+9*v by omega,show 8+9*v+3=11+9*v by omega,A,B]
theorem route0 (w : Nat) : Gap 3 (256*w+30) ↔ Gap 1 (81*w+10) := by
  have H := pair (32*w+3)
  rw [show 8*(32*w+3)+6=256*w+30 by omega,show 9*(32*w+3)+8=32*(9*w+1)+3 by omega] at H
  have R := ShadowBurdaDyadicGapReturnV2.route0 (9*w+1)
  rw [show 9*(9*w+1)+1=81*w+10 by omega] at R
  exact H.trans R
theorem route1 (w : Nat) : Gap 3 (256*w+94) ↔ Gap 3 (243*w+91) := by
  have H := pair (32*w+11)
  rw [show 8*(32*w+11)+6=256*w+94 by omega,show 9*(32*w+11)+8=32*(9*w+3)+11 by omega] at H
  have R := ShadowBurdaDyadicGapReturnV2.route1 (9*w+3)
  rw [show 27*(9*w+3)+10=243*w+91 by omega] at R
  exact H.trans R
theorem route2 (w : Nat) : Gap 3 (256*w+158) ↔ Gap 3 (243*w+152) := by
  have H := pair (32*w+19)
  rw [show 8*(32*w+19)+6=256*w+158 by omega,show 9*(32*w+19)+8=32*(9*w+5)+19 by omega] at H
  have R := ShadowBurdaDyadicGapReturnV2.route2 (9*w+5)
  rw [show 27*(9*w+5)+17=243*w+152 by omega] at R
  exact H.trans R
theorem route3 (w : Nat) : Gap 3 (256*w+222) ↔ Gap 9 (729*w+638) := by
  have H := pair (32*w+27)
  rw [show 8*(32*w+27)+6=256*w+222 by omega,show 9*(32*w+27)+8=32*(9*w+7)+27 by omega] at H
  have R := ShadowBurdaDyadicGapReturnV2.route3 (9*w+7)
  rw [show 81*(9*w+7)+71=729*w+638 by omega] at R
  exact H.trans R
theorem solve (other : ∀ p : Nat, p%8≠3 → p%64≠30 → Gap 3 p)
    (adj : ∀ w : Nat, Gap 1 (9*w+1))
    (nine : ∀ w : Nat, Gap 9 (81*w+71)) (p : Nat) : Gap 3 p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases H : p%8=3
    · let w := p/32
      have split : p%32=3 ∨ p%32=11 ∨ p%32=19 ∨ p%32=27 := by omega
      rcases split with A|A|A|A
      · rw [show p=32*w+3 by dsimp [w]; omega]
        exact (ShadowBurdaDyadicGapReturnV2.route0 w).mpr (adj w)
      · rw [show p=32*w+11 by dsimp [w]; omega]
        exact (ShadowBurdaDyadicGapReturnV2.route1 w).mpr (ih (27*w+10) (by dsimp [w]; omega))
      · rw [show p=32*w+19 by dsimp [w]; omega]
        exact (ShadowBurdaDyadicGapReturnV2.route2 w).mpr (ih (27*w+17) (by dsimp [w]; omega))
      · rw [show p=32*w+27 by dsimp [w]; omega]
        exact (ShadowBurdaDyadicGapReturnV2.route3 w).mpr (nine w)
    · by_cases J : p%64=30
      · let w := p/256
        have split : p%256=30 ∨ p%256=94 ∨ p%256=158 ∨ p%256=222 := by omega
        rcases split with A|A|A|A
        · rw [show p=256*w+30 by dsimp [w]; omega]
          exact (route0 w).mpr (by simpa only [show 9*(9*w+1)+1=81*w+10 by omega] using adj (9*w+1))
        · rw [show p=256*w+94 by dsimp [w]; omega]
          exact (route1 w).mpr (ih (243*w+91) (by dsimp [w]; omega))
        · rw [show p=256*w+158 by dsimp [w]; omega]
          exact (route2 w).mpr (ih (243*w+152) (by dsimp [w]; omega))
        · rw [show p=256*w+222 by dsimp [w]; omega]
          exact (route3 w).mpr (by simpa only [show 81*(9*w+7)+71=729*w+638 by omega] using nine (9*w+7))
      · exact other p H J
end ShadowBurdaDyadicGapEvenReturn
