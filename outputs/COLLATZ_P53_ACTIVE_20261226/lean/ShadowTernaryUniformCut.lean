import ShadowTernaryThreeSourceCut
namespace ShadowTernaryUniformCut
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem row0_1 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(2+12*j)+1) → Transfer i) :
    Converges (X (2+12*j)) → Converges (9*(2+12*j)+8) := by
  have A := meet_sound ⟨8,36⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨20,81⟩ 0 ⟨26,108⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have A1 : orbit (X (2+12*j)) 2 = orbit (X (0+3*j)) 0 := by
    rw [show X (2+12*j) = 8+36*j by unfold X; omega,
        show X (0+3*j) = 2+9*j by unfold X; omega]
    exact A
  have B1 : orbit (Y (0+3*j)) 0 = orbit (9*(2+12*j)+8) 2 := by
    rw [show Y (0+3*j) = 20+81*j by unfold Y; omega,
        show 9*(2+12*j)+8 = 26+108*j by omega]
    exact B
  have paid : Transfer (0+3*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport B1 (paid (transport A1 hx))
theorem row0_3 (j : Nat) (_pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(8+12*j)+1) → Transfer i) :
    Converges (X (8+12*j)) → Converges (9*(8+12*j)+8) := by
  have H := meet_sound ⟨26,36⟩ 2 ⟨80,108⟩ 2 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (8+12*j) = 26+36*j by unfold X; omega,
      show 9*(8+12*j)+8 = 80+108*j by omega]
  exact transport H
theorem row1_1 (j : Nat) (_pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(5+24*j)+1) → Transfer i) :
    Converges (X (5+24*j)) → Converges (9*(5+24*j)+8) := by
  have H := meet_sound ⟨17,72⟩ 3 ⟨53,216⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (5+24*j) = 17+72*j by unfold X; omega,
      show 9*(5+24*j)+8 = 53+216*j by omega]
  exact transport H
theorem row1_3 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(17+24*j)+1) → Transfer i) :
    Converges (X (17+24*j)) → Converges (9*(17+24*j)+8) := by
  have A := meet_sound ⟨53,72⟩ 3 ⟨20,27⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨182,243⟩ 0 ⟨161,216⟩ 3 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have A1 : orbit (X (17+24*j)) 3 = orbit (X (6+9*j)) 0 := by
    rw [show X (17+24*j) = 53+72*j by unfold X; omega,
        show X (6+9*j) = 20+27*j by unfold X; omega]
    exact A
  have B1 : orbit (Y (6+9*j)) 0 = orbit (9*(17+24*j)+8) 3 := by
    rw [show Y (6+9*j) = 182+243*j by unfold Y; omega,
        show 9*(17+24*j)+8 = 161+216*j by omega]
    exact B
  have paid : Transfer (6+9*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport B1 (paid (transport A1 hx))
theorem row2_1 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(11+48*j)+1) → Transfer i) :
    Converges (X (11+48*j)) → Converges (9*(11+48*j)+8) := by
  have A := meet_sound ⟨35,144⟩ 4 ⟨20,81⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨182,729⟩ 0 ⟨107,432⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have A1 : orbit (X (11+48*j)) 4 = orbit (X (6+27*j)) 0 := by
    rw [show X (11+48*j) = 35+144*j by unfold X; omega,
        show X (6+27*j) = 20+81*j by unfold X; omega]
    exact A
  have B1 : orbit (Y (6+27*j)) 0 = orbit (9*(11+48*j)+8) 4 := by
    rw [show Y (6+27*j) = 182+729*j by unfold Y; omega,
        show 9*(11+48*j)+8 = 107+432*j by omega]
    exact B
  have paid : Transfer (6+27*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport B1 (paid (transport A1 hx))
theorem row2_3 (j : Nat) (_pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(35+48*j)+1) → Transfer i) :
    Converges (X (35+48*j)) → Converges (9*(35+48*j)+8) := by
  have H := meet_sound ⟨107,144⟩ 4 ⟨323,432⟩ 4 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (35+48*j) = 107+144*j by unfold X; omega,
      show 9*(35+48*j)+8 = 323+432*j by omega]
  exact transport H
theorem row3_1 (j : Nat) (_pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(23+96*j)+1) → Transfer i) :
    Converges (X (23+96*j)) → Converges (9*(23+96*j)+8) := by
  have H := meet_sound ⟨71,288⟩ 5 ⟨215,864⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (23+96*j) = 71+288*j by unfold X; omega,
      show 9*(23+96*j)+8 = 215+864*j by omega]
  exact transport H
theorem row3_3 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(71+96*j)+1) → Transfer i) :
    Converges (X (71+96*j)) → Converges (9*(71+96*j)+8) := by
  have A := meet_sound ⟨215,288⟩ 5 ⟨182,243⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1640,2187⟩ 0 ⟨647,864⟩ 5 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have A1 : orbit (X (71+96*j)) 5 = orbit (X (60+81*j)) 0 := by
    rw [show X (71+96*j) = 215+288*j by unfold X; omega,
        show X (60+81*j) = 182+243*j by unfold X; omega]
    exact A
  have B1 : orbit (Y (60+81*j)) 0 = orbit (9*(71+96*j)+8) 5 := by
    rw [show Y (60+81*j) = 1640+2187*j by unfold Y; omega,
        show 9*(71+96*j)+8 = 647+864*j by omega]
    exact B
  have paid : Transfer (60+81*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport B1 (paid (transport A1 hx))
theorem row4_1 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(47+192*j)+1) → Transfer i) :
    Converges (X (47+192*j)) → Converges (9*(47+192*j)+8) := by
  have A := meet_sound ⟨143,576⟩ 6 ⟨182,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1640,6561⟩ 0 ⟨431,1728⟩ 6 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have A1 : orbit (X (47+192*j)) 6 = orbit (X (60+243*j)) 0 := by
    rw [show X (47+192*j) = 143+576*j by unfold X; omega,
        show X (60+243*j) = 182+729*j by unfold X; omega]
    exact A
  have B1 : orbit (Y (60+243*j)) 0 = orbit (9*(47+192*j)+8) 6 := by
    rw [show Y (60+243*j) = 1640+6561*j by unfold Y; omega,
        show 9*(47+192*j)+8 = 431+1728*j by omega]
    exact B
  have paid : Transfer (60+243*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport B1 (paid (transport A1 hx))
theorem row4_3 (j : Nat) (_pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(143+192*j)+1) → Transfer i) :
    Converges (X (143+192*j)) → Converges (9*(143+192*j)+8) := by
  have H := meet_sound ⟨431,576⟩ 6 ⟨1295,1728⟩ 6 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (143+192*j) = 431+576*j by unfold X; omega,
      show 9*(143+192*j)+8 = 1295+1728*j by omega]
  exact transport H
theorem row5_1 (j : Nat) (_pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(95+384*j)+1) → Transfer i) :
    Converges (X (95+384*j)) → Converges (9*(95+384*j)+8) := by
  have H := meet_sound ⟨287,1152⟩ 7 ⟨863,3456⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at H
  rw [show X (95+384*j) = 287+1152*j by unfold X; omega,
      show 9*(95+384*j)+8 = 863+3456*j by omega]
  exact transport H
theorem row5_3 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*(287+384*j)+1) → Transfer i) :
    Converges (X (287+384*j)) → Converges (9*(287+384*j)+8) := by
  have A := meet_sound ⟨863,1152⟩ 7 ⟨1640,2187⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨14762,19683⟩ 0 ⟨2591,3456⟩ 7 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have A1 : orbit (X (287+384*j)) 7 = orbit (X (546+729*j)) 0 := by
    rw [show X (287+384*j) = 863+1152*j by unfold X; omega,
        show X (546+729*j) = 1640+2187*j by unfold X; omega]
    exact A
  have B1 : orbit (Y (546+729*j)) 0 = orbit (9*(287+384*j)+8) 7 := by
    rw [show Y (546+729*j) = 14762+19683*j by unfold Y; omega,
        show 9*(287+384*j)+8 = 2591+3456*j by omega]
    exact B
  have paid : Transfer (546+729*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport B1 (paid (transport A1 hx))
theorem all (a : Nat) (tern : 3∣a+1)
    (pay : ∀ i, i%3≠2 → 2*i+1≤512*(2*a+1) → Transfer i) :
    Converges (X a) → Converges (9*a+8) := by
  by_cases high : 192∣a+1
  · exact ShadowTernaryThreeSourceCut.high a high pay
  by_cases h0 : (a+1)%6=3
  ·
    have split : (a+1)%12=3 ∨ (a+1)%12=9 := by omega
    rcases split with h|h
    ·
      have eq : a=2+12*(a/12) := by omega
      rw [eq] at pay ⊢
      exact row0_1 (a/12) pay
    ·
      have eq : a=8+12*(a/12) := by omega
      rw [eq] at pay ⊢
      exact row0_3 (a/12) pay
  by_cases h1 : (a+1)%12=6
  ·
    have split : (a+1)%24=6 ∨ (a+1)%24=18 := by omega
    rcases split with h|h
    ·
      have eq : a=5+24*(a/24) := by omega
      rw [eq] at pay ⊢
      exact row1_1 (a/24) pay
    ·
      have eq : a=17+24*(a/24) := by omega
      rw [eq] at pay ⊢
      exact row1_3 (a/24) pay
  by_cases h2 : (a+1)%24=12
  ·
    have split : (a+1)%48=12 ∨ (a+1)%48=36 := by omega
    rcases split with h|h
    ·
      have eq : a=11+48*(a/48) := by omega
      rw [eq] at pay ⊢
      exact row2_1 (a/48) pay
    ·
      have eq : a=35+48*(a/48) := by omega
      rw [eq] at pay ⊢
      exact row2_3 (a/48) pay
  by_cases h3 : (a+1)%48=24
  ·
    have split : (a+1)%96=24 ∨ (a+1)%96=72 := by omega
    rcases split with h|h
    ·
      have eq : a=23+96*(a/96) := by omega
      rw [eq] at pay ⊢
      exact row3_1 (a/96) pay
    ·
      have eq : a=71+96*(a/96) := by omega
      rw [eq] at pay ⊢
      exact row3_3 (a/96) pay
  by_cases h4 : (a+1)%96=48
  ·
    have split : (a+1)%192=48 ∨ (a+1)%192=144 := by omega
    rcases split with h|h
    ·
      have eq : a=47+192*(a/192) := by omega
      rw [eq] at pay ⊢
      exact row4_1 (a/192) pay
    ·
      have eq : a=143+192*(a/192) := by omega
      rw [eq] at pay ⊢
      exact row4_3 (a/192) pay
  have h5 : (a+1)%192=96 := by omega
  have split : (a+1)%384=96 ∨ (a+1)%384=288 := by omega
  rcases split with h|h
  ·
    have eq : a=95+384*(a/384) := by omega
    rw [eq] at pay ⊢
    exact row5_1 (a/384) pay
  ·
    have eq : a=287+384*(a/384) := by omega
    rw [eq] at pay ⊢
    exact row5_3 (a/384) pay
end ShadowTernaryUniformCut
