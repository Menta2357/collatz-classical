import ShadowTernaryUniformCut
namespace ShadowTernaryReserveRows1
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached
theorem row5_27 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(5+27*j)+1) → Transfer i)
    (cut : Converges (X (5+27*j)) → Converges (9*(5+27*j)+8)) : Transfer (5+27*j) := by
  have A := meet_sound ⟨122,576⟩ 6 ⟨53,243⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨1100,5184⟩ 6 ⟨155,729⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (40+192*j)) 6 = orbit (9*(5+27*j)+8) 0 := by
    rw [show X (40+192*j) = 122+576*j by unfold X; omega,
        show 9*(5+27*j)+8 = 53+243*j by omega]
    exact A
  have Hy : orbit (Y (40+192*j)) 6 = orbit (Y (5+27*j)) 0 := by
    rw [show Y (40+192*j) = 1100+5184*j by unfold Y; omega,
        show Y (5+27*j) = 155+729*j by unfold Y; omega]
    exact B
  have paid : Transfer (40+192*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row23_27 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(23+27*j)+1) → Transfer i)
    (cut : Converges (X (23+27*j)) → Converges (9*(23+27*j)+8)) : Transfer (23+27*j) := by
  have A := meet_sound ⟨506,576⟩ 6 ⟨215,243⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨4556,5184⟩ 6 ⟨641,729⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (168+192*j)) 6 = orbit (9*(23+27*j)+8) 0 := by
    rw [show X (168+192*j) = 506+576*j by unfold X; omega,
        show 9*(23+27*j)+8 = 215+243*j by omega]
    exact A
  have Hy : orbit (Y (168+192*j)) 6 = orbit (Y (23+27*j)) 0 := by
    rw [show Y (168+192*j) = 4556+5184*j by unfold Y; omega,
        show Y (23+27*j) = 641+729*j by unfold Y; omega]
    exact B
  have paid : Transfer (168+192*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row14_27 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(14+27*j)+1) → Transfer i)
    (cut : Converges (X (14+27*j)) → Converges (9*(14+27*j)+8)) : Transfer (14+27*j) := by
  have A := meet_sound ⟨1256,2304⟩ 8 ⟨134,243⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨11306,20736⟩ 8 ⟨398,729⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (418+768*j)) 8 = orbit (9*(14+27*j)+8) 0 := by
    rw [show X (418+768*j) = 1256+2304*j by unfold X; omega,
        show 9*(14+27*j)+8 = 134+243*j by omega]
    exact A
  have Hy : orbit (Y (418+768*j)) 8 = orbit (Y (14+27*j)) 0 := by
    rw [show Y (418+768*j) = 11306+20736*j by unfold Y; omega,
        show Y (14+27*j) = 398+729*j by unfold Y; omega]
    exact B
  have paid : Transfer (418+768*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row11_81 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(11+81*j)+1) → Transfer i)
    (cut : Converges (X (11+81*j)) → Converges (9*(11+81*j)+8)) : Transfer (11+81*j) := by
  have A := meet_sound ⟨83,576⟩ 6 ⟨107,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨749,5184⟩ 6 ⟨317,2187⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (27+192*j)) 6 = orbit (9*(11+81*j)+8) 0 := by
    rw [show X (27+192*j) = 83+576*j by unfold X; omega,
        show 9*(11+81*j)+8 = 107+729*j by omega]
    exact A
  have Hy : orbit (Y (27+192*j)) 6 = orbit (Y (11+81*j)) 0 := by
    rw [show Y (27+192*j) = 749+5184*j by unfold Y; omega,
        show Y (11+81*j) = 317+2187*j by unfold Y; omega]
    exact B
  have paid : Transfer (27+192*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row38_81 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(38+81*j)+1) → Transfer i)
    (cut : Converges (X (38+81*j)) → Converges (9*(38+81*j)+8)) : Transfer (38+81*j) := by
  have A := meet_sound ⟨275,576⟩ 6 ⟨350,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨2477,5184⟩ 6 ⟨1046,2187⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (91+192*j)) 6 = orbit (9*(38+81*j)+8) 0 := by
    rw [show X (91+192*j) = 275+576*j by unfold X; omega,
        show 9*(38+81*j)+8 = 350+729*j by omega]
    exact A
  have Hy : orbit (Y (91+192*j)) 6 = orbit (Y (38+81*j)) 0 := by
    rw [show Y (91+192*j) = 2477+5184*j by unfold Y; omega,
        show Y (38+81*j) = 1046+2187*j by unfold Y; omega]
    exact B
  have paid : Transfer (91+192*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row2_81 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(2+81*j)+1) → Transfer i)
    (cut : Converges (X (2+81*j)) → Converges (9*(2+81*j)+8)) : Transfer (2+81*j) := by
  have A := meet_sound ⟨38,1152⟩ 7 ⟨26,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨344,10368⟩ 7 ⟨74,2187⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (12+384*j)) 7 = orbit (9*(2+81*j)+8) 0 := by
    rw [show X (12+384*j) = 38+1152*j by unfold X; omega,
        show 9*(2+81*j)+8 = 26+729*j by omega]
    exact A
  have Hy : orbit (Y (12+384*j)) 7 = orbit (Y (2+81*j)) 0 := by
    rw [show Y (12+384*j) = 344+10368*j by unfold Y; omega,
        show Y (2+81*j) = 74+2187*j by unfold Y; omega]
    exact B
  have paid : Transfer (12+384*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row56_81 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(56+81*j)+1) → Transfer i)
    (cut : Converges (X (56+81*j)) → Converges (9*(56+81*j)+8)) : Transfer (56+81*j) := by
  have A := meet_sound ⟨806,1152⟩ 7 ⟨512,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨7256,10368⟩ 7 ⟨1532,2187⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (268+384*j)) 7 = orbit (9*(56+81*j)+8) 0 := by
    rw [show X (268+384*j) = 806+1152*j by unfold X; omega,
        show 9*(56+81*j)+8 = 512+729*j by omega]
    exact A
  have Hy : orbit (Y (268+384*j)) 7 = orbit (Y (56+81*j)) 0 := by
    rw [show Y (268+384*j) = 7256+10368*j by unfold Y; omega,
        show Y (56+81*j) = 1532+2187*j by unfold Y; omega]
    exact B
  have paid : Transfer (268+384*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row20_81 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(20+81*j)+1) → Transfer i)
    (cut : Converges (X (20+81*j)) → Converges (9*(20+81*j)+8)) : Transfer (20+81*j) := by
  have A := meet_sound ⟨4712,18432⟩ 11 ⟨188,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨42410,165888⟩ 11 ⟨560,2187⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (1570+6144*j)) 11 = orbit (9*(20+81*j)+8) 0 := by
    rw [show X (1570+6144*j) = 4712+18432*j by unfold X; omega,
        show 9*(20+81*j)+8 = 188+729*j by omega]
    exact A
  have Hy : orbit (Y (1570+6144*j)) 11 = orbit (Y (20+81*j)) 0 := by
    rw [show Y (1570+6144*j) = 42410+165888*j by unfold Y; omega,
        show Y (20+81*j) = 560+2187*j by unfold Y; omega]
    exact B
  have paid : Transfer (1570+6144*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
theorem row47_81 (j : Nat) (pay : ∀ i, i%3≠2 → 2*i+1≤2^23*(2*(47+81*j)+1) → Transfer i)
    (cut : Converges (X (47+81*j)) → Converges (9*(47+81*j)+8)) : Transfer (47+81*j) := by
  have A := meet_sound ⟨10856,18432⟩ 11 ⟨431,729⟩ 0 (by decide +kernel) j
  have B := meet_sound ⟨97706,165888⟩ 11 ⟨1289,2187⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at A B
  have Hx : orbit (X (3618+6144*j)) 11 = orbit (9*(47+81*j)+8) 0 := by
    rw [show X (3618+6144*j) = 10856+18432*j by unfold X; omega,
        show 9*(47+81*j)+8 = 431+729*j by omega]
    exact A
  have Hy : orbit (Y (3618+6144*j)) 11 = orbit (Y (47+81*j)) 0 := by
    rw [show Y (3618+6144*j) = 97706+165888*j by unfold Y; omega,
        show Y (47+81*j) = 1289+2187*j by unfold Y; omega]
    exact B
  have paid : Transfer (3618+6144*j) := pay _ (by omega) (by omega)
  intro hx
  exact transport Hy (paid (transport Hx.symm (cut hx)))
end ShadowTernaryReserveRows1
