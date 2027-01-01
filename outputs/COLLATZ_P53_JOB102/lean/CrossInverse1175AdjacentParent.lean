import CrossInverseR5TwoLeavesV2
namespace CrossInverse1175AdjacentParent
open TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Shadow1175Terminal1607V3 (high low)
open Shadow1175Cut19BarrierV2 (root j)
def e : Prog := ⟨3300309611932,42845606719488⟩
def s : Prog := ⟨11138544940274,144603922678272⟩
def t : Prog := ⟨11138544940273,144603922678272⟩
theorem payEven (v : Nat) (P : Transfer (e.at v)) : Transfer (root.at v) := by
  have H := shift_meet high 0 (xp e) 12 (by decide +kernel) v
  have L := shift_meet (yp e) 12 low 0 (by decide +kernel) v
  have a := shift_meet (xp j) 20 high 0 (by decide +kernel) v
  have b := shift_meet low 0 (yp j) 20 (by decide +kernel) v
  rw [xp_at] at H a
  rw [yp_at] at L b
  exact Shadow1175Cut19BarrierV2.firstLink v (fun h => b (L (P (H (a h)))))
theorem adjacent (v : Nat) (P : Converges (s.at v) → Converges (t.at v)) :
    Transfer (root.at v) := by
  apply payEven v
  have A := shift_meet (xp e) 3 s 0 (by decide +kernel) v
  have B := shift_meet t 0 (yp e) 3 (by decide +kernel) v
  rw [xp_at] at A
  rw [yp_at] at B
  exact fun h => B (P (A h))
theorem gap (v : Nat) : s.at v=t.at v+1 := by dsimp [s,t,Prog.at]; omega
theorem arithmeticMargin (v : Nat) : 4096*(2*e.at v+1)<729*(2*root.at v+1) := by
  dsimp [root,e,Prog.at]
  omega
theorem evenSource (v : Nat) : e.at v%96=28 := by dsimp [e,Prog.at]; omega
end CrossInverse1175AdjacentParent
