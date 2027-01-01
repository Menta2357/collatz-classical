import CoberturaV4Kernel

namespace CollatzCharacterBridge.CoberturaV4LayerAOdd

open CoberturaV4Kernel

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def threshold (r : Nat) : Affine := ⟨768*r+4,12288⟩
def target (r : Nat) : Affine := ⟨20736*r+128,331776⟩

/-- Here z=81*(r+16*n). Each word starts at Y(v), while the affine
endpoint is the positive regional source. -/
def row : Nat → List Move × Affine
  | 1 => ([.E,.E,.E,.E,.o,.e,.e,.P,.E,.O,.E,.O,.E,.O,.E,.E,.O,.E,.O,.P,.o],⟨3,54⟩)
  | 3 => ([.E,.E,.E,.E,.E,.E,.E,.O,.O,.O,.E,.O,.P,.o,.e,.P,.E],⟨10,54⟩)
  | 5 => ([.E,.E,.E,.E,.E,.E,.E,.O,.O,.E,.O,.P,.o,.P],⟨11,36⟩)
  | 7 => ([.E,.E,.E,.E,.o,.e,.e,.P,.E,.O,.E,.O,.E,.O,.E,.E,.E,.E,.o,.P],⟨5,12⟩)
  | 9 => ([.E,.E,.E,.E,.o,.e,.e,.P,.E,.O,.E,.O,.E,.O,.E,.E,.O,.E,.E,.o,.e,.P],⟨20,36⟩)
  | 11 => ([.E,.E,.E,.E,.E,.E,.E,.O,.O,.O,.E,.E,.P,.e,.e,.P,.E],⟨37,54⟩)
  | 13 => ([.E,.E,.E,.E,.E,.E,.E,.O,.O,.E,.O,.P,.o,.P],⟨29,36⟩)
  | 15 => ([.E,.E,.E,.E,.o,.e,.e,.P,.E,.O,.E,.O,.E,.O,.E,.E,.E,.E,.o,.P],⟨11,12⟩)
  | _ => ([],⟨0,0⟩)

/-- All eight odd classes validate the affine books and their
strict regional inequalities by coefficient arithmetic. -/
theorem row_check {r : Nat} (bounded : r<16) (odd : r%2=1) :
    run (threshold r) (target r) (row r).1=some (row r).2 ∧
    0<(row r).2.base ∧ 171*((row r).2.base+1)<(threshold r).base ∧
    171*(row r).2.slope≤(threshold r).slope := by
  have cases : r=1 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=9 ∨ r=11 ∨ r=13 ∨ r=15 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst r <;> decide

theorem layer_odd (z : Nat) (_positive : 0<z) (multiple : 81∣z) (odd : z%2=1)
    (ih : IH (256*(z/27)+4)) (region : Region (256*(z/27)+4)) :
    C (2*z+1) := by
  obtain ⟨m,zm⟩ := multiple
  let r := m%16
  let n := m/16
  have mr : m=r+16*n := by dsimp only [r,n]; exact (Nat.mod_add_div m 16).symm
  have bounded : r<16 := Nat.mod_lt m (by decide)
  have parity : r%2=1 := by omega
  obtain ⟨accepted,nonzero,base,slope⟩ := row_check bounded parity
  have val : (threshold r).eval n=256*(z/27)+4 := by
    simp only [threshold,Affine.eval]
    omega
  have sourcePos : 0<(row r).2.eval n := by simp only [Affine.eval]; omega
  let price : Affine := ⟨171*((row r).2.base+1),171*(row r).2.slope⟩
  have expense : price.eval n=171*((row r).2.eval n+1) := by
    simp only [price,Affine.eval,Nat.mul_add,←Nat.mul_assoc]
    omega
  have lt := price.eval_lt (threshold r) n base slope
  rw [expense,val] at lt
  have starts : (target r).eval n=Y (256*(z/27)+4) := by
    change 20736*r+128+331776*n=27*(256*(z/27)+4)+20
    omega
  have old : IH ((threshold r).eval n) := val.symm ▸ ih
  have converges := run_sound accepted n old (region _ sourcePos lt)
  rw [starts] at converges
  have small := (even_seven (z/27)).mp converges
  have cut : 54*(z/27)+1=2*z+1 := by omega
  rwa [cut] at small

end CollatzCharacterBridge.CoberturaV4LayerAOdd
