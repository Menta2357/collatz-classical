import A1563Q37LongX
import A1563Q37LongY
import A1563Q37Rest

namespace A1563Q37

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open A1563Clock (Reserve First first_meeting)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def q (v : Nat) : Nat := 37+2^1120*v
def n (v : Nat) : Nat := 691+2^11*q v

private theorem sourceResidues (v : Nat) :
    s v%2048=503 ∧ s v%54=45 ∧
    u v%2048=919 ∧ u v%54=39 ∧
    c v%2048=457 ∧ c v%54=33 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    (simp only [s,u,c,Nat.add_mod,Nat.mul_mod,Nat.mod_mod,
      Nat.reduceMod,Nat.zero_mul,Nat.add_zero])

private theorem cleanS (v : Nat) : A1563P28Chain112.Clean (s v) := by
  obtain ⟨h2048,h54,-⟩ := sourceResidues v
  unfold A1563P28Chain112.Clean
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem cleanU (v : Nat) : A1563P28Chain112.Clean (u v) := by
  obtain ⟨-,-,h2048,h54,-⟩ := sourceResidues v
  unfold A1563P28Chain112.Clean
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem cleanC (v : Nat) : A1563P28Chain112.Clean (c v) := by
  obtain ⟨-,-,-,-,h2048,h54⟩ := sourceResidues v
  unfold A1563P28Chain112.Clean
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem prices (v : Nat) :
    0<s v ∧ s v<a v ∧ 0<u v ∧ u v<a v ∧ 0<c v ∧ c v<B v ∧ B v<a v := by
  unfold s u c B a
  omega

private theorem orbitConv {x y k : Nat} (h : orbit x k=y) :
    Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [h] at shift
  exact shift.symm

private theorem pathConv {x y k o D : Nat} {w : String}
    (p : Path x k y o D w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

/-- All six meetings, in the forward order X(a) to Y(a). -/
theorem transport (v : Nat)
    (ps : Transfer (s v)) (pc : Transfer (c v)) (pu : Transfer (u v)) :
    Transfer (a v) := by
  intro hx
  have h1 := (pathConv (ax v)).mp hx
  have hsx := (pathConv (sx v)).mpr h1
  have hsy := ps hsx
  have h2 := (pathConv (sy v)).mp hsy
  have hbx := (pathConv (bx v)).mpr h2
  have h3 := (orbitConv (bxxBook v).1).mp hbx
  have hcx := (pathConv (cx v)).mpr h3
  have hcy := pc hcx
  have h4 := (pathConv (cy v)).mp hcy
  have hby := (orbitConv (byBook v).1).mpr h4
  have h5 := (pathConv (by0 v)).mp hby
  have hux := (pathConv (ux v)).mpr h5
  have huy := pu hux
  have h6 := (pathConv (uy v)).mp huy
  exact (pathConv (ay v)).mpr h6

/-- Pointwise payment from the entire 1563 reserve. No older exterior is restored. -/
theorem transferFamily (E : Reserve) (v : Nat) : Transfer (a v) :=
  transport v
    (A1563P28Chain112.pay E (s v) (cleanS v))
    (A1563P28Chain112.pay E (c v) (cleanC v))
    (A1563P28Chain112.pay E (u v) (cleanU v))

/-- Only the local B-to-c bridge has debit 1107. -/
theorem debit1107 (v τ : Nat) (ht : First (X (B v)) τ) :
    ∃ k, First (X (c v)) k ∧ τ=k+1107 := by
  have same := (bxxBook v).1.trans (cx v).1.symm
  obtain ⟨k,hk,eq⟩ := first_meeting ht same
    (by rw [(bxxBook v).1]; unfold K3; omega)
  exact ⟨k,hk,by omega⟩


end A1563Q37
