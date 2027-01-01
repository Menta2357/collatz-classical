import NexoChain45
import JKL
namespace NexoOrigin46
open CollatzCharacterBridge.CoberturaInverted NexoMatch42 NexoBase43 NexoPhysical44
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 750000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
def ta : Nat := 2048*(initial.1/288)
def tb : Nat := 673+2048*(initial.2/288)
def t (z : Nat) := ta*v z+tb
def R (z : Nat) := 323+512*t z
def K (z : Nat) := 5+9*t z
def L (z : Nat) := idx 0 z
private theorem add1 (n : Nat) : n+5449=15+(n+5434) := by omega
private theorem add2 (n : Nat) : n+5449=266+(n+5183) := by omega
private theorem aff1 (a b u : Nat) : 323+512*(a*u+b)=512*a*u+(323+512*b) := by ring
private theorem aff2 (a b u : Nat) : 3*(5+9*(a*u+b))+2=27*a*u+(17+27*b) := by ring
private theorem aff3 (a b u : Nat) : 192*a*u+(140+192*b)=12+64*(3*(a*u+b)+2) := by ring
private theorem aff4 (t : Nat) : 155+3^5*t=27*(5+9*t)+20 := by ring
private theorem aff5 (l : Nat) : 2+3^2*(3*l+2)=27*l+20 := by ring
theorem book (z : Nat) : 3^1101*R z+PrincipalJKL.D=2^(K2Period.exp z+5449) := by
  have a : 3^1101*(512*ta)=2^15*C := by decide +kernel
  have b : 3^1101*(323+512*tb)+PrincipalJKL.D=2^15*D := by decide +kernel
  rw [add1 (K2Period.exp z), Nat.pow_add, NexoBase43.base]
  have h : R z=512*ta*v z+(323+512*tb) := aff1 ta tb (v z)
  rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, a, b, Nat.mul_add (2^15) (C*v z), Nat.mul_assoc (2^15) C]
theorem kl (z : Nat) : X (K z)=12+64*X (L z) := by
  have a : 27*ta=192*initial.1 := by decide +kernel
  have b : 17+27*tb=140+192*initial.2 := by decide +kernel
  have e : L z=initial.1*v z+initial.2 := by rfl
  rw [e]
  calc
    X (K z) = 27*ta*v z+(17+27*tb) := aff2 ta tb (v z)
    _ = _ := by rw [a,b]; exact aff3 _ _ _
private theorem step9 (u : Nat) : orbit (323+512*u) 9 = Y (5+9*u) := by
  rw [show (512:Nat)=2^9 from rfl, (R370Cut149.liftOrbit 9 323 u).2,
      show orbit 323 9=155 by decide +kernel,show oddCount 323 9=5 by decide +kernel]
  exact aff4 u
private theorem step6 (k l : Nat) (e : X k=12+64*X l) : orbit (X k) 6 = Y l := by
  rw [e, show (64:Nat)=2^6 from rfl, (R370Cut149.liftOrbit 6 12 (X l)).2,
      show orbit 12 6=2 by decide +kernel,show oddCount 12 6=2 by decide +kernel]
  exact aff5 l
private theorem glue (u k l : Nat) (f : orbit u 9=Y k) (e : orbit (X k) 6=Y l)
    (pk : Transfer k) (pl : Transfer l) (cl : Converges (X l)) : Converges u :=
  (converges_shift u 9).mp (f.symm ▸ pk ((converges_shift (X k) 6).mp (e.symm ▸ pl cl)))
theorem reach (z : Nat) (rest : NexoChain45.Rest z) : Converges (R z) := by
  have g : (3^1101*R z+PrincipalJKL.D)%2^266=0 := by
    rw [book,add2 (K2Period.exp z),Nat.pow_add,Nat.mul_mod_right]
  obtain ⟨_,_,pk,pl⟩ := PrincipalJKL.contacts (R z) (t z) (K z) (L z) g rfl rfl (kl z)
  exact glue (R z) (K z) (L z) (step9 (t z)) (step6 _ _ (kl z)) pk pl (NexoChain45.start z rest)
end NexoOrigin46
