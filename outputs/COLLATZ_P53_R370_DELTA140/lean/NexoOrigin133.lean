import NexoPair104
import NexoRight109
import NexoBridge82
import NexoChain132
namespace NexoOrigin133
open NexoFree121 NexoMatch42 NexoPhysical44
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount)
open CentralBridge (LiveNow)
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
private theorem aux (a b j : Nat) (h : 4096*2^490*b<729*a) (lo : 1*(2*j+1)≤b) :
    2^36*(756682*(j+1)+1)<a := by omega
def u (z : Nat) := K2Period.r+K2Period.M*z
theorem base (z : Nat) : 2^5434*u z=C*w z+D := by
  have a : 2^5434*K2Period.M=C*2^64 := by decide +kernel
  have b : 2^5434*K2Period.r=C*14554241653716343095+D := by decide +kernel
  unfold u w
  rw [Nat.mul_add,←Nat.mul_assoc,a,b]
  ring
def ta : Nat := 2048*(initial.1/288)
def tb : Nat := 673+2048*(initial.2/288)
def t (z : Nat) := ta*w z+tb
def R (z : Nat) := 323+512*t z
def K (z : Nat) := 5+9*t z
def L (z : Nat) := idxA 0 z
private theorem add1 (n : Nat) : n+5449=15+(n+5434) := by omega
private theorem add2 (n : Nat) : n+5449=266+(n+5183) := by omega
private theorem aff1 (a b u : Nat) : 323+512*(a*u+b)=512*a*u+(323+512*b) := by ring
private theorem aff2 (a b u : Nat) : 3*(5+9*(a*u+b))+2=27*a*u+(17+27*b) := by ring
private theorem aff3 (a b u : Nat) : 192*a*u+(140+192*b)=12+64*(3*(a*u+b)+2) := by ring
private theorem aff4 (t : Nat) : 155+3^5*t=27*(5+9*t)+20 := by ring
private theorem aff5 (l : Nat) : 2+3^2*(3*l+2)=27*l+20 := by ring
theorem book (z : Nat) : 3^1101*R z+PrincipalJKL.D=2^5449*u z := by
  have a : 3^1101*(512*ta)=2^15*C := by decide +kernel
  have b : 3^1101*(323+512*tb)+PrincipalJKL.D=2^15*D := by decide +kernel
  rw [show (2:Nat)^5449*u z=2^15*(2^5434*u z) by rw [←Nat.mul_assoc,←Nat.pow_add], base]
  have h : R z=512*ta*w z+(323+512*tb) := aff1 ta tb (w z)
  rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, a, b, Nat.mul_add (2^15) (C*w z), Nat.mul_assoc (2^15) C]
theorem kl (z : Nat) : X (K z)=12+64*X (L z) := by
  have a : 27*ta=192*initial.1 := by decide +kernel
  have b : 17+27*tb=140+192*initial.2 := by decide +kernel
  have e : L z=initial.1*w z+initial.2 := by rfl
  rw [e]
  calc
    X (K z) = 27*ta*w z+(17+27*tb) := aff2 ta tb (w z)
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
theorem reach (z : Nat) (rest : Converges (X (idxA 0 z))) : Converges (R z) := by
  have g : (3^1101*R z+PrincipalJKL.D)%2^266=0 := by
    rw [book,show (2:Nat)^5449*u z=2^266*(2^5183*u z) by rw [←Nat.mul_assoc,←Nat.pow_add],Nat.mul_mod_right]
  obtain ⟨_,_,pk,pl⟩ := PrincipalJKL.contacts (R z) (t z) (K z) (L z) g rfl rfl (kl z)
  exact glue (R z) (K z) (L z) (step9 (t z)) (step6 _ _ (kl z)) pk pl rest

def ja := (2^1102*(512*ta))/9
def jb := (2^1102*(323+512*tb)-7)/9
def J (z : Nat) := ja*w z+jb
private theorem aff (a b p q e x : Nat) (h : 9*a=e*(512*p)) (g : 9*b+7=e*(323+512*q)) :
    9*(a*x+b)+7=e*(323+512*(p*x+q)) := by
  calc
    _ = 9*a*x+(9*b+7) := by ring
    _ = _ := by rw [h,g]; ring
theorem jbook (z : Nat) : 9*J z+7=2^1102*R z :=
  aff ja jb ta tb (2^1102) (w z) (by decide +kernel) (by decide +kernel)
theorem payJ (i z : Nat) (e : 9*i+7=2^5335*u z)
    (cone : NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer i) :
    Transfer (J z) := by
  have d : 2^28 ∣ 9*J z+7 := by
    rw [jbook]
    exact dvd_mul_of_dvd_left (by decide +kernel : 2^28 ∣ 2^1102) _
  apply NexoCone104.pay i _ cone d
  have b : (9*i+7)*2^99=C*w z+D := by
    rw [e,Nat.mul_right_comm,←Nat.pow_add,show (5335:Nat)+99=5434 from rfl,base]
  have s : TailBudget.Slack (2^490) i (J z) :=
    NexoWall58.alg i ja jb (w z) C D b (by decide +kernel) (by decide +kernel)
  have lb : 1*(2*J z+1) ≤ newRank (J z) := Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (J z%g.m=g.r)) P53Balance.weights522)
  exact aux _ _ _ s lb
open K2Period TerrasClock
theorem terminal (t : Nat) : X (idxA 824 t)=2^64*u t := by
  have a : 3*(src 824).1=M := by decide +kernel
  have b : M*14554241653716343095 + (3*(src 824).2+2)=r*2^64 := by decide +kernel
  unfold u
  unfold X idxA w
  rw [Nat.mul_add, ← Nat.mul_assoc, a, Nat.mul_add M, Nat.add_assoc, Nat.add_assoc, b]
  ring
private theorem first (j a : Nat) (h : 9*j+7=2*a) :
    shortcut (3*j+2)=a := by
  unfold shortcut
  rw [if_pos (by omega)]
  omega
theorem anchor (i t : Nat) (h : 9*i+7=2^5335*u t) :
    Converges (X i) ↔ Converges (X (idxA 824 t)) := by
  have h1 : orbit (X i) 1=2^5334*u t := first i _ (by rw [← Nat.mul_assoc];exact h)
  have h2 : orbit (X i) (1+5334)=u t := by rw [orbit_add,h1,NexoJ47.evens]
  rw [terminal,←converges_shift (X i) (1+5334),h2,←converges_shift (2^64*u t) 64,NexoJ47.evens]
end NexoOrigin133
