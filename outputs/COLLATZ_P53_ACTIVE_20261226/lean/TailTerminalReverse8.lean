import TailTerminalPaidNormalize
namespace TailTerminalReverse8
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open Rest28Triple (Get)
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def p : Prog := ⟨221157,221184⟩
def q : Prog := ⟨27643,27648⟩
def e8 : Prog := ⟨6560,6561⟩
def e9 : Prog := ⟨19682,19683⟩
private theorem price (r : Prog) (t u outer : Nat)
    (wt : AutoRank.high weights522 r.a r.d=1)
    (small : 2*r.at t+1≤1024*(2*u+1))
    (slack : 4096*1024*(2*u+1)<729*newRank outer) :
    NewDown outer (r.at t) := by
  have b := AutoRank.upper weights522 r.a r.d t
  rw [wt] at b
  have hi := Nat.mul_le_mul_right (2*r.at t+1) b
  rw [Nat.one_mul] at hi
  unfold NewDown newRank AutoRank.rank at *
  rw [Nat.mul_assoc] at slack
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans hi small)) slack
theorem reverse8 (u outer : Nat) (hu : 256 ∣ u+1)
    (slack : 4096*1024*(2*u+1)<729*newRank outer) (get : Get outer) :
    Converges (3*u+2) → Converges u := by
  obtain ⟨D,e⟩ := hu
  have hd : 0<D := by omega
  let t := D-1
  have eu : u=2^8*D-1 := by omega
  have tp := Q19Exact.payExact (p:=p) (w:=t) (by decide +kernel) (by decide +kernel)
    (price p t u outer (by decide +kernel) (by dsimp [p,Prog.at,t]; omega) slack)
    (by dsimp [p,Prog.at]; omega) (by decide +kernel) get
  have tq := Q19Exact.payExact (p:=q) (w:=t) (by decide +kernel) (by decide +kernel)
    (price q t u outer (by decide +kernel) (by dsimp [q,Prog.at,t]; omega) slack)
    (by dsimp [q,Prog.at]; omega) (by decide +kernel) get
  have c0 := shift_meet e9 0 (xp p) 13 (by decide +kernel) t
  have c1 := shift_meet (yp p) 13 (xp q) 10 (by decide +kernel) t
  have c2 := shift_meet (yp q) 10 e8 0 (by decide +kernel) t
  simp only [xp_at,yp_at] at c0 c1 c2
  have l := (oddPrefix 8 D hd).1
  have r := (oddPrefix 8 (3*D) (by omega)).1
  have el : e8.at t=3^8*D-1 := by dsimp [e8,Prog.at,t]; omega
  have eh : e9.at t=3^8*(3*D)-1 := by dsimp [e9,Prog.at,t]; omega
  have ex : 3*u+2=2^8*(3*D)-1 := by omega
  intro hc
  have hc' := (converges_shift (3*u+2) 8).mpr hc
  rw [ex,r,←eh] at hc'
  have low := c2 (tq (c1 (tp (c0 hc'))))
  rw [el,←l,←eu] at low
  exact (converges_shift u 8).mp low
def A : Prog := ⟨4092,4096⟩
def U : Prog := ⟨767,768⟩
def Z : Prog := ⟨2303,2304⟩
def B : Prog := ⟨12272,12288⟩
theorem directA (v outer : Nat) (slack : 4096*1024*(2*U.at v+1)<729*newRank outer) (get : Get outer) :
    Converges (A.at v) → Converges (B.at v) := by
  have x := shift_meet A 4 Z 0 (by decide +kernel) v
  have y := shift_meet U 0 B 4 (by decide +kernel) v
  have eq : Z.at v=3*U.at v+2 := by dsimp [Z,U,Prog.at]; omega
  have div : 256 ∣ U.at v+1 := by
    refine ⟨3*(v+1),?_⟩
    dsimp [U,Prog.at]; omega
  rw [eq] at x
  exact fun hc => y (reverse8 (U.at v) outer div slack get (x hc))
open TailTerminalNormalize (src dst)
theorem normalizedForward (h d v outer : Nat) (hd : 0<d) (eq : dst h d=A.at v)
    (slack : 4096*1024*(2*src h d+1)<729*newRank outer) (get : Get outer) :
    Converges (src h d) → Converges (9*src h d-10) := by
  have small := TailTerminalNormalize.smaller h d hd
  have u : U.at v<src h d := by
    have e : U.at v<A.at v := by dsimp [U,A,Prog.at]; omega
    exact Nat.lt_trans e (by rwa [←eq])
  have su : 4096*1024*(2*U.at v+1)<729*newRank outer :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) slack
  have E := TailTerminalNormalize.normalize h d
  have eB : 3*dst h d-4=B.at v := by rw [eq]; dsimp [A,B,Prog.at]; omega
  intro hc
  have hA := (converges_shift (src h d) (2+2*h)).mpr hc
  rw [E.1,eq] at hA
  have hB := directA v outer su get hA
  rw [←eB,←E.2] at hB
  exact (converges_shift (9*src h d-10) (2+2*h)).mp hB
#print axioms reverse8
#print axioms directA
#print axioms normalizedForward
end TailTerminalReverse8
