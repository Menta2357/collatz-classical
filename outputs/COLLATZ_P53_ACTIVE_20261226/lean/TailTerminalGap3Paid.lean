import TailTerminalGap3Normalize
namespace TailTerminalGap3Paid
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailTerminalNormalize (src dst)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def A : Prog := ⟨4,16⟩
def B : Prog := ⟨8,48⟩
def Z : Prog := ⟨1,3⟩
def V : Prog := ⟨2,9⟩
theorem gap3 (w k D outer : Nat) (hw : w=4^k*D)
    (hx : (1+3^(k+1)*D)%1024=1023)
    (slack : 4096*1024*(2*A.at w+1)<729*newRank outer) (get : Get outer) :
    Converges (A.at w) → Converges (B.at w) := by
  let x := 1+3^(k+1)*D
  have ez : Z.at w=TailTerminalGap3Normalize.src k (3*D) := by
    dsimp [Z,Prog.at,TailTerminalGap3Normalize.src]
    rw [hw]; ac_rfl
  have ev : V.at w=3*Z.at w-1 := by dsimp [V,Z,Prog.at]; omega
  have E := TailTerminalGap3Normalize.normalize k (3*D)
  have ex : TailTerminalGap3Normalize.dst k (3*D)=x := by
    dsimp [TailTerminalGap3Normalize.dst,x]
    rw [Nat.pow_succ,Nat.mul_assoc]
  have xle : x≤Z.at w := by
    rw [ez,←ex]
    unfold TailTerminalGap3Normalize.src TailTerminalGap3Normalize.dst
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)) _
  let v := x/4
  have xv : x=3+4*v := by unfold v x at *; omega
  let u := 2+3*v
  have div : 256∣u+1 := by
    refine ⟨3*((x+1)/1024),?_⟩
    unfold u v
    unfold x at *
    omega
  have ule : u<x := by unfold u; omega
  have zla : Z.at w<A.at w := by dsimp [Z,A,Prog.at]; omega
  have us : 4096*1024*(2*u+1)<729*newRank outer :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) slack
  have L := shift_meet A 4 Z 0 (by decide +kernel) w
  have R := shift_meet V 0 B 4 (by decide +kernel) w
  have L2 : orbit (Z.at w) (2*k)=x := by rw [ez,E.1,ex]
  have R2 : orbit (V.at w) (2*k)=3*x-1 := by rw [ev,ez,E.2,ex]
  have O := TailTerminalGap3Normalize.oddExit v
  have l3 : orbit x 2=3*u+2 := by rw [xv,O.1]; unfold u; omega
  have r3 : orbit (3*x-1) 2=u := by rw [xv,show 3*(3+4*v)-1=8+12*v by omega,O.2]
  intro hc
  have c := (converges_shift (Z.at w) (2*k)).mpr (L hc)
  rw [L2] at c
  have c' := (converges_shift x 2).mpr c
  rw [l3] at c'
  have cu := TailTerminalReverse8.reverse8 u outer div us get c'
  rw [←r3] at cu
  have cb := (converges_shift (3*x-1) 2).mp cu
  rw [←R2] at cb
  exact R ((converges_shift (V.at w) (2*k)).mp cb)

theorem normalizedForward (h d w k D outer : Nat) (hd : 0<d)
    (ea : dst h d=A.at w) (hw : w=4^k*D)
    (hx : (1+3^(k+1)*D)%1024=1023)
    (slack : 4096*1024*(2*src h d+1)<729*newRank outer) (get : Get outer) :
    Converges (src h d) → Converges (9*src h d-10) := by
  have small := TailTerminalNormalize.smaller h d hd
  have sa : 4096*1024*(2*A.at w+1)<729*newRank outer := by
    rw [←ea]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) slack
  have E := TailTerminalNormalize.normalize h d
  have eb : 3*dst h d-4=B.at w := by rw [ea]; dsimp [A,B,Prog.at]; omega
  intro hc
  have c := (converges_shift (src h d) (2+2*h)).mpr hc
  rw [E.1,ea] at c
  have b := gap3 w k D outer hw hx sa get c
  rw [←eb,←E.2] at b
  exact (converges_shift (9*src h d-10) (2+2*h)).mp b

theorem actual (v h d w k D outer : Nat) (hd : 0<d)
    (es : TailTerminalPaidActual8.S.at v=src h d) (ea : dst h d=A.at w)
    (hw : w=4^k*D) (hx : (1+3^(k+1)*D)%1024=1023)
    (slack : Slack 1024 outer (TailTerminalPaidActual8.root.at v)) (get : Get outer) :
    Transfer (TailTerminalPaidActual8.root.at v) := by
  open TailTerminalPaidActual8 (root S Z) in
  have x := shift_meet (xp root) 13 S 0 (by decide +kernel) v
  have y := shift_meet TailTerminalPaidActual8.Z 0 (yp root) 13 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : TailTerminalPaidActual8.Z.at v=9*S.at v-10 := by dsimp [TailTerminalPaidActual8.Z,S,Prog.at]; omega
  rw [ez,es] at y
  rw [es] at x
  have lo := Nat.mul_le_mul_right (2*root.at v+1)
    (show 1≤AutoRank.wt weights522 (root.at v) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have small : 2*src h d+1≤2*root.at v+1 := by
    rw [←es]; dsimp [S,root,Prog.at]; omega
  have le : 2*src h d+1≤newRank (root.at v) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans small lo
  have bound : 4096*1024*(2*src h d+1)<729*newRank outer :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) slack
  exact fun hc => y (normalizedForward h d w k D outer hd ea hw hx bound get (x hc))
#print axioms gap3
#print axioms normalizedForward
#print axioms actual
end TailTerminalGap3Paid
