import TailTerminalPlusTwoReverseHigh
import TailVecinos7EightLift
namespace TailTerminalPaidNormalize
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem numericReverse (u outer : Nat) (hu : 512 ∣ u+1)
    (slack : 4096*131072*(2*u+1)<729*newRank outer) (get : Get outer) :
    Converges (3*u+2) → Converges u := by
  obtain ⟨D,e⟩ := hu
  have hd : 0<D := by omega
  let t := D-1
  have eu : u=2^9*D-1 := by omega
  have er : TailVecinosReverse.root.at t=32*u+30 := by
    dsimp [TailVecinosReverse.root,Prog.at,t]
    omega
  have wh := AutoRank.upper weights522 TailVecinosReverse.root.a TailVecinosReverse.root.d t
  rw [show AutoRank.high weights522 TailVecinosReverse.root.a TailVecinosReverse.root.d=1 by decide +kernel] at wh
  have hi := Nat.mul_le_mul_right (2*TailVecinosReverse.root.at t+1) wh
  rw [Nat.one_mul] at hi
  have price : newRank (TailVecinosReverse.root.at t)≤64*(2*u+1) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (by rw [er]; omega)
  have s : Slack 2048 outer (TailVecinosReverse.root.at t) := by
    unfold Slack
    calc
      4096*2048*newRank (TailVecinosReverse.root.at t) ≤ 4096*2048*(64*(2*u+1)) :=
        Nat.mul_le_mul_left _ price
      _ = 4096*131072*(2*u+1) := by
        change 4096*2048*(64*(2*u+1))=4096*(2048*64)*(2*u+1)
        ac_rfl
      _ < 729*newRank outer := slack
  have m := TailVecinosReverse.step10 t outer s get
  have l := (oddPrefix 9 D hd).1
  have r := (oddPrefix 9 (3*D) (by omega)).1
  have el : TailVecinosReverse.end9.at t=3^9*D-1 := by
    dsimp [TailVecinosReverse.end9,Prog.at,t]; omega
  have eh : TailVecinosReverse.end10.at t=3^9*(3*D)-1 := by
    dsimp [TailVecinosReverse.end10,Prog.at,t]; omega
  have ex : 3*u+2=2^9*(3*D)-1 := by omega
  intro hc
  have hc' := (converges_shift (3*u+2) 9).mpr hc
  rw [ex,r,←eh] at hc'
  have low := m hc'
  rw [el,←l,←eu] at low
  exact (converges_shift u 9).mp low
#print axioms numericReverse
open TailTerminalNormalize (src dst)
def A : Prog := ⟨8188,8192⟩
def U : Prog := ⟨1535,1536⟩
def Z : Prog := ⟨4607,4608⟩
def B : Prog := ⟨24560,24576⟩
theorem directA (v outer : Nat) (slack : 4096*131072*(2*U.at v+1)<729*newRank outer) (get : Get outer) :
    Converges (A.at v) → Converges (B.at v) := by
  have x := shift_meet A 4 Z 0 (by decide +kernel) v
  have y := shift_meet U 0 B 4 (by decide +kernel) v
  have eq : Z.at v=3*U.at v+2 := by dsimp [Z,U,Prog.at]; omega
  have div : 512 ∣ U.at v+1 := by
    refine ⟨3*(v+1),?_⟩
    dsimp [U,Prog.at]; omega
  rw [eq] at x
  exact fun hc => y (numericReverse (U.at v) outer div slack get (x hc))

theorem normalizedForward (h d v outer : Nat) (hd : 0<d) (eq : dst h d=A.at v)
    (slack : 4096*131072*(2*src h d+1)<729*newRank outer) (get : Get outer) :
    Converges (src h d) → Converges (9*src h d-10) := by
  have p := TailTerminalNormalize.smaller h d hd
  have u : U.at v<src h d := by
    have e : U.at v<A.at v := by dsimp [U,A,Prog.at]; omega
    exact Nat.lt_trans e (by rwa [←eq])
  have su : 4096*131072*(2*U.at v+1)<729*newRank outer :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) slack
  have E := TailTerminalNormalize.normalize h d
  have eB : 3*dst h d-4=B.at v := by rw [eq]; dsimp [A,B,Prog.at]; omega
  intro hc
  have hA := (converges_shift (src h d) (2+2*h)).mpr hc
  rw [E.1,eq] at hA
  have hB := directA v outer su get hA
  rw [←eB,←E.2] at hB
  exact (converges_shift (9*src h d-10) (2+2*h)).mp hB
#print axioms directA
#print axioms normalizedForward
end TailTerminalPaidNormalize
