import TailTerminalShapeRouter
namespace TailTerminalPlusTwoReverseHigh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem reverseHigh (u outer : Nat) (hu : 512 ∣ u+1)
    (slack : Slack 131072 outer u) (get : Get outer) :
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
  have lo := Nat.mul_le_mul_right (2*u+1)
    (show 1≤AutoRank.wt weights522 u from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have price : newRank (TailVecinosReverse.root.at t)≤64*newRank u := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans (by rw [er]; omega) (Nat.mul_le_mul_left 64 lo))
  have s : Slack 2048 outer (TailVecinosReverse.root.at t) := by
    unfold Slack at *
    calc
      4096*2048*newRank (TailVecinosReverse.root.at t) ≤ 4096*2048*(64*newRank u) :=
        Nat.mul_le_mul_left _ price
      _ = 4096*131072*newRank u := by
        change 4096*2048*(64*newRank u)=4096*(2048*64)*newRank u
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
#print axioms reverseHigh
end TailTerminalPlusTwoReverseHigh
