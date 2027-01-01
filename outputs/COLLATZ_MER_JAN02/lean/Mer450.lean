import Mer445
import Mer448
import Mer449

namespace Mer450
open TerrasClock Mer449 Mer448

def fee (f : Table) (d : Bool) (y : Nat) := f (2^48*y%6561) d
def actual (f : Table) := Mer445.cost (fee f false) (fee f true)

theorem tick (f : Table) (z t : Nat) :
    actual f z (t+1) = actual f z t + fee f (bit z t) (orbit z (t+1)) := by
  unfold actual
  rw [Mer445.cost]
  rcases Nat.mod_two_eq_zero_or_one (orbit z t) with h|h <;> simp [bit,h]

theorem initial {f : Table} (hf : Bounded f) (z n : Nat) :
    actual f z n ≤ n*3072 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tick,Nat.succ_mul]
    exact Nat.add_le_add ih (hf _ (Nat.mod_lt _ (by decide)) _)

theorem concat (z i j : Nat) :
    trace z (i+j) = trace z i ++ trace (orbit z i) j := by
  induction j with
  | zero => simp [trace]
  | succ j ih =>
    have sn (x n : Nat) : trace x (n+1)=trace x n ++ [bit x n] := by
      simp [trace,List.range_succ]
    have eq : bit z (i+j)=bit (orbit z i) j := by unfold bit; rw [orbit_add]
    rw [← Nat.add_assoc,sn,ih,sn (orbit z i),List.append_assoc,eq]

theorem slice (z i L n : Nat) (room : i+L≤n) :
    ((trace z n).drop i).take L = trace (orbit z i) L := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [Nat.add_assoc,concat z i,concat (orbit z i) L]
  have drop (u v : Mer447.Word) (h : u.length=i) : (u++v).drop i=v := by
    rw [← h,List.drop_left]
  rw [drop _ _ (lengthTrace z i)]
  have take (u v : Mer447.Word) (h : u.length=L) : (u++v).take L=u := by
    rw [← h,List.take_left]
  exact take _ _ (lengthTrace _ _)

theorem window {f : Table} (hf : Bounded f) (z i n : Nat) (room : i+48≤n) :
    fee f (bit z (i+47)) (orbit z (i+48)) ≤
      cost f (((trace z n).drop i).take 48) := by
  rw [slice _ _ _ _ room, orbit_add]
  have h : bit z (i+47)=bit (orbit z i) 47 := by unfold bit; rw [orbit_add]
  rw [h]
  exact dominates48 hf _

theorem partialBound {f : Table} (hf : Bounded f) (z k n : Nat) (room : k+47≤n) :
    actual f z (k+47) ≤ 47*3072 +
      sums k (fun i => cost f (((trace z n).drop i).take 48)) := by
  induction k with
  | zero => exact initial hf z 47
  | succ k ih =>
    rw [show k+1+47=k+47+1 by omega,tick,sums,← Nat.add_assoc]
    exact Nat.add_le_add (ih (by omega)) (window hf z k n (by omega))

theorem bound {f : Table} (hf : Bounded f) (z b : Nat) :
    actual f z (48*b+47) ≤ majorant (cost f) b (trace z (48*b+47)) := by
  rw [majorant,windows]
  exact partialBound hf z _ _ (Nat.le_refl _)

def exceptional (f : Table) (z b : Nat) :=
  if 25*actual f z (48*b+47) > 1536*(48*b+47) then 1 else 0

theorem indicator {f : Table} (hf : Bounded f) (z b : Nat) :
    exceptional f z b ≤ bad (cost f) b (trace z (48*b+47)) := by
  have h := bound hf z b
  unfold exceptional bad
  split <;> split <;> omega

end Mer450
