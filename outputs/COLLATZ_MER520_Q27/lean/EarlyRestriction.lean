import TernaryOrder
import Min223
import OddBarrier

namespace Incoming
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 2200000

theorem nexoEq (x n : Nat) :
    Min176.walk x n=orbit x n ∧ Min177.odds x n=oddCount x n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Min177.last,Min177.odds,orbit,oddCount,ih.1,ih.2]
    refine ⟨rfl,?_⟩
    split <;> omega

/-- At the special origin, even without supposing excess or
    optimality, k odd steps after the initial three force an
    exponential lower bound on the incoming clock. -/
theorem logarithmic {i m n l d : Nat} (entry : 9*i+7=2^m) (le : n≤m)
    (win : Win (16*i+11) (n+1+3) l d) :
    0<l ∧ 2*3^n ∣ l ∧ 2*3^n+2≤m-n ∧ l<d ∧ d≤m := by
  obtain ⟨_,div,cost⟩ := win
  obtain ⟨a,b⟩ := nexoEq (16*i+11) (n+1+3)
  rw [←a] at div
  rw [←b] at cost
  obtain ⟨q,_,pos,lt,small,dvd⟩ := Min222.cut i m (n+1) (m-n) l d entry (by omega) div cost
  obtain ⟨ltd,dm⟩ := Min223.bound i m (n+1+3) l d entry (by omega) div cost
  have ord := order3 n dvd
  exact ⟨pos,ord,by have := Nat.le_of_dvd pos ord;omega,ltd,dm⟩

theorem nexoOrigin {i t : Nat} (entry : 9*i+7=2^(18*t+16)) :
    ¬ Gate (16*i+11) := by
  obtain ⟨dv,lt⟩ := Min222.first i t entry
  exact fun g => noWin.mp g 0 0 1 ⟨by decide,dv,lt⟩

theorem arbitraryFiltered {a : Nat} (ha : MCycle.survive a) (cut : Nat) :
    ∃ r z, cut≤r ∧ MCycle.B≤z ∧ z%36=a%36 ∧
      z%16≠3 ∧ z%729≠91 ∧ z%19683≠6766 ∧
      (∀ j, j≤r → oddCount z j=j) ∧ Prefix z r ∧
      0<orbit z (r+r) ∧ orbit z (r+r)<z ∧ Win z (r+r) 0 1 := by
  obtain ⟨r,z,le,high,rem,low,od,pass,late⟩ := arbitraryPrefix ha cut
  refine ⟨r,z,le,high,rem,by omega,?_,?_,od,pass,late⟩
  · intro residue
    exact pass 0 (Nat.zero_le _) 3 6
      ⟨by decide,by change 729 ∣ 8*z+1;omega,by change 512*1<1*729;decide⟩
  · intro residue
    exact pass 0 (Nat.zero_le _) 5 9
      ⟨by decide,by change 19683 ∣ 32*z+1;omega,by change 16384*1<1*19683;decide⟩
end Incoming
