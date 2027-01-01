import ComponentFloor
import FirstPure

namespace Incoming
open TerrasClock (orbit oddCount orbit_add oddCount_add shortcut)
open MCycle (Excess)
set_option maxHeartbeats 2000000

def Gate (z : Nat) :=
  ∀ j l d : Nat, 0<d → 3^d ∣ 2^l*orbit z j + 1 →
    2^j * 3^d ≤ 2^(d+l) * 3^oddCount z j

def Win (z j l d : Nat) :=
  0<d ∧ 3^d ∣ 2^l*orbit z j + 1 ∧
  2^(d+l)*3^oddCount z j < 2^j*3^d

theorem noWin {z : Nat} : Gate z ↔ ∀ j l d, ¬Win z j l d := by
  constructor
  · intro g j l d w
    exact (Nat.not_lt_of_ge (g j l d w.1 w.2.1)) w.2.2
  · intro h j l d pos dv
    exact Nat.le_of_not_gt fun lt => h j l d ⟨pos,dv,lt⟩

theorem different {n : Nat} (pos : 0<n) (p : Nat) : 2^n≠3^p := by
  have odd : 3^p%2=1 := by rw [Nat.pow_mod,show (3:Nat)%2=1 by decide,Nat.one_pow]
  cases n with
  | zero => omega
  | succ n => rw [Nat.pow_succ];omega

/-- At the first odd state after any chosen cut, one odd inverse
    suffices to expose a multiplicative deficit. -/
theorem nextOdd {z : Nat} (pos : 0<z) (j : Nat) :
    ∃ k, j≤k ∧ oddCount z j=oddCount z k ∧ orbit z k%2=1 := by
  suffices ∀ x : Nat, 0<x → ∀ n : Nat, orbit z n=x →
      ∃ k, n≤k ∧ oddCount z n=oddCount z k ∧ orbit z k%2=1 from
    this _ (MCMinimum.positive pos j) j rfl
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro h n e
    by_cases o : x%2=1
    · exact ⟨n,Nat.le_refl _,rfl,e.symm ▸ o⟩
    have low : orbit z (n+1)=x/2 := by rw [orbit,e]; unfold shortcut; rw [if_neg o]
    obtain ⟨k,le,eq,odd⟩ := ih (x/2) (by omega) (by omega) (n+1) low
    rw [oddCount,e,if_neg o,Nat.add_zero] at eq
    exact ⟨k,by omega,eq,odd⟩

theorem oneTest {z : Nat} (pos : 0<z) :
    (∀ j, 3 ∣ orbit z j+1 → 2^j*3 ≤ 2*3^oddCount z j) → Excess z := by
  intro test j jp
  obtain ⟨k,le,eq,o⟩ := nextOdd pos j
  have ht := TerrasClock.shortcut_odd o
  have dvd : 3 ∣ orbit z (k+1)+1 := by rw [orbit];omega
  have good := test (k+1) dvd
  rw [oddCount, if_pos o, Nat.pow_succ, Nat.pow_succ] at good
  have base := Nat.pow_le_pow_right (by decide : 0<2) le
  rw [eq]
  have := different jp (oddCount z k)
  omega

theorem gateExcess {z : Nat} (pos : 0<z) (g : Gate z) : Excess z := by
  apply oneTest pos
  intro j dv
  exact g j 0 1 (by decide) (by simpa using dv)

end Incoming
