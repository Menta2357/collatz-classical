import MemoryRecord
namespace MemoryRecord
open TerrasClock (orbit shortcut oddCount orbit_add)
set_option maxHeartbeats 1500000

/-- While no state is below 32, the exact odd multiplier is at most 97/64.
    The extra 1 has been accounted for. -/
theorem estimate (x n : Nat) (lb : ∀ t < n, 32 ≤ orbit x t) :
    2^(n+5*oddCount x n) * orbit x n ≤ 97^(oddCount x n)*x := by
  induction n with
  | zero => simp [orbit,oddCount]
  | succ n ih =>
    have prev := ih (fun t h => lb t (by omega))
    have low := lb n (by omega)
    rw [TerrasClock.orbit_succ,oddCount]
    by_cases o : orbit x n % 2 = 1
    · rw [if_pos o,show n+1+5*(oddCount x n+1) = n+5*oddCount x n+6 by omega,
          Nat.pow_add, Nat.pow_succ 97]
      have h := TerrasClock.shortcut_odd o
      have step : 2^6*shortcut (orbit x n) ≤ 97*orbit x n := by omega
      calc
        _ = 2^(n+5*oddCount x n)*(2^6 * shortcut (orbit x n)) := Nat.mul_assoc _ _ _
        _ ≤ 2^(n+5*oddCount x n)*(97*orbit x n) := Nat.mul_le_mul_left _ step
        _ = 97*(2^(n+5*oddCount x n)*orbit x n) := by ac_rfl
        _ ≤ 97*(97^(oddCount x n)*x) := Nat.mul_le_mul_left _ prev
        _ = _ := by ac_rfl
    · rw [if_neg o, Nat.add_zero (oddCount x n),show n+1+5*oddCount x n = n+5*oddCount x n+1 by omega,
          Nat.pow_succ, Nat.mul_assoc, TerrasClock.shortcut_even (by omega : orbit x n % 2=0)]
      exact prev

theorem excess {x n : Nat} (start : 32 ≤ x) (npos : 0 < n)
    (low : ∀ t ≤ n, x ≤ orbit x t) : 5*n < 8*oddCount x n := by
  have est := estimate x n (fun t h => Nat.le_trans start (low t (by omega)))
  have cancel := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left (2^(n+5*oddCount x n)) (low n (Nat.le_refl _))) est)
    (show 0<x by omega)
  generalize oddCount x n = p at *
  have nz : p ≠ 0 := by
    intro hz
    subst p
    have big := Nat.pow_lt_pow_right (a:=2) (by decide)
      (by omega : 0<n+5*0)
    simp only [Nat.pow_zero] at big cancel
    omega
  apply Nat.lt_of_not_ge
  intro hyp
  have lift := Nat.pow_le_pow_left cancel 5
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm p 5,Nat.pow_mul 97] at lift
  have big := Nat.pow_lt_pow_left (by decide : 97^5 < 2^33) nz
  rw [← Nat.pow_mul 2 33 p] at big
  have comp := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 33*p ≤ (n+5*p)*5)
  exact (Nat.not_lt_of_le (Nat.le_trans comp lift)) big

def Resistant (b : Nat) : Prop :=
  ∀ n, 0 < n → n ≤ budget b → 5*n < 8*oddCount b n

/-- An unsuccessful search leaves an explicit first-record obstruction.
    No successful search is assumed. -/
theorem obstruction {i v : Nat} (price : 18 ≤ i) (pos : 0 < v)
    (miss : inspectPath i v v = false) :
    ∃ t, Record v t ∧ 16*i < 9*(orbit v t+1) ∧ Resistant (orbit v t) ∧
        ∀ j ≤ budget (orbit v t), orbit v t ≤ orbit (orbit v t) j := by
  obtain ⟨t,record,p,off,low⟩ := first_obstruction (Nat.le_refl _) pos miss
  unfold finish at off
  refine ⟨t,record,by omega,?_,low⟩
  intro n hn le
  exact excess (by omega) hn (fun j lj => low j (by omega))

theorem succeeds {i v : Nat} (price : 18 ≤ i) (pos : 0 < v)
    (gate : ∀ t, Record v t → 16*i < 9*(orbit v t+1) → ¬Resistant (orbit v t)) :
    inspectPath i v v = true := by
  cases h : inspectPath i v v with
  | true => rfl
  | false =>
    obtain ⟨t,record,off,r,_⟩ := obstruction price pos h
    exact (gate t record off r).elim
end MemoryRecord
