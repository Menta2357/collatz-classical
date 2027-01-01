import MemoryRecord
namespace MCycle
open TerrasClock (orbit shortcut orbit_add)
open MemoryRecord (finish)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

/-- Only the physical clock is advanced. Failure to find a paid value returns false. -/
def untilPaid (i x : Nat) : Nat → Bool
  | 0 => decide (finish i x)
  | n+1 => if finish i x then true else untilPaid i (shortcut x) n

theorem untilPaid_sound {i x fuel : Nat} (h : untilPaid i x fuel = true) :
    ∃ k ≤ fuel, finish i (orbit x k) := by
  induction fuel generalizing x with
  | zero => exact ⟨0,by decide,of_decide_eq_true h⟩
  | succ n ih =>
    by_cases stop : finish i x
    · exact ⟨0,by omega,stop⟩
    rw [untilPaid,if_neg stop] at h
    obtain ⟨k,le,hk⟩ := ih h
    exact ⟨1+k,by omega,by rw [orbit_add]; exact hk⟩

/-- The state after the initial m odd steps of Y is 3^(m+1)-1. -/
def checked (m : Nat) : Bool :=
  untilPaid ((2^m-7)/9) (3^(m+1)-1) (6*m+64)

def block (j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checked (4+6*j) && block (j+1) n

theorem member {j n k : Nat} (ok : block j n = true) (lo : j≤k) (hi : k<j+n) :
    checked (4+6*k) = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [block,Bool.and_eq_true] at ok
    by_cases e : j=k
    · exact e ▸ ok.1
    exact ih ok.2 (by omega) (by omega)
end MCycle
