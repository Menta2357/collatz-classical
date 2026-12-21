import Fusion701Dense

namespace Entrance1107
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut orbit_add)
open Salida545875 (a b Restricted Pending)
open P53Balance (newRank NewDown)

def Power (t : Nat) : Prop := ∃ k : Nat, 1708 + 19683*t = 2^k

private theorem powers (k : Nat) : orbit (2^k) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_comm k 1,orbit_add]
    have h : orbit (2^(1+k)) 1 = 2^k := by
      change shortcut (2^(1+k)) = 2^k
      rw [Nat.pow_add]
      change shortcut (2*2^k) = 2^k
      unfold shortcut
      split <;> omega
    rw [h]
    exact ih

theorem powerEntry {t : Nat} (p : Power t) : Converges (X (b t)) := by
  obtain ⟨k,h⟩ := p
  refine ⟨11+k, ?_⟩
  rw [orbit_add,(Entrada701Densa.rightPrefix t).1,h,powers]

/-- These inputs have a direct terminal even though the required
    physical clocks cannot fit the short synchronous window. -/
private theorem larger (x k n : Nat) (hx : 2^k < x) (h : n ≤ k) :
    orbit (2^k) n < orbit x n := by
  induction n generalizing x k with
  | zero => exact hx
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.add_comm n 1,orbit_add,orbit_add x]
      have h1 : orbit (2^(k+1)) 1 = 2^k := by
        change shortcut (2^(k+1)) = 2^k
        rw [Nat.pow_succ]
        unfold shortcut
        split <;> omega
      rw [h1]
      apply ih _ _ _ (by omega)
      change 2^k < shortcut x
      rw [Nat.pow_succ] at hx
      unfold shortcut
      split <;> omega

theorem powerNotShort {t : Nat} (p : Power t) : ¬Short t := by
  obtain ⟨k,h⟩ := p
  rintro ⟨n,lo,j⟩
  have hn : n ≤ k := by
    by_cases ht : n ≤ k
    · exact ht
    have hu : 2^k ≤ (2:Nat)^n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  unfold Joined at j
  rw [orbit_add,orbit_add (X (b t)),(Entrada701Densa.leftPrefix t).1,
      (Entrada701Densa.rightPrefix t).1,h] at j
  exact (Nat.ne_of_lt (larger (33614432+387420489*t) k n (by omega) hn)) j.symm

def exp701 (j : Nat) := 1042+13122*j
def seed (j : Nat) := 2^(exp701 j)/19683

theorem seedExact (j : Nat) : 1708 + 19683*seed j = 2^(exp701 j) := by
  have h : 2^(exp701 j) % 19683 = 1708 := by
    induction j with
    | zero => unfold exp701; decide +kernel
    | succ j ih =>
      rw [show exp701 (j+1) = exp701 j + 13122 by unfold exp701; omega,
          Nat.pow_add,Nat.mul_mod,ih,show (2:Nat)^13122%19683=1 by decide +kernel]
  unfold seed
  have := Nat.div_add_mod (2^(exp701 j)) 19683
  omega

theorem seedIncreases (j : Nat) : seed j < seed (j+1) := by
  have h := seedExact j
  have k := seedExact (j+1)
  have he : exp701 j < exp701 (j+1) := by unfold exp701; omega
  have hl : (2:Nat)^exp701 j < 2^exp701 (j+1) :=
    Nat.pow_lt_pow_right (by decide) he
  omega

theorem seedPaid (j : Nat) :
    Pending (a (seed j)) ∧ ¬Short (seed j) ∧ Converges (X (b (seed j))) ∧
    (Restricted (a (seed j)) → Transfer (a (seed j))) := by
  have p : Power (seed j) := ⟨_,seedExact j⟩
  have h := powerEntry p
  exact ⟨Salida545875.activeA _,powerNotShort p,h,
    fun ih => Salida545875.viaExit _ ih (fun _ => h)⟩

def RestPlus : Prop := ∀ i, Pending i → ¬Added i →
    (¬∃ t, i=a t ∧ Power t) → Transfer i

theorem plus_iff :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ RestPlus := by
  refine ⟨fun h i hp _ _ => Salida545875.scope.mp h i hp, ?_⟩
  intro ext
  apply Salida545875.scope.mpr
  have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Pending i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih i hR hp
    have ind : Restricted i := by
      intro j jp jd
      have low : newRank j<n := by unfold NewDown at jd; omega
      exact ih _ low _ rfl jp
    by_cases h : Added i
    · exact pay h ind
    by_cases p : ∃ t, i=a t ∧ Power t
    · obtain ⟨t,rfl,ht⟩ := p
      exact Salida545875.viaExit _ ind (fun _ => powerEntry ht)
    exact ext i hp h p
  exact fun i hp => all _ _ rfl hp

end Entrance1107
