import NexoInverseMinimumFilter
namespace NexoMinimumTernaryPartition
open Pruned370 NexoReserveMinimalOneArm NexoInverseMinimumFilter
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def Banned (n : Nat) : Prop := n%3=2 ∨ n%9=4 ∨ n%81=10 ∨ n%729=433 ∨ n%729=604 ∨ n%2187=205 ∨ n%2187=991 ∨ n%2187=2170 ∨ n%2187=325 ∨ n%2187=1000 ∨ n%2187=1171 ∨ n%2187=919 ∨ n%2187=1090
instance (n : Nat) : Decidable (Banned n) := by unfold Banned; infer_instance
theorem notBanned (n : Nat) (bad : MinimalBad n) : ¬Banned n := by
  intro H
  unfold Banned at H
  rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H
  · have E : n=2+3*(n/3) := by omega
    exact r0 (n/3) (by rwa [←E])
  · have E : n=4+9*(n/9) := by omega
    exact r1 (n/9) (by rwa [←E])
  · have E : n=10+81*(n/81) := by omega
    exact r2 (n/81) (by rwa [←E])
  · have E : n=433+729*(n/729) := by omega
    exact r3 (n/729) (by rwa [←E])
  · have E : n=604+729*(n/729) := by omega
    exact r4 (n/729) (by rwa [←E])
  · have E : n=205+2187*(n/2187) := by omega
    exact r5 (n/2187) (by rwa [←E])
  · have E : n=991+2187*(n/2187) := by omega
    exact r6 (n/2187) (by rwa [←E])
  · have E : n=2170+2187*(n/2187) := by omega
    exact r7 (n/2187) (by rwa [←E])
  · have E : n=325+2187*(n/2187) := by omega
    exact r8 (n/2187) (by rwa [←E])
  · have E : n=1000+2187*(n/2187) := by omega
    exact r9 (n/2187) (by rwa [←E])
  · have E : n=1171+2187*(n/2187) := by omega
    exact r10 (n/2187) (by rwa [←E])
  · have E : n=919+2187*(n/2187) := by omega
    exact r11 (n/2187) (by rwa [←E])
  · have E : n=1090+2187*(n/2187) := by omega
    exact r12 (n/2187) (by rwa [←E])

def allowed : List Nat := (List.range 2187).filter (fun n => decide (¬Banned n))
theorem count : allowed.length=1174 := by decide +kernel
theorem modEq (n : Nat) : Banned (n%2187) ↔ Banned n := by
  unfold Banned
  rw [Nat.mod_mod_of_dvd n (by decide : 3∣2187)]
  rw [Nat.mod_mod_of_dvd n (by decide : 9∣2187)]
  rw [Nat.mod_mod_of_dvd n (by decide : 81∣2187)]
  rw [Nat.mod_mod_of_dvd n (by decide : 729∣2187)]
  simp [Nat.mod_mod]

theorem locate (n : Nat) (bad : MinimalBad n) : n%2187 ∈ allowed := by
  unfold allowed
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt n (by decide)),?_⟩
  apply decide_eq_true
  intro H
  exact notBanned n bad ((modEq n).mp H)
#print axioms locate
#print axioms count
end NexoMinimumTernaryPartition
