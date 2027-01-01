import Component159
import MemoryPeriod
namespace MCycle
open TerrasClock (orbit orbit_add shortcut oddCount)
set_option maxHeartbeats 1500000

def same (y x : Nat) : Prop := ∃ a b, orbit x a = orbit y b

theorem stepSame (y x : Nat) : same y x ↔ same y (Component159.T x) := by
  have defn : Component159.T x=orbit x 1 := by
    change Component159.T x = shortcut x
    unfold Component159.T shortcut
    rfl
  rw [defn]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a,b+1,by rw [←orbit_add,Nat.add_comm 1 a,orbit_add,e,←orbit_add]⟩
  · rintro ⟨a,b,e⟩
    exact ⟨1+a,b,by rw [orbit_add,e]⟩

def MemberMin (y b : Nat) : Prop := 0 < b ∧ same y b ∧ ∀ x, 0 < x → same y x → b ≤ x

theorem componentExists (y : Nat) (hy : 0<y) : ∃ b, MemberMin y b := by
  have pick : ∀ x, 0<x → same y x → ∃ b, MemberMin y b := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro pos mem
      by_cases existsSmall : ∃ z, z<x ∧ 0<z ∧ same y z
      · obtain ⟨z,lt,zp,hz⟩ := existsSmall
        exact ih z lt zp hz
      exact ⟨x,pos,mem,fun z zp hz => Nat.le_of_not_gt fun lt => existsSmall ⟨z,lt,zp,hz⟩⟩
  exact pick y hy ⟨0,0,rfl⟩

def survive (b : Nat) := b%36=3 ∨ b%36=7 ∨ b%36=15 ∨ b%36=19 ∨ b%36=27

theorem componentFilter {i b : Nat} (least : MemberMin (27*i+20) b) (gt : 1<b) :
    b≤16*i+11 ∧ survive b := by
  obtain ⟨hi,h4,h3,h9⟩ := Component159.window (same (27*i+20)) i b
    ⟨0,0,rfl⟩ least.2.1 gt least.2.2 (stepSame _)
  refine ⟨hi,?_⟩
  unfold survive
  have h : b%36%4=3 ∧ b%36%3≠2 ∧ b%36%9≠4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 4∣36),Nat.mod_mod_of_dvd _ (by decide : 3∣36),
        Nat.mod_mod_of_dvd _ (by decide : 9∣36)]
    exact ⟨h4,h3,h9⟩
  have l := Nat.mod_lt b (by decide : 0<36)
  generalize b%36=x at *
  have casesX : x=3 ∨ x=7 ∨ x=11 ∨ x=15 ∨ x=19 ∨ x=23 ∨ x=27 ∨ x=31 ∨ x=35 := by omega
  rcases casesX with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
end MCycle
