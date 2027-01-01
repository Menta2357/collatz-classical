import NexoRegion
import CoberturaV4Kernel

namespace CollatzCharacterBridge.M3ParityNexo

open CoberturaInverted (X Y single_swap converges_shift)
open CoberturaV4Kernel (Affine IH C)
open TerrasClock (orbit oddCount additive orbit_add oddCount_add additive_add)

private def profile : Affine := ⟨29632, 65536⟩
private def full_start : Affine := ⟨800084, 1769472⟩
private def start : Affine := ⟨4688, 10368⟩
private def finish : Affine := ⟨110, 243⟩

def index (u : Nat) : Nat := profile.eval u
def parameter (u : Nat) : Nat := 57 + 128*u
def middle (u : Nat) : Nat := 23 + 27*parameter u
def terminal (u : Nat) : Nat := finish.eval u

private theorem index_form (u : Nat) : index u = 448+512*parameter u := by
  dsimp [index, profile, Affine.eval, parameter]
  omega

private theorem start_form (u : Nat) : start.eval u = X (middle u) := by
  dsimp [start, Affine.eval, X, middle, parameter]
  omega

theorem full_start_form (u : Nat) : full_start.eval u = Y (index u) := by
  dsimp [full_start, Affine.eval, Y, index, profile]
  omega

/-- All sixteen physical parity letters, including the certified swap. -/
theorem full_word_compiles :
    CoberturaV4Kernel.run profile full_start
      [.E, .E, .O, .E, .E, .E, .E, .E, .E,
       .E, .E, .E, .E, .O, .E, .E] = some finish := by
  decide

/-- The seven physical parity letters are checked at both coefficient levels. -/
theorem tail_compiles :
    CoberturaV4Kernel.run profile start
      [.E, .E, .E, .E, .O, .E, .E] = some finish := by
  decide

/-- The existing nine-step swap gives the first physical segment and its book. -/
theorem swap_history (u : Nat) :
    orbit (Y (index u)) 9 = X (middle u) ∧
    oddCount (Y (index u)) 9 = 1 ∧
    additive (Y (index u)) 9 = 4 := by
  obtain ⟨_, target, _, _, count, cost⟩ := single_swap (parameter u)
  rw [←index_form u] at target count cost
  exact ⟨target, count, cost⟩

/-- EEEE O EE has one odd source state and local additive sixteen. -/
theorem tail_history (u : Nat) :
    orbit (X (middle u)) 7 = terminal u ∧
    oddCount (X (middle u)) 7 = 1 ∧
    additive (X (middle u)) 7 = 16 := by
  have shape : X (middle u) = 4688 + 2^7*(81*u) := by
    dsimp [X, middle, parameter]
    omega
  obtain ⟨state, count, cost⟩ := CoberturaInverted.cylinder 4688 7 (81*u)
  have base_state : orbit 4688 7 = 110 := by decide
  have base_count : oddCount 4688 7 = 1 := by decide
  have base_cost : additive 4688 7 = 16 := by decide
  constructor
  · rw [shape, state, base_state, base_count]
    dsimp [terminal, finish, Affine.eval]
    omega
  constructor
  · rw [shape, count, base_count]
  · rw [shape, cost, base_cost]

/-- The original Y(v) book is retained across both physical segments. -/
theorem complete_history (u : Nat) :
    orbit (Y (index u)) 16 = terminal u ∧
    oddCount (Y (index u)) 16 = 2 ∧
    additive (Y (index u)) 16 = 8204 ∧
    2^16*terminal u = 3^2*Y (index u)+8204 := by
  obtain ⟨head, head_count, head_cost⟩ := swap_history u
  obtain ⟨tail, tail_count, tail_cost⟩ := tail_history u
  have state : orbit (Y (index u)) 16 = terminal u := by
    rw [show (16:Nat) = 9+7 by decide, orbit_add, head, tail]
  have count : oddCount (Y (index u)) 16 = 2 := by
    rw [show (16:Nat) = 9+7 by decide, oddCount_add, head, head_count, tail_count]
  have cost : additive (Y (index u)) 16 = 8204 := by
    rw [show (16:Nat) = 9+7 by decide, additive_add, head, head_cost, tail_count, tail_cost]
  have book := TerrasClock.exact_book (Y (index u)) 16
  rw [state, count, cost] at book
  exact ⟨state, count, cost, book⟩

theorem price (u : Nat) : 171*(terminal u+1) < index u := by
  dsimp [terminal, finish, index, profile, Affine.eval]
  omega

/-- Nexo pays the positive terminal under IH(v); the affine compiler
then propagates convergence through the physical tail and swap. -/
theorem converges_from_ih (u : Nat) (ih : IH (index u)) : C (Y (index u)) := by
  have positive : 0 < terminal u := by dsimp [terminal, finish, Affine.eval]; omega
  have last : C (terminal u) :=
    NexoRegion.converges_of_le ih (terminal u) positive (Nat.le_of_lt (price u))
  have back := CoberturaV4Kernel.run_sound tail_compiles u ih
  have at_start : C (X (middle u)) := by
    rw [←start_form u]
    exact back last
  have head := (swap_history u).1
  have along : C (orbit (Y (index u)) 9) := by rw [head]; exact at_start
  exact (converges_shift (Y (index u)) 9).mp along

end CollatzCharacterBridge.M3ParityNexo
