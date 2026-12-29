import Std
namespace NexoConeRestore

def Cone (rank : Nat → Nat) (live p transfer : Nat → Prop) (i : Nat) :=
  ∀ x, live x → ¬p x → 4096 * rank x < 729 * rank i → transfer x

/-- A local payment demanding only strictly smaller parent obligations restores one mask inside the frozen cone. -/
theorem restore {rank : Nat → Nat} {live p q transfer : Nat → Prop} {i : Nat}
    (pay : ∀ x, live x → ¬p x → q x →
      (∀ y, live y → ¬p y → rank y < rank x → transfer y) → transfer x)
    (get : Cone rank live q transfer i) : Cone rank live p transfer i := by
  intro x lx px dx
  have aux : ∀ n : Nat, ∀ x, rank x = n → live x → ¬p x →
      4096 * rank x < 729 * rank i → transfer x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x ex lx px dx
      by_cases qx : q x
      · apply pay x lx px qx
        intro y ly py dy
        exact ih (rank y) (by omega) y rfl ly py (by omega)
      · exact get x lx qx dx
  exact aux (rank x) x rfl lx px dx

/-- A finite sequence of certified masks, each with a local payment, restores the first mask. -/
theorem restoreChain {rank : Nat → Nat} {live transfer : Nat → Prop} {i : Nat}
    (masks : Nat → Nat → Prop)
    (pay : ∀ k x, live x → ¬masks k x → masks (k+1) x →
      (∀ y, live y → ¬masks k y → rank y < rank x → transfer y) → transfer x)
    (n : Nat) (get : Cone rank live (masks n) transfer i) : Cone rank live (masks 0) transfer i := by
  induction n with
  | zero => exact get
  | succ k ih =>
    exact ih (restore (pay k) get)

end NexoConeRestore
#print axioms NexoConeRestore.restore
#print axioms NexoConeRestore.restoreChain
