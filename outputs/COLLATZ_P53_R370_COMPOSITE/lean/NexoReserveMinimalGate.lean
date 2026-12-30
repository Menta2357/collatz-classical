import NexoReserveMinimalAfterArm
namespace NexoReserveMinimalGate
open Pruned370 NexoReserveMinimalOneArm
set_option maxHeartbeats 0
def Direct (n : Nat) : Prop := ∃ t, 0<orbit n t ∧ orbit n t<n
def Paid (n : Nat) : Prop :=
  ∃ j px t s, Transfer j ∧ 0<orbit (3*j+2) px ∧ orbit (3*j+2) px<n ∧
    orbit n t=orbit (27*j+20) s
theorem direct_excludes (n : Nat) (r : Direct n) : ¬MinimalBad n := by
  rintro ⟨pos,bad,small⟩
  obtain ⟨t,hp,hl⟩ := r
  exact bad ((conv_shift n t).mp (small _ hp hl))
theorem paid_excludes (n : Nat) (r : Paid n) : ¬MinimalBad n := by
  rintro ⟨pos,bad,small⟩
  obtain ⟨j,px,t,s,cert,hp,hl,eq⟩ := r
  have H := cert ((conv_shift (3*j+2) px).mp (small _ hp hl))
  apply bad
  apply (conv_shift n t).mp
  rw [eq]
  exact (conv_shift (27*j+20) s).mpr H
theorem close_if_cover (cover : ∀ n : Nat, 1<n → Direct n ∨ Paid n) :
    ∀ n : Nat, 0<n → Conv n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    by_cases h : n=1
    · subst n
      exact ⟨0,rfl⟩
    · have hlt : 1<n := by omega
      by_cases good : Conv n
      · exact good
      · have bad : MinimalBad n := ⟨pos,good,fun m hp hl => ih m hl hp⟩
        rcases cover n hlt with D|P
        · exact (direct_excludes n D bad).elim
        · exact (paid_excludes n P bad).elim
theorem classicalClosure (cover : ∀ n : Nat, 1<n → Direct n ∨ Paid n) :
    ∀ n : Nat, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n := by
  intro n hp
  exact (R370OrbitAdapter.conv_eq n).mp (close_if_cover cover n hp)
#print axioms close_if_cover
#print axioms classicalClosure
end NexoReserveMinimalGate
