import CollatzResidualBase0Direct27
import Base0Inversion95Even
import Base0Inversion95Monks

namespace CollatzResidualBase0Inversion95

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed)

def Nexo (i : Nat) : Prop := ∃ t, i=20975444+33554432*t
def Monks (i : Nat) : Prop := ∃ t, i=136318804+268435456*t

theorem disjoint (i : Nat) : Nexo i → ¬Monks i := by
  rintro ⟨s,rfl⟩ ⟨t,eq⟩
  omega

theorem six_outside (j : Nat) : ¬Nexo (6+96*j) ∧ ¬Monks (6+96*j) := by
  constructor <;> (rintro ⟨t,eq⟩; omega)

theorem example3924 : LowRank 3924 ∧ Eligible0 3924 ∧ ¬Nexo 3924 ∧ ¬Monks 3924 := by
  refine ⟨⟨1,1963,by decide,by decide,by decide⟩, ?_, ?_, ?_⟩
  · refine ⟨by omega,by omega,?_⟩
    rintro (⟨b,k,d,eq,guard,phase⟩ | ⟨b,_,_,eq,_,_⟩)
    · have h : b=981 := by omega
      subst b
      cases k with
      | zero => simp at guard phase; omega
      | succ k =>
        have multiple : 2*4^(k+1)*d=8*(4^k*d) := by
          rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
          ac_rfl
        rw [multiple] at guard
        omega
    · omega
  · rintro ⟨t,eq⟩
    omega
  · rintro ⟨t,eq⟩
    omega

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i →
    i%32≠15 → ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i → Transfer i

theorem remaining_iff : CollatzResidualBase0Direct27.Remaining0 ↔ Remaining0 := by
  constructor
  · exact fun old i low eligible outside no15 noDirect _ _ =>
      old i low eligible outside no15 noDirect
  · intro rem i low eligible outside no15 noDirect
    by_cases nexo : Nexo i
    · obtain ⟨t,rfl⟩ := nexo
      exact Base0Inversion95Even.transfer t
    by_cases monks : Monks i
    · obtain ⟨t,rfl⟩ := monks
      exact Base0Inversion95Monks.transfer t
    · exact rem i low eligible outside no15 noDirect nexo monks

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Direct27.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i → Transfer i) :=
  convergence_iff_remaining

end CollatzResidualBase0Inversion95
