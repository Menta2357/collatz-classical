import Frontier2047HostUnion

namespace Frontier2047HostPartition
set_option maxHeartbeats 150000000

def H (u : Nat) := 541065761875+5944066965504*u

def Gap (u : Nat) : Prop :=
  u%27=5 ∨ u%27=24 ∨ u%81=9 ∨ u%243=96

instance (u : Nat) : Decidable (Gap u) := by
  unfold Gap
  infer_instance

theorem cut_iff (u : Nat) : Frontier2047HostUnion.Cut (H u) ↔ ¬Gap u := by
  constructor
  · intro h
    rcases h with (⟨m, g, e⟩ | ⟨m,g,e⟩) | (⟨m,e⟩ | ⟨m,e,g⟩)
    · have eq : u=3*m := by unfold H Frontier2047Ternary.A at e; omega
      subst u
      unfold Gap Frontier2047Ternary.OK at *
      omega
    · have eq : u=6+9*m := by unfold H Frontier2047Ternary.B at e; omega
      subst u
      unfold Gap Frontier2047Ternary.OK2 at *
      omega
    · have eq : u=1+3*m := by unfold H at e; omega
      subst u
      unfold Gap
      omega
    · have eq : u=2+3*m := by unfold H at e; omega
      subst u
      unfold Gap
      omega
  · intro h
    unfold Gap at h
    by_cases h1 : u%3=1
    · exact Or.inr (Or.inl ⟨u/3,by unfold H; omega⟩)
    by_cases h2 : u%3=2
    · refine Or.inr (Or.inr ⟨u/3,by unfold H; omega,?_⟩)
      omega
    by_cases h3 : u%9=6
    · refine Or.inl (Or.inr ⟨u/9,?_,by unfold H Frontier2047Ternary.B; omega⟩)
      unfold Frontier2047Ternary.OK2
      omega
    · refine Or.inl (Or.inl ⟨u/3,?_,by unfold H Frontier2047Ternary.A; omega⟩)
      unfold Frontier2047Ternary.OK
      omega

theorem gap_count : ((List.range 243).filter fun u => decide (Gap u)).length=22 := by
  decide +kernel

theorem fixed_veto (h : Nat) :
    (3924201988095+4398046511104*h)%8192=8191 := by omega

#print axioms cut_iff
#print axioms gap_count
#print axioms fixed_veto
end Frontier2047HostPartition
