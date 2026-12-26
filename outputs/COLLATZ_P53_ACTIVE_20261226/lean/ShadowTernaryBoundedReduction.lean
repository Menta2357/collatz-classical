import ShadowTernaryReserveOne
namespace ShadowTernaryBoundedReduction
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
def Covered (i : Nat) : Prop := i%3≠2 ∨ i%81=65
def Bounded (C a : Nat) : Prop :=
  (∀ i, Covered i → 2*i+1≤C*(2*a+1) → Transfer i) → Transfer a

private theorem transport {x y k l : Nat} (h : orbit x k=orbit y l) (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [h] at reached
  exact (converges_shift y l).mp reached

theorem drop (j : Nat) (prior : Transfer (7+8*j))
    (cut : Converges (X (8+9*j)) → Converges (9*(8+9*j)+8)) : Transfer (8+9*j) := by
  have H := meet_sound ⟨23,24⟩ 3 ⟨80,81⟩ 0 (by decide +kernel) j
  have K := meet_sound ⟨209,216⟩ 3 ⟨236,243⟩ 0 (by decide +kernel) j
  dsimp only [Prog.at] at H K
  have hx : orbit (X (7+8*j)) 3=orbit (9*(8+9*j)+8) 0 := by
    rw [show X (7+8*j)=23+24*j by unfold X; omega,
        show 9*(8+9*j)+8=80+81*j by omega]
    exact H
  have hy : orbit (Y (7+8*j)) 3=orbit (Y (8+9*j)) 0 := by
    rw [show Y (7+8*j)=209+216*j by unfold Y; omega,
        show Y (8+9*j)=236+243*j by unfold Y; omega]
    exact K
  intro h
  exact transport hy (prior (transport hx.symm (cut h)))

theorem bounded (a : Nat) : Bounded (2^23) a := by
  induction a using Nat.strongRecOn with
  | ind a smaller =>
    intro pay
    by_cases nz : a%3≠2
    · exact pay a (Or.inl nz) (by omega)
    have tern : a%3=2 := by omega
    by_cases deep : a%9=8
    · have eq : a=8+9*(a/9) := by omega
      have prior : Transfer (7+8*(a/9)) := by
        apply smaller _ (by omega)
        intro i cl size
        exact pay i cl (Nat.le_trans size (by omega))
      have cut := ShadowTernaryUniformCut.all a (by omega)
        (fun i nz h => pay i (Or.inl nz) (Nat.le_trans h (by omega)))
      rw [eq] at cut ⊢
      exact drop (a/9) prior cut
    · exact ShadowTernaryReserveOne.bounded a tern deep
        (fun i nz h => pay i (Or.inl nz) h)
        (fun sixtyfive => pay a (Or.inr sixtyfive) (by omega))

theorem failure (a : Nat) (bad : ¬Transfer a) :
    ∃ i, Covered i ∧ 2*i+1≤2^23*(2*a+1) ∧ ¬Transfer i := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply bounded a
  intro i cl size
  exact Classical.byContradiction (fun h => no ⟨i,cl,size,h⟩)
end ShadowTernaryBoundedReduction
