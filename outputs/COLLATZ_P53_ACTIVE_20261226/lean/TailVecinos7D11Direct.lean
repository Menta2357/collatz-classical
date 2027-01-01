import TailVecinos7Reverse141
namespace TailVecinos7D11Direct
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

namespace R85
def root : Prog := ⟨197246,589824⟩
def S : Prog := ⟨177724,531441⟩
def Z : Prog := ⟨1599506,4782969⟩
theorem branch (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have x := shift_meet (xp root) 16 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 16 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez] at y
  obtain ⟨k,hk⟩ := hit
  intro hx
  have hm := (converges_shift (S.at v) k).mpr (x hx)
  rw [←hk] at hm
  exact y ((converges_shift (9*S.at v-10) k).mp hm)

theorem family (h : Nat) : ∃ v, v<2^(2*h+8) ∧ ∀ u, Transfer (root.at (v+2^(2*h+8)*u)) := by
  obtain ⟨w,hw,_,rule⟩ := GapSixSecondZ.terminal h
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine 177724 531441 w (2*h+8) (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  let Vv := v+2^(2*h+8)*u
  have residue : (S.at Vv)%2^(2*h+8)=w := by
    dsimp [S,Prog.at,Vv]
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 531441*(2^(2*h+8)*u)=(531441*u)*2^(2*h+8) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt hw)
  exact branch Vv (rule (S.at Vv) residue)
#print axioms family
end R85

namespace R238
def root : Prog := ⟨549758,589824⟩
def S : Prog := ⟨495343,531441⟩
def Z : Prog := ⟨4458077,4782969⟩
theorem branch (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have x := shift_meet (xp root) 16 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 16 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez] at y
  obtain ⟨k,hk⟩ := hit
  intro hx
  have hm := (converges_shift (S.at v) k).mpr (x hx)
  rw [←hk] at hm
  exact y ((converges_shift (9*S.at v-10) k).mp hm)

theorem family (h : Nat) : ∃ v, v<2^(2*h+8) ∧ ∀ u, Transfer (root.at (v+2^(2*h+8)*u)) := by
  obtain ⟨w,hw,_,rule⟩ := GapSixSecondZ.terminal h
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine 495343 531441 w (2*h+8) (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  let Vv := v+2^(2*h+8)*u
  have residue : (S.at Vv)%2^(2*h+8)=w := by
    dsimp [S,Prog.at,Vv]
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 531441*(2^(2*h+8)*u)=(531441*u)*2^(2*h+8) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt hw)
  exact branch Vv (rule (S.at Vv) residue)
#print axioms family
end R238
end TailVecinos7D11Direct
