import TailVecinos7D11Direct
namespace TailVecinos7EvenLift
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem evenTerminal (A B h : Nat) (odd : B%2=1) :
    ∃ v, v<2^(2*h+7) ∧ ∀ u, ∃ k,
      orbit (9*(2*(A+B*(v+2^(2*h+7)*u)))-10) k =
      orbit (2*(A+B*(v+2^(2*h+7)*u))) k := by
  obtain ⟨w,hw,even,rule⟩ := GapSixSecondZ.terminal h
  have twoM : 2^(2*h+8)=2*2^(2*h+7) := by
    rw [show 2*h+8=(2*h+7)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have we : w=2*(w/2) := by omega
  have half : w/2<2^(2*h+7) := by rw [twoM] at hw; omega
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine A B (w/2) (2*h+7) odd
  refine ⟨v,hv,?_⟩
  intro u
  let s := 2*(A+B*(v+2^(2*h+7)*u))
  have small : (A+B*(v+2^(2*h+7)*u))%2^(2*h+7)=w/2 := by
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show B*(2^(2*h+7)*u)=(B*u)*2^(2*h+7) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt half)
  have residue : s%2^(2*h+8)=w := by
    rw [twoM]
    unfold s
    rw [Nat.mul_mod_mul_left,small,←we]
  exact rule s residue
#print axioms evenTerminal

namespace D11R113
def root : Prog := ⟨261758,589824⟩
def S : Prog := ⟨157234,354294⟩
def Z : Prog := ⟨1415096,3188646⟩
theorem branch (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have x := shift_meet (xp root) 15 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 15 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez] at y
  obtain ⟨k,hk⟩ := hit
  intro hx
  have hm := (converges_shift (S.at v) k).mpr (x hx)
  rw [←hk] at hm
  exact y ((converges_shift (9*S.at v-10) k).mp hm)
theorem family (h : Nat) : ∃ v, v<2^(2*h+7) ∧ ∀ u, Transfer (root.at (v+2^(2*h+7)*u)) := by
  obtain ⟨v,hv,rule⟩ := evenTerminal 78617 177147 h (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  apply branch
  have e : S.at (v+2^(2*h+7)*u) = 2*(78617+177147*(v+2^(2*h+7)*u)) := by
    dsimp [S,Prog.at]; omega
  rw [e]
  exact rule u
#print axioms family
end D11R113

namespace D11R211
def root : Prog := ⟨487550,589824⟩
def S : Prog := ⟨292862,354294⟩
def Z : Prog := ⟨2635748,3188646⟩
theorem branch (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have x := shift_meet (xp root) 15 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 15 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ez] at y
  obtain ⟨k,hk⟩ := hit
  intro hx
  have hm := (converges_shift (S.at v) k).mpr (x hx)
  rw [←hk] at hm
  exact y ((converges_shift (9*S.at v-10) k).mp hm)
theorem family (h : Nat) : ∃ v, v<2^(2*h+7) ∧ ∀ u, Transfer (root.at (v+2^(2*h+7)*u)) := by
  obtain ⟨v,hv,rule⟩ := evenTerminal 146431 177147 h (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  apply branch
  have e : S.at (v+2^(2*h+7)*u) = 2*(146431+177147*(v+2^(2*h+7)*u)) := by
    dsimp [S,Prog.at]; omega
  rw [e]
  exact rule u
#print axioms family
end D11R211

namespace D35R161
def root : Prog := ⟨746366,1179648⟩
def S : Prog := ⟨672490,1062882⟩
def Z : Prog := ⟨6052400,9565938⟩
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
theorem family (h : Nat) : ∃ v, v<2^(2*h+7) ∧ ∀ u, Transfer (root.at (v+2^(2*h+7)*u)) := by
  obtain ⟨v,hv,rule⟩ := evenTerminal 336245 531441 h (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  apply branch
  have e : S.at (v+2^(2*h+7)*u) = 2*(336245+531441*(v+2^(2*h+7)*u)) := by
    dsimp [S,Prog.at]; omega
  rw [e]
  exact rule u
#print axioms family
end D35R161

namespace D7R144
def root : Prog := ⟨222078,393216⟩
def S : Prog := ⟨200098,354294⟩
def Z : Prog := ⟨1800872,3188646⟩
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
theorem family (h : Nat) : ∃ v, v<2^(2*h+7) ∧ ∀ u, Transfer (root.at (v+2^(2*h+7)*u)) := by
  obtain ⟨v,hv,rule⟩ := evenTerminal 100049 177147 h (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  apply branch
  have e : S.at (v+2^(2*h+7)*u) = 2*(100049+177147*(v+2^(2*h+7)*u)) := by
    dsimp [S,Prog.at]; omega
  rw [e]
  exact rule u
#print axioms family
end D7R144
end TailVecinos7EvenLift
