import TailVecinos6D1Direct
import GapSixSecondZ
namespace TailVecinos6D1Lift
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def param (v : Nat) : Nat := 125+512*v
def S : Prog := ⟨389410,1594323⟩
def V : Prog := ⟨768334,3145728⟩
def Z : Prog := ⟨3504680,14348907⟩
theorem leaf (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) :
    Transfer (334+6144*param v) := by
  have x := shift_meet (xp V) 20 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp V) 20 (by decide +kernel) v
  rw [xp_at] at x
  rw [yp_at] at y
  have ev : V.at v=334+6144*param v := by dsimp [V,Prog.at,param]; omega
  have ez : Z.at v=9*S.at v-10 := by dsimp [Z,S,Prog.at]; omega
  rw [ev] at x y
  rw [ez] at y
  obtain ⟨k,hk⟩ := hit
  intro hx
  have hm := (converges_shift (S.at v) k).mpr (x hx)
  rw [←hk] at hm
  exact y ((converges_shift (9*S.at v-10) k).mp hm)

theorem family (h : Nat) : ∃ v, v<2^(2*h+8) ∧ ∀ u outer,
    Slack 1048576 outer (62+1152*param (v+2^(2*h+8)*u)) → Get outer →
    Transfer (62+1152*param (v+2^(2*h+8)*u)) := by
  obtain ⟨w,hw,_,rule⟩ := GapSixSecondZ.terminal h
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine 389410 1594323 w (2*h+8) (by decide)
  refine ⟨v,hv,?_⟩
  intro u outer slack get
  let Vv := v+2^(2*h+8)*u
  have residue : (S.at Vv)%2^(2*h+8)=w := by
    dsimp [S,Prog.at,Vv]
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 1594323*(2^(2*h+8)*u)=(1594323*u)*2^(2*h+8) by ac_rfl, Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt hw)
  have pay := leaf Vv (rule (S.at Vv) residue)
  exact TailVecinos6D1.branch (param Vv) outer slack get pay
#print axioms leaf
#print axioms family
end TailVecinos6D1Lift
