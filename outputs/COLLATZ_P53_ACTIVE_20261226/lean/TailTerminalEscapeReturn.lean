import TailVecinos7EightLift
namespace TailTerminalEscapeReturn
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem oddReturn (u : Nat) :
    orbit (50+64*u) 6=22+27*u ∧
    orbit (440+576*u) 6=188+243*u := by
  constructor
  · have e := meet_sound ⟨50,64⟩ 6 ⟨22,27⟩ 0 (by decide +kernel) u
    simpa [Prog.at] using e
  · have e := meet_sound ⟨440,576⟩ 6 ⟨188,243⟩ 0 (by decide +kernel) u
    simpa [Prog.at] using e
theorem evenReturn (u : Nat) :
    orbit (18+64*u) 6=26+81*u ∧
    orbit (152+576*u) 6=22+81*u := by
  constructor
  · have e := meet_sound ⟨18,64⟩ 6 ⟨26,81⟩ 0 (by decide +kernel) u
    simpa [Prog.at] using e
  · have e := meet_sound ⟨152,576⟩ 6 ⟨22,81⟩ 0 (by decide +kernel) u
    simpa [Prog.at] using e
theorem continuation (u : Nat) (hit : ∃ k, orbit (9*(22+27*u)-10) k=orbit (22+27*u) k) :
    ∃ k, orbit (9*(50+64*u)-10) k=orbit (50+64*u) k := by
  obtain ⟨k,hk⟩ := hit
  refine ⟨6+k,?_⟩
  have E := oddReturn u
  rw [show 9*(50+64*u)-10=440+576*u by omega,orbit_add,orbit_add,E.1,E.2]
  rwa [show 188+243*u=9*(22+27*u)-10 by omega]
def root : Prog := ⟨2860670,4718592⟩
def S : Prog := ⟨966568,1594323⟩
def Z : Prog := ⟨8699102,14348907⟩
theorem branch (v : Nat) (hit : ∃ k, orbit (9*S.at v-10) k=orbit (S.at v) k) : Transfer (root.at v) := by
  have x := shift_meet (xp root) 19 S 0 (by decide +kernel) v
  have y := shift_meet Z 0 (yp root) 19 (by decide +kernel) v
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
  obtain ⟨v,hv,eq⟩ := DyadicSelector.existsAffine 966568 1594323 w (2*h+8) (by decide)
  refine ⟨v,hv,?_⟩
  intro u
  let Vv := v+2^(2*h+8)*u
  have residue : (S.at Vv)%2^(2*h+8)=w := by
    dsimp [S,Prog.at,Vv]
    rw [Nat.mul_add,←Nat.add_assoc]
    rw [show 1594323*(2^(2*h+8)*u)=(1594323*u)*2^(2*h+8) by ac_rfl,Nat.add_mul_mod_self_right]
    exact eq.trans (Nat.mod_eq_of_lt hw)
  exact branch Vv (rule (S.at Vv) residue)
#print axioms oddReturn
#print axioms evenReturn
#print axioms continuation
#print axioms family
end TailTerminalEscapeReturn
