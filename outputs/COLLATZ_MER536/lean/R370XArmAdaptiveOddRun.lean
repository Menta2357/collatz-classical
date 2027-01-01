import R370RegionNineSixteenthsYOnly
namespace R370XArmAdaptiveOddRun
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
open TerrasClock (orbit orbit_add shortcut shortcut_even shortcut_odd)
set_option maxHeartbeats 1500000

theorem meeting (i h u : Nat) (entry : i+1=2^h*u) (phase : (3^h*u)%4=3) :
    Joined i (X i) := by
  let U:=3^h*u
  have p : U%4=3 := phase
  have a : orbit i h+1=U := oddRun_endpoint entry
  have e : X i+1=2^h*(3*u) := by
    unfold X
    rw [show 2^h*(3*u)=3*(2^h*u) by ac_rfl,←entry]
    omega
  have b : orbit (X i) h+1=3*U := by
    have q := oddRun_endpoint e
    unfold U
    rw [show 3*(3^h*u)=3^h*(3*u) by ac_rfl]
    exact q
  have x : orbit i h%4=2 := by omega
  have y : orbit (X i) h%4=0 := by omega
  have f := shortcut_even (x:=orbit i h) (by omega)
  have g := shortcut_odd (x:=shortcut (orbit i h)) (by omega)
  have m := shortcut_even (x:=orbit (X i) h) (by omega)
  have n := shortcut_even (x:=shortcut (orbit (X i) h)) (by omega)
  refine ⟨h+2,h+2,?_⟩
  rw [orbit_add,orbit_add]
  change shortcut (shortcut (orbit i h))=shortcut (shortcut (orbit (X i) h))
  omega

theorem armX (i h u : Nat) (hi : 2≤i) (entry : i+1=2^h*u) (phase : (3^h*u)%4=3)
    (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  have c := regionNineSixteenths i sm i (by omega) (by omega)
  obtain ⟨s,t,eq⟩ := meeting i h u entry phase
  have z := (converges_shift i s).mpr c
  rw [eq] at z
  exact (converges_shift (X i) t).mp z
end R370XArmAdaptiveOddRun
