import R370YArmLowerSource
namespace R370YArmEightAdaptive
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths R370XArmAdaptiveYFusion R370YArmLowerSource
open R370RegionNineSixteenthsYOnly
set_option maxHeartbeats 1500000

theorem excludedEight (v : Nat) (sm : ∀j<8+9*v,¬Hard j)
    (xc : Converges (X (7+8*v))) : ¬Hard (8+9*v) := by
  apply arms_exclude _ _ (armEightLinked v sm xc)
  rw [show 8+9*v=2+3*(2+3*v) by omega] at sm ⊢
  exact R370XArmEnlarged.armModThree _ sm

theorem adaptiveSource (v h u : Nat) (entry : v+1=2^h*u) (phase : 3^h*u%4=1)
    (sm : ∀j<8+9*v,¬Hard j) : Converges (X (7+8*v)) := by
  have en : 7+8*v+1=2^(h+3)*u := by
    rw [pow_add,show 2^3=8 by decide,show 2^h*8*u=8*(2^h*u) by ac_rfl,←entry]
    omega
  have ph : 3^(h+3)*u%4=3 := by
    rw [pow_add,show 3^3=27 by decide,show 3^h*27*u=27*(3^h*u) by ac_rfl,Nat.mul_mod,phase]
  exact R370XArmAdaptiveOddRun.armX _ (h+3) u (by omega) en ph (fun j hj => sm j (by omega))

theorem excluded_adaptive (v h u : Nat) (entry : v+1=2^h*u) (phase : 3^h*u%4=1)
    (sm : ∀j<8+9*v,¬Hard j) : ¬Hard (8+9*v) :=
  excludedEight v sm (adaptiveSource v h u entry phase sm)

theorem excluded_source_guard (v : Nat)
    (guard : (7+8*v)%3=2 ∨ (7+8*v)%27=6 ∨ (7+8*v)%27=23 ∨ (7+8*v)%27=18 ∨ (7+8*v)%27=2 ∨ (7+8*v)%27=21)
    (sm : ∀j<8+9*v,¬Hard j) : ¬Hard (8+9*v) := by
  apply excludedEight v sm
  have small : ∀ j<7+8*v,¬Hard j := fun j hj => sm j (by omega)
  rcases guard with a|b|c|d|e|f
  · exact R370XArmEnlarged.newGuard _ (by omega) (Or.inr (Or.inl a)) small
  · exact R370XArmEnlarged.newGuard _ (by omega) (Or.inr (Or.inr b)) small
  · exact fourGuard _ (Or.inl c) small
  · exact fourGuard _ (Or.inr (Or.inl d)) small
  · exact fourGuard _ (Or.inr (Or.inr (Or.inl e))) small
  · exact fourGuard _ (Or.inr (Or.inr (Or.inr f))) small
end R370YArmEightAdaptive
