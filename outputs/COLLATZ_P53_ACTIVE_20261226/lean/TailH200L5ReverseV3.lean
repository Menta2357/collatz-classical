import TailH200CommonCenter
import Offset2Expanded
namespace TailH200L5ReverseV3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailH200CommonCenter (l5)
set_option maxHeartbeats 1500000
def q (v : Nat) := 190241+559872*v
theorem physical (v : Nat) :
    orbit (3*l5.at v+2) 7=9*q v+2 ∧ orbit (27*l5.at v+20) 7=q v := by
  constructor
  · have e := meet_sound ⟨901883,2654208⟩ 7 ⟨1712171,5038848⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 3*l5.at v+2=901883+2654208*v by dsimp [l5,Prog.at];omega,
        show 9*q v+2=1712171+5038848*v by unfold q;omega]
    exact e
  · have e := meet_sound ⟨8116949,23887872⟩ 7 ⟨190241,559872⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 27*l5.at v+20=8116949+23887872*v by dsimp [l5,Prog.at];omega,
        show q v=190241+559872*v by rfl]
    exact e
theorem reversePort (v : Nat) :
    Transfer (l5.at v) ↔ (Converges (9*q v+2) → Converges (q v)) := by
  have x := converges_shift (3*l5.at v+2) 7
  have y := converges_shift (27*l5.at v+20) 7
  obtain ⟨h1,h2⟩ := physical v
  rw [h1] at x
  rw [h2] at y
  change (Converges (3*l5.at v+2) → Converges (27*l5.at v+20)) ↔ _
  constructor
  · intro h c
    exact y.mpr (h (x.mp c))
  · intro h c
    exact y.mp (h (x.mpr c))
theorem terminalWall (v : Nat) : ¬ReverseQ64.GoodQ (q v) := by
  intro h
  obtain ⟨s,n,d,e,_,_⟩ := h
  unfold q at e
  omega
theorem adaptiveWall (v : Nat) : ¬ ReverseAdaptiveQ64.Guard (760964+2239488*v) := by
  rintro ⟨h,m,e,hg⟩
  cases h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e hg
    rcases hg with hm|⟨a,ea,ha⟩
    · omega
    · have eq : a=q v := by unfold q;omega
      rw [eq] at ha
      exact terminalWall v ha
  | succ h =>
    rw [Nat.pow_succ, show 2^h*2*m=2*(2^h*m) by ac_rfl] at e
    omega
theorem beforeWall (v : Nat) : ¬ForwardQ64.Before37 (1014619+2985984*v) := by
  rintro (⟨n,d,e,hg⟩|⟨a,e,ha⟩)
  · cases n with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at e hg
      unfold ReverseQ64.Terminal at hg
      omega
    | succ n =>
      rw [Nat.pow_succ, show 4^n*4*d=4*(4^n*d) by ac_rfl] at e
      omega
  · rcases ha with ⟨z,ez,hz⟩|⟨z,ez,hz⟩
    · have qeq : z=760964+2239488*v := by omega
      rw [qeq] at hz
      exact adaptiveWall v hz
    · omega
theorem liftWall (v : Nat) : ¬Lift37Q64.Guard (1014619+2985984*v) := by
  rintro ⟨h,m,e,hg⟩
  cases h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e hg
    rcases hg with hb|⟨z,ez,hz⟩
    · rw [←e] at hb
      exact beforeWall v hb
    · omega
  | succ h =>
    rw [Nat.pow_succ, show 4^h*4*m=4*(4^h*m) by ac_rfl] at e
    omega
theorem offsetWall (v : Nat) : ¬Offset2Expanded.Guard (2029238+5971968*v) := by
  rintro ⟨h,m,e,hg⟩
  cases h with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e hg
    rcases hg with ⟨z,ez,hz⟩|⟨z,ez,hz⟩
    · have qeq : z=1014619+2985984*v := by omega
      rw [qeq] at hz
      exact liftWall v hz
    · omega
  | succ h =>
    rw [Nat.pow_succ, show 4^h*4*m=4*(4^h*m) by ac_rfl] at e
    omega
end TailH200L5ReverseV3
