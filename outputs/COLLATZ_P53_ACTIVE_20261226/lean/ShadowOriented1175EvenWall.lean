import ShadowDyadic471ActiveV2
import ShadowOrientedGetAdmissionWallV2
namespace ShadowOriented1175EvenWall
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance CentralBridge
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def root : Prog := ⟨1803397266583,2507653251072⟩
def leaf : Prog := ⟨320965968588,446308403328⟩
def wall : Prog := ⟨2567727748711,3570467226624⟩

theorem lower (t : Nat) : NewDown (root.at t) (leaf.at t) :=
  AutoRank.sound weights522 ⟨root.a,root.d,leaf.a,leaf.d⟩ (by decide +kernel) t

theorem transfer (t : Nat) (pay : Transfer (leaf.at t)) : Transfer (root.at t) := by
  have left := shift_meet (xp root) 14 (xp leaf) 2 (by decide +kernel) t
  have right := shift_meet (yp leaf) 4 (yp root) 16 (by decide +kernel) t
  rw [xp_at,xp_at] at left
  rw [yp_at,yp_at] at right
  exact fun h => right (pay (left h))

theorem veto (t : Nat) : ¬LiveNow (leaf.at t) := by
  intro H
  have p := (ShadowOrientedGetAdmissionWallV2.liveNecessary H).1
  change (320965968588+446308403328*t)%2=1 at p
  omega

theorem historical12 (t : Nat) :
    leaf.at t=12+96*(3343395506+4649045868*t) ∧
    103+768*(3343395506+4649045868*t)=wall.at t := by
  change 320965968588+446308403328*t=12+96*(3343395506+4649045868*t) ∧
    103+768*(3343395506+4649045868*t)=2567727748711+3570467226624*t
  omega

theorem wallPrice (t : Nat) : ¬NewDown (root.at t) (wall.at t) := by
  have A := AutoRank.upper weights522 root.a root.d t
  have B := AutoRank.lower weights522 wall.a wall.d t
  have U : AutoRank.high weights522 root.a root.d=1 := by decide +kernel
  have L : AutoRank.low weights522 wall.a wall.d=1 := by decide +kernel
  rw [U] at A
  rw [L] at B
  have G := Nat.mul_le_mul_right (2*root.at t+1) A
  have H := Nat.mul_le_mul_right (2*wall.at t+1) B
  change newRank (root.at t)≤1*(2*(1803397266583+2507653251072*t)+1) at G
  change 1*(2*(2567727748711+3570467226624*t)+1)≤newRank (wall.at t) at H
  intro down
  unfold NewDown at down
  omega
end ShadowOriented1175EvenWall
