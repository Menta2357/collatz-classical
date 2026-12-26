import JointLast22No1855Exact
namespace J22Rest20Source
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open P53Balance (NewDown weights522)
def a (w : Nat) := 97067155044180519933+186773283746309210112*w
def b (w : Nat) := 13696359849597349+26354064908115072*w
def da := 186773283746309210112*16
def db := 26354064908115072*16
theorem route (w : Nat) (p : Transfer (b w)) : Transfer (a w) := by
  have H := shift_meet (xp ⟨97067155044180519933,186773283746309210112⟩) 57
    (xp ⟨13696359849597349,26354064908115072⟩) 3 (by decide +kernel) w
  have G := shift_meet (yp ⟨13696359849597349,26354064908115072⟩) 7
    (yp ⟨97067155044180519933,186773283746309210112⟩) 61 (by decide +kernel) w
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (p (H hx))
theorem price (w t : Nat) (h : AutoRank.check weights522 ⟨a w,da,b w,db⟩ = true) :
    NewDown (a (w+16*t)) (b (w+16*t)) := by
  have H := AutoRank.sound weights522 ⟨a w,da,b w,db⟩ h t
  have ea : a (w+16*t) = a w+da*t := by unfold a da; omega
  have eb : b (w+16*t) = b w+db*t := by unfold b db; omega
  rw [ea,eb]
  exact H
theorem first_price (t : Nat) : NewDown (a (16*t)) (b (16*t)) := by
  simpa only [Nat.zero_add] using price 0 t (by decide +kernel)

def allowed := [0,1,3,4,6,7,8,9,10,11,12,13,14,15]
def late : List (Nat×Nat) := [(880602513408,3921),(60183678025728,268033),(4760622968832,21201),(5015306502144,22335),(5283615080448,23529),(39582418599936,176277),(2048,17),(2048,257)]
def checks (w : Nat) :=
  PortV7WideMainChecks.leafOK (a w) da (b w) db &&
  decide (JointGate92V7Last22Guard.AvoidGate (b w) db) &&
  decide (JointGate92V7Last22Guard.Avoid42 (b w) db) &&
  late.all (fun p => decide ((b w)%Nat.gcd db p.1 ≠ p.2%Nat.gcd db p.1))
theorem table : allowed.all checks = true := by decide +kernel

end J22Rest20Source
