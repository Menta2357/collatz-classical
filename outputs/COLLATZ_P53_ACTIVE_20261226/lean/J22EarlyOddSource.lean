import JointLast22No1855Exact
namespace J22EarlyOddSource
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open P53Balance (NewDown weights522)
def a (w : Nat) := 34323005035654769661+186773283746309210112*w
def b (w : Nat) := 454035109643197+2470693585135788*w
def da := 186773283746309210112*512
def db := 2470693585135788*512
theorem route (w : Nat) (p : Transfer (b w)) : Transfer (a w) := by
  have H := shift_meet (xp ⟨34323005035654769661,186773283746309210112⟩) 60
    (xp ⟨454035109643197,2470693585135788⟩) 1 (by decide +kernel) w
  have G := shift_meet (yp ⟨454035109643197,2470693585135788⟩) 2
    (yp ⟨34323005035654769661,186773283746309210112⟩) 61 (by decide +kernel) w
  rw [xp_at,xp_at] at H
  rw [yp_at,yp_at] at G
  exact fun hx => G (p (H hx))
theorem price (w t : Nat) (h : AutoRank.check weights522 ⟨a w,da,b w,db⟩ = true) :
    NewDown (a (w+512*t)) (b (w+512*t)) := by
  have H := AutoRank.sound weights522 ⟨a w,da,b w,db⟩ h t
  have ea : a (w+512*t) = a w+da*t := by unfold a da; omega
  have eb : b (w+512*t) = b w+db*t := by unfold b db; omega
  rw [ea,eb]
  exact H
theorem first_price (t : Nat) : NewDown (a (512*t)) (b (512*t)) := by
  simpa only [Nat.zero_add] using price 0 t (by decide +kernel)
end J22EarlyOddSource
