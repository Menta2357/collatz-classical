import NexoJ47b
namespace NexoMeet48
open CollatzCharacterBridge.CoberturaInverted NexoJ47
open TerrasClock (orbit shortcut orbit_add)
private theorem endPair (a x y : Nat) (hx : x+1=3*a) (hy : y+1=9*a)
    (h : a%4=1) : orbit x 2=orbit y 2 := by
  change shortcut (shortcut x)=shortcut (shortcut y)
  have ex : shortcut x=x/2 := by unfold shortcut; rw [if_neg (by omega)]
  have ey : shortcut y=y/2 := by unfold shortcut; rw [if_neg (by omega)]
  rw [ex,ey]
  unfold shortcut
  rw [if_pos (by omega : x/2%2=1),if_neg (by omega : ¬ y/2%2=1)]
  omega
theorem meet (m x y : Nat) (even : 2 ∣ m) (hx : x+1=3*2^m) (hy : y+1=9*2^m) :
    orbit x (m+2)=orbit y (m+2) := by
  have hm : 3^m%4=1 := by
    obtain ⟨k,hk⟩ := even
    rw [hk,Nat.pow_mul,Nat.pow_mod]
    simp
  rw [orbit_add,orbit_add]
  apply endPair (3^m) _ _ _ _ hm
  · rw [Nat.mul_comm] at hx ⊢
    exact odds m 3 x hx
  · rw [Nat.mul_comm] at hy ⊢
    exact odds m 9 y hy
end NexoMeet48
