import ShadowChargeConstruct45
namespace ShadowChargeConstruct103
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
def root : Prog := ⟨103,12715312595542766575413698302604038832652288⟩
private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def u0 : Prog := ⟨4,612404819987119354409481481256267755290624⟩
theorem down0 (t : Nat) : NewDown (root.at t) (u0.at t) :=
  AutoRank.sound weights522 ⟨103,12715312595542766575413698302604038832652288,4,612404819987119354409481481256267755290624⟩ (by decide +kernel) t
def u1 : Prog := ⟨15,1764023790118144994594133964926286408187904⟩
theorem down1 (t : Nat) : NewDown (root.at t) (u1.at t) :=
  AutoRank.sound weights522 ⟨103,12715312595542766575413698302604038832652288,15,1764023790118144994594133964926286408187904⟩ (by decide +kernel) t
theorem transfer (t : Nat) (pay : ∀ i, NewDown (root.at t) i → Transfer i) : Transfer (root.at t) := by
  have r0 := eqConv (p:=xp root) (q:=xp u0) (k:=56) (l:=12) (by decide +kernel) t
  have r1 := eqConv (p:=yp u0) (q:=xp u1) (k:=9) (l:=66) (by decide +kernel) t
  have r2 := eqConv (p:=yp u1) (q:=yp root) (k:=39) (l:=26) (by decide +kernel) t
  rw [xp_at,xp_at] at r0
  rw [yp_at,xp_at] at r1
  rw [yp_at,yp_at] at r2
  intro hx
  have h0 := pay _ (down0 t) (r0.mp hx)
  have h1 := pay _ (down1 t) (r1.mp h0)
  exact r2.mp h1
end ShadowChargeConstruct103
