import ShadowChargeConstruct1585
namespace ShadowChargeConstruct8191
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
def root : Prog := ⟨8191,28224380641890319913506143438820582531006464⟩
private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def u0 : Prog := ⟨129,447022708437050387416887830950923240210432⟩
theorem down0 (t : Nat) : NewDown (root.at t) (u0.at t) :=
  AutoRank.sound weights522 ⟨8191,28224380641890319913506143438820582531006464,129,447022708437050387416887830950923240210432⟩ (by decide +kernel) t
theorem transfer (t : Nat) (pay : ∀ i, NewDown (root.at t) i → Transfer i) : Transfer (root.at t) := by
  have r0 := eqConv (p:=xp root) (q:=xp u0) (k:=102) (l:=77) (by decide +kernel) t
  have r1 := eqConv (p:=yp u0) (q:=yp root) (k:=58) (l:=83) (by decide +kernel) t
  rw [xp_at,xp_at] at r0
  rw [yp_at,yp_at] at r1
  intro hx
  have h0 := pay _ (down0 t) (r0.mp hx)
  exact r1.mp h0
end ShadowChargeConstruct8191
