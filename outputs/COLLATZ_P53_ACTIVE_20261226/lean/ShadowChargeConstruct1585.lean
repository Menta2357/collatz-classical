import ShadowChargeConstruct103
namespace ShadowChargeConstruct1585
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
def root : Prog := ⟨1585,3879129337816781172719565912474220121034933403027243008⟩
private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def u0 : Prog := ⟨30,73809247612522150970484667620111078755134828129026048⟩
theorem down0 (t : Nat) : NewDown (root.at t) (u0.at t) :=
  AutoRank.sound weights522 ⟨1585,3879129337816781172719565912474220121034933403027243008,30,73809247612522150970484667620111078755134828129026048⟩ (by decide +kernel) t
theorem transfer (t : Nat) (pay : ∀ i, NewDown (root.at t) i → Transfer i) : Transfer (root.at t) := by
  have r0 := eqConv (p:=xp root) (q:=xp u0) (k:=52) (l:=13) (by decide +kernel) t
  have r1 := eqConv (p:=yp u0) (q:=yp root) (k:=86) (l:=125) (by decide +kernel) t
  rw [xp_at,xp_at] at r0
  rw [yp_at,yp_at] at r1
  intro hx
  have h0 := pay _ (down0 t) (r0.mp hx)
  exact r1.mp h0
end ShadowChargeConstruct1585
