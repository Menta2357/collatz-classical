import ShadowChargeForward9
namespace ShadowChargeConstruct45
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
def root : Prog := ⟨45,969782334454195293179891478118555030258733350756810752⟩
private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def u0 : Prog := ⟨0,12469374453368627050369689383411233204112882040569856⟩
theorem down0 (t : Nat) : NewDown (root.at t) (u0.at t) :=
  AutoRank.sound weights522 ⟨45,969782334454195293179891478118555030258733350756810752,0,12469374453368627050369689383411233204112882040569856⟩ (by decide +kernel) t
def u1 : Prog := ⟨2,42084138780119116294997701669012912063880976886923264⟩
theorem down1 (t : Nat) : NewDown (root.at t) (u1.at t) :=
  AutoRank.sound weights522 ⟨45,969782334454195293179891478118555030258733350756810752,2,42084138780119116294997701669012912063880976886923264⟩ (by decide +kernel) t
def u2 : Prog := ⟨2,33705326481489443604916982501268764166396861493542912⟩
theorem down2 (t : Nat) : NewDown (root.at t) (u2.at t) :=
  AutoRank.sound weights522 ⟨45,969782334454195293179891478118555030258733350756810752,2,33705326481489443604916982501268764166396861493542912⟩ (by decide +kernel) t
theorem transfer (t : Nat) (pay : ∀ i, NewDown (root.at t) i → Transfer i) : Transfer (root.at t) := by
  have r0 := eqConv (p:=xp root) (q:=xp u0) (k:=58) (l:=1) (by decide +kernel) t
  have r1 := eqConv (p:=yp u0) (q:=xp u1) (k:=6) (l:=3) (by decide +kernel) t
  have r2 := eqConv (p:=yp u1) (q:=xp u2) (k:=16) (l:=3) (by decide +kernel) t
  have r3 := eqConv (p:=yp u2) (q:=yp root) (k:=16) (l:=89) (by decide +kernel) t
  rw [xp_at,xp_at] at r0
  rw [yp_at,xp_at] at r1
  rw [yp_at,xp_at] at r2
  rw [yp_at,yp_at] at r3
  intro hx
  have h0 := pay _ (down0 t) (r0.mp hx)
  have h1 := pay _ (down1 t) (r1.mp h0)
  have h2 := pay _ (down2 t) (r2.mp h1)
  exact r3.mp h2
end ShadowChargeConstruct45
