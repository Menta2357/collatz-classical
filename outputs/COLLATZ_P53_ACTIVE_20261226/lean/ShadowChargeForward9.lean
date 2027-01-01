import ShadowReverse15Charge
namespace ShadowChargeForward9
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
def root : Prog := ⟨9,9223372036854775808⟩

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def u0 : Prog := ⟨0,547187354725515264⟩
theorem down0 (t : Nat) : NewDown (root.at t) (u0.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,547187354725515264⟩ (by decide +kernel) t
def u1 : Prog := ⟨0,461689330549653504⟩
theorem down1 (t : Nat) : NewDown (root.at t) (u1.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,461689330549653504⟩ (by decide +kernel) t
def u2 : Prog := ⟨0,389550372651270144⟩
theorem down2 (t : Nat) : NewDown (root.at t) (u2.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,389550372651270144⟩ (by decide +kernel) t
def u3 : Prog := ⟨0,328683126924509184⟩
theorem down3 (t : Nat) : NewDown (root.at t) (u3.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,328683126924509184⟩ (by decide +kernel) t
def u4 : Prog := ⟨0,277326388342554624⟩
theorem down4 (t : Nat) : NewDown (root.at t) (u4.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,277326388342554624⟩ (by decide +kernel) t
def u5 : Prog := ⟨0,233994140164030464⟩
theorem down5 (t : Nat) : NewDown (root.at t) (u5.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,233994140164030464⟩ (by decide +kernel) t
def u6 : Prog := ⟨0,197432555763400704⟩
theorem down6 (t : Nat) : NewDown (root.at t) (u6.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,197432555763400704⟩ (by decide +kernel) t
def u7 : Prog := ⟨0,166583718925369344⟩
theorem down7 (t : Nat) : NewDown (root.at t) (u7.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,166583718925369344⟩ (by decide +kernel) t
def u8 : Prog := ⟨0,140555012843280384⟩
theorem down8 (t : Nat) : NewDown (root.at t) (u8.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,140555012843280384⟩ (by decide +kernel) t
def u9 : Prog := ⟨0,118593292086517824⟩
theorem down9 (t : Nat) : NewDown (root.at t) (u9.at t) :=
  AutoRank.sound weights522 ⟨9,9223372036854775808,0,118593292086517824⟩ (by decide +kernel) t
theorem transfer (t : Nat) (pay : ∀ i, NewDown (root.at t) i → Transfer i) : Transfer (root.at t) := by
  have r0 := eqConv (p:=xp root) (q:=xp u0) (k:=13) (l:=1) (by decide +kernel) t
  have r1 := eqConv (p:=yp u0) (q:=xp u1) (k:=6) (l:=1) (by decide +kernel) t
  have r2 := eqConv (p:=yp u1) (q:=xp u2) (k:=6) (l:=1) (by decide +kernel) t
  have r3 := eqConv (p:=yp u2) (q:=xp u3) (k:=6) (l:=1) (by decide +kernel) t
  have r4 := eqConv (p:=yp u3) (q:=xp u4) (k:=6) (l:=1) (by decide +kernel) t
  have r5 := eqConv (p:=yp u4) (q:=xp u5) (k:=6) (l:=1) (by decide +kernel) t
  have r6 := eqConv (p:=yp u5) (q:=xp u6) (k:=6) (l:=1) (by decide +kernel) t
  have r7 := eqConv (p:=yp u6) (q:=xp u7) (k:=6) (l:=1) (by decide +kernel) t
  have r8 := eqConv (p:=yp u7) (q:=xp u8) (k:=6) (l:=1) (by decide +kernel) t
  have r9 := eqConv (p:=yp u8) (q:=xp u9) (k:=6) (l:=1) (by decide +kernel) t
  have r10 := eqConv (p:=yp u9) (q:=yp root) (k:=6) (l:=63) (by decide +kernel) t
  rw [xp_at,xp_at] at r0
  rw [yp_at,xp_at] at r1
  rw [yp_at,xp_at] at r2
  rw [yp_at,xp_at] at r3
  rw [yp_at,xp_at] at r4
  rw [yp_at,xp_at] at r5
  rw [yp_at,xp_at] at r6
  rw [yp_at,xp_at] at r7
  rw [yp_at,xp_at] at r8
  rw [yp_at,xp_at] at r9
  rw [yp_at,yp_at] at r10
  intro hx
  have h0 := pay _ (down0 t) (r0.mp hx)
  have h1 := pay _ (down1 t) (r1.mp h0)
  have h2 := pay _ (down2 t) (r2.mp h1)
  have h3 := pay _ (down3 t) (r3.mp h2)
  have h4 := pay _ (down4 t) (r4.mp h3)
  have h5 := pay _ (down5 t) (r5.mp h4)
  have h6 := pay _ (down6 t) (r6.mp h5)
  have h7 := pay _ (down7 t) (r7.mp h6)
  have h8 := pay _ (down8 t) (r8.mp h7)
  have h9 := pay _ (down9 t) (r9.mp h8)
  exact r10.mp h9
end ShadowChargeForward9
