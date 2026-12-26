import ShadowOrientedMinimum
namespace ShadowOrientedBroad15
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance ShadowOrientedMinimum
set_option maxHeartbeats 1500000
def root : Prog := ⟨15,1073741824⟩
def leaf : Prog := ⟨17,1162261467⟩
def child : Prog := ⟨17,4991874990165983232⟩
private theorem eqConv {p q : Prog} {k : Nat} (h : Phase85Unweighted.meet p k q 0=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q 0 h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm

theorem broadForward (t : Nat) : ¬Minimal (root.at t) false := by
  intro h
  have H : Converges (X (root.at t)) ∧ ¬Converges (Y (root.at t)) := h.1
  have L := eqConv (p:=xp root) (q:=yp leaf) (k:=30) (by decide +kernel) t
  have R := eqConv (p:=yp root) (q:=xp leaf) (k:=30) (by decide +kernel) t
  rw [xp_at,yp_at] at L
  rw [yp_at,xp_at] at R
  have B : Bad (leaf.at t) true := ⟨L.mp H.1,fun c => H.2 (R.mpr c)⟩
  have lt : value (leaf.at t) true<value (root.at t) false := by
    change 3*(17+1162261467*t)+2<27*(15+1073741824*t)+20
    omega
  have v := h.2 _ true B
  omega
def b0 : Prog := ⟨53,14975624970497949696⟩
def b1 : Prog := ⟨8,2105947261476274176⟩
def b2 : Prog := ⟨74,18953525353286467584⟩
def b3 : Prog := ⟨26,5997013881313296384⟩
def b4 : Prog := ⟨236,53973124931819667456⟩
def b5 : Prog := ⟨20,4052555153018976267⟩
def b6 : Prog := ⟨2,450283905890997363⟩
def bj1 : Prog := ⟨2,701982420492091392⟩
def bj3 : Prog := ⟨8,1999004627104432128⟩
def bj5 : Prog := ⟨0,150094635296999121⟩
def g0 : Prog := ⟨479,134780624734481547264⟩
def g1 : Prog := ⟨20,5403406870691968356⟩
def g2 : Prog := ⟨2,600378541187996484⟩
def g3 : Prog := ⟨2,450283905890997363⟩
def gj1 : Prog := ⟨0,200126180395998828⟩
theorem broadReverse (t : Nat) : ¬Minimal (child.at t) true := by
  intro h
  have H : Converges (Y (child.at t)) ∧
      ¬ Converges (X (child.at t)) := h.1
  have bstart : b0.at t=X (child.at t) := by
    change 53+14975624970497949696*t=3*(17+4991874990165983232*t)+2
    omega
  have bh0 : ¬Converges (b0.at t) := by rw [bstart]; exact H.2
  have beq0 := eqConv (p:=b0) (q:=b1) (k:=6) (by decide +kernel) t
  have bh1 : ¬Converges (b1.at t) := fun z => bh0 (beq0.mpr z)
  have bin1 : b1.at t=X (bj1.at t) := by
    change 8+2105947261476274176*t=3*(2+701982420492091392*t)+2
    omega
  have bout1 : b2.at t=Y (bj1.at t) := by
    change 74+18953525353286467584*t=27*(2+701982420492091392*t)+20
    omega
  have blt1 : X (bj1.at t)<value (child.at t) true := by
    change 3*(2+701982420492091392*t)+2<3*(17+4991874990165983232*t)+2
    omega
  have bh2 : ¬Converges (b2.at t) := by
    intro z
    apply bh1
    rw [bin1]
    apply payReverse h blt1
    rwa [← bout1]
  have beq2 := eqConv (p:=b2) (q:=b3) (k:=8) (by decide +kernel) t
  have bh3 : ¬Converges (b3.at t) := fun z => bh2 (beq2.mpr z)
  have bin3 : b3.at t=X (bj3.at t) := by
    change 26+5997013881313296384*t=3*(8+1999004627104432128*t)+2
    omega
  have bout3 : b4.at t=Y (bj3.at t) := by
    change 236+53973124931819667456*t=27*(8+1999004627104432128*t)+20
    omega
  have blt3 : X (bj3.at t)<value (child.at t) true := by
    change 3*(8+1999004627104432128*t)+2<3*(17+4991874990165983232*t)+2
    omega
  have bh4 : ¬Converges (b4.at t) := by
    intro z
    apply bh3
    rw [bin3]
    apply payReverse h blt3
    rwa [← bout3]
  have beq4 := eqConv (p:=b4) (q:=b5) (k:=18) (by decide +kernel) t
  have bh5 : ¬Converges (b5.at t) := fun z => bh4 (beq4.mpr z)
  have bin5 : b5.at t=Y (bj5.at t) := by
    change 20+4052555153018976267*t=27*(0+150094635296999121*t)+20
    omega
  have bout5 : b6.at t=X (bj5.at t) := by
    change 2+450283905890997363*t=3*(0+150094635296999121*t)+2
    omega
  have blt5 : Y (bj5.at t)<value (child.at t) true := by
    change 27*(0+150094635296999121*t)+20<3*(17+4991874990165983232*t)+2
    omega
  have bh6 : ¬Converges (b6.at t) := by
    intro z
    apply bh5
    rw [bin5]
    apply payForward h blt5
    rwa [← bout5]
  have gstart : g0.at t=Y (child.at t) := by
    change 479+134780624734481547264*t=27*(17+4991874990165983232*t)+20
    omega
  have gh0 : Converges (g0.at t) := by rw [gstart]; exact H.1
  have geq0 := eqConv (p:=g0) (q:=g1) (k:=30) (by decide +kernel) t
  have gh1 : Converges (g1.at t) := geq0.mp gh0
  have gin1 : g1.at t=Y (gj1.at t) := by
    change 20+5403406870691968356*t=27*(0+200126180395998828*t)+20
    omega
  have gout1 : g2.at t=X (gj1.at t) := by
    change 2+600378541187996484*t=3*(0+200126180395998828*t)+2
    omega
  have glt1 : X (gj1.at t)<value (child.at t) true := by
    change 3*(0+200126180395998828*t)+2<3*(17+4991874990165983232*t)+2
    omega
  have gh2 : Converges (g2.at t) := by
    rw [gout1]
    apply payReverse h glt1
    rwa [← gin1]
  have geq2 := eqConv (p:=g2) (q:=g3) (k:=2) (by decide +kernel) t
  have gh3 : Converges (g3.at t) := geq2.mp gh2
  exact bh6 gh3
end ShadowOrientedBroad15
