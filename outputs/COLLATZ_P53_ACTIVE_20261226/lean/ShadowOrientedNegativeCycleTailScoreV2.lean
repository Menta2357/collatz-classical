import ShadowOrientedNegativeCycleTailSharp
namespace ShadowOrientedNegativeCycleTailScoreV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedNegativePrefix
set_option maxHeartbeats 1500000

def ex (r k : Nat) : Nat := 1+minusOdd (3*r-2) k
def ey (r k : Nat) : Nat := 3+minusOdd (27*r-20) k
def vx (r k h : Nat) : Nat := 2^(h-k)*3^ex r k
def vy (r k h : Nat) : Nat := 2^(h-k)*3^ey r k

private theorem scale3 (e : Nat) (he : 3≤e) : 3^e=27*3^(e-3) := by
  calc
    _ = 3^(3+(e-3)) := congrArg (fun x : Nat => 3^x) (by omega)
    _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]

theorem normalizeTo {n x h c k b : Nat} (sum : n+x=2^h*c) (hk : k≤h)
    (seed : minusOrbit x k=b) :
    Converges n ↔ Converges (2^(h-k)*(3^minusOdd x k*c)-b) := by
  have E := sumPrefix sum hk
  rw [seed] at E
  have T : orbit n k=2^(h-k)*(3^minusOdd x k*c)-b := by omega
  rw [←T]
  exact (converges_shift n k).symm

private theorem scale2 (e : Nat) (he : 6≤e) : 2^e=64*2^(e-6) := by
  calc
    _ = 2^(6+(e-6)) := congrArg (fun x : Nat => 2^x) (by omega)
    _ = _ := by rw [Nat.pow_add,show (2:Nat)^6=64 by decide]

/-- At given h both signed-shadow arrivals give independent factors of
2 and 3. No extra clock is spent after arriving at the negative fixed point. -/
theorem tail {r a h c kx ky bx byy : Nat} (rp : 0<r) (cp : 0<c)
    (form : a+r=2^h*c) (hx : kx+6≤h) (hy : ky+6≤h)
    (px : minusOrbit (3*r-2) kx=bx) (py : minusOrbit (27*r-20) ky=byy)
    (bX : bx=1 ∨ bx=5 ∨ bx=17) (bY : byy=1 ∨ byy=5 ∨ byy=17)
    (smallX : 3≤ex r kx)
    (rev : Bool)
    (budget : 21*max (vx r kx h*c) (vy r ky h*c)≤ShadowOrientedPrice43NarrowDual.score a rev) : ¬WMin a rev := by
  intro LM
  have E1 : X a+(3*r-2)=2^h*(3*c) := by
    unfold X
    rw [show 2^h*(3*c)=3*(2^h*c) by ac_rfl]
    omega
  have E2 : Y a+(27*r-20)=2^h*(27*c) := by
    unfold Y
    rw [show 2^h*(27*c)=27*(2^h*c) by ac_rfl]
    omega
  have NX := normalizeTo E1 (by omega) px
  have NY := normalizeTo E2 (by omega) py
  have F1 : 2^(h-kx)*(3^minusOdd (3*r-2) kx*(3*c))=vx r kx h*c := by
    unfold vx ex
    rw [Nat.pow_add,show (3:Nat)^1=3 by decide]
    ac_rfl
  have F2 : 2^(h-ky)*(3^minusOdd (27*r-20) ky*(27*c))=vy r ky h*c := by
    unfold vy ey
    rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
    ac_rfl
  rw [F1] at NX
  rw [F2] at NY
  let dx:=2^(h-kx-6)*3^(ex r kx-3)*c
  let dy:=2^(h-ky-6)*3^(ey r ky-3)*c
  have dpx : 0<dx := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) cp
  have dpy : 0<dy := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) cp
  have DX : vx r kx h*c=1728*dx := by
    unfold vx dx
    rw [scale2 _ (by omega),scale3 _ smallX,show (1728:Nat)=64*27 by decide]
    ac_rfl
  have DY : vy r ky h*c=1728*dy := by
    unfold vy dy
    rw [scale2 _ (by omega),scale3 _ (by unfold ey; omega),show (1728:Nat)=64*27 by decide]
    ac_rfl
  have B := budget
  have Bx : 21*(1728*dx)≤ShadowOrientedPrice43NarrowDual.score a rev := by rw [←DX]; omega
  have By : 21*(1728*dy)≤ShadowOrientedPrice43NarrowDual.score a rev := by rw [←DY]; omega
  have CX := ShadowOrientedNegativeCycleBridgeSharp.bridge LM dpx bX Bx
  have CY := ShadowOrientedNegativeCycleBridgeSharp.bridge LM dpy bY By
  rw [←DX] at CX
  rw [←DY] at CY
  have NX1:=NX.trans CX
  have NY1:=NY.trans CY
  have EX : vx r kx h*c=27*(2^(h-kx)*3^(ex r kx-3)*c) := by
    unfold vx
    rw [scale3 _ smallX]; ac_rfl
  have EY : vy r ky h*c=27*(2^(h-ky)*3^(ey r ky-3)*c) := by
    unfold vy
    rw [scale3 _ (by unfold ey; omega)]; ac_rfl
  rw [EX] at B NX1
  rw [EY] at B NY1
  have B20 : 20*max (27*(2^(h-kx)*3^(ex r kx-3)*c)) (27*(2^(h-ky)*3^(ey r ky-3)*c))≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have conv := NX1.trans ((ShadowOrientedNegativePowerSharp.twoPowers LM cp _ _ _ _ B20).trans NY1.symm)
  cases rev
  · exact LM.1.2 (conv.mp LM.1.1)
  · exact LM.1.2 (conv.mpr LM.1.1)

private theorem powerScale {k H h : Nat} (hk : k≤H) (hh : H≤h) :
    2^(h-k)=2^(H-k)*2^(h-H) := by
  rw [←Nat.pow_add,show H-k+(h-H)=h-k by omega]

/-- A single base-height budget check propagates to all higher heights
and all positive coefficients; no assumption on oddness of c is necessary. -/
theorem uniform {r H kx ky bx byy K : Nat} (rp : 0<r)
    (hx : kx+6≤H) (hy : ky+6≤H) (rh : r≤2^H)
    (px : minusOrbit (3*r-2) kx=bx) (py : minusOrbit (27*r-20) ky=byy)
    (bX : bx=1 ∨ bx=5 ∨ bx=17) (bY : byy=1 ∨ byy=5 ∨ byy=17)
    (smallX : 3≤ex r kx)
    (base : 21*max (vx r kx H) (vy r ky H)≤K*(2^H-r))
    {h c : Nat} (hh : H≤h) (cp : 0<c) (rev : Bool)
    (lower : K*(2^h*c-r)≤ShadowOrientedPrice43NarrowDual.score (2^h*c-r) rev) :
    ¬WMin (2^h*c-r) rev := by
  let a:=2^h*c-r
  let f:=2^(h-H)*c
  have fp : 0<f := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have D : 2^h*c=2^H*f := by unfold f; rw [←Nat.mul_assoc,←Nat.pow_add,show H+(h-H)=h by omega]
  have R := Nat.mul_le_mul_left r (show 1≤f by omega)
  simp only [Nat.mul_one] at R
  have E := congrArg (fun z : Nat => z*f) (show (2^H-r)+r=2^H by omega)
  change ((2^H-r)+r)*f=2^H*f at E
  rw [Nat.add_mul,←D] at E
  have A : a+r=2^h*c := by unfold a; omega
  have L : (2^H-r)*f≤a := by unfold a; omega
  have X : vx r kx h*c=vx r kx H*f := by
    unfold vx f
    rw [powerScale (by omega : kx≤H) hh]; ac_rfl
  have Y : vy r ky h*c=vy r ky H*f := by
    unfold vy f
    rw [powerScale (by omega : ky≤H) hh]; ac_rfl
  have U1 : 21*vx r kx H≤K*(2^H-r) := by omega
  have U2 : 21*vy r ky H≤K*(2^H-r) := by omega
  have P1 := Nat.mul_le_mul_right f U1
  have P2 := Nat.mul_le_mul_right f U2
  rw [Nat.mul_assoc,Nat.mul_assoc] at P1 P2
  have L0 := Nat.mul_le_mul_left K L
  have Q1 := Nat.le_trans P1 L0
  have Q2 := Nat.le_trans P2 L0
  have B : 21*max (vx r kx h*c) (vy r ky h*c)≤K*a := by
    rw [X,Y]
    omega
  exact tail rp cp A (by omega) (by omega) px py bX bY smallX rev (Nat.le_trans B lower)

theorem lowerForward (a : Nat) : 81*a≤ShadowOrientedPrice43NarrowDual.score a false := by
  unfold ShadowOrientedPrice43NarrowDual.score Y
  simp only [Bool.false_eq_true,if_false]
  split <;> omega
theorem lowerForwardFull {a : Nat} (guard : a%8192≠8191) :
    108*a≤ShadowOrientedPrice43NarrowDual.score a false := by
  simp [ShadowOrientedPrice43NarrowDual.score,guard,Y]
  omega
theorem lowerReverseFull {a : Nat} (guard : a%8192≠5460) :
    12*a≤ShadowOrientedPrice43NarrowDual.score a true := by
  simp [ShadowOrientedPrice43NarrowDual.score,guard,X]
  omega

theorem negativeResidue {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 13≤h) (cp : 0<c) :
    (2^h*c-r)%8192=8192-r := by
  let q:=2^(h-13)*c
  have qp : 0<q := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have E : 2^h*c=8192*q := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 8192*q := by unfold q; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,Nat.mul_assoc]
  have F : 2^h*c-r=8192*(q-1)+(8192-r) := by rw [E,Nat.mul_sub]; omega
  rw [F,Nat.add_mod,Nat.mul_mod]
  simp only [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.zero_add]
  rw [Nat.mod_eq_of_lt (by omega : 8192-r<8192), Nat.mod_eq_of_lt (by omega : 8192-r<8192)]

end ShadowOrientedNegativeCycleTailScoreV2
