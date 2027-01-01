import ShadowOrientedPositivePrefixGeneralV2
namespace ShadowOrientedPositiveAllTailsV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

def burden (r kx ky : Nat) : Nat := max (1+oddCount (X r) kx) (3+oddCount (Y r) ky)
def threshold (r kx ky : Nat) : Nat := max kx ky+6+8*(burden r kx ky+3)

private theorem scale3 {e c : Nat} (he : 3≤e) :
    3^e*c=27*(3^(e-3)*c) := by
  have E : 3^e=27*3^(e-3) := by
    calc
      _ = 3^(3+(e-3)) := congrArg (fun x : Nat => 3^x) (by omega)
      _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
  rw [E,Nat.mul_assoc]

/-- Every representative with two authentic prefixes reaching 1 has a
whole sufficiently high dyadic tail excluded from the fixed narrow
minimum order. The threshold is explicit in the two finite words. -/
theorem tail {r kx ky : Nat}
    (seedX : orbit (X r) kx=1) (seedY : orbit (Y r) ky=1)
    {h c : Nat} (hh : threshold r kx ky≤h) (hc : c%2=1)
    (rev : Bool) : ¬WMin (r+2^h*c) rev := by
  intro LM
  let a:=r+2^h*c
  let B:=burden r kx ky
  have H0 : max kx ky+6+8*(B+3)≤h := hh
  have hx : kx≤h := by omega
  have hy : ky≤h := by omega
  let ex:=1+oddCount (X r) kx+(h-kx)/2
  let ey:=3+oddCount (Y r) ky+(h-ky)/2
  have ex3 : 3≤ex := by unfold ex; omega
  have ey3 : 3≤ey := by unfold ey; omega
  have Emax : max ex ey≤B+h/2 := by unfold ex ey B burden; omega
  let tx:=(h-kx)%2==1
  let ty:=(h-ky)%2==1
  have PX:=ShadowOrientedPositivePrefixGeneralV2.normalizePrefix (p:=X r) (m:=1) (c:=c) hx seedX
  have PY:=ShadowOrientedPositivePrefixGeneralV2.normalizePrefix (p:=Y r) (m:=3) (c:=c) hy seedY
  have EX : X a=X r+3^1*2^h*c := by unfold a X; rw [show (3:Nat)^1=3 by decide,Nat.mul_add,Nat.mul_assoc]; omega
  have EY : Y a=Y r+3^3*2^h*c := by unfold a Y; rw [show (3:Nat)^3=27 by decide,Nat.mul_add,Nat.mul_assoc]; omega
  rw [←EX] at PX
  rw [←EY] at PY
  change Converges (X a) ↔ Converges (2^((h-kx)%2)*(3^ex*c)+1) at PX
  change Converges (Y a) ↔ Converges (2^((h-ky)%2)*(3^ey*c)+1) at PY
  rw [scale3 ex3] at PX
  rw [scale3 ey3] at PY
  have AX : Converges (X a) ↔ Converges (if tx then 2*(27*(3^(ex-3)*c))+1 else 27*(3^(ex-3)*c)+1) := by
    have H : (h-kx)%2=0 ∨ (h-kx)%2=1 := by omega
    rcases H with H|H <;> simp [tx,H] at PX ⊢ <;> exact PX
  have AY : Converges (Y a) ↔ Converges (if ty then 2*(27*(3^(ey-3)*c))+1 else 27*(3^(ey-3)*c)+1) := by
    have H : (h-ky)%2=0 ∨ (h-ky)%2=1 := by omega
    rcases H with H|H <;> simp [ty,H] at PY ⊢ <;> exact PY
  have G := ShadowOrientedPositivePrefixGeneralV2.growth (B+3) (h/2) (by omega)
  have G0 : 3^(B+3+h/2)=27*3^(B+h/2) := by
    calc
      _ = 3^(3+(B+h/2)) := congrArg (fun x : Nat => 3^x) (by omega)
      _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
  rw [G0] at G
  have G1 : 4^(h/2)≤2^h := by
    have E : 4^(h/2)=2^(2*(h/2)) := by rw [Nat.pow_mul,show (2:Nat)^2=4 by decide]
    rw [E]
    exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
  have G2 := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) Emax
  have basePrice : 136*3^(max ex ey)≤9*2^h := by omega
  have H := Nat.mul_le_mul_right c basePrice
  rw [Nat.mul_assoc 136,Nat.mul_assoc 9,scale3 (show 3≤max ex ey by omega)] at H
  have M : max (ex-3) (ey-3)=max ex ey-3 := by omega
  have L := ShadowOrientedPositiveGeneralShiftV2.lower a rev
  have budget : 4*(34*(27*(3^(max (ex-3) (ey-3))*c)))≤ShadowOrientedPrice43NarrowDual.score a rev := by
    rw [M]
    change 9*(r+2^h*c)≤ShadowOrientedPrice43NarrowDual.score a rev at L
    omega
  have E := AX.trans ((ShadowOrientedPositivePowerPair.twoPowers LM c (ex-3) (ey-3) hc tx ty budget).trans AY.symm)
  cases rev
  · exact LM.1.2 (E.mp LM.1.1)
  · exact LM.1.2 (E.mpr LM.1.1)

theorem eventually {r kx ky : Nat}
    (seedX : orbit (X r) kx=1) (seedY : orbit (Y r) ky=1) :
    ∃ H, ∀ h c : Nat, H≤h → c%2=1 → ∀ rev : Bool, ¬WMin (r+2^h*c) rev :=
  ⟨threshold r kx ky, fun h c hh hc rev => tail seedX seedY (h:=h) (c:=c) hh hc rev⟩
end ShadowOrientedPositiveAllTailsV2
