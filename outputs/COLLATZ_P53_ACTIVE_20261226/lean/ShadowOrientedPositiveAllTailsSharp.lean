import ShadowOrientedPositiveAllTailsV2
namespace ShadowOrientedPositiveAllTailsSharp
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

def ex (r kx h : Nat) := 1+oddCount (X r) kx+(h-kx)/2
def ey (r ky h : Nat) := 3+oddCount (Y r) ky+(h-ky)/2
def ready (r kx ky h : Nat) : Prop :=
  kx≤h ∧ ky≤h ∧ 3≤ex r kx h ∧ 3≤ey r ky h ∧
  136*3^(max (ex r kx h) (ey r ky h))≤9*2^h

theorem readyStep {r kx ky h : Nat} (H : ready r kx ky h) :
    ready r kx ky (h+2) := by
  rcases H with ⟨hx,hy,px,py,price⟩
  have E : ex r kx (h+2)=ex r kx h+1 := by unfold ex; omega
  have F : ey r ky (h+2)=ey r ky h+1 := by unfold ey; omega
  have M : max (ex r kx (h+2)) (ey r ky (h+2))=max (ex r kx h) (ey r ky h)+1 := by omega
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [M,Nat.pow_succ,Nat.pow_add,show (2:Nat)^2=4 by decide]
  omega

theorem readyTail {r kx ky H h : Nat}
    (even : ready r kx ky H) (odd : ready r kx ky (H+1))
    (hh : H≤h) : ready r kx ky h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases E : h=H
    · simpa [E] using even
    by_cases F : h=H+1
    · simpa [F] using odd
    have H2 : H≤h-2 := by omega
    have T := readyStep (ih (h-2) (by omega) H2)
    rwa [show h-2+2=h by omega] at T

private theorem scale3 {e c : Nat} (he : 3≤e) :
    3^e*c=27*(3^(e-3)*c) := by
  have E : 3^e=27*3^(e-3) := by
    calc
      _ = 3^(3+(e-3)) := congrArg (fun x : Nat => 3^x) (by omega)
      _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
  rw [E,Nat.mul_assoc]

/-- Exact budget test for a representative at the given dyadic height. -/
theorem tail {r kx ky : Nat}
    (seedX : orbit (X r) kx=1) (seedY : orbit (Y r) ky=1)
    {h c : Nat} (hh : ready r kx ky h) (hc : c%2=1)
    (rev : Bool) : ¬WMin (r+2^h*c) rev := by
  intro LM
  let a:=r+2^h*c
  rcases hh with ⟨hx,hy,ex3,ey3,basePrice⟩
  let ex:=ShadowOrientedPositiveAllTailsSharp.ex r kx h
  let ey:=ShadowOrientedPositiveAllTailsSharp.ey r ky h
  change 3≤ex at ex3
  change 3≤ey at ey3
  change 136*3^(max ex ey)≤9*2^h at basePrice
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

theorem uniform {r kx ky H : Nat}
    (seedX : orbit (X r) kx=1) (seedY : orbit (Y r) ky=1)
    (even : ready r kx ky H) (odd : ready r kx ky (H+1))
    {h c : Nat} (hh : H≤h) (hc : c%2=1) (rev : Bool) :
    ¬WMin (r+2^h*c) rev :=
  tail seedX seedY (readyTail even odd hh) hc rev
end ShadowOrientedPositiveAllTailsSharp
