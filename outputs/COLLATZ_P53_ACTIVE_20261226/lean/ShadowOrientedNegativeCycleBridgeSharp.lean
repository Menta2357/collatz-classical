import ShadowOrientedNegativePowerSharp
namespace ShadowOrientedNegativeCycleBridgeSharp
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

def left (b17 : Bool) : Prog := if b17 then ⟨1711,1728⟩ else ⟨1723,1728⟩
def right (b17 : Bool) : Prog := if b17 then ⟨431,432⟩ else ⟨1727,1728⟩
def budget : Prog := ⟨9072,9072⟩
def terminal (b17 : Bool) : Prog := if b17 then ⟨3874,3888⟩ else ⟨11654,11664⟩
def P (b17 : Bool) : List Edge := if b17 then [⟨.backward,⟨3422,3456⟩⟩,⟨.drop ⟨126,128⟩,⟨380,384⟩⟩,⟨.forward,⟨190,192⟩⟩,⟨.forward,⟨95,96⟩⟩,⟨.forward,⟨143,144⟩⟩,⟨.forward,⟨215,216⟩⟩,⟨.lift ⟨71,72⟩,⟨1937,1944⟩⟩,⟨.backward,⟨3874,3888⟩⟩] else [⟨.forward,⟨2585,2592⟩⟩,⟨.drop ⟨95,96⟩,⟨287,288⟩⟩,⟨.forward,⟨431,432⟩⟩,⟨.forward,⟨647,648⟩⟩,⟨.forward,⟨971,972⟩⟩,⟨.lift ⟨323,324⟩,⟨8741,8748⟩⟩,⟨.backward,⟨5827,5832⟩⟩,⟨.backward,⟨11654,11664⟩⟩]
def Q (b17 : Bool) : List Edge := if b17 then [⟨.backward,⟨287,288⟩⟩,⟨.backward,⟨191,192⟩⟩,⟨.lift ⟨63,64⟩,⟨1721,1728⟩⟩,⟨.forward,⟨2582,2592⟩⟩,⟨.forward,⟨1291,1296⟩⟩,⟨.forward,⟨1937,1944⟩⟩,⟨.backward,⟨3874,3888⟩⟩] else [⟨.backward,⟨1151,1152⟩⟩,⟨.backward,⟨767,768⟩⟩,⟨.lift ⟨255,256⟩,⟨6905,6912⟩⟩,⟨.forward,⟨10358,10368⟩⟩,⟨.forward,⟨5179,5184⟩⟩,⟨.forward,⟨7769,7776⟩⟩,⟨.forward,⟨11654,11664⟩⟩]

theorem valid (b17 orient : Bool) :
    ShadowOrientedExternalChecker.pathOK budget orient (left b17) (terminal b17) (P b17)=true ∧
    ShadowOrientedExternalChecker.pathOK budget (!orient) (right b17) (terminal b17) (Q b17)=true := by
  cases b17 <;> cases orient <;> decide +kernel

theorem noDiscord {a : Nat} {rev : Bool} (LM : WMin a rev) (b17 orient : Bool) (t : Nat)
    (bound : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev)
    (HX : State (left b17) orient t) (HY : State (right b17) (!orient) t) : False := by
  have V := valid b17 orient
  have A := ShadowOrientedWeightedExternalPathV2.pathSound V.1 t LM bound HX
  have B := ShadowOrientedWeightedExternalPathV2.pathSound V.2 t LM bound HY
  cases orient
  · exact B A
  · exact A B

theorem connect {a : Nat} {rev : Bool} (LM : WMin a rev) (b17 : Bool) (t : Nat)
    (bound : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges ((left b17).at t) ↔ Converges ((right b17).at t) := by
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hy
    exact noDiscord LM b17 false t bound hx hy
  · intro hy
    apply Classical.byContradiction
    intro hx
    exact noDiscord LM b17 true t bound hx hy

theorem bridge5 {a d : Nat} {rev : Bool} (LM : WMin a rev) (hd : 0<d)
    (bound : 21*(1728*d)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (1728*d-5) ↔ Converges (1728*d-1) := by
  let t:=d-1
  have E : d=t+1 := by unfold t; omega
  have B : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev := by
    change 4*(9072+9072*t)≤ShadowOrientedPrice43NarrowDual.score a rev
    omega
  have C:=connect LM false t B
  change Converges (1723+1728*t) ↔ Converges (1727+1728*t) at C
  have X : 1723+1728*t=1728*d-5 := by omega
  have Y : 1727+1728*t=1728*d-1 := by omega
  rwa [X,Y] at C

theorem bridge17 {a d : Nat} {rev : Bool} (LM : WMin a rev) (hd : 0<d)
    (bound : 21*(1728*d)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (1728*d-17) ↔ Converges (1728*d-1) := by
  let t:=d-1
  have E : d=t+1 := by unfold t; omega
  have B : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev := by
    change 4*(9072+9072*t)≤ShadowOrientedPrice43NarrowDual.score a rev
    omega
  have C:=connect LM true t B
  change Converges (1711+1728*t) ↔ Converges (431+432*t) at C
  have X : 1711+1728*t=1728*d-17 := by omega
  have Y : 431+432*t=432*d-1 := by omega
  rw [X,Y] at C
  have D : 0<16*d := by omega
  have U : 20*(27*(2^2*(16*d)))≤ShadowOrientedPrice43NarrowDual.score a rev := by
    simp only [Nat.reducePow,Nat.mul_assoc] at *; omega
  have F := ShadowOrientedNegativePowerSharp.chainTwo LM D 2 U
  have J : 27*(16*d)-1=432*d-1 := by omega
  have K : 27*(2^2*(16*d))-1=1728*d-1 := by simp only [Nat.reducePow,Nat.mul_assoc]; omega
  rw [J,K] at F
  exact C.trans F

theorem bridge {a d b : Nat} {rev : Bool} (LM : WMin a rev) (hd : 0<d)
    (hb : b=1 ∨ b=5 ∨ b=17)
    (bound : 21*(1728*d)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (1728*d-b) ↔ Converges (1728*d-1) := by
  rcases hb with rfl|rfl|rfl
  · rfl
  · exact bridge5 LM hd bound
  · exact bridge17 LM hd bound
end ShadowOrientedNegativeCycleBridgeSharp
