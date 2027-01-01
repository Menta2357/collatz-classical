import ShadowOrientedLexHighSourcesRows
namespace ShadowOrientedLexHighTight
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionLexMinimum ShadowOrientedLexTiedDrop
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
def L2 : Prog := ⟨215,1728⟩
def R2 : Prog := ⟨431,3456⟩
def T2 : Prog := ⟨1640,13122⟩
def B2 : Prog := ⟨1674,13392⟩
def P2 : List Edge := [⟨.forward,⟨323,2592⟩⟩,⟨.forward,⟨485,3888⟩⟩,⟨.forward,⟨728,5832⟩⟩,⟨.forward,⟨364,2916⟩⟩,⟨.forward,⟨182,1458⟩⟩,⟨.lift ⟨60,486⟩,⟨1640,13122⟩⟩]
def Q2 : List Edge := [⟨.forward,⟨647,5184⟩⟩,⟨.forward,⟨971,7776⟩⟩,⟨.forward,⟨1457,11664⟩⟩,⟨.forward,⟨2186,17496⟩⟩,⟨.forward,⟨1093,8748⟩⟩,⟨.forward,⟨1640,13122⟩⟩]
theorem ok2 :
    ShadowOrientedExternalChecker.pathOK B2 false L2 T2 P2=true ∧
    ShadowOrientedExternalChecker.pathOK B2 true R2 T2 Q2=true := by decide +kernel

theorem pair2 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 3348*(2+16*t)≤ShadowOrientedPrice43NarrowDual.score o rev) :
    Converges (108*(2+16*t)-1) → Converges (216*(2+16*t)-1) := by
  intro good
  apply Classical.byContradiction
  intro bad
  have B : 4*B2.at t≤ShadowOrientedPrice43NarrowDual.score o rev := by
    change 4*(1674+13392*t)≤ShadowOrientedPrice43NarrowDual.score o rev
    omega
  have C : State L2 false t := by
    change Converges (215+1728*t)
    have E : 108*(2+16*t)-1=215+1728*t := by omega
    rwa [E] at good
  have D : State R2 true t := by
    change ¬Converges (431+3456*t)
    have E : 216*(2+16*t)-1=431+3456*t := by omega
    rwa [E] at bad
  exact ShadowOrientedWeightedExternalPathV2.pathSound ok2.2 t LM B D
    (ShadowOrientedWeightedExternalPathV2.pathSound ok2.1 t LM B C)

def L10 : Prog := ⟨1079,1728⟩
def R10 : Prog := ⟨2159,3456⟩
def T10 : Prog := ⟨5467,8748⟩
def B10 : Prog := ⟨8370,13392⟩
def P10 : List Edge := [⟨.forward,⟨1619,2592⟩⟩,⟨.forward,⟨2429,3888⟩⟩,⟨.forward,⟨3644,5832⟩⟩,⟨.forward,⟨1822,2916⟩⟩,⟨.forward,⟨911,1458⟩⟩,⟨.lift ⟨303,486⟩,⟨8201,13122⟩⟩,⟨.backward,⟨5467,8748⟩⟩]
def Q10 : List Edge := [⟨.forward,⟨3239,5184⟩⟩,⟨.forward,⟨4859,7776⟩⟩,⟨.forward,⟨7289,11664⟩⟩,⟨.forward,⟨10934,17496⟩⟩,⟨.forward,⟨5467,8748⟩⟩]
theorem ok10 :
    ShadowOrientedExternalChecker.pathOK B10 false L10 T10 P10=true ∧
    ShadowOrientedExternalChecker.pathOK B10 true R10 T10 Q10=true := by decide +kernel

theorem pair10 {o : Nat} {rev : Bool} (LM : WMin o rev) (t : Nat)
    (bound : 3348*(10+16*t)≤ShadowOrientedPrice43NarrowDual.score o rev) :
    Converges (108*(10+16*t)-1) → Converges (216*(10+16*t)-1) := by
  intro good
  apply Classical.byContradiction
  intro bad
  have B : 4*B10.at t≤ShadowOrientedPrice43NarrowDual.score o rev := by
    change 4*(8370+13392*t)≤ShadowOrientedPrice43NarrowDual.score o rev
    omega
  have C : State L10 false t := by
    change Converges (1079+1728*t)
    have E : 108*(10+16*t)-1=1079+1728*t := by omega
    rwa [E] at good
  have D : State R10 true t := by
    change ¬Converges (2159+3456*t)
    have E : 216*(10+16*t)-1=2159+3456*t := by omega
    rwa [E] at bad
  exact ShadowOrientedWeightedExternalPathV2.pathSound ok10.2 t LM B D
    (ShadowOrientedWeightedExternalPathV2.pathSound ok10.1 t LM B C)


theorem exclude2 {w : Nat} (hw : w%8=2) : ¬LMin (9*(32*w-1)+6) true := by
  intro LM
  have wp : 0<w := by omega
  let j:=32*w-1
  have B : ShadowOrientedPrice43NarrowDual.score (9*j+6) true=3456*w-28 := by
    rw [fullScore]
    unfold j
    omega
  have good : Converges (48*w-1) := by
    apply ShadowOrientedRegion68V2.region LM.1 (by omega)
    rw [B]
    omega
  have F1 := shortcut_odd (show (48*w-1)%2=1 by omega)
  have E1 : shortcut (48*w-1)=72*w-1 := by omega
  have F2 := shortcut_odd (show (72*w-1)%2=1 by omega)
  have E2 : shortcut (72*w-1)=108*w-1 := by omega
  have U1 := (converges_shift (48*w-1) 1).mpr good
  change Converges (shortcut (48*w-1)) at U1
  rw [E1] at U1
  have U := (converges_shift (72*w-1) 1).mpr U1
  change Converges (shortcut (72*w-1)) at U
  rw [E2] at U
  have price : 3348*w≤ShadowOrientedPrice43NarrowDual.score (9*j+6) true := by rw [B]; omega
  have W : w%16=2 ∨ w%16=10 := by omega
  have C : Converges (216*w-1) := by
    rcases W with H|H
    · have E : w=2+16*(w/16) := by omega
      rw [E] at U price ⊢
      exact pair2 LM.1 _ price U
    · have E : w=10+16*(w/16) := by omega
      rw [E] at U price ⊢
      exact pair10 LM.1 _ price U
  have Z1 := shortcut_odd (show (96*w-1)%2=1 by omega)
  have A1 : shortcut (96*w-1)=144*w-1 := by omega
  have Z2 := shortcut_odd (show (144*w-1)%2=1 by omega)
  have A2 : shortcut (144*w-1)=216*w-1 := by omega
  have N : X j=96*w-1 := by unfold j X; omega
  have V1 : Converges (144*w-1) := (converges_shift (144*w-1) 1).mp (by change Converges (shortcut (144*w-1)); rwa [A2])
  have V : Converges (96*w-1) := (converges_shift (96*w-1) 1).mp (by change Converges (shortcut (96*w-1)); rwa [A1])
  exact tiedDrop j LM (N.symm ▸ V)

theorem exclude9 {w : Nat} (wp : 0<w) (hw : w%9=0) :
    ¬LMin (9*(32*w-1)+6) true := by
  intro LM
  let j:=32*w-1
  let d:=16*(w/9)
  have dp : 0<d := by unfold d; omega
  have E : 27*d=48*w := by unfold d; omega
  have B : ShadowOrientedPrice43NarrowDual.score (9*j+6) true=3456*w-28 := by
    rw [fullScore]; unfold j; omega
  have good : Converges (48*w-1) := by
    apply ShadowOrientedRegion68V2.region LM.1 (by omega)
    rw [B]; omega
  have price : 40*(27*d)≤ShadowOrientedPrice43NarrowDual.score (9*j+6) true := by
    rw [E,B]; omega
  have C:=ShadowOrientedNegativePairV2.pair LM.1 d dp price
  rw [E] at C
  have N : X j=96*w-1 := by unfold j X; omega
  exact tiedDrop j LM (by rw [N,show 96*w=2*(48*w) by omega]; exact C.mp good)
end ShadowOrientedLexHighTight
