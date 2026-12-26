import ShadowOrientedNegativeHighRegion14
namespace ShadowOrientedNegativeHighTwoPhase2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def left (v : Prog) : Prog := ⟨v.a-1,v.d⟩
def right (v : Prog) : Prog := ⟨2*v.a-1,2*v.d⟩
def budget (v : Prog) : Prog := ⟨12*v.a,12*v.d⟩
theorem sound {v z : Prog} {P Q : List Edge} {a : Nat} {rev : Bool}
    (pos : 0<v.a)
    (okP : ShadowOrientedNarrowExternalPathV2.pathOK (budget v) false (left v) z P=true)
    (okQ : ShadowOrientedNarrowExternalPathV2.pathOK (budget v) true (right v) z Q=true)
    (t : Nat) (LM : WMin a rev)
    (B : 12*v.at t≤ShadowOrientedPrice43NarrowDual.score a rev)
    (C : Converges (v.at t-1)) : Converges (2*v.at t-1) := by
  apply Classical.byContradiction
  intro N
  have E1 : (left v).at t=v.at t-1 := by
    change v.a-1+v.d*t=v.a+v.d*t-1
    omega
  have E2 : (right v).at t=2*v.at t-1 := by
    change 2*v.a-1+(2*v.d)*t=2*(v.a+v.d*t)-1
    rw [Nat.mul_add,Nat.mul_assoc]; omega
  have E3 : (budget v).at t=12*v.at t := by
    change 12*v.a+(12*v.d)*t=12*(v.a+v.d*t)
    rw [Nat.mul_add,Nat.mul_assoc]
  have L : State (left v) false t := by change Converges ((left v).at t); rwa [E1]
  have R : State (right v) true t := by change ¬Converges ((right v).at t); rwa [E2]
  have K : (budget v).at t≤ShadowOrientedPrice43NarrowDual.score a rev := by rw [E3]; exact B
  exact ShadowOrientedNarrowExternalPathV2.pathSound okQ t LM K R
    (ShadowOrientedNarrowExternalPathV2.pathSound okP t LM K L)

def v2 : Prog := ⟨56623104,84934656⟩
def z2 : Prog := ⟨33554431,50331648⟩
def P2 : List Edge := [⟨.backward,⟨37748735,56623104⟩⟩,
  ⟨.backward,⟨75497470,113246208⟩⟩,
  ⟨.backward,⟨150994940,226492416⟩⟩,
  ⟨.backward,⟨301989880,452984832⟩⟩,
  ⟨.backward,⟨603979760,905969664⟩⟩,
  ⟨.drop ⟨22369620,33554432⟩,⟨67108862,100663296⟩⟩,
  ⟨.forward,⟨33554431,50331648⟩⟩]
def Q2 : List Edge := [⟨.backward,⟨75497471,113246208⟩⟩,
  ⟨.backward,⟨50331647,75497472⟩⟩,
  ⟨.backward,⟨33554431,50331648⟩⟩]
theorem okP2 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v2) false (left v2) z2 P2=true := by decide +kernel
theorem okQ2 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v2) true (right v2) z2 Q2=true := by decide +kernel

theorem two {a w : Nat} {rev : Bool} (LM : WMin a rev) (guard : w%3=2)
    (B : 12*(28311552*w)≤ShadowOrientedPrice43NarrowDual.score a rev)
    (C : Converges (28311552*w-1)) : Converges (2*(28311552*w)-1) := by
  have E : v2.at (w/3)=28311552*w := by change 56623104+84934656*(w/3)=28311552*w; omega
  rw [←E] at B C ⊢
  exact sound (by decide : 0<v2.a) okP2 okQ2 _ LM B C

/-- Cost 7(n+1) on an exact ternary subphase at dyadic height ≥25. -/
theorem region {a w : Nat} {rev : Bool} (LM : WMin a rev) (guard : w%3=2)
    (B : 7*(905969664*w)≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (905969664*w-1) := by
  have wp : 0<w := by omega
  have R : 14*(452984832*w)≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have C:=ShadowOrientedNegativeHighRegion14.region LM wp R
  have E : 28311552*(16*w)=452984832*w := by omega
  have G : (16*w)%3=2 := by omega
  have P : 12*(28311552*(16*w))≤ShadowOrientedPrice43NarrowDual.score a rev := by rw [E]; omega
  have C1 : Converges (28311552*(16*w)-1) := by rw [E]; exact C
  have D:=two LM G P C1
  rw [E,show 2*(452984832*w)=905969664*w by omega] at D
  exact D
end ShadowOrientedNegativeHighTwoPhase2
