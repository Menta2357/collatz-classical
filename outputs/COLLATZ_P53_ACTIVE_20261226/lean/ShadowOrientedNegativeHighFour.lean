import ShadowOrientedNarrowExternalPathV2
namespace ShadowOrientedNegativeHighFour
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def left (v : Prog) : Prog := ⟨v.a-1,v.d⟩
def right (v : Prog) : Prog := ⟨4*v.a-1,4*v.d⟩
def budget (v : Prog) : Prog := ⟨54*v.a,54*v.d⟩
theorem sound {v z : Prog} {P Q : List Edge} {a : Nat} {rev : Bool}
    (pos : 0<v.a)
    (okP : ShadowOrientedNarrowExternalPathV2.pathOK (budget v) false (left v) z P=true)
    (okQ : ShadowOrientedNarrowExternalPathV2.pathOK (budget v) true (right v) z Q=true)
    (t : Nat) (LM : WMin a rev)
    (B : 54*v.at t≤ShadowOrientedPrice43NarrowDual.score a rev)
    (C : Converges (v.at t-1)) : Converges (4*v.at t-1) := by
  apply Classical.byContradiction
  intro N
  have E1 : (left v).at t=v.at t-1 := by
    change v.a-1+v.d*t=v.a+v.d*t-1
    omega
  have E2 : (right v).at t=4*v.at t-1 := by
    change 4*v.a-1+(4*v.d)*t=4*(v.a+v.d*t)-1
    rw [Nat.mul_add,Nat.mul_assoc]; omega
  have E3 : (budget v).at t=54*v.at t := by
    change 54*v.a+(54*v.d)*t=54*(v.a+v.d*t)
    rw [Nat.mul_add,Nat.mul_assoc]
  have L : State (left v) false t := by change Converges ((left v).at t); rwa [E1]
  have R : State (right v) true t := by change ¬Converges ((right v).at t); rwa [E2]
  have K : (budget v).at t≤ShadowOrientedPrice43NarrowDual.score a rev := by rw [E3]; exact B
  exact ShadowOrientedNarrowExternalPathV2.pathSound okQ t LM K R
    (ShadowOrientedNarrowExternalPathV2.pathSound okP t LM K L)

def v1 : Prog := ⟨28311552,84934656⟩
def z1 : Prog := ⟨150994940,452984832⟩
def P1 : List Edge := [⟨.lift ⟨9437183,28311552⟩,⟨254803961,764411904⟩⟩,
  ⟨.backward,⟨169869307,509607936⟩⟩,
  ⟨.backward,⟨339738614,1019215872⟩⟩,
  ⟨.backward,⟨226492409,679477248⟩⟩,
  ⟨.drop ⟨8388607,25165824⟩,⟨25165823,75497472⟩⟩,
  ⟨.forward,⟨37748735,113246208⟩⟩,
  ⟨.backward,⟨75497470,226492416⟩⟩,
  ⟨.backward,⟨150994940,452984832⟩⟩]
def Q1 : List Edge := [⟨.backward,⟨75497471,226492416⟩⟩,
  ⟨.backward,⟨50331647,150994944⟩⟩,
  ⟨.backward,⟨33554431,100663296⟩⟩,
  ⟨.backward,⟨67108862,201326592⟩⟩,
  ⟨.lift ⟨22369620,67108864⟩,⟨603979760,1811939328⟩⟩,
  ⟨.forward,⟨301989880,905969664⟩⟩,
  ⟨.forward,⟨150994940,452984832⟩⟩]
theorem okP1 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v1) false (left v1) z1 P1=true := by decide +kernel
theorem okQ1 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v1) true (right v1) z1 Q1=true := by decide +kernel
theorem case1 {a : Nat} {rev : Bool} (t : Nat) (LM : WMin a rev)
    (B : 54*v1.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (C : Converges (v1.at t-1)) : Converges (4*v1.at t-1) :=
  sound (by decide : 0<v1.a) okP1 okQ1 t LM B C

def v2 : Prog := ⟨56623104,84934656⟩
def z2 : Prog := ⟨75497471,113246208⟩
def P2 : List Edge := [⟨.forward,⟨84934655,127401984⟩⟩,
  ⟨.lift ⟨28311551,42467328⟩,⟨764411897,1146617856⟩⟩,
  ⟨.backward,⟨509607931,764411904⟩⟩,
  ⟨.backward,⟨1019215862,1528823808⟩⟩,
  ⟨.backward,⟨679477241,1019215872⟩⟩,
  ⟨.drop ⟨25165823,37748736⟩,⟨75497471,113246208⟩⟩]
def Q2 : List Edge := [⟨.backward,⟨150994943,226492416⟩⟩,
  ⟨.backward,⟨100663295,150994944⟩⟩,
  ⟨.lift ⟨33554431,50331648⟩,⟨905969657,1358954496⟩⟩,
  ⟨.forward,⟨1358954486,2038431744⟩⟩,
  ⟨.forward,⟨679477243,1019215872⟩⟩,
  ⟨.forward,⟨1019215865,1528823808⟩⟩,
  ⟨.drop ⟨37748735,56623104⟩,⟨113246207,169869312⟩⟩,
  ⟨.backward,⟨75497471,113246208⟩⟩]
theorem okP2 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v2) false (left v2) z2 P2=true := by decide +kernel
theorem okQ2 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v2) true (right v2) z2 Q2=true := by decide +kernel
theorem case2 {a : Nat} {rev : Bool} (t : Nat) (LM : WMin a rev)
    (B : 54*v2.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (C : Converges (v2.at t-1)) : Converges (4*v2.at t-1) :=
  sound (by decide : 0<v2.a) okP2 okQ2 t LM B C

def v3 : Prog := ⟨84934656,84934656⟩
def z3 : Prog := ⟨113246207,113246208⟩
def P3 : List Edge := [⟨.lift ⟨28311551,28311552⟩,⟨764411897,764411904⟩⟩,
  ⟨.backward,⟨509607931,509607936⟩⟩,
  ⟨.backward,⟨1019215862,1019215872⟩⟩,
  ⟨.backward,⟨679477241,679477248⟩⟩,
  ⟨.drop ⟨25165823,25165824⟩,⟨75497471,75497472⟩⟩,
  ⟨.forward,⟨113246207,113246208⟩⟩]
def Q3 : List Edge := [⟨.backward,⟨226492415,226492416⟩⟩,
  ⟨.backward,⟨150994943,150994944⟩⟩,
  ⟨.backward,⟨100663295,100663296⟩⟩,
  ⟨.lift ⟨33554431,33554432⟩,⟨905969657,905969664⟩⟩,
  ⟨.forward,⟨1358954486,1358954496⟩⟩,
  ⟨.forward,⟨679477243,679477248⟩⟩,
  ⟨.forward,⟨1019215865,1019215872⟩⟩,
  ⟨.drop ⟨37748735,37748736⟩,⟨113246207,113246208⟩⟩]
theorem okP3 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v3) false (left v3) z3 P3=true := by decide +kernel
theorem okQ3 : ShadowOrientedNarrowExternalPathV2.pathOK (budget v3) true (right v3) z3 Q3=true := by decide +kernel
theorem case3 {a : Nat} {rev : Bool} (t : Nat) (LM : WMin a rev)
    (B : 54*v3.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (C : Converges (v3.at t-1)) : Converges (4*v3.at t-1) :=
  sound (by decide : 0<v3.a) okP3 okQ3 t LM B C

theorem four {a w : Nat} {rev : Bool} (LM : WMin a rev) (wp : 0<w)
    (B : 54*(28311552*w)≤ShadowOrientedPrice43NarrowDual.score a rev)
    (C : Converges (28311552*w-1)) : Converges (4*(28311552*w)-1) := by
  have H : w%3=0 ∨ w%3=1 ∨ w%3=2 := by omega
  rcases H with H|H|H
  · have E : v3.at (w/3-1)=28311552*w := by change 84934656+84934656*(w/3-1)=28311552*w; omega
    rw [←E] at B C ⊢
    exact case3 _ LM B C
  · have E : v1.at (w/3)=28311552*w := by change 28311552+84934656*(w/3)=28311552*w; omega
    rw [←E] at B C ⊢
    exact case1 _ LM B C
  · have E : v2.at (w/3)=28311552*w := by change 56623104+84934656*(w/3)=28311552*w; omega
    rw [←E] at B C ⊢
    exact case2 _ LM B C
end ShadowOrientedNegativeHighFour
