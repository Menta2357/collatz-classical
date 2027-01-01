import ShadowOrientedRegion42TerminalRows
namespace ShadowOrientedRegion42RootRowsV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Row where
  root : Prog
  rev : Bool
  start : Prog
  rk : Nat
  rl : Nat
  terminal : Prog
  source : Prog
  k : Nat
  l : Nat
  path : List Edge

def valid (s : Row) : Bool :=
  decide (s.root.d%8192=0 ∧ s.root.d%3=0 ∧
    0<s.source.a ∧ 42*(s.source.a+1)≤(price s.root s.rev).a ∧
    42*s.source.d≤(price s.root s.rev).d) &&
  meet (badArm s.root s.rev) s.rk s.start s.rl &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) true s.start s.terminal s.path &&
  meet s.terminal s.k s.source s.l

theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬WMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨h8,h3,pos,p0,p1⟩:=ok.1.1.1
  have P := priceAt s.root s.rev t h8 h3
  have regionPrice : 42*(s.source.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.source.at t := by unfold Prog.at; omega
  have init : ¬Converges ((badArm s.root s.rev).at t) := by
    rw [badValue]
    have M := LM.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have E0 := meet_sound (badArm s.root s.rev) s.rk s.start s.rl ok.1.1.2 t
  have startBad : State s.start true t := by
    intro h
    have H := (converges_shift (s.start.at t) s.rl).mpr h
    rw [←E0] at H
    exact init ((converges_shift ((badArm s.root s.rev).at t) s.rk).mp H)
  have bad := ShadowOrientedNarrowExternalPathV2.pathSound ok.1.2 t LM (by rw [P]; exact Nat.le_refl _) startBad
  have C:=ShadowOrientedRegion42V2.region LM termPos regionPrice
  have E:=meet_sound s.terminal s.k s.source s.l ok.2 t
  have K:Converges (orbit (s.source.at t) s.l) := (converges_shift (s.source.at t) s.l).mpr C
  rw [←E] at K
  exact bad ((converges_shift (s.terminal.at t) s.k).mp K)

def row0 : Row := ⟨⟨667680141731,2507653251072⟩,true,⟨890240188975,3343537668096⟩,0,2,⟨1502280318896,5642219814912⟩,⟨187785039862,705277476864⟩,3,0,[⟨.backward,⟨1780480377950,6687075336192⟩⟩,
  ⟨.lift ⟨593493459316,2229025112064⟩,⟨16024323401552,60183678025728⟩⟩,
  ⟨.forward,⟨8012161700776,30091839012864⟩⟩,
  ⟨.forward,⟨4006080850388,15045919506432⟩⟩,
  ⟨.forward,⟨2003040425194,7522959753216⟩⟩,
  ⟨.forward,⟨1001520212597,3761479876608⟩⟩,
  ⟨.forward,⟨1502280318896,5642219814912⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨1843931248439,2507653251072⟩,false,⟨33190762471915,45137758519296⟩,0,1,⟨78674399933426,106993205379072⟩,⟨4604628802687,6262062317568⟩,0,7,[⟨.backward,⟨66381524943830,90275517038592⟩⟩,
  ⟨.backward,⟨44254349962553,60183678025728⟩⟩,
  ⟨.backward,⟨29502899975035,40122452017152⟩⟩,
  ⟨.backward,⟨59005799950070,80244904034304⟩⟩,
  ⟨.backward,⟨39337199966713,53496602689536⟩⟩,
  ⟨.backward,⟨78674399933426,106993205379072⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬WMin (row1.root.at t) row1.rev := exclude row1 ok1 t

def row2 : Row := ⟨⟨2291763070078,2507653251072⟩,false,⟨30938801446063,33853318889472⟩,1,0,⟨352412285221568,385610460475392⟩,⟨5506441956587,6025163444928⟩,6,0,[⟨.forward,⟨46408202169095,50779978334208⟩⟩,
  ⟨.lift ⟨15469400723031,16926659444736⟩,⟨417673819521857,457019805007872⟩⟩,
  ⟨.forward,⟨626510729282786,685529707511808⟩⟩,
  ⟨.forward,⟨313255364641393,342764853755904⟩⟩,
  ⟨.forward,⟨469883046962090,514147280633856⟩⟩,
  ⟨.forward,⟨234941523481045,257073640316928⟩⟩,
  ⟨.forward,⟨352412285221568,385610460475392⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel
theorem exclude2 (t : Nat) : ¬WMin (row2.root.at t) row2.rev := exclude row2 ok2 t

def row3 : Row := ⟨⟨1290921490398,2507653251072⟩,true,⟨1936382235598,3761479876608⟩,1,0,⟨272303751881,528958107648⟩,⟨272303751881,528958107648⟩,0,0,[⟨.forward,⟨968191117799,1880739938304⟩⟩,
  ⟨.forward,⟨1452286676699,2821109907456⟩⟩,
  ⟨.forward,⟨2178430015049,4231664861184⟩⟩,
  ⟨.forward,⟨3267645022574,6347497291776⟩⟩,
  ⟨.forward,⟨1633822511287,3173748645888⟩⟩,
  ⟨.forward,⟨2450733766931,4760622968832⟩⟩,
  ⟨.drop ⟨90767917293,176319369216⟩,⟨272303751881,528958107648⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel
theorem exclude3 (t : Nat) : ¬WMin (row3.root.at t) row3.rev := exclude row3 ok3 t
end ShadowOrientedRegion42RootRowsV2
