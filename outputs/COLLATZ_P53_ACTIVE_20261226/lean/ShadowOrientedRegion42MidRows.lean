import ShadowOrientedRegion42RootRowsV2
namespace ShadowOrientedRegion42MidRows
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Row where
  root : Prog
  rev : Bool
  u : Prog
  v : Prog
  uk : Nat
  vl : Nat
  terminal : Prog
  source : Prog
  k : Nat
  l : Nat
  P : List Edge
  Q : List Edge

def valid (s : Row) : Bool :=
  decide (s.root.d%8192=0 ∧ s.root.d%3=0 ∧
    0<s.source.a ∧ 42*(s.source.a+1)≤(price s.root s.rev).a ∧
    42*s.source.d≤(price s.root s.rev).d) &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) true (badArm s.root s.rev) s.u s.P &&
  meet s.u s.uk s.v s.vl &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) true s.v s.terminal s.Q &&
  meet s.terminal s.k s.source s.l

theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬WMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨h8,h3,pos,p0,p1⟩:=ok.1.1.1.1
  have P := priceAt s.root s.rev t h8 h3
  have regionPrice : 42*(s.source.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.source.at t := by unfold Prog.at; omega
  have init : State (badArm s.root s.rev) true t := by
    change ¬Converges ((badArm s.root s.rev).at t)
    rw [badValue]
    have M := LM.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have P0 : (price s.root s.rev).at t≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by rw [P]; exact Nat.le_refl _
  have badU := ShadowOrientedNarrowExternalPathV2.pathSound ok.1.1.1.2 t LM P0 init
  have EU := meet_sound s.u s.uk s.v s.vl ok.1.1.2 t
  have badV : State s.v true t := by
    intro h
    have H := (converges_shift (s.v.at t) s.vl).mpr h
    rw [←EU] at H
    exact badU ((converges_shift (s.u.at t) s.uk).mp H)
  have bad := ShadowOrientedNarrowExternalPathV2.pathSound ok.1.2 t LM P0 badV
  have C:=ShadowOrientedRegion42V2.region LM termPos regionPrice
  have E:=meet_sound s.terminal s.k s.source s.l ok.2 t
  have K:Converges (orbit (s.source.at t) s.l) := (converges_shift (s.source.at t) s.l).mpr C
  rw [←E] at K
  exact bad ((converges_shift (s.terminal.at t) s.k).mp K)

def row0 : Row := ⟨⟨1341865940289,2507653251072⟩,false,⟨144921521551292,270826551115776⟩,⟨12722877063487,23776267862016⟩,0,6,⟨3769741352144,7044820107264⟩,⟨2513160901429,4696546738176⟩,0,1,[⟨.backward,⟨72460760775646,135413275557888⟩⟩,
  ⟨.backward,⟨144921521551292,270826551115776⟩⟩],[⟨.backward,⟨25445754126974,47552535724032⟩⟩,
  ⟨.backward,⟨16963836084649,31701690482688⟩⟩,
  ⟨.backward,⟨33927672169298,63403380965376⟩⟩,
  ⟨.drop ⟨1256580450714,2348273369088⟩,⟨3769741352144,7044820107264⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨1375326764597,2507653251072⟩,true,⟨6962591745776,12694994583552⟩,⟨435161984111,793437161472⟩,4,0,⟨435161984111,793437161472⟩,⟨290107989407,528958107648⟩,0,1,[⟨.backward,⟨2750653529195,5015306502144⟩⟩,
  ⟨.lift ⟨916884509731,1671768834048⟩,⟨24755881762757,45137758519296⟩⟩,
  ⟨.forward,⟨37133822644136,67706637778944⟩⟩,
  ⟨.forward,⟨18566911322068,33853318889472⟩⟩,
  ⟨.forward,⟨9283455661034,16926659444736⟩⟩,
  ⟨.forward,⟨4641727830517,8463329722368⟩⟩,
  ⟨.forward,⟨6962591745776,12694994583552⟩⟩],[]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬WMin (row1.root.at t) row1.rev := exclude row1 ok1 t

def row2 : Row := ⟨⟨1358118583593,2507653251072⟩,false,⟨48892269009374,90275517038592⟩,⟨4292325399999,7925422620672⟩,0,6,⟨2861550266666,5283615080448⟩,⟨2861550266666,5283615080448⟩,0,0,[⟨.backward,⟨24446134504687,45137758519296⟩⟩,
  ⟨.backward,⟨48892269009374,90275517038592⟩⟩],[⟨.forward,⟨6438488099999,11888133931008⟩⟩,
  ⟨.backward,⟨12876976199998,23776267862016⟩⟩,
  ⟨.backward,⟨25753952399996,47552535724032⟩⟩,
  ⟨.drop ⟨953850088888,1761205026816⟩,⟨2861550266666,5283615080448⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel
theorem exclude2 (t : Nat) : ¬WMin (row2.root.at t) row2.rev := exclude row2 ok2 t

def row3 : Row := ⟨⟨255406852149,2507653251072⟩,false,⟨55167880064336,541653102231552⟩,⟨3447992504021,33853318889472⟩,4,0,⟨5171988756032,50779978334208⟩,⟨646498594504,6347497291776⟩,3,0,[⟨.backward,⟨4597323338695,45137758519296⟩⟩,
  ⟨.backward,⟨9194646677390,90275517038592⟩⟩,
  ⟨.backward,⟨6129764451593,60183678025728⟩⟩,
  ⟨.backward,⟨4086509634395,40122452017152⟩⟩,
  ⟨.lift ⟨1362169878131,13374150672384⟩,⟨36778586709557,361102068154368⟩⟩,
  ⟨.forward,⟨55167880064336,541653102231552⟩⟩],[⟨.forward,⟨5171988756032,50779978334208⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel
theorem exclude3 (t : Nat) : ¬WMin (row3.root.at t) row3.rev := exclude row3 ok3 t

def row4 : Row := ⟨⟨1265838248673,2507653251072⟩,true,⟨12816612267824,25389989167104⟩,⟨801038266739,1586874322944⟩,4,0,⟨801038266739,1586874322944⟩,⟨356017007439,705277476864⟩,0,2,[⟨.forward,⟨5696272119032,11284439629824⟩⟩,
  ⟨.forward,⟨2848136059516,5642219814912⟩⟩,
  ⟨.forward,⟨1424068029758,2821109907456⟩⟩,
  ⟨.lift ⟨474689343252,940369969152⟩,⟨12816612267824,25389989167104⟩⟩],[]⟩
theorem ok4 : valid row4=true := by decide +kernel
theorem exclude4 (t : Nat) : ¬WMin (row4.root.at t) row4.rev := exclude row4 ok4 t

def row5 : Row := ⟨⟨1310065273715,2507653251072⟩,true,⟨31441566569168,60183678025728⟩,⟨1965097910573,3761479876608⟩,4,0,⟨81879079607,156728328192⟩,⟨81879079607,156728328192⟩,0,0,[⟨.backward,⟨2620130547431,5015306502144⟩⟩,
  ⟨.backward,⟨1746753698287,3343537668096⟩⟩,
  ⟨.backward,⟨3493507396574,6687075336192⟩⟩,
  ⟨.lift ⟨1164502465524,2229025112064⟩,⟨31441566569168,60183678025728⟩⟩],[⟨.forward,⟨2947646865860,5642219814912⟩⟩,
  ⟨.forward,⟨1473823432930,2821109907456⟩⟩,
  ⟨.forward,⟨736911716465,1410554953728⟩⟩,
  ⟨.drop ⟨27293026535,52242776064⟩,⟨81879079607,156728328192⟩⟩]⟩
theorem ok5 : valid row5=true := by decide +kernel
theorem exclude5 (t : Nat) : ¬WMin (row5.root.at t) row5.rev := exclude row5 ok5 t
end ShadowOrientedRegion42MidRows
