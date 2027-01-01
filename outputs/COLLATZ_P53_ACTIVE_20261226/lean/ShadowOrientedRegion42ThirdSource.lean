import ShadowOrientedRegion42MidRows
namespace ShadowOrientedRegion42ThirdSource
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Row where
  root : Prog
  rev : Bool
  seed : Prog
  bs : Prog
  bk : Nat
  bl : Nat
  terminal : Prog
  regionSource : Prog
  meeting : Prog
  P : List Edge
  Q : List Edge
  R : List Edge

def valid (s : Row) : Bool :=
  decide (s.root.d%8192=0 ∧ s.root.d%3=0 ∧
    0<s.regionSource.a ∧ 42*(s.regionSource.a+1)≤(price s.root s.rev).a ∧
    42*s.regionSource.d≤(price s.root s.rev).d) &&
  meet (badArm s.root s.rev) s.bk s.bs s.bl &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) true s.seed s.regionSource s.R &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) false s.seed s.meeting s.P &&
  ShadowOrientedNarrowExternalPathV2.pathOK (price s.root s.rev) true s.bs s.meeting s.Q

/-- Prove the third source converges independently before meeting the
bad arm; no equal-priced transfer to or from the original is used. -/
theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬WMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ⟨h8,h3,pos,p0,p1⟩:=ok.1.1.1.1
  have P := priceAt s.root s.rev t h8 h3
  have regionPrice : 42*(s.regionSource.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.regionSource.at t := by unfold Prog.at; omega
  have init : ¬Converges ((badArm s.root s.rev).at t) := by
    rw [badValue]
    have M := LM.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have P0 : (price s.root s.rev).at t≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by rw [P]; exact Nat.le_refl _
  have E := meet_sound (badArm s.root s.rev) s.bk s.bs s.bl ok.1.1.1.2 t
  have badB : State s.bs true t := by
    intro h
    have H := (converges_shift (s.bs.at t) s.bl).mpr h
    rw [←E] at H
    exact init ((converges_shift ((badArm s.root s.rev).at t) s.bk).mp H)
  have regionConv:=ShadowOrientedRegion42V2.region LM termPos regionPrice
  have third : State s.seed false t := by
    apply Classical.byContradiction
    intro N
    exact ShadowOrientedNarrowExternalPathV2.pathSound ok.1.1.2 t LM P0 N regionConv
  exact ShadowOrientedNarrowExternalPathV2.pathSound ok.2 t LM P0 badB
    (ShadowOrientedNarrowExternalPathV2.pathSound ok.1.2 t LM P0 third)

def row0 : Row := ⟨⟨2163631349886,2507653251072⟩,false,⟨32860151126405,38084983750656⟩,⟨38945364297961,45137758519296⟩,0,1,⟨1369172963600,1586874322944⟩,⟨1369172963600,1586874322944⟩,⟨116836092893882,135413275557888⟩,[⟨.backward,⟨21906767417603,25389989167104⟩⟩,
  ⟨.backward,⟨43813534835206,50779978334208⟩⟩,
  ⟨.backward,⟨87627069670412,101559956668416⟩⟩,
  ⟨.backward,⟨58418046446941,67706637778944⟩⟩,
  ⟨.backward,⟨116836092893882,135413275557888⟩⟩],[⟨.backward,⟨77890728595922,90275517038592⟩⟩,
  ⟨.backward,⟨51927152397281,60183678025728⟩⟩,
  ⟨.backward,⟨34618101598187,40122452017152⟩⟩,
  ⟨.lift ⟨11539367199395,13374150672384⟩,⟨311562914383685,361102068154368⟩⟩,
  ⟨.forward,⟨467344371575528,541653102231552⟩⟩,
  ⟨.forward,⟨233672185787764,270826551115776⟩⟩,
  ⟨.forward,⟨116836092893882,135413275557888⟩⟩],[⟨.forward,⟨49290226689608,57127475625984⟩⟩,
  ⟨.forward,⟨24645113344804,28563737812992⟩⟩,
  ⟨.forward,⟨12322556672402,14281868906496⟩⟩,
  ⟨.drop ⟨456390987866,528958107648⟩,⟨1369172963600,1586874322944⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem exclude0 (t : Nat) : ¬WMin (row0.root.at t) row0.rev := exclude row0 ok0 t

def row1 : Row := ⟨⟨470220318750,2507653251072⟩,false,⟨7141471091027,38084983750656⟩,⟨8463965737513,45137758519296⟩,0,1,⟨446341943189,2380311484416⟩,⟨446341943189,2380311484416⟩,⟨25391897212538,135413275557888⟩,[⟨.backward,⟨4760980727351,25389989167104⟩⟩,
  ⟨.backward,⟨9521961454702,50779978334208⟩⟩,
  ⟨.backward,⟨19043922909404,101559956668416⟩⟩,
  ⟨.backward,⟨12695948606269,67706637778944⟩⟩,
  ⟨.backward,⟨25391897212538,135413275557888⟩⟩],[⟨.backward,⟨16927931475026,90275517038592⟩⟩,
  ⟨.backward,⟨11285287650017,60183678025728⟩⟩,
  ⟨.backward,⟨7523525100011,40122452017152⟩⟩,
  ⟨.lift ⟨2507841700003,13374150672384⟩,⟨67711725900101,361102068154368⟩⟩,
  ⟨.forward,⟨101567588850152,541653102231552⟩⟩,
  ⟨.forward,⟨50783794425076,270826551115776⟩⟩,
  ⟨.forward,⟨25391897212538,135413275557888⟩⟩],[⟨.forward,⟨10712206636541,57127475625984⟩⟩,
  ⟨.forward,⟨16068309954812,85691213438976⟩⟩,
  ⟨.forward,⟨8034154977406,42845606719488⟩⟩,
  ⟨.forward,⟨4017077488703,21422803359744⟩⟩,
  ⟨.drop ⟨148780647729,793437161472⟩,⟨446341943189,2380311484416⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem exclude1 (t : Nat) : ¬WMin (row1.root.at t) row1.rev := exclude row1 ok1 t
end ShadowOrientedRegion42ThirdSource
