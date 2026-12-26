import ShadowOrientedRegion81Over2
namespace ShadowOrientedRegion81Over2LocalDescentRowsV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker ShadowOrientedRegion42VetoFrontierRows
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem exclude (root terminal : Prog) (rev : Bool) (path : List ShadowOrientedRegion42VetoFrontierRows.Link)
    (periodic : root.d%8192=0 ∧ root.d%3=0)
    (pos : 0<terminal.a)
    (p0 : 81*(terminal.a+1)≤2*(price root rev).a)
    (p1 : 81*terminal.d≤2*(price root rev).d)
    (ok : pathOK (price root rev) true (badArm root rev) terminal path=true)
    (t : Nat) : ¬WMin (root.at t) rev := by
  intro LM
  have P := priceAt root rev t periodic.1 periodic.2
  have B : (price root rev).at t≤score (root.at t) rev := by rw [P]; exact Nat.le_refl _
  have regionPrice : 81*(terminal.at t+1)≤2*score (root.at t) rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    simp only [Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<terminal.at t := by unfold Prog.at; omega
  have init : State (badArm root rev) true t := by
    change ¬Converges ((badArm root rev).at t)
    rw [badValue]
    cases R : rev
    · simp [R,value] at *; exact LM.1.2
    · simp [R,value] at *; exact LM.1.2
  exact pathSound ok t LM B init (ShadowOrientedRegion81Over2.region LM termPos regionPrice)

def root0 : Prog := ⟨1346598982863,2507653251072⟩
def target0 : Prog := ⟨303326886517,564859072962⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨8627964772042,16067102519808⟩ 10 0,
  .physical ⟨1213307546068,2259436291848⟩ 9 3,
  .physical ⟨606653773034,1129718145924⟩ 1 0,
  .physical ⟨303326886517,564859072962⟩ 1 0]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root1 : Prog := ⟨1964536432207,2507653251072⟩
def target1 : Prog := ⟨295013203393,376572715308⟩
def path1 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨29836397064158,38084983750656⟩ 4 0,
  .physical ⟨22377297798109,28563737812992⟩ 15 13,
  .physical ⟨8391486674291,10711401679872⟩ 3 0,
  .physical ⟨8391486674290,10711401679872⟩ 4 4,
  .physical ⟨4195743337145,5355700839936⟩ 1 0,
  .physical ⟨3146807502859,4016775629952⟩ 2 0,
  .physical ⟨5310237661076,6778308875544⟩ 4 0,
  .edge ⟨.drop ⟨196675468928,251048476872⟩,⟨590026406786,753145430616⟩⟩,
  .physical ⟨3146807502858,4016775629952⟩ 0 4,
  .physical ⟨1573403751429,2008387814976⟩ 1 0,
  .physical ⟨1180052813572,1506290861232⟩ 2 0,
  .physical ⟨590026406786,753145430616⟩ 1 0,
  .physical ⟨295013203393,376572715308⟩ 1 0]
theorem exclude1 (t : Nat) : ¬WMin (root1.at t) true := exclude root1 target1 true path1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
end ShadowOrientedRegion81Over2LocalDescentRowsV2
