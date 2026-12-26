import ShadowOrientedRegionCheapY
namespace ShadowOrientedRegionCheapRRows
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker ShadowOrientedRegion42VetoFrontierRows
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem excludeCheap (root terminal : Prog) (rev : Bool)
    (path : List ShadowOrientedRegion42VetoFrontierRows.Link)
    (periodic : root.d%8192=0 ∧ root.d%3=0)
    (res : terminal.a%27=20 ∧ terminal.d%27=0)
    (p0 : 4*terminal.a<(price root rev).a)
    (p1 : 4*terminal.d≤(price root rev).d)
    (ok : pathOK (price root rev) true (badArm root rev) terminal path=true)
    (t : Nat) : ¬WMin (root.at t) rev := by
  intro LM
  have P := priceAt root rev t periodic.1 periodic.2
  have B : (price root rev).at t≤score (root.at t) rev := by rw [P]; exact Nat.le_refl _
  have regionPrice : 4*terminal.at t<score (root.at t) rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    simp only [Nat.mul_add,←Nat.mul_assoc]
    omega
  have mod27 : terminal.at t%27=20 := by
    simp [Prog.at,Nat.add_mod,Nat.mul_mod,res.1,res.2]
  have init : State (badArm root rev) true t := by
    change ¬Converges ((badArm root rev).at t)
    rw [badValue]
    cases R : rev
    · simp [R,value] at *; exact LM.1.2
    · simp [R,value] at *; exact LM.1.2
  exact pathSound ok t LM B init (ShadowOrientedRegionCheapY.cheapResidue LM mod27 regionPrice)

def root0 : Prog := ⟨2363816027619,2507653251072⟩
def target0 : Prog := ⟨437249987823,463856467968⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨25214037627940,26748301344768⟩ 0 5,
  .physical ⟨14941651927667,15850845241344⟩ 1 5,
  .physical ⟨14941651927666,15850845241344⟩ 4 4,
  .physical ⟨13281468380147,14089640214528⟩ 0 3,
  .physical ⟨8854312253431,9393093476352⟩ 0 1,
  .physical ⟨7870499780827,8349416423424⟩ 0 3,
  .physical ⟨6995999805179,7421703487488⟩ 0 3,
  .physical ⟨4663999870119,4947802324992⟩ 0 1,
  .physical ⟨6995999805179,7421703487488⟩ 1 0,
  .edge ⟨.lift ⟨2331999935059,2473901162496⟩,⟨62963998246613,66795331387392⟩⟩,
  .physical ⟨1475718708905,1565515579392⟩ 7 0,
  .physical ⟨437249987823,463856467968⟩ 0 3]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

def root1 : Prog := ⟨493384022911,2507653251072⟩
def target1 : Prog := ⟨308017216559,1565515579392⟩
def path1 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨6237348635326,31701690482688⟩ 0 10,
  .physical ⟨5544309898067,28179280429056⟩ 0 3,
  .physical ⟨5544309898066,28179280429056⟩ 4 4,
  .physical ⟨4928275464947,25048249270272⟩ 0 3,
  .physical ⟨3285516976631,16698832846848⟩ 0 1,
  .physical ⟨2190344651087,11132555231232⟩ 0 1,
  .physical ⟨2190344651086,11132555231232⟩ 6 6,
  .physical ⟨1946973023187,9895604649984⟩ 0 3,
  .physical ⟨1946973023186,9895604649984⟩ 4 4,
  .physical ⟨973486511593,4947802324992⟩ 1 0,
  .physical ⟨1460229767390,7421703487488⟩ 1 0,
  .edge ⟨.lift ⟨486743255796,2473901162496⟩,⟨13142067906512,66795331387392⟩⟩,
  .physical ⟨308017216559,1565515579392⟩ 7 0]
theorem exclude1 (t : Nat) : ¬WMin (root1.at t) true := excludeCheap root1 target1 true path1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
end ShadowOrientedRegionCheapRRows
