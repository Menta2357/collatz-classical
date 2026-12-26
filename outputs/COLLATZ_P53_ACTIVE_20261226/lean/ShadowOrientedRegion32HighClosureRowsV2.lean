import ShadowOrientedRegion42InternalPhysicalRows
namespace ShadowOrientedRegion32HighClosureRowsV2
open ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Row where
  root : Prog
  terminal : Prog
  path : List ShadowOrientedRegion42VetoFrontierRows.Link

def budget (s : Row) : Prog := ⟨32*(s.root.a+1),32*s.root.d⟩

def valid (s : Row) : Bool :=
  decide (0<s.terminal.a ∧ s.terminal.a<s.root.a ∧ s.terminal.d≤s.root.d) &&
  ShadowOrientedRegion42VetoFrontierRows.pathOK (budget s) true s.root s.terminal s.path

theorem liftRow (s : Row) (ok : valid s=true) (t : Nat)
    {o : Nat} {rev : Bool} (LM : WMin o rev)
    (bound : 32*(s.root.at t+1)≤score o rev)
    (earlier : ∀ n<s.root.at t, 0<n → Converges n) : Converges (s.root.at t) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have B : (budget s).at t≤score o rev := by
    have H : (budget s).at t=32*(s.root.at t+1) := by
      change 32*(s.root.a+1)+(32*s.root.d)*t = 32*(s.root.a+s.root.d*t+1)
      simp only [Nat.mul_add,Nat.mul_assoc]
      omega
    rw [H]
    exact bound
  have LT : s.terminal.at t<s.root.at t := by
    unfold Prog.at
    exact Nat.add_lt_add_of_lt_of_le ok.1.2.1 (Nat.mul_le_mul_right _ ok.1.2.2)
  have POS : 0<s.terminal.at t := by unfold Prog.at; omega
  apply Classical.byContradiction
  intro N
  exact ShadowOrientedRegion42VetoFrontierRows.pathSound ok.2 t LM B N (earlier _ LT POS)

def row0 : Row := ⟨⟨639,6144⟩,⟨455,4374⟩,[.physical ⟨959,9216⟩ 1 0,
  .edge ⟨.lift ⟨319,3072⟩,⟨8633,82944⟩⟩,
  .physical ⟨683,6561⟩ 10 0,
  .physical ⟨455,4374⟩ 0 1]⟩
theorem ok0 : valid row0=true := by decide +kernel
theorem lift0 (t : Nat) {o : Nat} {rev : Bool} (LM : WMin o rev) (bound : 32*(row0.root.at t+1)≤score o rev) (earlier : ∀ n<row0.root.at t, 0<n → Converges n) : Converges (row0.root.at t) := liftRow row0 ok0 t LM bound earlier

def row1 : Row := ⟨⟨1215,6144⟩,⟨865,4374⟩,[.physical ⟨1823,9216⟩ 1 0,
  .physical ⟨9722,49152⟩ 0 4,
  .edge ⟨.lift ⟨3240,16384⟩,⟨87500,442368⟩⟩,
  .physical ⟨1298,6561⟩ 14 0,
  .physical ⟨865,4374⟩ 0 1]⟩
theorem ok1 : valid row1=true := by decide +kernel
theorem lift1 (t : Nat) {o : Nat} {rev : Bool} (LM : WMin o rev) (bound : 32*(row1.root.at t+1)≤score o rev) (earlier : ∀ n<row1.root.at t, 0<n → Converges n) : Converges (row1.root.at t) := liftRow row1 ok1 t LM bound earlier

def row2 : Row := ⟨⟨1791,6144⟩,⟨1275,4374⟩,[.physical ⟨2687,9216⟩ 1 0,
  .physical ⟨14330,49152⟩ 0 4,
  .edge ⟨.lift ⟨4776,16384⟩,⟨128972,442368⟩⟩,
  .physical ⟨20405,69984⟩ 9 0,
  .physical ⟨1275,4374⟩ 5 1]⟩
theorem ok2 : valid row2=true := by decide +kernel
theorem lift2 (t : Nat) {o : Nat} {rev : Bool} (LM : WMin o rev) (bound : 32*(row2.root.at t+1)≤score o rev) (earlier : ∀ n<row2.root.at t, 0<n → Converges n) : Converges (row2.root.at t) := liftRow row2 ok2 t LM bound earlier

def row3 : Row := ⟨⟨3711,6144⟩,⟨2642,4374⟩,[.physical ⟨5567,9216⟩ 1 0,
  .physical ⟨29690,49152⟩ 0 4,
  .edge ⟨.lift ⟨9896,16384⟩,⟨267212,442368⟩⟩,
  .physical ⟨23780,39366⟩ 13 0,
  .edge ⟨.drop ⟨880,1458⟩,⟨2642,4374⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel
theorem lift3 (t : Nat) {o : Nat} {rev : Bool} (LM : WMin o rev) (bound : 32*(row3.root.at t+1)≤score o rev) (earlier : ∀ n<row3.root.at t, 0<n → Converges n) : Converges (row3.root.at t) := liftRow row3 ok3 t LM bound earlier

def row4 : Row := ⟨⟨4287,6144⟩,⟨1526,2187⟩,[.physical ⟨6431,9216⟩ 1 0,
  .edge ⟨.lift ⟨2143,3072⟩,⟨57881,82944⟩⟩,
  .physical ⟨13736,19683⟩ 10 0,
  .edge ⟨.drop ⟨508,729⟩,⟨1526,2187⟩⟩]⟩
theorem ok4 : valid row4=true := by decide +kernel
theorem lift4 (t : Nat) {o : Nat} {rev : Bool} (LM : WMin o rev) (bound : 32*(row4.root.at t+1)≤score o rev) (earlier : ∀ n<row4.root.at t, 0<n → Converges n) : Converges (row4.root.at t) := liftRow row4 ok4 t LM bound earlier

def row5 : Row := ⟨⟨5631,6144⟩,⟨5630,6144⟩,[.physical ⟨144341,157464⟩ 8 0,
  .physical ⟨5630,6144⟩ 3 11]⟩
theorem ok5 : valid row5=true := by decide +kernel
theorem lift5 (t : Nat) {o : Nat} {rev : Bool} (LM : WMin o rev) (bound : 32*(row5.root.at t+1)≤score o rev) (earlier : ∀ n<row5.root.at t, 0<n → Converges n) : Converges (row5.root.at t) := liftRow row5 ok5 t LM bound earlier
end ShadowOrientedRegion32HighClosureRowsV2
