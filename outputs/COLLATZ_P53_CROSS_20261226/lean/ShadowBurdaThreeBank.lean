import ShadowBurdaGenericCheck
namespace ShadowBurdaThreeBank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
structure Bank where
  shape : Shape
  entries : List Entry
  pairs : List PairRow

def bank1 : Bank :=
  ⟨⟨1,3,2⟩,
    ShadowBurdaGroup1Minus1.entries.map (fun e => ⟨e.root,e.base,e.swap⟩),
    ShadowBurdaGroup1Minus1.pairs.map (fun r => ⟨r.root,r.k,r.terminal⟩)⟩
def bank4 : Bank :=
  ⟨⟨2,3,2⟩,
    ShadowBurdaGroup1Minus4.entries.map (fun e => ⟨e.root,e.base,e.swap⟩),
    ShadowBurdaGroup1Minus4.pairs.map (fun r => ⟨r.root,r.k,r.terminal⟩)⟩
def bank2 : Bank :=
  ⟨ShadowBurdaGroup1Minus2.shape,ShadowBurdaGroup1Minus2.entries,ShadowBurdaGroup1Minus2.pairs⟩
def banks : List Bank := [bank1,bank4,bank2]
def safeEntries (b : Bank) := b.entries.filter (fun e => check e.root.a)
def validBank (b : Bank) : Bool :=
  (safeEntries b).all (fun e => validEntry b.shape e 11 && decide (e.root.d=2048)) &&
  b.pairs.all (valid b.shape) &&
  (safeEntries b).all (fun e => b.pairs.all (validCRT e))

theorem allOK : banks.all validBank=true := by decide +kernel

theorem network (b : Bank) (bm : b∈banks)
    (e : Entry) (em : e∈safeEntries b) (r : PairRow) (rm : r∈b.pairs) (w : Nat)
    (h3 : cylinder e r w%3≠2) (h54 : cylinder e r w%54≠9) :
    LiveNow (cylinder e r w) ∧ ¬CompressionDelta.Updated (cylinder e r w) ∧
    (cylinder e r w)%2048≠1037 ∧ (cylinder e r w)%2048≠1663 ∧
    (cylinder e r w)%2048≠471 ∧ (cylinder e r w)%2048≠1175 ∧ Transfer (cylinder e r w) := by
  have H := List.all_eq_true.mp allOK b bm
  simp only [validBank,Bool.and_eq_true] at H
  obtain ⟨⟨he,hp⟩,hc⟩ := H
  have E := List.all_eq_true.mp he e em
  simp only [Bool.and_eq_true] at E
  have sc := (List.mem_filter.mp em).2
  exact cylinderNet b.shape e 11 E.1 (of_decide_eq_true E.2) sc r
    (List.all_eq_true.mp hp r rm) (List.all_eq_true.mp (List.all_eq_true.mp hc e em) r rm) w h3 h54

def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧
    ∃ b : Bank, b∈banks ∧ ∃ e : Entry, e∈safeEntries b ∧
      ∃ r : PairRow, r∈b.pairs ∧ ∃ w : Nat, i=cylinder e r w

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧ Transfer i := by
  obtain ⟨h3,h54,b,bm,e,em,r,rm,w,rfl⟩ := g
  exact network b bm e em r rm w h3 h54

#eval banks.map (fun b => ((safeEntries b).length,b.pairs.length))
#eval (banks.map (fun b => (safeEntries b).length*b.pairs.length*17)).foldl (·+·) 0
end ShadowBurdaThreeBank
