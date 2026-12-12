import CollatzResidualMonks89

namespace K2CogenticR26

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open FuenteEtiquetada (Book)

def parameter (j : Nat) : Nat := 205275297879832349 + 2^58*j
def index (j : Nat) : Nat := Base65K2.originalIndex (parameter j)
def h (j : Nat) : Nat := 801856632343095 + 2^50*j
def p (j : Nat) : Nat := 1566126235045 + 2^41*j
def sourceIndex (j : Nat) : Nat := 95541186233057056511753994 + 134150929655722049475182592*j
def common (j : Nat) : Nat := 170427009623729967227828 + 239299329230617529590083*j
def cofactor (j : Nat) : Nat := 13887391475301465 + 19499511680335872*j

theorem index_value (j : Nat) :
    index j = 117686160972367356825285752 + 165245047968574625317650432*j := by
  have value := Base65K2.inputValue (parameter j)
  change 27*index j+20=10094780+15479341056*parameter j at value
  unfold parameter at value
  omega

theorem historical_parameters (j : Nat) :
    parameter j=29+256*h j ∧ h j=55+512*p j ∧
    sourceIndex j=6566745598674+61004779879896*p j ∧ sourceIndex j%24=18 := by
  unfold parameter h p sourceIndex
  omega

/-- Exact reserve 26 in the historical cut, with its odd remaining cofactor. -/
theorem reserve26 (j : Nat) :
    131665394+1162261467*h j+1=2^26*cofactor j ∧ cofactor j%2=1 := by
  unfold h cofactor
  omega

theorem original_domains (j : Nat) : LowRank (index j) ∧ Eligible65 (index j) := by
  rw [show index j=308+324*(363228891890022706250881+510015580149921683079168*j) by
    rw [index_value]; omega]
  exact rankOne65Eligible _

theorem source_domains (j : Nat) :
    sourceIndex j<index j ∧ LowRank (sourceIndex j) ∧ Eligible0 (sourceIndex j) := by
  have parity : sourceIndex j%4=2 := by unfold sourceIndex; omega
  have ternary : (sourceIndex j+1)%3=1 := by unfold sourceIndex; omega
  refine ⟨by rw [index_value]; unfold sourceIndex; omega,
    ⟨2,23885296558264264127938499+33537732413930512368795648*j,by decide,by omega,?_⟩,
    ?_,?_,?_⟩
  · unfold sourceIndex
    omega
  · rintro ⟨m,e⟩
    omega
  · rintro ⟨m,e⟩
    omega
  · rintro (⟨a,k,c,e,_,_⟩ | ⟨a,k,c,e,_,_⟩) <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem originalX_base :
    Book 353058482917102070475857258 170427009623729967227828
      76 41 47565413054499011653634 := by
  unfold Book
  exact ⟨by decide,by decide,by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem sourceX_base :
    Book 286623558699171169535261984 170427009623729967227828
      44 21 11060620673696 := by
  unfold Book
  exact ⟨by decide,by decide,by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem originalY_base :
    Book 3177526346253918634282715324 2579612028292540525817357858
      32 20 53591751044 := by
  unfold Book
  exact ⟨by decide,by decide,by decide⟩

theorem originalX_book (j : Nat) :
    Book (X (index j)) (common j) 76 41 47565413054499011653634 := by
  rw [show X (index j)=353058482917102070475857258+2^76*(6561*j) by
    rw [index_value]; unfold X; omega,
    show common j=170427009623729967227828+3^41*(6561*j) by unfold common; omega]
  exact Base65K2.liftBook originalX_base _

theorem sourceX_book (j : Nat) :
    Book (X (sourceIndex j)) (common j) 44 21 11060620673696 := by
  rw [show X (sourceIndex j)=286623558699171169535261984+2^44*(22876792454961*j) by
    unfold X sourceIndex; omega,
    show common j=170427009623729967227828+3^21*(22876792454961*j) by unfold common; omega]
  exact Base65K2.liftBook sourceX_base _

theorem original_book (j : Nat) :
    Book (Y (index j)) (Y (sourceIndex j)) 32 20 53591751044 := by
  rw [show Y (index j)=3177526346253918634282715324+2^32*(1038800993736720384*j) by
    rw [index_value]; unfold Y; omega,
    show Y (sourceIndex j)=2579612028292540525817357858+3^20*(1038800993736720384*j) by
      unfold Y sourceIndex; omega]
  exact Base65K2.liftBook originalY_base _

theorem antecedents_iff (j : Nat) :
    Converges (X (index j)) ↔ Converges (X (sourceIndex j)) := by
  have original := converges_shift (X (index j)) 76
  have source := converges_shift (X (sourceIndex j)) 44
  rw [(originalX_book j).1] at original
  rw [(sourceX_book j).1] at source
  exact original.symm.trans source

theorem transfer_local (j : Nat)
    (smaller : ∀ i, i<index j → LowRank i → Eligible0 i → Transfer i) :
    Transfer (index j) := by
  intro start
  obtain ⟨price,rank,guard⟩ := source_domains j
  have source := smaller _ price rank guard ((antecedents_iff j).mp start)
  have history := converges_shift (Y (index j)) 32
  rw [(original_book j).1] at history
  exact history.mp source

def Covered (i : Nat) : Prop := ∃ j, i=index j

theorem transfer_of_covered (base : LowResidual0) {i : Nat} (covered : Covered i) : Transfer i := by
  obtain ⟨j,rfl⟩ := covered
  exact transfer_local j (fun i _ => base i)

end K2CogenticR26
