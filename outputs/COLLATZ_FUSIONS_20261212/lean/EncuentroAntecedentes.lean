import DescensoPosterior

namespace EncuentroAntecedentes

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open FuenteEtiquetada (Book)
open DescensoPosterior (originalIndex lateIndex)

def u (p : Nat) := originalIndex (32768 * p)
def w (p : Nat) := lateIndex (16 * p)

def left (p : Nat) := X (u p)
def right (p : Nat) := X (w p)

theorem left_shape (p : Nat) : left p = 645119 + (2^32 * 3^5) * p := by
  unfold left u
  rw [(DescensoPosterior.index_books _).2.2.1]
  omega

theorem right_shape (p : Nat) : right p = 34484 + (2^4 * 3^20) * p := by
  unfold right w X lateIndex
  omega

theorem index_domains (p : Nat) :
    LowRank (u p) ∧ Eligible65 (u p) ∧ ¬ Eligible0 (u p) ∧
      LowRank (w p) ∧ Eligible0 (w p) := by
  have phase : 2048 * (16 * p) = 32768 * p := by omega
  have eligible := DescensoPosterior.original_eligible65 (16 * p)
  rw [phase] at eligible
  obtain ⟨rank, guard⟩ := DescensoPosterior.late_eligible0 p
  exact ⟨(DescensoPosterior.index_ranks _).1, eligible,
    (DescensoPosterior.index_guards0 _).1, rank, guard⟩

private theorem lift_book {x z n s B : Nat} (base : Book x z n s B) (d : Nat) :
    Book (x + 2^n*d) (z + 3^s*d) n s B := by
  obtain ⟨state, odds, cost⟩ := cylinder x n d
  rw [base.1, base.2.1] at state
  exact ⟨state, odds.trans base.2.1, cost.trans base.2.2⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem left_zero : Book 645119 971 49 25 22424336835235 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem right_zero : Book 34484 971 86 51 859503511433981419480801796 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

private theorem convergence_iff_of_meeting {x y z i j : Nat}
    (hx : orbit x i = z) (hy : orbit y j = z) :
    Converges x ↔ Converges y := by
  have cx := converges_shift x i
  have cy := converges_shift y j
  rw [hx] at cx
  rw [hy] at cy
  exact cx.symm.trans cy

theorem zero_adapter : Converges (left 0) ↔ Converges (right 0) := by
  rw [left_shape, right_shape]
  simp only [Nat.mul_zero, Nat.add_zero]
  exact convergence_iff_of_meeting left_zero.1 right_zero.1

theorem zero_left_lift (a : Nat) :
    Book (left (2^82*a)) (971 + (2^65*3^30)*a) 49 25 22424336835235 := by
  have entry : left (2^82*a) = 645119 + 2^49*((2^65*3^5)*a) := by
    rw [left_shape]
    omega
  have book := lift_book left_zero ((2^65*3^5)*a)
  rw [← entry] at book
  have endpoint : 971 + 3^25*((2^65*3^5)*a) = 971 + (2^65*3^30)*a := by omega
  rwa [endpoint] at book

theorem zero_right_lift (a : Nat) :
    Book (right (2^82*a)) (971 + 3^71*a) 86 51 859503511433981419480801796 := by
  have entry : right (2^82*a) = 34484 + 2^86*(3^20*a) := by
    rw [right_shape]
    omega
  have book := lift_book right_zero (3^20*a)
  rw [← entry] at book
  have endpoint : 971 + 3^51*(3^20*a) = 971 + 3^71*a := by omega
  rwa [endpoint] at book

theorem zero_meeting_does_not_lift (a : Nat) (positive : 0 < a) :
    orbit (left (2^82*a)) 49 ≠ orbit (right (2^82*a)) 86 := by
  rw [(zero_left_lift a).1, (zero_right_lift a).1]
  omega

def parameter (r : Nat) := 95 + 2^24*r
def common (r : Nat) := 31477854089 + 3^33*r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem left_at_95 : Book 99149320673279 31477854089 56 28 37314177501243185 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

private theorem right_at_95 : Book 5299912324004 31477854089 28 13 139150292 := by
  unfold Book
  decide

theorem left_book (r : Nat) :
    Book (left (parameter r)) (common r) 56 28 37314177501243185 := by
  have entry : left (parameter r) = 99149320673279 + 2^56*(3^5*r) := by
    rw [left_shape]
    unfold parameter
    omega
  have book := lift_book left_at_95 (3^5*r)
  rw [← entry] at book
  have endpoint : 31477854089 + 3^28*(3^5*r) = common r := by unfold common; omega
  rwa [endpoint] at book

theorem right_book (r : Nat) :
    Book (right (parameter r)) (common r) 28 13 139150292 := by
  have entry : right (parameter r) = 5299912324004 + 2^28*(3^20*r) := by
    rw [right_shape]
    unfold parameter
    omega
  have book := lift_book right_at_95 (3^20*r)
  rw [← entry] at book
  have endpoint : 31477854089 + 3^13*(3^20*r) = common r := by unfold common; omega
  rwa [endpoint] at book

theorem common_is_smaller_label (r : Nat) :
    0 < common r ∧ common r < left (parameter r) ∧
      common r < right (parameter r) ∧ common r % 27 = 20 := by
  rw [left_shape, right_shape]
  unfold common parameter
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem antecedents_iff (r : Nat) :
    Converges (left (parameter r)) ↔ Converges (right (parameter r)) :=
  convergence_iff_of_meeting (left_book r).1 (right_book r).1

theorem transfer_on_progression (base0 : LowResidual0) (r : Nat) :
    Transfer (u (parameter r)) :=
  DescensoPosterior.transfer_from_late (parameter r) base0 (antecedents_iff r).mp

#print axioms index_domains
#print axioms zero_meeting_does_not_lift
#print axioms left_book
#print axioms right_book
#print axioms common_is_smaller_label
#print axioms antecedents_iff
#print axioms transfer_on_progression

end EncuentroAntecedentes
