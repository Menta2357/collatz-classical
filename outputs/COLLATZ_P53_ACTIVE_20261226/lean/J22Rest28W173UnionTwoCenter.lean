import J22Rest28W173TwoCenter
namespace J22Rest28W173UnionTwoCenter
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def Proposed (i : Nat) : Prop :=
  J22Rest28W173Union26.Proposed i ∨ J22Rest28W173TwoCenter.Proposed i
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i (h|h)
  · exact J22Rest28W173Union26.solves i h
  · exact J22Rest28W173TwoCenter.solves i h

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  intro hp
  have ho : LiveNow i ∧ ¬Joint1001.Candidate i := by
    rcases hp with h|h
    · exact ⟨((J22Rest28W173Union26.exact_delta i).mpr h).1, ((J22Rest28W173Union26.exact_delta i).mpr h).2.1⟩
    · exact ⟨((J22Rest28W173TwoCenter.exact_delta i).mpr h).1, ((J22Rest28W173TwoCenter.exact_delta i).mpr h).2.1⟩

  exact ⟨ho.1,ho.2,Or.inr hp⟩

theorem absorbed770 (i : Nat) (h : J22Rest28W173Even770.Proposed i) :
    J22Rest28W173TwoCenter.Proposed i := by
  obtain ⟨v,_,rfl⟩ := h
  refine ⟨92+256*v,?_⟩
  have e : J22Rest28W173Even770.z v=106+2048*(92+256*v) := by
    unfold J22Rest28W173Even770.z
    omega
  rw [e]

def supports : List (Nat×Nat) :=
  (106,2048) :: (J22Rest28W173Union26.supports.filter fun p => decide (p ≠ (188522,524288)))

def apart (p q : Nat×Nat) : Bool :=
  decide (p.1%Nat.gcd p.2 q.2 ≠ q.1%Nat.gcd p.2 q.2)
def matrixOK (p q : Nat×Nat) : Bool := decide (p=q) || apart p q

theorem matrix : supports.all (fun p => supports.all (matrixOK p)) = true := by decide +kernel
theorem supportCount : supports.length=26 := by decide +kernel

theorem disjoint {p q : Nat×Nat} (hp : p∈supports) (hq : q∈supports)
    (hne : p≠q) (u v : Nat) : p.1+p.2*u≠q.1+q.2*v := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp matrix _ hp) _ hq
  simp only [matrixOK,apart,Bool.or_eq_true,decide_eq_true_eq] at h
  have hdiff := h.resolve_left hne
  intro eq
  have dl : p.2 % Nat.gcd p.2 q.2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have dr : q.2 % Nat.gcd p.2 q.2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have e := congrArg (fun x : Nat => x%Nat.gcd p.2 q.2) eq
  simp only [Nat.add_mod,Nat.mul_mod,dl,dr,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at e
  exact hdiff e

end J22Rest28W173UnionTwoCenter
