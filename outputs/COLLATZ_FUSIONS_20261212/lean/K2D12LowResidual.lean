import K2D12
import K2LowResidual

namespace K2D12LowResidual

open CollatzCharacterBridge.CoberturaInverted
open Base0Length32 VecinosResiduals

def u (h : Nat) : Nat := Base65K2.originalIndex (K2D12.parameter h)
def p (h : Nat) : Nat := 5024362098+132239526912*h
def v (h : Nat) : Nat := K2D12.sourceIndex h

def firstMeeting (h : Nat) : Nat := 2826203681+74384733888*h
def secondMeeting (h : Nat) : Nat := 9538437422+251048476872*h

theorem u_value (h : Nat) : u h=713769989240+18786186952704*h := by
  have entry := Base65K2.inputValue (K2D12.parameter h)
  change Y (u h)=10094780+15479341056*K2D12.parameter h at entry
  unfold Y K2D12.parameter at entry
  omega

theorem indices (h : Nat) : p h<v h ∧ v h<u h := by
  rw [u_value]
  unfold p v K2D12.sourceIndex
  omega

theorem origin_in_base65 (h : Nat) : LowRank (u h) ∧ Eligible65 (u h) := by
  have eq : u h=308+324*(2202993793+57982058496*h) := by rw [u_value]; omega
  rw [eq]
  exact rankOne65Eligible _

private theorem eligible0_of_phase {i : Nat} (parity : i%4=2 ∨ i%4=3)
    (ternary : (i+1)%3=1) (bound : (i+1)%8≠0) : Eligible0 i := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨m,hm⟩
    omega
  · rintro ⟨m,hm⟩
    omega
  · rintro (⟨a,_,_,atIndex,_,_⟩ | ⟨a,_,_,atIndex,_,_⟩) <;> omega

theorem first_in_base0 (h : Nat) : LowRank (p h) ∧ Eligible0 (p h) := by
  constructor
  · refine ⟨2,1256090525+33059881728*h,by decide,by omega,?_⟩
    unfold p
    simp only [Nat.reducePow]
    omega
  · apply eligible0_of_phase
    · left
      unfold p
      omega
    · unfold p
      omega
    · unfold p
      omega

theorem source_in_base0 (h : Nat) : LowRank (v h) ∧ Eligible0 (v h) := by
  constructor
  · exact ⟨0,v h+2,by decide,K2D12.rank_zero h,by simp⟩
  · apply eligible0_of_phase
    · right
      unfold v K2D12.sourceIndex
      omega
    · unfold v K2D12.sourceIndex
      omega
    · unfold v K2D12.sourceIndex
      omega

/-- Carry the convergent antecedent of the original to the first Base0 index. -/
theorem first_books (h : Nat) :
    Book (X (u h)) (firstMeeting h) 27 11 77007634 ∧
      Book (X (p h)) (firstMeeting h) 4 1 8 := by
  have origin : X (u h)=2141309967722+2^27*(419904*h) := by
    rw [u_value]
    unfold X
    simp only [Nat.reducePow]
    omega
  have auxiliary : X (p h)=15073086296+2^4*(24794911296*h) := by
    unfold X p
    simp only [Nat.reducePow]
    omega
  constructor
  · have base : Book 2141309967722 2826203681 27 11 77007634 := by unfold Book; decide
    rw [origin,firstMeeting]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using
      Base65K2.liftBook base (419904*h)
  · have base : Book 15073086296 2826203681 4 1 8 := by unfold Book; decide
    rw [auxiliary,firstMeeting]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using
      Base65K2.liftBook base (24794911296*h)

/-- After applying P(p), its consequent meets the antecedent of the D12 source. -/
theorem second_books (h : Nat) :
    Book (Y (p h)) (secondMeeting h) 7 2 22 ∧
      Book (X (v h)) (secondMeeting h) 6 3 47 := by
  have auxiliary : Y (p h)=135657776666+2^7*(27894275208*h) := by
    unfold Y p
    simp only [Nat.reducePow]
    omega
  have source : X (v h)=22609629443+2^6*(9298091736*h) := by
    unfold X v K2D12.sourceIndex
    simp only [Nat.reducePow]
    omega
  constructor
  · have base : Book 135657776666 9538437422 7 2 22 := by unfold Book; decide
    rw [auxiliary,secondMeeting]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using
      Base65K2.liftBook base (27894275208*h)
  · have base : Book 22609629443 9538437422 6 3 47 := by unfold Book; decide
    rw [source,secondMeeting]
    simpa only [Nat.reducePow,Nat.reduceMul,←Nat.mul_assoc] using
      Base65K2.liftBook base (9298091736*h)

theorem source_convergence (h : Nat) (hx : Converges (X (u h)))
    (smaller : ∀ i, i<u h → LowRank i → Eligible0 i → Transfer i) :
    Converges (Y (v h)) := by
  obtain ⟨hpv,hvu⟩ := indices h
  obtain ⟨rp,ep⟩ := first_in_base0 h
  obtain ⟨rv,ev⟩ := source_in_base0 h
  obtain ⟨origin,antecedent⟩ := first_books h
  obtain ⟨consequent,source⟩ := second_books h
  have first := (converges_shift (X (u h)) 27).mpr hx
  rw [origin.1,←antecedent.1] at first
  have atP := smaller _ (Nat.lt_trans hpv hvu) rp ep
    ((converges_shift (X (p h)) 4).mp first)
  have second := (converges_shift (Y (p h)) 7).mpr atP
  rw [consequent.1,←source.1] at second
  exact smaller _ hvu rv ev ((converges_shift (X (v h)) 6).mp second)

theorem transfer_of_smaller_base0 (h : Nat)
    (smaller : ∀ i, i<u h → LowRank i → Eligible0 i → Transfer i) :
    Transfer (u h) := by
  intro hx
  have source := source_convergence h hx smaller
  have atMeeting := (converges_shift (Y (v h)) 7).mpr source
  change Converges (TerrasClock.orbit (Y (K2D12.sourceIndex h)) 7) at atMeeting
  rw [(K2D12.source_book h).1] at atMeeting
  apply (converges_shift (Y (u h)) 31).mp
  change Converges (TerrasClock.orbit (Y (Base65K2.originalIndex (K2D12.parameter h))) 31)
  rw [(K2D12.original_book h).1]
  exact atMeeting

/-- The Base65 obligation with both of the admitted K2 families removed. -/
def RemainingLowResidual65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i=K2Transfer16.u s) →
    (¬ ∃ h, i=u h) → Transfer i

theorem restore_without_d12 (base0 : LowResidual0) (remaining : RemainingLowResidual65) :
    K2LowResidual.RemainingLowResidual65 := by
  intro i rank phase noK2
  by_cases covered : ∃ h, i=u h
  · obtain ⟨h,rfl⟩ := covered
    exact transfer_of_smaller_base0 h (fun j _ => base0 j)
  · exact remaining i rank phase noK2 covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (LowResidual0 ∧ RemainingLowResidual65) := by
  constructor
  · intro convergence
    obtain ⟨base0,remaining⟩ := K2LowResidual.convergence_iff_remaining.mp convergence
    exact ⟨base0,fun i rank phase noK2 _ => remaining i rank phase noK2⟩
  · rintro ⟨base0,remaining⟩
    exact K2LowResidual.convergence_iff_remaining.mpr ⟨base0,restore_without_d12 base0 remaining⟩

end K2D12LowResidual
