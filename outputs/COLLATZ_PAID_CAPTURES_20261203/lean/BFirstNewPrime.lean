import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.BFirstNewPrime

open A2SecondSwitchWordCompiler (compile_word)
open StagedCylinder (Segment compose)

def seed (t : Nat) : Nat := 187+576*t
def pivot (t : Nat) : Nat := 211+648*t
def entryCofactor (t : Nat) : Nat := 47+144*t
def exitCofactor (t : Nat) : Nat := 53+162*t
def afterOne (t : Nat) : Nat := 317+972*t
def afterTwo (t : Nat) : Nat := 238+729*t

/-- The first block grows while retaining the complete original book. -/
theorem firstPair (t : Nat) :
    Segment (seed t) (pivot t) 2 3 5 ∧ seed t<pivot t := by
  have history : Segment (seed t) (pivot t) 2 3 5 :=
    compile_word [1,2] (by unfold seed; omega) (by unfold seed; omega)
      (by unfold pivot; omega) (by unfold pivot; omega)
      (by intro a member; simp at member; omega)
      (by change 8*pivot t=9*seed t+5; unfold seed pivot; omega)
  exact ⟨history,by unfold seed pivot; omega⟩

/-- Both shifted endpoints have exactly two factors of two in their
successors by one. The two remaining odd cofactors are coprime. -/
theorem cofactorRenewal (t : Nat) :
    seed t+1=4*entryCofactor t ∧ pivot t+1=4*exitCofactor t ∧
      entryCofactor t%2=1 ∧ exitCofactor t%2=1 ∧ 1<exitCofactor t ∧
      8*exitCofactor t=9*entryCofactor t+1 ∧
      Nat.gcd (entryCofactor t) (exitCofactor t)=1 := by
  have relation : 8*exitCofactor t=9*entryCofactor t+1 := by
    unfold entryCofactor exitCofactor
    omega
  have left := Nat.dvd_trans (Nat.gcd_dvd_left (entryCofactor t) (exitCofactor t))
    (Nat.dvd_mul_left (entryCofactor t) 9)
  have right := Nat.dvd_trans (Nat.gcd_dvd_right (entryCofactor t) (exitCofactor t))
    (Nat.dvd_mul_left (exitCofactor t) 8)
  rw [relation] at right
  refine ⟨?_,?_,?_,?_,?_,relation,Nat.dvd_one.mp ((Nat.dvd_add_iff_right left).2 right)⟩
  all_goals simp only [seed,pivot,entryCofactor,exitCofactor] <;> omega

private theorem throughOne (t : Nat) : Segment (seed t) (afterOne t) 3 4 23 := by
  have one : Segment (pivot t) (afterOne t) 1 1 1 :=
    compile_word [1] (by unfold pivot; omega) (by unfold pivot; omega)
      (by unfold afterOne; omega) (by unfold afterOne; omega)
      (by intro a member; simp at member; omega)
      (by change 2*afterOne t=3*pivot t+1; unfold pivot afterOne; omega)
  exact compose (firstPair t).1 one

private theorem throughTwo {t : Nat} (odd : t%2=1) :
    Segment (seed t) (afterTwo t) 4 6 85 := by
  have two : Segment (afterOne t) (afterTwo t) 1 2 1 :=
    compile_word [2] (by unfold afterOne; omega) (by unfold afterOne; omega)
      (by unfold afterTwo; omega) (by unfold afterTwo; omega)
      (by intro a member; simp at member; omega)
      (by change 4*afterTwo t=3*afterOne t+1; unfold afterOne afterTwo; omega)
  exact compose (throughOne t) two

private theorem valuationAtLeast {x a k : Nat} (factor : 3*x+1=2^a*step x)
    (divides : 2^k ∣ 3*x+1) : k≤a := by
  by_cases bound : k≤a
  · exact bound
  · have power : 2^(a+1) ∣ (2:Nat)^k := Nat.pow_dvd_pow 2 (by omega)
    exact False.elim ((P5R3S5.exact_reserve (step_odd x) factor).2 (Nat.dvd_trans power divides))

/-- The true valuation is left free above three. -/
theorem descentEven {t : Nat} (even : t%2=0) :
    ∃ a : Nat, 3≤a ∧ Segment (seed t) (step (afterOne t)) 4 (4+a) 85 ∧
      step (afterOne t)<seed t := by
  have positive : 0<afterOne t := by unfold afterOne; omega
  have odd : afterOne t%2=1 := by unfold afterOne; omega
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor (afterOne t) odd
  have divides : (2:Nat)^3 ∣ 3*afterOne t+1 :=
    Nat.dvd_of_mod_eq_zero (by unfold afterOne; omega)
  have strong := valuationAtLeast factor divides
  have power : 8≤(2:Nat)^a := Nat.pow_le_pow_right (by decide : 0<2) strong
  have bound : 8*step (afterOne t)≤3*afterOne t+1 := by
    rw [factor]
    exact Nat.mul_le_mul_right _ power
  have below : step (afterOne t)<seed t := by
    unfold afterOne seed at *
    omega
  exact ⟨a,strong,compose (throughOne t) (P5R3S5.step_segment _ a positive odd live factor),below⟩

/-- The extra physical two allows descent in the residue three. -/
theorem descentThree {t : Nat} (phase : t%4=3) :
    ∃ a : Nat, 2≤a ∧ Segment (seed t) (step (afterTwo t)) 5 (6+a) 319 ∧
      step (afterTwo t)<seed t := by
  have inputOdd : t%2=1 := by omega
  have positive : 0<afterTwo t := by unfold afterTwo; omega
  have odd : afterTwo t%2=1 := by unfold afterTwo; omega
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor (afterTwo t) odd
  have divides : (2:Nat)^2 ∣ 3*afterTwo t+1 :=
    Nat.dvd_of_mod_eq_zero (by unfold afterTwo; omega)
  have strong := valuationAtLeast factor divides
  have power : 4≤(2:Nat)^a := Nat.pow_le_pow_right (by decide : 0<2) strong
  have bound : 4*step (afterTwo t)≤3*afterTwo t+1 := by
    rw [factor]
    exact Nat.mul_le_mul_right _ power
  have below : step (afterTwo t)<seed t := by
    unfold afterTwo seed at *
    omega
  exact ⟨a,strong,compose (throughTwo inputOdd)
    (P5R3S5.step_segment _ a positive odd live factor),below⟩

/-- Three parameter residues have a certified descent under the same seed. -/
theorem covered (t : Nat) (phase : t%4≠1) : A2CertifiedLanding.Descended (seed t) := by
  by_cases even : t%2=0
  · obtain ⟨a,_,history,below⟩ := descentEven even
    exact ⟨_,4,4+a,85,step_pos _,step_odd _,below,history⟩
  · have three : t%4=3 := by omega
    obtain ⟨a,_,history,below⟩ := descentThree three
    exact ⟨_,5,6+a,319,step_pos _,step_odd _,below,history⟩

end CollatzCharacterBridge.BFirstNewPrime
