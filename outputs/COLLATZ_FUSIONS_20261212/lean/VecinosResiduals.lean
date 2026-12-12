import VecinosRank
import Fusion701Cobertura

namespace VecinosResiduals

open CollatzCharacterBridge.CoberturaInverted
open VecinosRank

def LowRank (u : Nat) : Prop :=
  ∃ j d : Nat, j<14 ∧ d%2=1 ∧ u+2=2^j*d

def Eligible0 (u : Nat) : Prop :=
  ¬3 ∣ (u+1) ∧ ¬8192 ∣ (u+1) ∧ ¬Fusion701Pruned.NeighborGuard u

def Eligible65 (u : Nat) : Prop :=
  u%81=65 ∧ ¬4096 ∣ (u+1) ∧
    ¬(Fusion701Pruned.Odd65Guard u ∨ Fusion701Pruned.Even65Guard u ∨
      Fusion701Cobertura.H0Guard u)

def LowResidual0 : Prop := ∀ u, LowRank u → Eligible0 u → Transfer u
def LowResidual65 : Prop := ∀ u, LowRank u → Eligible65 u → Transfer u

private theorem eligible0_of_mods {u : Nat} (two : u%4=2) (three : (u+1)%3≠0) :
    Eligible0 u := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨m,hm⟩
    omega
  · rintro ⟨m,hm⟩
    omega
  · rintro (⟨a,_,_,ha,_,_⟩ | ⟨a,_,_,ha,_,_⟩) <;> omega

theorem auxiliariesEligible0 (k d : Nat) (positive : 0<d) :
    Eligible0 (firstAux k d) ∧ Eligible0 (secondAux k d) := by
  have p3 : 0<3^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have p2 : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  exact ⟨eligible0_of_mods (by unfold firstAux; omega) (by unfold firstAux; omega),
    eligible0_of_mods (by unfold secondAux; omega) (by unfold secondAux; omega)⟩

private theorem dyadicFactor (n : Nat) (positive : 0<n) :
    ∃ j d : Nat, d%2=1 ∧ n=2^j*d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,odd,by simp⟩
    · obtain ⟨j,d,hd,eq⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨j+1,d,hd,?_⟩
      calc
        n=2*(n/2) := by omega
        _=2*(2^j*d) := by rw [eq]
        _=2^(j+1)*d := by rw [Nat.pow_succ]; ac_rfl

private theorem indexAt {u j d k : Nat} (rank : j=14+k) (entry : u+2=2^j*d) :
    u=index k d := by
  rw [rank,Nat.pow_add,show (2:Nat)^14=16384 by decide,Nat.mul_assoc] at entry
  unfold index
  omega

private theorem liftHigh (k d : Nat) (odd : d%2=1)
    (smaller : ∀ j<14+k, ∀ u b : Nat, b%2=1 → u+2=2^j*b → Eligible0 u → Transfer u) :
    Transfer (index k d) := by
  have positive : 0<d := by omega
  obtain ⟨a,b,ha,hb,left,right⟩ := auxiliaryRanks k d odd
  obtain ⟨eligibleLeft,eligibleRight⟩ := auxiliariesEligible0 k d positive
  exact transferOfAuxiliaries k d positive
    (smaller 2 (by omega) (firstAux k d) a ha left eligibleLeft)
    (smaller (3+k) (by omega) (secondAux k d) b hb right eligibleRight)

private theorem transferOnBase0 (base : LowResidual0) (j : Nat) :
    ∀ u d : Nat, d%2=1 → u+2=2^j*d → Eligible0 u → Transfer u := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro u d odd entry eligible
    by_cases small : j<14
    · exact base u ⟨j,d,small,odd,entry⟩ eligible
    · let k := j-14
      have rank : j=14+k := by dsimp [k]; omega
      rw [indexAt rank entry]
      exact liftHigh k d odd fun a lower => ih a (by omega)

theorem restoreResidual0 (base : LowResidual0) : Fusion701Cobertura.Residual0 := by
  intro u phase bound guards
  obtain ⟨j,d,odd,entry⟩ := dyadicFactor (u+2) (by omega)
  exact (Fusion701Cobertura.same_transfer u).mpr
    (transferOnBase0 base j u d odd entry ⟨phase,bound,guards⟩)

theorem highTransferFromLow0 (base : LowResidual0) (u k d : Nat)
    (odd : d%2=1) (entry : u+2=2^(14+k)*d) : Transfer u := by
  rw [indexAt rfl entry]
  exact liftHigh k d odd fun j _ => transferOnBase0 base j

theorem restoreResidual65 (base0 : LowResidual0) (base65 : LowResidual65) :
    Fusion701Cobertura.Residual65 := by
  intro u phase bound guards
  apply (Fusion701Cobertura.same_transfer u).mpr
  obtain ⟨j,d,odd,entry⟩ := dyadicFactor (u+2) (by omega)
  by_cases small : j<14
  · exact base65 u ⟨j,d,small,odd,entry⟩ ⟨phase,bound,guards⟩
  · let k := j-14
    have rank : j=14+k := by dsimp [k]; omega
    rw [rank] at entry
    exact highTransferFromLow0 base0 u k d odd entry

theorem convergenceIffLowResiduals :
    (∀ n : Nat, 0<n → Converges n) ↔ (LowResidual0 ∧ LowResidual65) := by
  constructor
  · intro convergence
    exact ⟨fun u _ _ _ => convergence (Y u) (by unfold Y; omega),
      fun u _ _ _ => convergence (Y u) (by unfold Y; omega)⟩
  · rintro ⟨base0,base65⟩
    exact Fusion701Cobertura.positive_convergence_iff_residuals.mpr
      ⟨restoreResidual0 base0,restoreResidual65 base0 base65⟩

theorem rankOne65Progression (u : Nat) :
    u%81=65 ∧ (∃ d : Nat, d%2=1 ∧ u+2=2*d) ↔ (∃ s : Nat, u=308+324*s) := by
  constructor
  · rintro ⟨phase,d,odd,entry⟩
    have form : u=81*(u/81)+65 := by omega
    have qPhase : (u/81)%4=3 := by omega
    refine ⟨u/81/4,?_⟩
    omega
  · rintro ⟨s,rfl⟩
    exact ⟨by omega,155+162*s,by omega,by omega⟩

theorem rankOne65Eligible (s : Nat) : LowRank (308+324*s) ∧ Eligible65 (308+324*s) := by
  constructor
  · exact ⟨1,155+162*s,by decide,by omega,by simp only [Nat.pow_one]; omega⟩
  · refine ⟨by omega,?_,?_⟩
    · rintro ⟨m,hm⟩
      omega
    · rintro (⟨t,eq⟩ | ⟨j,_,_,_,eq,_,_,_⟩ | ⟨t,eq,_⟩)
      · unfold Base65Odd.seed at eq
        omega
      · unfold Base65Nexo.seed at eq
        omega
      · unfold Base65H0.seed Base65Nexo.seed at eq
        omega

end VecinosResiduals
