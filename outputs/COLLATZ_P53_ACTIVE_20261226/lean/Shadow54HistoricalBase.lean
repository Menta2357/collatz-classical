import ShadowTernaryCleanFrontier
namespace Shadow54HistoricalBase
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def Exterior (i : Nat) : Prop := Clean i ∧ i%54≠9 ∧ i%128≠103 ∧ i%32≠17
def BoundedExterior (C a : Nat) : Prop :=
  (∀ i, Exterior i → 2*i+1≤C*(2*a+1) → Transfer i) → Transfer a

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem prior (i : Nat) (ex : Exterior i) (bad : ¬Transfer i) : TailCleanLast54.Prior i := by
  obtain ⟨⟨odd,h3,h8192,h15,h45⟩,h54,h103,h17⟩ := ex
  have E : VecinosResiduals.Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      exact h3 (by omega)
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      exact h8192 (by omega)
    · exact fun g => bad (P53Flex.neighborTransfer g)
  exact A7971387.priorNo54 i odd E h15 (fun d => bad (Base0Direct27.transfer i d)) h45 h103 h54
    (fun h => h17 (Base0Corte58Q12.removed58Phase h))
end Shadow54HistoricalBase
