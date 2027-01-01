import NexoRootMinimumPartition
import NexoMinimumTernaryPartition
namespace NexoRootMinimumCombined
open Pruned370 NexoReserveMinimalOneArm NexoR370BoundedWitness
open NexoR370BoundedExtractor NexoR370ComponentExtractor
open NexoRootMinimumPartition NexoMinimumTernaryPartition
open Selector370Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def candidates : List Prog := residual 3 4 partition
def Candidate (n : Nat) : Prop :=
  (∃ p ∈ candidates, ∃ v, n=p.eval v) ∧ n%2187 ∈ allowed
theorem certified (n : Nat) (bad : MinimalBad n) : Candidate n :=
  ⟨minimalLocate n bad,NexoMinimumTernaryPartition.locate n bad⟩
theorem countDyadic : candidates.length=532 := by decide +kernel
theorem countTernary : allowed.length=1174 := NexoMinimumTernaryPartition.count
def weight : Nat := candidates.foldl (fun total p => total+4194304/p.d) 0
theorem weightExact : weight=120326 := by decide +kernel
theorem modulus : candidates.all (fun p=>decide (0<p.d ∧ p.d∣4194304 ∧ p.a<p.d))=true := by decide +kernel
theorem extract (n : Nat) (bad : MinimalBad n) :
    Candidate n ∧ ∃ s, Rem root s ∧ Outside n (81*s+2) ∧ Join n (729*s+20) ∧ Yval s≤B*n :=
  ⟨certified n bad,bounded_witness n bad⟩
theorem classicalClosure (cover : ∀ n, Candidate n → ¬MinimalBad n) :
    ∀ n, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n := by
  have all : ∀ n : Nat, 0<n → Conv n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pos
      by_cases h : Conv n
      · exact h
      · have bad : MinimalBad n := ⟨pos,h,fun m hp hl=>ih m hl hp⟩
        exact (cover n (certified n bad) bad).elim
  exact fun n hp => (R370OrbitAdapter.conv_eq n).mp (all n hp)
#print axioms certified
#print axioms weightExact
#print axioms modulus
#print axioms extract
#print axioms classicalClosure
end NexoRootMinimumCombined
