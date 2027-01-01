import NexoPhase1021Live
import Job101Phase1021Shadow39Delta
namespace NexoR370Job101ActualSource
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def a : Nat := 960392620536757245
def j : Nat := 113952835346890629
theorem exclusions (i : Nat) (ph : i%2048=1925) :
    ¬Fusion701Pruned.NeighborGuard i ∧ ¬Base0Direct27.Direct i ∧ ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
  refine ⟨?_,?_,?_⟩
  · rintro (⟨a,k,c,e,g,_⟩|⟨a,k,c,e,g,_⟩)
    · omega
    · have h : 32*4^k*c=32*(4^k*c) := by ac_rfl
      rw [h] at g
      omega
  · rintro ⟨s,rev,h,c,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,s,h,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega
theorem live : LiveNow j ∧ ¬Joint1001.Candidate j := by
  obtain ⟨ng,dr,fv⟩:=exclusions j (by decide)
  exact NexoPhase1021Live.alive (p:=⟨j,0⟩) (w:=0) (by decide +kernel) (by decide +kernel) ng dr fv
theorem price : NewDown a j := by unfold NewDown; decide +kernel
theorem outsideR370 : j%27 ≠ 0 := by decide
#print axioms live
#print axioms price
#print axioms outsideR370
end NexoR370Job101ActualSource
