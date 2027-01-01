import Q19R7
import LastEvenDelta
namespace NexoR7FreshAfterRows
open Q19Second (org)
open CentralBridge
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem outside (v : Nat)
    (test : LastEvenRows.frozen.all (fun w => decide (v%2^(w.k+26) ≠ w.a%2^(w.k+26))) = true) :
    ¬LastEvenRows.Guard (Q19PairHeight.T v) := by
  rintro ⟨w,mem,n,e⟩
  have bad : v%2^(w.k+26) ≠ w.a%2^(w.k+26) := of_decide_eq_true (List.all_eq_true.mp test w mem)
  dsimp [LastEvenRows.idx,Q19PairHeight.T] at e
  have e' : v=w.a+2^(w.k+26)*n := by omega
  apply bad
  rw [e',Nat.add_mod,Nat.mul_mod]
  simp

theorem witness3 : LiveNow (org 32734593860226) ∧ ¬LastEvenDelta.Updated (org 32734593860226) := by
  obtain ⟨hl,old⟩ := NexoR7Fresh.witness3
  refine ⟨hl,?_⟩
  rintro (prev|⟨t,g,eq⟩)
  · exact old prev
  · have e : t=32734593860226 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eq
      omega
    subst t
    have hg := outside 4091824232528 (by decide +kernel)
    exact hg (by simpa only [Q19PairHeight.T] using g)
#print axioms witness3

theorem witness4 : LiveNow (org 24990687535610) ∧ ¬LastEvenDelta.Updated (org 24990687535610) := by
  obtain ⟨hl,old⟩ := NexoR7Fresh.witness4
  refine ⟨hl,?_⟩
  rintro (prev|⟨t,g,eq⟩)
  · exact old prev
  · have e : t=24990687535610 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eq
      omega
    subst t
    have hg := outside 3123835941951 (by decide +kernel)
    exact hg (by simpa only [Q19PairHeight.T] using g)
#print axioms witness4

theorem witness5 : LiveNow (org 23500860476778) ∧ ¬LastEvenDelta.Updated (org 23500860476778) := by
  obtain ⟨hl,old⟩ := NexoR7Fresh.witness5
  refine ⟨hl,?_⟩
  rintro (prev|⟨t,g,eq⟩)
  · exact old prev
  · have e : t=23500860476778 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eq
      omega
    subst t
    have hg := outside 2937607559597 (by decide +kernel)
    exact hg (by simpa only [Q19PairHeight.T] using g)
#print axioms witness5
end NexoR7FreshAfterRows
