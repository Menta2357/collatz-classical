import NexoStable128
namespace NexoFree121
open NexoMatch42 NexoPhysical44 CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
open K2Hits320 K2Assembly320 NexoJump65
theorem jump (n m s t : Nat) (h : NexoJump65.ok n m s t = true) (z : Nat) :
    orbit (Y (label w n z)) s = orbit (X (label w m z)) t := by
  unfold NexoJump65.ok at h
  obtain ⟨hy,hx,e,c⟩ := of_decide_eq_true h
  have a : Y (label w n z) = by0 n + ay n * z := by
    unfold Y label w by0 ay
    unfold Y
    ring
  have b : X (label w m z) = bx m + ax m * z := by
    unfold X label w bx ax
    unfold X
    ring
  rw [a,b,hy,hx,Nat.mul_assoc (2^s),Nat.mul_assoc (2^t),
    (R370Cut149.liftOrbit s _ _).2,(R370Cut149.liftOrbit t _ _).2,e,
    ← Nat.mul_assoc,← Nat.mul_assoc,c]
theorem payOne (z : Nat) (pay : ∀ n ∈ NexoSkip113.pending, Transfer (label w n z))
    (n : Nat) (lo : 0<n) (hi : n≤824) (h : keep n=true) : Transfer (label w n z) := by
  have a := List.all_eq_true.mp NexoSkip113.cover n (List.mem_range'.mpr ⟨n-1, by omega, by omega⟩)
  unfold NexoSkip113.test at a
  exact ((of_decide_eq_true a) h).elim (pay n) (fun b => sync n z b)
#check payOne
theorem start (z : Nat) (ht : Converges (X (idxA 824 z))) (payAll : ∀ n, 0<n → n≤824 → keep n=true → Transfer (label w n z)) :
    Converges (X (idxA 0 z)) := by
  have aux : ∀ d p : Nat, p≤824 → 824≤p+d → Visible p → Converges (X (idxA p z)) := by
    intro d
    induction d with
    | zero =>
       intro p le ge _
       have e : p=824 := by omega
       rw [e]
       exact ht
    | succ d ih =>
       intro p le ge vis
       by_cases eq : p=824
       · rw [eq]
         exact ht
       apply (converges_shift _ (ticks p)).mp
       rw [physical p z (by omega)]
       by_cases ex : ∃ m s t : Nat,(p+1,m,s,t)∈hits
       · obtain ⟨m,s,t,mem⟩ := ex
         obtain ⟨⟨_,gt,lm⟩,vm⟩ := ends mem
         have prev := ih m lm (by omega) vm
         have nz : m≠0 := by omega
         have nxt : idxA m z = label w m z := by simp [idxA,src,label,nz]
         rw [nxt] at prev
         apply (converges_shift _ s).mp
         rw [jump (p+1) m s t (List.all_eq_true.mp NexoLinks66.book (p+1,m,s,t) mem) z]
         exact (converges_shift _ t).mpr prev
       · obtain ⟨vn,ke⟩ := walk vis ex
         have prev := ih (p+1) (by omega) (by omega) vn
         have nxt : idxA (p+1) z = label w (p+1) z := by simp [idxA,src,label]
         rw [nxt] at prev
         exact payAll _ (by omega) (by omega) ke prev
  exact aux 824 0 (by decide) (by decide) origin
end NexoFree121
