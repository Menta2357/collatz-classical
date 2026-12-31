import NexoSync112
import NexoFold68
namespace NexoSkip113
open K2Hits320 K2Assembly320 NexoMatch42 NexoPhysical44 NexoAffine107 NexoJump65
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
theorem jump (n m s t : Nat) (h : NexoJump65.ok n m s t = true) (z : Nat) :
    orbit (Y (label w n z)) s = orbit (X (label w m z)) t := by
  unfold NexoJump65.ok at h
  obtain ⟨hy,hx,e,c⟩ := of_decide_eq_true h
  have a : Y (label w n z) = by0 n + ay n * q z := by
    unfold Y label w q by0 ay
    unfold Y
    ring
  have b : X (label w m z) = bx m + ax m * q z := by
    unfold X label w q bx ax
    unfold X
    ring
  rw [a,b,hy,hx,Nat.mul_assoc (2^s),Nat.mul_assoc (2^t),
    (R370Cut149.liftOrbit s _ _).2,(R370Cut149.liftOrbit t _ _).2,e,
    ← Nat.mul_assoc,← Nat.mul_assoc,c]
def pending : List Nat := [16, 18, 38, 47, 65, 70, 78, 88, 93, 107, 115, 121, 122, 125, 126, 129, 131, 141, 151, 158, 165, 172, 174, 181, 184, 189, 193, 200, 206, 213, 214, 221, 223, 235, 248, 251, 282, 291, 292, 295, 313, 316, 330, 332, 333, 335, 349, 357, 369, 380, 382, 401, 410, 417, 419, 423, 426, 440, 443, 444, 446, 459, 465, 466, 470, 471, 473, 481, 482, 487, 510, 515, 521, 524, 529, 535, 541, 552, 554, 558, 559, 579, 580, 582, 587, 591, 602, 603, 604, 620, 625, 626, 627, 644, 650, 654, 658, 662, 673, 675, 676, 683, 694, 704, 712, 715, 716, 718, 719, 735, 736, 743, 756, 758, 760, 766, 769, 771, 772, 775, 780, 781, 782, 785, 786, 788, 799, 800, 802, 804, 805, 806, 807, 809, 812, 813, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824]
def test (n : Nat) := decide (keep n=true → n ∈ pending ∨ n ∈ NexoSync112.bank.map Prod.fst)
theorem cover : (List.range' 1 824).all test=true := by decide +kernel
theorem payOne (z : Nat) (pay : ∀ n ∈ pending, Transfer (label w n z))
    (n : Nat) (lo : 0<n) (hi : n≤824) (h : keep n=true) : Transfer (label w n z) := by
  have a := List.all_eq_true.mp cover n (List.mem_range'.mpr ⟨n-1, by omega, by omega⟩)
  unfold test at a
  exact ((of_decide_eq_true a) h).elim (pay n) (fun b => NexoSync112.transfer n z b)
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
       rw [NexoAffine107.physical p z (by omega)]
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
end NexoSkip113
