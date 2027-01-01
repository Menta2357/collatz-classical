import Mer534

namespace Mer535
open TerrasClock Mer534

theorem cap {N U j T L : Nat} (hn : 0<N) (first : N≤orbit U j)
    (last : orbit U (j+T)≤2*N) (cnt : L≤oddCount (orbit U j) T) :
    3^L≤2^(T+1) := by
  rw [orbit_add] at last
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 3^oddCount (orbit U j) T * orbit U j :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) cnt) first
    _ ≤ 2^T * orbit (orbit U j) T := by
      rw [exact_book]
      exact Nat.le_add_right _ _
    _ ≤ 2^T*(2*N) := Nat.mul_le_mul_left _ last
    _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem fifteen {N U j : Nat} {ts : List Nat} (hn : 2048≤N)
    (v : Visits N U j ts) (ok : ∀ t ∈ ts, t=3 ∨ t=6) : ts.sum≤15 := by
  obtain ⟨cnt,last⟩ := Mer534.chain hn v ok
  have rate := Mer532.mixRate ok
  have upper := cap (by omega : 0<N) (Mer534.start v).1 last cnt
  have := Mer532.limit upper (Nat.le_of_eq rate)
  omega

theorem longStart {N U j : Nat} {ts : List Nat} (hn : 2048≤N)
    (v : Visits N U j ts) (ok : ∀ t ∈ ts, t=3 ∨ t=6) (long : 12≤ts.sum) :
    orbit U (j+1)≤2*N ∧ (orbit U j % 2=1 → 3*orbit U j<4*N) := by
  have h : orbit U (j+1)≤2*N := by
    apply Nat.le_of_not_gt
    intro out
    have := Mer534.external hn v out ok
    omega
  refine ⟨h, ?_⟩
  intro odd
  rw [orbit_succ] at h
  have := shortcut_odd odd
  omega

theorem witness :
    Visits 39414 39414 0 [3,3,3,3,3] ∧
    (List.range 16).map (orbit 39414) =
      [39414,19707,29561,44342,22171,33257,49886,24943,
       37415,56123,84185,126278,63139,94709,142064,71032] := by
  simp only [Visits]
  decide

theorem firstReturns :
    ∀ i : Fin 16,
      (i.val%3=0 → 39414≤orbit 39414 i.val ∧ orbit 39414 i.val≤78828) ∧
      (i.val%3≠0 → if i.val<9 then orbit 39414 i.val<39414
        else 78828<orbit 39414 i.val) := by
  decide

end Mer535
